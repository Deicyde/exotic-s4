/-
Bigraded complexes over a commutative ring, in the conventions of
"Exotic four-spheres detected by Khovanov homology" (paper X, l.211-217) and
"Gluing, sweep operators and skein width in dimension four" (paper F, l.205-217).
-/
module

public import Mathlib

/-!
# Bigraded complexes

A `GComplex k` is a `k`-module `V` with a bigrading `deg h q` (`h` homological, written
cohomologically; `q` quantum), a differential of bidegree `(1, 0)` and the parity operator
`sgn = (-1)^h` that governs Koszul signs ("Signs always use the original `h`", F l.212-213).
The diagonal grading is `δ = h + q` (X l.215).

We use one total module with a family of submodules rather than a family of types, so that
tensor products, direct sums and bar constructions are plain `TensorProduct`s and `DirectSum`s.

Skeleton status: all data are real definitions. `Prop` fields of the constructions
(`shift`, `tensor`, `sum`, `cone`) are proof obligations, tracked in `PLAN.md` as node `H.1`.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

/-- A bigraded complex of `k`-modules: bidegree `(h, q)`, differential of bidegree `(1, 0)`,
parity operator `sgn = (-1)^h`. (X l.211-217; F l.205-213.) -/
structure GComplex (k : Type) [CommRing k] where
  /-- The total module. -/
  V : Type
  [acg : AddCommGroup V]
  [mod : Module k V]
  /-- The homogeneous part of bidegree `(h, q)`. -/
  deg : ℤ → ℤ → Submodule k V
  /-- The differential, of bidegree `(1, 0)`. -/
  d : V →ₗ[k] V
  /-- The parity operator `(-1)^h`. -/
  sgn : V →ₗ[k] V
  isInternal : DirectSum.IsInternal (fun p : ℤ × ℤ => deg p.1 p.2)
  d_sq : d ∘ₗ d = 0
  d_deg : ∀ h q x, x ∈ deg h q → d x ∈ deg (h + 1) q
  sgn_deg : ∀ h q x, x ∈ deg h q → sgn x = (Int.negOnePow h : ℤ) • x

attribute [instance] GComplex.acg GComplex.mod

namespace GComplex

variable {k : Type} [CommRing k]

/-- Cocycles. -/
def cocycles (A : GComplex k) : Submodule k A.V := LinearMap.ker A.d

/-- Coboundaries. -/
def coboundaries (A : GComplex k) : Submodule k A.V := LinearMap.range A.d

/-- Total cohomology, as a `k`-module. -/
abbrev H (A : GComplex k) : Type :=
  A.cocycles ⧸ (A.coboundaries.comap A.cocycles.subtype)

/-- The cohomology class of a cocycle. -/
def cls (A : GComplex k) (x : A.V) (hx : A.d x = 0) : A.H :=
  Submodule.Quotient.mk ⟨x, hx⟩

/-- The part `H^{h,q}` of cohomology. -/
def Hdeg (A : GComplex k) (h q : ℤ) : Submodule k A.H :=
  ((A.deg h q).comap A.cocycles.subtype).map (Submodule.mkQ _)

/-- The diagonal part `H_δ^n = ⨁_{h+q=n} H^{h,q}` (X l.215-216). -/
def Hδ (A : GComplex k) (n : ℤ) : Submodule k A.H := ⨆ h : ℤ, A.Hdeg h (n - h)

/-- `H_δ^{<n}(A) = 0`: the cohomology is supported in `δ ≥ n`. -/
def CohGE (A : GComplex k) (n : ℤ) : Prop := ∀ m : ℤ, m < n → A.Hδ m = ⊥

/-- `H^{h,*}(A) = 0` for `h > n`: the cohomology is supported in homological degrees `≤ n`. -/
def CohHLE (A : GComplex k) (n : ℤ) : Prop := ∀ h q : ℤ, n < h → A.Hdeg h q = ⊥

/-- A chain map of bidegree `(0, 0)`. -/
structure Hom (A B : GComplex k) where
  /-- The underlying linear map. -/
  f : A.V →ₗ[k] B.V
  comm : f ∘ₗ A.d = B.d ∘ₗ f
  deg_le : ∀ h q, A.deg h q ≤ (B.deg h q).comap f

namespace Hom

variable {A B C : GComplex k}

/-- The identity chain map. -/
def id (A : GComplex k) : Hom A A where
  f := LinearMap.id
  comm := rfl
  deg_le _ _ := le_rfl

/-- Composition of chain maps. -/
def comp (g : Hom B C) (f : Hom A B) : Hom A C where
  f := g.f ∘ₗ f.f
  comm := by
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]
  deg_le h q x hx := g.deg_le h q (f.deg_le h q hx)

/-- The induced map on total cohomology. -/
def mapH (φ : Hom A B) : A.H →ₗ[k] B.H :=
  Submodule.mapQ _ _
    (φ.f.restrict (p := A.cocycles) (q := B.cocycles) (fun x hx => by
      have h := LinearMap.congr_fun φ.comm x
      simp only [LinearMap.comp_apply] at h
      simp only [cocycles, LinearMap.mem_ker] at hx ⊢
      rw [← h, hx, map_zero]))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨φ.f y, ?_⟩
      have h := LinearMap.congr_fun φ.comm y
      simp only [LinearMap.comp_apply] at h
      simp only [Submodule.coe_subtype] at hy
      simp [← h, hy])

/-- A quasi-isomorphism: a bijection on total cohomology. Since `mapH` respects bidegrees
this is a bijection on each `H^{h,q}`. -/
def QuasiIso (φ : Hom A B) : Prop := Function.Bijective φ.mapH

end Hom

/-- Two complexes are quasi-isomorphic through a zigzag of length at most two. -/
def QuasiIsomorphic (A B : GComplex k) : Prop :=
  ∃ (Z : GComplex k) (f : Hom Z A) (g : Hom Z B), f.QuasiIso ∧ g.QuasiIso

/-- The shift `A[1]`, with `A[1]^{h,q} = A^{h+1,q}`, differential `-d` and parity `-sgn`. -/
def shift (A : GComplex k) : GComplex k where
  V := A.V
  deg h q := A.deg (h + 1) q
  d := -A.d
  sgn := -A.sgn
  isInternal := sorry
  d_sq := sorry
  d_deg := sorry
  sgn_deg := sorry

/-- The inverse shift `A[-1]`. -/
def unshift (A : GComplex k) : GComplex k where
  V := A.V
  deg h q := A.deg (h - 1) q
  d := -A.d
  sgn := -A.sgn
  isInternal := sorry
  d_sq := sorry
  d_deg := sorry
  sgn_deg := sorry

/-- The quantum shift `A{j}`, with `A{j}^{h,q} = A^{h,q-j}` (F l.243). -/
def qshift (A : GComplex k) (j : ℤ) : GComplex k where
  V := A.V
  deg h q := A.deg h (q - j)
  d := A.d
  sgn := A.sgn
  isInternal := sorry
  d_sq := A.d_sq
  d_deg := fun h q x hx => A.d_deg h (q - j) x hx
  sgn_deg := fun h q x hx => A.sgn_deg h (q - j) x hx

/-- The tensor product over `k`, with differential `d ⊗ 1 + sgn ⊗ d` (Koszul sign rule in the
homological degree). -/
def tensor (A B : GComplex k) : GComplex k where
  V := A.V ⊗[k] B.V
  deg h q := ⨆ (a : ℤ) (b : ℤ),
    Submodule.map₂ (TensorProduct.mk k A.V B.V) (A.deg a b) (B.deg (h - a) (q - b))
  d := TensorProduct.map A.d LinearMap.id + TensorProduct.map A.sgn B.d
  sgn := TensorProduct.map A.sgn B.sgn
  isInternal := sorry
  d_sq := sorry
  d_deg := sorry
  sgn_deg := sorry

open Classical in
/-- The direct sum of a family of complexes. -/
noncomputable def sum (ι : Type) (A : ι → GComplex k) : GComplex k where
  V := ⨁ i, (A i).V
  deg h q := ⨆ i, ((A i).deg h q).map (DirectSum.lof k ι (fun i => (A i).V) i)
  d := DirectSum.lmap (fun i => (A i).d)
  sgn := DirectSum.lmap (fun i => (A i).sgn)
  isInternal := sorry
  d_sq := sorry
  d_deg := sorry
  sgn_deg := sorry

/-- The cone (cofibre) of a chain map `φ : A → B`: `A[1] ⊕ B` with differential
`(a, b) ↦ (-d a, φ a + d b)`. -/
def cone {A B : GComplex k} (φ : Hom A B) : GComplex k where
  V := A.V × B.V
  deg h q := (A.deg (h + 1) q).prod (B.deg h q)
  d := LinearMap.coprod (LinearMap.prod (-A.d) φ.f) (LinearMap.inr k A.V B.V ∘ₗ B.d)
  sgn := LinearMap.prodMap (-A.sgn) B.sgn
  isInternal := sorry
  d_sq := sorry
  d_deg := sorry
  sgn_deg := sorry

/-- The inclusion `B → cone φ`. -/
def coneIncl {A B : GComplex k} (φ : Hom A B) : Hom B (cone φ) where
  f := LinearMap.inr k A.V B.V
  comm := sorry
  deg_le := sorry

/-- The ground ring as a complex concentrated in bidegree `(0, 0)`. -/
def unit (k : Type) [CommRing k] : GComplex k where
  V := k
  deg h q := if h = 0 ∧ q = 0 then ⊤ else ⊥
  d := 0
  sgn := LinearMap.id
  isInternal := sorry
  d_sq := by simp
  d_deg := by intro h q x _; simp
  sgn_deg := sorry

/-- A `k`-module placed in bidegree `(0, 0)` with zero differential. -/
def ofModule (W : Type) [AddCommGroup W] [Module k W] : GComplex k where
  V := W
  deg h q := if h = 0 ∧ q = 0 then ⊤ else ⊥
  d := 0
  sgn := LinearMap.id
  isInternal := sorry
  d_sq := by simp
  d_deg := by intro h q x _; simp
  sgn_deg := sorry

end GComplex

end ExoticS4
