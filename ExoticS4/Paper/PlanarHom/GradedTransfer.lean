import ExoticS4.Lib.Homological.GComplex
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Bidegree components of cohomology and transfer along quasi-isomorphisms

The skeleton's `GComplex.Hom.QuasiIso` is bijectivity on total cohomology, with the remark that
"since `mapH` respects bidegrees this is a bijection on each `H^{h,q}`".  This file proves that
remark (`GComplex.Hom.QuasiIso.hdegEquiv`) and its consequences for the support conditions
`CohGE`, `CohHLE`, which is what is needed to move the bounds of Proposition 7.2 (paper X) from
a cut complex to the Hom complex it computes.
-/

namespace ExoticS4.GComplex

open ExoticS4

variable {k : Type} [CommRing k]

theorem coeLinearMap_bijective (A : GComplex k) :
    Function.Bijective (DirectSum.coeLinearMap fun p : ℤ × ℤ => A.deg p.1 p.2) :=
  A.isInternal

/-- The total module as the direct sum of its bidegree components. -/
noncomputable def decomp (A : GComplex k) :
    (DirectSum (ℤ × ℤ) fun p => A.deg p.1 p.2) ≃ₗ[k] A.V :=
  LinearEquiv.ofBijective _ A.coeLinearMap_bijective

/-- The projection of the total module onto its component of bidegree `p`. -/
noncomputable def proj (A : GComplex k) (p : ℤ × ℤ) : A.V →ₗ[k] A.V :=
  (A.deg p.1 p.2).subtype ∘ₗ DirectSum.component k (ℤ × ℤ) (fun p => A.deg p.1 p.2) p ∘ₗ
    A.decomp.symm.toLinearMap

theorem proj_mem (A : GComplex k) (p : ℤ × ℤ) (x : A.V) : A.proj p x ∈ A.deg p.1 p.2 :=
  Submodule.coe_mem _

theorem proj_of_mem (A : GComplex k) {p p' : ℤ × ℤ} {x : A.V} (hx : x ∈ A.deg p'.1 p'.2) :
    A.proj p x = if p' = p then x else 0 := by
  classical
  have : A.decomp.symm x = DirectSum.lof k (ℤ × ℤ) (fun p => A.deg p.1 p.2) p' ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq, decomp, LinearEquiv.ofBijective_apply, DirectSum.lof_eq_of,
      DirectSum.coeLinearMap_of]
  simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this]
  rw [DirectSum.lof_eq_of, ← DirectSum.apply_eq_component]
  split_ifs with h
  · subst h
    simp [DirectSum.of_eq_same]
  · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]

theorem proj_same (A : GComplex k) {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    A.proj (h, q) x = x := by
  rw [A.proj_of_mem (p' := (h, q)) hx]; simp

/-- Two linear maps that agree on homogeneous elements are equal. -/
theorem ext_of_deg (A : GComplex k) {W : Type*} [AddCommGroup W] [Module k W]
    {f g : A.V →ₗ[k] W} (hfg : ∀ p : ℤ × ℤ, ∀ x ∈ A.deg p.1 p.2, f x = g x) : f = g := by
  ext x
  have hx : x ∈ ⨆ p : ℤ × ℤ, A.deg p.1 p.2 := by
    rw [A.isInternal.submodule_iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem p x hx => exact hfg p x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- A chain map commutes with the bidegree projections. -/
theorem Hom.proj_comm {A B : GComplex k} (φ : Hom A B) (p : ℤ × ℤ) :
    φ.f ∘ₗ A.proj p = B.proj p ∘ₗ φ.f := by
  apply A.ext_of_deg
  intro p' x hx
  simp only [LinearMap.comp_apply]
  rw [A.proj_of_mem hx, B.proj_of_mem (p' := p') (φ.deg_le _ _ hx)]
  split_ifs <;> simp

/-- The differential shifts the bidegree projections. -/
theorem d_proj (A : GComplex k) (h q : ℤ) (x : A.V) :
    A.d (A.proj (h, q) x) = A.proj (h + 1, q) (A.d x) := by
  have : A.d ∘ₗ A.proj (h, q) = A.proj (h + 1, q) ∘ₗ A.d := by
    apply A.ext_of_deg
    intro p' x hx
    simp only [LinearMap.comp_apply]
    rw [A.proj_of_mem hx, A.proj_of_mem (p' := (p'.1 + 1, p'.2)) (A.d_deg _ _ x hx)]
    by_cases hp : p' = (h, q)
    · subst hp; simp
    · have : ¬ (p'.1 + 1, p'.2) = (h + 1, q) := by
        intro h'
        apply hp
        ext
        · simpa using congrArg Prod.fst h'
        · simpa using congrArg Prod.snd h'
      simp [hp, this]
  exact LinearMap.congr_fun this x

/-- Membership in `H^{h,q}`: the class of a homogeneous cocycle. -/
theorem mem_Hdeg {A : GComplex k} {h q : ℤ} {y : A.H} :
    y ∈ A.Hdeg h q ↔ ∃ (x : A.V) (hx : A.d x = 0), x ∈ A.deg h q ∧ A.cls x hx = y := by
  constructor
  · rintro ⟨⟨x, hx⟩, hdeg, rfl⟩
    exact ⟨x, hx, hdeg, rfl⟩
  · rintro ⟨x, hx, hdeg, rfl⟩
    exact ⟨⟨x, hx⟩, hdeg, rfl⟩

theorem cls_eq_zero_iff {A : GComplex k} {x : A.V} (hx : A.d x = 0) :
    A.cls x hx = 0 ↔ ∃ c, A.d c = x := by
  rw [cls, Submodule.Quotient.mk_eq_zero]
  rfl

theorem Hom.mapH_cls {A B : GComplex k} (φ : Hom A B) (x : A.V) (hx : A.d x = 0)
    (hx' : B.d (φ.f x) = 0) : φ.mapH (A.cls x hx) = B.cls (φ.f x) hx' :=
  rfl

/-- A homogeneous cocycle that is a coboundary is the coboundary of a homogeneous element. -/
theorem exists_homogeneous_primitive {A : GComplex k} {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q)
    (c : A.V) (hc : A.d c = x) : ∃ c' ∈ A.deg (h - 1) q, A.d c' = x := by
  refine ⟨A.proj (h - 1, q) c, A.proj_mem (h - 1, q) c, ?_⟩
  rw [A.d_proj, hc, sub_add_cancel, A.proj_same hx]

/-- A chain map sends `H^{h,q}` to `H^{h,q}`. -/
theorem Hom.mapH_mem_Hdeg {A B : GComplex k} (φ : Hom A B) {h q : ℤ} {y : A.H}
    (hy : y ∈ A.Hdeg h q) : φ.mapH y ∈ B.Hdeg h q := by
  obtain ⟨x, hx, hdeg, rfl⟩ := mem_Hdeg.1 hy
  have hx' : B.d (φ.f x) = 0 := by
    have := LinearMap.congr_fun φ.comm x
    simp only [LinearMap.comp_apply] at this
    rw [← this, hx, map_zero]
  exact mem_Hdeg.2 ⟨φ.f x, hx', φ.deg_le _ _ hdeg, rfl⟩

/-- A quasi-isomorphism is surjective on each `H^{h,q}`. -/
theorem Hom.QuasiIso.exists_mem_Hdeg {A B : GComplex k} {φ : Hom A B} (hφ : φ.QuasiIso)
    {h q : ℤ} {y : B.H} (hy : y ∈ B.Hdeg h q) : ∃ x ∈ A.Hdeg h q, φ.mapH x = y := by
  obtain ⟨b, hb, hdeg, rfl⟩ := mem_Hdeg.1 hy
  obtain ⟨x, hx⟩ := hφ.2 (B.cls b hb)
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have ha : A.d a = 0 := ha
  have hpa : A.d (A.proj (h, q) a) = 0 := by rw [A.d_proj, ha, map_zero]
  have hcomm : ∀ z, B.d (φ.f z) = φ.f (A.d z) := fun z =>
    (LinearMap.congr_fun φ.comm z).symm
  have hpa' : B.d (φ.f (A.proj (h, q) a)) = 0 := by rw [hcomm, hpa, map_zero]
  refine ⟨A.cls _ hpa, mem_Hdeg.2 ⟨_, hpa, A.proj_mem (h, q) a, rfl⟩, ?_⟩
  -- `φ a - b` is a coboundary; project it to bidegree `(h, q)`
  have hφa : B.d (φ.f a) = 0 := by rw [hcomm, ha, map_zero]
  have hdiff : B.cls (φ.f a - b) (by rw [map_sub, hφa, hb, sub_zero]) = 0 := by
    have : B.cls (φ.f a - b) (by rw [map_sub, hφa, hb, sub_zero]) =
        B.cls (φ.f a) hφa - B.cls b hb := rfl
    rw [this, sub_eq_zero]
    exact hx
  obtain ⟨c, hc⟩ := (cls_eq_zero_iff _).1 hdiff
  rw [φ.mapH_cls _ hpa hpa', ← sub_eq_zero]
  have : B.cls (φ.f (A.proj (h, q) a)) hpa' - B.cls b hb =
      B.cls (φ.f (A.proj (h, q) a) - b) (by rw [map_sub, hpa', hb, sub_zero]) := rfl
  rw [this, cls_eq_zero_iff]
  refine ⟨B.proj (h - 1, q) c, ?_⟩
  have e1 := LinearMap.congr_fun (φ.proj_comm (h, q)) a
  simp only [LinearMap.comp_apply] at e1
  rw [B.d_proj, hc, sub_add_cancel, map_sub, B.proj_same hdeg, e1]

/-- **A quasi-isomorphism is a bijection on each `H^{h,q}`.** -/
noncomputable def Hom.QuasiIso.hdegEquiv {A B : GComplex k} {φ : Hom A B} (hφ : φ.QuasiIso)
    (h q : ℤ) : A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofBijective
    (φ.mapH.restrict (p := A.Hdeg h q) (q := B.Hdeg h q) fun _ hy => φ.mapH_mem_Hdeg hy)
    ⟨fun x y hxy => Subtype.ext (hφ.1 (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx, hxy⟩ := hφ.exists_mem_Hdeg y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

theorem Hom.QuasiIso.Hdeg_eq_bot_iff {A B : GComplex k} {φ : Hom A B} (hφ : φ.QuasiIso)
    (h q : ℤ) : A.Hdeg h q = ⊥ ↔ B.Hdeg h q = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (hφ.hdegEquiv h q).toEquiv.subsingleton_congr

theorem QuasiIsomorphic.Hdeg_eq_bot_iff {A B : GComplex k} (hAB : A.QuasiIsomorphic B)
    (h q : ℤ) : A.Hdeg h q = ⊥ ↔ B.Hdeg h q = ⊥ := by
  obtain ⟨Z, f, g, hf, hg⟩ := hAB
  rw [← hf.Hdeg_eq_bot_iff, hg.Hdeg_eq_bot_iff]

theorem QuasiIsomorphic.finrank_Hdeg {A B : GComplex k} (hAB : A.QuasiIsomorphic B)
    (h q : ℤ) : Module.finrank k ↥(A.Hdeg h q) = Module.finrank k ↥(B.Hdeg h q) := by
  obtain ⟨Z, f, g, hf, hg⟩ := hAB
  rw [← (hf.hdegEquiv h q).finrank_eq, (hg.hdegEquiv h q).finrank_eq]

theorem cohHLE_iff {A : GComplex k} {n : ℤ} :
    A.CohHLE n ↔ ∀ h q : ℤ, n < h → A.Hdeg h q = ⊥ := Iff.rfl

theorem cohGE_iff {A : GComplex k} {n : ℤ} :
    A.CohGE n ↔ ∀ h q : ℤ, h + q < n → A.Hdeg h q = ⊥ := by
  constructor
  · intro H h q hq
    have := H (h + q) hq
    rw [Hδ, iSup_eq_bot] at this
    simpa using this h
  · intro H m hm
    rw [Hδ, iSup_eq_bot]
    exact fun h => H h (m - h) (by omega)

theorem QuasiIsomorphic.cohGE_iff {A B : GComplex k} (hAB : A.QuasiIsomorphic B) (n : ℤ) :
    A.CohGE n ↔ B.CohGE n := by
  simp only [GComplex.cohGE_iff, hAB.Hdeg_eq_bot_iff]

theorem QuasiIsomorphic.cohHLE_iff {A B : GComplex k} (hAB : A.QuasiIsomorphic B) (n : ℤ) :
    A.CohHLE n ↔ B.CohHLE n := by
  simp only [GComplex.cohHLE_iff, hAB.Hdeg_eq_bot_iff]

end ExoticS4.GComplex
