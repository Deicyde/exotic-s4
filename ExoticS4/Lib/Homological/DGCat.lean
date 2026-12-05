/-
Bigraded dg categories, their modules and the two-sided bar construction, as used for the
derived gluing of paper F (l.205-217) and of paper X (l.243-262).
-/
module

public import ExoticS4.Lib.Homological.GComplex

/-!
# dg categories, modules, and the derived tensor product

"Tensor products and coends of complexes and enriched categories are derived. We realize bar
constructions by direct sums, giving the term of simplicial degree `r` a homological shift `-r`"
(F l.214-216). "In length `s` the bar sums over all composable strings of `s` arrows, with
homological shift `-s`. Internal differentials, compositions and the two module actions give its
total differential" (X l.253-256).

`DGCat.barTensor M L` is that complex for a right module `M` and a left module `L`. A dg algebra
is a `DGCat` with one object, so the same definition gives `M ⊗^L_A L`.

Sign conventions. Write `σ = sgn` for the parity operator and `sa` for `a` regarded in the
shifted complex. On `sA^{⊗ s} ⊗ L` the bar face is
`β(sa ⊗ sb ⊗ ⋯) = (σa ∘ b) ⊗ ⋯ - σa ⊗ β(sb ⊗ ⋯)`, `β(sa ⊗ x) = a • x`, and on
`M ⊗ sA^{⊗ s} ⊗ L` the total differential is
`D(m ⊗ t) = dm ⊗ t + σm ⊗ (d t + β t) - ((σm) • a) ⊗ t'` for `t = sa ⊗ t'`.

Skeleton status: the data are real definitions; that `D ∘ D = 0` and the grading axioms hold is
node `H.2` of `PLAN.md`.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

/-- A (small) bigraded dg category over `k`. `Hom a b` is the complex of morphisms `a → b` and
`comp a b c` composes `g ⊗ f ↦ g ∘ f` for `f : a → b`, `g : b → c`. -/
structure DGCat (k : Type) [CommRing k] where
  /-- Objects. -/
  Obj : Type
  /-- Morphism complexes. -/
  Hom : Obj → Obj → GComplex k
  /-- Composition `Hom b c ⊗ Hom a b → Hom a c`. -/
  comp : ∀ a b c, GComplex.Hom ((Hom b c).tensor (Hom a b)) (Hom a c)
  /-- Identities. -/
  id : ∀ a, (Hom a a).V
  id_deg : ∀ a, id a ∈ (Hom a a).deg 0 0
  id_closed : ∀ a, (Hom a a).d (id a) = 0
  id_comp : ∀ a b (f : (Hom a b).V), (comp a b b).f (id b ⊗ₜ f) = f
  comp_id : ∀ a b (f : (Hom a b).V), (comp a a b).f (f ⊗ₜ id a) = f
  assoc : ∀ a b c e (f : (Hom a b).V) (g : (Hom b c).V) (h : (Hom c e).V),
    (comp a b e).f ((comp b c e).f (h ⊗ₜ g) ⊗ₜ f) = (comp a c e).f (h ⊗ₜ (comp a b c).f (g ⊗ₜ f))

namespace DGCat

/-- A left dg module (covariant): `Hom a b ⊗ L a → L b`. -/
structure LeftModule (C : DGCat k) where
  /-- Values. -/
  obj : C.Obj → GComplex k
  /-- The action. -/
  act : ∀ a b, GComplex.Hom ((C.Hom a b).tensor (obj a)) (obj b)
  id_act : ∀ a (x : (obj a).V), (act a a).f (C.id a ⊗ₜ x) = x
  act_act : ∀ a b c (f : (C.Hom a b).V) (g : (C.Hom b c).V) (x : (obj a).V),
    (act b c).f (g ⊗ₜ (act a b).f (f ⊗ₜ x)) = (act a c).f ((C.comp a b c).f (g ⊗ₜ f) ⊗ₜ x)

/-- A right dg module (contravariant): `M b ⊗ Hom a b → M a`. -/
structure RightModule (C : DGCat k) where
  /-- Values. -/
  obj : C.Obj → GComplex k
  /-- The action. -/
  act : ∀ a b, GComplex.Hom ((obj b).tensor (C.Hom a b)) (obj a)
  act_id : ∀ a (x : (obj a).V), (act a a).f (x ⊗ₜ C.id a) = x
  act_act : ∀ a b c (f : (C.Hom a b).V) (g : (C.Hom b c).V) (x : (obj c).V),
    (act a b).f ((act b c).f (x ⊗ₜ g) ⊗ₜ f) = (act a c).f (x ⊗ₜ (C.comp a b c).f (g ⊗ₜ f))

variable {C : DGCat k}

/-- A map of left modules. -/
structure LeftModule.Hom (L L' : C.LeftModule) where
  /-- Components. -/
  app : ∀ a, GComplex.Hom (L.obj a) (L'.obj a)
  natural : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
    (app b).f ((L.act a b).f (f ⊗ₜ x)) = (L'.act a b).f (f ⊗ₜ (app a).f x)

/-- A map of right modules. -/
structure RightModule.Hom (M M' : C.RightModule) where
  /-- Components. -/
  app : ∀ a, GComplex.Hom (M.obj a) (M'.obj a)
  natural : ∀ a b (f : (C.Hom a b).V) (x : (M.obj b).V),
    (app a).f ((M.act a b).f (x ⊗ₜ f)) = (M'.act a b).f ((app b).f x ⊗ₜ f)

/-- The representable left module `Hom(a, -)`. -/
def yoneda (C : DGCat k) (a : C.Obj) : C.LeftModule where
  obj b := C.Hom a b
  act b c := C.comp a b c
  id_act b x := C.id_comp a b x
  act_act b c e f g x := (C.assoc a b c e x f g).symm

/-- The representable right module `Hom(-, a)`. -/
def coyoneda (C : DGCat k) (a : C.Obj) : C.RightModule where
  obj b := C.Hom b a
  act b c := C.comp b c a
  act_id b x := C.comp_id b a x
  act_act b c e f g x := C.assoc b c e a f g x

/-- The map of left modules `Hom(a, -) → L` determined by a closed element of `L a` of
bidegree `(0, 0)`: `f ↦ f • x`. -/
def LeftModule.ofElement (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V)
    (_hx : (L.obj a).d x = 0) (_hdeg : x ∈ (L.obj a).deg 0 0) : (C.yoneda a).Hom L where
  app b :=
    { f := (L.act a b).f ∘ₗ (TensorProduct.mk k (C.Hom a b).V (L.obj a).V).flip x
      comm := sorry
      deg_le := sorry }
  natural := sorry

/-- The cone of a map of left modules, objectwise the cone of complexes. The action on the
shifted summand carries the Koszul sign: `f • (s x) = s((sgn f) • x)`. -/
def LeftModule.cone {L L' : C.LeftModule} (φ : L.Hom L') : C.LeftModule where
  obj a := GComplex.cone (φ.app a)
  act a b :=
    { f := TensorProduct.lift
        { toFun := fun f =>
            LinearMap.prodMap
              ((L.act a b).f ∘ₗ TensorProduct.mk k _ _ ((C.Hom a b).sgn f))
              ((L'.act a b).f ∘ₗ TensorProduct.mk k _ _ f)
          map_add' := sorry
          map_smul' := sorry }
      comm := sorry
      deg_le := sorry }
  id_act := sorry
  act_act := sorry

/-- The cone of a map of right modules, objectwise the cone of complexes. -/
def RightModule.cone {M M' : C.RightModule} (φ : M.Hom M') : C.RightModule where
  obj a := GComplex.cone (φ.app a)
  act a b :=
    { f := TensorProduct.lift
        { toFun := fun x =>
            { toFun := fun f =>
                ((M.act a b).f (x.1 ⊗ₜ f), (M'.act a b).f (x.2 ⊗ₜ f))
              map_add' := sorry
              map_smul' := sorry }
          map_add' := sorry
          map_smul' := sorry }
      comm := sorry
      deg_le := sorry }
  act_id := sorry
  act_act := sorry

/-! ### The bar construction -/

open Classical in
/-- One bar step: `Φ W c = ⨁_{c'} Hom(c', c)[1] ⊗ W c'`. -/
noncomputable def barStep (C : DGCat k) (W : C.Obj → GComplex k) : C.Obj → GComplex k :=
  fun c => GComplex.sum C.Obj (fun c' => ((C.Hom c' c).shift).tensor (W c'))

/-- `barT L s c = ⨁ Hom(c₁, c)[1] ⊗ ⋯ ⊗ Hom(c_s, c_{s-1})[1] ⊗ L c_s`. -/
noncomputable def barT (L : C.LeftModule) : ℕ → C.Obj → GComplex k
  | 0 => L.obj
  | s + 1 => barStep C (barT L s)

/-- The underlying module of `barStep C W c`, spelled out. -/
abbrev BarStepV (C : DGCat k) (W : C.Obj → GComplex k) (c : C.Obj) : Type :=
  ⨁ c' : C.Obj, (C.Hom c' c).V ⊗[k] (W c').V

open Classical in
/-- The part of the bar face that composes the first two arrows:
`sa ⊗ (sb ⊗ y) ↦ s((sgn a) ∘ b) ⊗ y`. -/
noncomputable def barMul (C : DGCat k) (W : C.Obj → GComplex k) (c c' : C.Obj) :
    (C.Hom c' c).V ⊗[k] BarStepV C W c' →ₗ[k] BarStepV C W c :=
  (DirectSum.toModule k C.Obj (BarStepV C W c) (fun c'' =>
      (DirectSum.lof k C.Obj (fun c'' => (C.Hom c'' c).V ⊗[k] (W c'').V) c'') ∘ₗ
        TensorProduct.map (C.comp c'' c' c).f LinearMap.id ∘ₗ
          (TensorProduct.assoc k (C.Hom c' c).V (C.Hom c'' c').V (W c'').V).symm.toLinearMap ∘ₗ
            TensorProduct.map (C.Hom c' c).sgn LinearMap.id)) ∘ₗ
    (TensorProduct.directSumRight k k (C.Hom c' c).V
      (fun c'' => (C.Hom c'' c').V ⊗[k] (W c'').V)).toLinearMap

open Classical in
/-- The inductive step for the bar face: from `b : Φ W → W` build `Φ (Φ W) → Φ W`,
`sa ⊗ t ↦ barMul (sa ⊗ t) - (sgn a) ⊗ b t`. -/
noncomputable def barFaceStepAux (C : DGCat k) (W : C.Obj → GComplex k)
    (b : ∀ c, BarStepV C W c →ₗ[k] (W c).V) (c : C.Obj) :
    (⨁ c' : C.Obj, (C.Hom c' c).V ⊗[k] BarStepV C W c') →ₗ[k] BarStepV C W c :=
  DirectSum.toModule k C.Obj (BarStepV C W c) (fun c' =>
    barMul C W c c' +
      (DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c') ∘ₗ
        TensorProduct.map (-(C.Hom c' c).sgn) (b c'))

/-- `barFaceStepAux` with the types of the bar construction. -/
noncomputable def barFaceStep (C : DGCat k) (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) (c : C.Obj) :
    (barStep C (barStep C W) c).V →ₗ[k] (barStep C W c).V :=
  barFaceStepAux C W b c

open Classical in
/-- The last bar face, the action on the module: `sa ⊗ x ↦ a • x`. -/
noncomputable def barFaceZeroAux (L : C.LeftModule) (c : C.Obj) :
    BarStepV C L.obj c →ₗ[k] (L.obj c).V :=
  DirectSum.toModule k C.Obj (L.obj c).V (fun c' => (L.act c' c).f)

/-- `barFaceZeroAux` with the types of the bar construction. -/
noncomputable def barFaceZero (L : C.LeftModule) (c : C.Obj) :
    (barStep C L.obj c).V →ₗ[k] (L.obj c).V :=
  barFaceZeroAux L c

/-- The bar face `β : barT L (s+1) c → barT L s c`. -/
noncomputable def barFace (L : C.LeftModule) : ∀ (s : ℕ) (c : C.Obj),
    (barT L (s + 1) c).V →ₗ[k] (barT L s c).V
  | 0 => barFaceZero L
  | s + 1 => barFaceStep C (barT L s) (barFace L s)

/-- The underlying module of the length-`s` layer, spelled out. -/
abbrev BarLayerV (M : C.RightModule) (W : C.Obj → GComplex k) : Type :=
  ⨁ c : C.Obj, (M.obj c).V ⊗[k] (W c).V

/-- The length-`s` layer `⨁_c M c ⊗ barT L s c` of the two-sided bar construction. -/
noncomputable def barLayer (M : C.RightModule) (L : C.LeftModule) (s : ℕ) : GComplex k :=
  GComplex.sum C.Obj (fun c => (M.obj c).tensor (barT L s c))

/-- The two-sided bar construction without the bar faces: `⨁_s barLayer M L s`. -/
noncomputable def barSum (M : C.RightModule) (L : C.LeftModule) : GComplex k :=
  GComplex.sum ℕ (barLayer M L)

open Classical in
/-- The right-module face: `m ⊗ (sa ⊗ t) ↦ ((sgn m) • a) ⊗ t`. -/
noncomputable def barActRight (M : C.RightModule) (W : C.Obj → GComplex k) (c : C.Obj) :
    (M.obj c).V ⊗[k] BarStepV C W c →ₗ[k] BarLayerV M W :=
  (DirectSum.toModule k C.Obj (BarLayerV M W) (fun c' =>
      (DirectSum.lof k C.Obj (fun c' => (M.obj c').V ⊗[k] (W c').V) c') ∘ₗ
        TensorProduct.map (M.act c' c).f LinearMap.id ∘ₗ
          (TensorProduct.assoc k (M.obj c).V (C.Hom c' c).V (W c').V).symm.toLinearMap ∘ₗ
            TensorProduct.map (M.obj c).sgn LinearMap.id)) ∘ₗ
    (TensorProduct.directSumRight k k (M.obj c).V
      (fun c' => (C.Hom c' c).V ⊗[k] (W c').V)).toLinearMap

open Classical in
/-- The sum of the two outer faces on a layer: for `b : Φ W → W`,
`m ⊗ t ↦ (sgn m) ⊗ b t - barActRight (m ⊗ t)`. -/
noncomputable def barOuterAux (M : C.RightModule) (W : C.Obj → GComplex k)
    (b : ∀ c, BarStepV C W c →ₗ[k] (W c).V) :
    (⨁ c : C.Obj, (M.obj c).V ⊗[k] BarStepV C W c) →ₗ[k] BarLayerV M W :=
  DirectSum.toModule k C.Obj (BarLayerV M W) (fun c =>
    (DirectSum.lof k C.Obj (fun c => (M.obj c).V ⊗[k] (W c).V) c) ∘ₗ
        TensorProduct.map (M.obj c).sgn (b c) -
      barActRight M W c)

/-- `barOuterAux` with the types of the bar construction: the bar faces
`barLayer M L (s+1) → barLayer M L s`. -/
noncomputable def barOuter (M : C.RightModule) (L : C.LeftModule) (s : ℕ) :
    (barLayer M L (s + 1)).V →ₗ[k] (barLayer M L s).V :=
  barOuterAux M (barT L s) (barFace L s)

open Classical in
/-- The sum of the bar faces on the layer of length `s`, with values in the total sum. -/
noncomputable def barFaceLayer (M : C.RightModule) (L : C.LeftModule) :
    ∀ s : ℕ, (barLayer M L s).V →ₗ[k] (⨁ s : ℕ, (barLayer M L s).V)
  | 0 => 0
  | s + 1 => (DirectSum.lof k ℕ (fun s => (barLayer M L s).V) s) ∘ₗ barOuter M L s

open Classical in
/-- All bar faces, as an endomorphism of the total sum. -/
noncomputable def barFaceTotalAux (M : C.RightModule) (L : C.LeftModule) :
    (⨁ s : ℕ, (barLayer M L s).V) →ₗ[k] (⨁ s : ℕ, (barLayer M L s).V) :=
  DirectSum.toModule k ℕ _ (barFaceLayer M L)

/-- `barFaceTotalAux` as an endomorphism of `barSum M L`. -/
noncomputable def barFaceTotal (M : C.RightModule) (L : C.LeftModule) :
    (barSum M L).V →ₗ[k] (barSum M L).V :=
  barFaceTotalAux M L

/-- The derived tensor product `M ⊗^L_C L`, realized as the two-sided bar construction with
direct sums and homological shift `-s` in length `s` (F l.214-216; X l.253-258). -/
noncomputable def barTensor (M : C.RightModule) (L : C.LeftModule) : GComplex k where
  V := (barSum M L).V
  deg := (barSum M L).deg
  d := (barSum M L).d + barFaceTotal M L
  sgn := (barSum M L).sgn
  isInternal := (barSum M L).isInternal
  d_sq := sorry
  d_deg := sorry
  sgn_deg := (barSum M L).sgn_deg

open Classical in
/-- The inclusion of a layer into the total sum, as a linear map. -/
noncomputable def barLayerIncl (M : C.RightModule) (L : C.LeftModule) (s : ℕ) :
    (barLayer M L s).V →ₗ[k] (barTensor M L).V :=
  show (barLayer M L s).V →ₗ[k] (⨁ s : ℕ, (barLayer M L s).V) from
    DirectSum.lof k ℕ (fun s => (barLayer M L s).V) s

/-- The inclusion of the length-zero layer `⨁_c M c ⊗ L c` into the bar construction. It is a
chain map because the bar faces vanish on length zero. -/
noncomputable def barZero (M : C.RightModule) (L : C.LeftModule) :
    GComplex.Hom (barLayer M L 0) (barTensor M L) where
  f := barLayerIncl M L 0
  comm := sorry
  deg_le := sorry

open Classical in
/-- The inclusion of the summand at `c` into the length-zero layer. -/
noncomputable def barLayerZeroIncl (M : C.RightModule) (L : C.LeftModule) (c : C.Obj) :
    (M.obj c).V ⊗[k] (L.obj c).V →ₗ[k] (barLayer M L 0).V :=
  show (M.obj c).V ⊗[k] (L.obj c).V →ₗ[k] (⨁ c : C.Obj, (M.obj c).V ⊗[k] (L.obj c).V) from
    DirectSum.lof k C.Obj (fun c => (M.obj c).V ⊗[k] (L.obj c).V) c

/-- The length-zero pairing `M c ⊗ L c → M ⊗^L_C L` at an object `c`
("A transverse filling maps to the length-zero pairing at its actual cut tangle", F l.277). -/
noncomputable def barPair (M : C.RightModule) (L : C.LeftModule) (c : C.Obj) :
    GComplex.Hom ((M.obj c).tensor (L.obj c)) (barTensor M L) where
  f := (barZero M L).f ∘ₗ barLayerZeroIncl M L c
  comm := sorry
  deg_le := sorry

/-- Pairing with a fixed closed element `x ∈ L c` of bidegree `(0, 0)`:
the chain map `M c → M ⊗^L_C L`, `m ↦ m ⊗ x` in bar length zero. -/
noncomputable def barPairWith (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (x : (L.obj c).V) (_hx : (L.obj c).d x = 0) (_hdeg : x ∈ (L.obj c).deg 0 0) :
    GComplex.Hom (M.obj c) (barTensor M L) where
  f := (barPair M L c).f ∘ₗ (TensorProduct.mk k (M.obj c).V (L.obj c).V).flip x
  comm := sorry
  deg_le := sorry

/-- The class in `H(M ⊗^L_C L)` of the length-zero pairing `m ⊗ x` of a cocycle `m` with a
closed element `x` of bidegree `(0, 0)`. -/
noncomputable def barClass (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (x : (L.obj c).V) (hm : (M.obj c).d m = 0) (hx : (L.obj c).d x = 0)
    (hdeg : x ∈ (L.obj c).deg 0 0) : (barTensor M L).H :=
  (barPairWith M L c x hx hdeg).mapH ((M.obj c).cls m hm)

/-- A `k`-algebra as a dg category with one object, concentrated in bidegree `(0, 0)`. -/
def ofAlgebra (A : Type) [Ring A] [Algebra k A] : DGCat k where
  Obj := Unit
  Hom _ _ := GComplex.ofModule A
  comp _ _ _ :=
    { f := LinearMap.mul' k A
      comm := sorry
      deg_le := sorry }
  id _ := (1 : A)
  id_deg := sorry
  id_closed := sorry
  id_comp := sorry
  comp_id := sorry
  assoc := sorry

/-- Functoriality of the bar construction in the left variable. -/
theorem barTensor_mapLeft_exists (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L') :
    ∃ Φ : GComplex.Hom (barTensor M L) (barTensor M L'),
      ∀ (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V),
        Φ.f ((barPair M L c).f (m ⊗ₜ x)) = (barPair M L' c).f (m ⊗ₜ (φ.app c).f x) := by
  sorry

/-- Functoriality of the bar construction in the right variable. -/
theorem barTensor_mapRight_exists {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule) :
    ∃ Φ : GComplex.Hom (barTensor M L) (barTensor M' L),
      ∀ (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V),
        Φ.f ((barPair M L c).f (m ⊗ₜ x)) = (barPair M' L c).f ((φ.app c).f m ⊗ₜ x) := by
  sorry

end DGCat

end ExoticS4
