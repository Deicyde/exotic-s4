/-
The bar construction of a cone of left modules: the three structure maps of the cone and the
resulting exactness statement.
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarMapRight
public import ExoticS4.Lib.Homological.Cohomology

/-!
# The bar construction of a cone

For a map `φ : L → L'` of left modules, `cone φ = L[1] ⊕ L'` comes with

* the inclusion `i : L' → cone φ`, an even map of modules and a chain map;
* the inclusion `j : L → cone φ` of the shifted summand, an odd map with `d j + j d = i φ`;
* the projection `p : cone φ → L`, an odd map with `d p + p d = 0`,

and `p j = 1`, `p i = 0`. Applying `barMapV` gives maps `I`, `J`, `P` between bar constructions
with the same relations (`barConeJ_d`, `barConeP_d`, `barConeP_J`, `barConeP_I`). This replaces
an identification of `M ⊗^L cone φ` with the cone of `M ⊗^L φ`. The same maps exist for a map
of right modules (`barConeRI`, `barConeRJ`, `barConeRP`, `barConeRQ`).

The consequence used for Theorem 11.1 of paper X (l.6753-6757) is `barCone_exact`: if a
cocycle `z` of `M ⊗^L L` of bidegree `(h, q)` maps to a coboundary in `M ⊗^L L'`, and
`H^{h-1,q}(M ⊗^L cone φ) = 0`, then `z` is a coboundary.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

namespace DGCat

variable {C : DGCat k} {L L' : C.LeftModule}

theorem LeftModule.cone_actL (φ : L.Hom L') (a b : C.Obj) (f : (C.Hom a b).V)
    (x : (L.obj a).V) (y : (L'.obj a).V) :
    (LeftModule.cone φ).actL a b f ((x, y) : (L.obj a).V × (L'.obj a).V) =
      ((L.actL a b ((C.Hom a b).sgn f) x, L'.actL a b f y) : (L.obj b).V × (L'.obj b).V) :=
  rfl

/-- The inclusion `L' → cone φ`, objectwise. -/
def coneI (φ : L.Hom L') (c : C.Obj) : (L'.obj c).V →ₗ[k] ((LeftModule.cone φ).obj c).V :=
  LinearMap.inr k (L.obj c).V (L'.obj c).V

/-- The inclusion `L → cone φ` of the shifted summand, objectwise. It has bidegree `(-1, 0)`. -/
def coneJ (φ : L.Hom L') (c : C.Obj) : (L.obj c).V →ₗ[k] ((LeftModule.cone φ).obj c).V :=
  LinearMap.inl k (L.obj c).V (L'.obj c).V

/-- The projection `cone φ → L`, objectwise. It has bidegree `(1, 0)`. -/
def coneP (φ : L.Hom L') (c : C.Obj) : ((LeftModule.cone φ).obj c).V →ₗ[k] (L.obj c).V :=
  LinearMap.fst k (L.obj c).V (L'.obj c).V

variable (M : C.RightModule) (φ : L.Hom L')

/-- `I : M ⊗^L L' → M ⊗^L cone φ`. -/
noncomputable def barConeI : (barTensor M L').V →ₗ[k] (barTensor M (LeftModule.cone φ)).V :=
  barMapV false M (coneI φ)

/-- `J : M ⊗^L L → M ⊗^L cone φ`, of bidegree `(-1, 0)`. -/
noncomputable def barConeJ : (barTensor M L).V →ₗ[k] (barTensor M (LeftModule.cone φ)).V :=
  barMapV true M (coneJ φ)

/-- `P : M ⊗^L cone φ → M ⊗^L L`, of bidegree `(1, 0)`. -/
noncomputable def barConeP : (barTensor M (LeftModule.cone φ)).V →ₗ[k] (barTensor M L).V :=
  barMapV true M (coneP φ)

/-- `I` is a chain map. -/
theorem barConeI_d (w : (barTensor M L').V) :
    (barTensor M (LeftModule.cone φ)).d (barConeI M φ w) = barConeI M φ ((barTensor M L').d w) := by
  have h := barMapV_d false M (coneI φ) (fun _ => 0)
    (fun a b f x => by
      rw [par_false]
      change ((0, L'.actL a b f x) : (L.obj b).V × (L'.obj b).V) =
        (LeftModule.cone φ).actL a b f ((0, x) : (L.obj a).V × (L'.obj a).V)
      rw [LeftModule.cone_actL, map_zero])
    (fun c x => by
      rw [sg_false, one_smul, LinearMap.zero_apply, sub_eq_zero]
      change (GComplex.cone (φ.app c)).d ((0, x) : (L.obj c).V × (L'.obj c).V) =
        ((0, (L'.obj c).d x) : (L.obj c).V × (L'.obj c).V)
      rw [GComplex.cone_d_apply]
      simp) w
  rw [sg_false, one_smul, barMapV_zero, sub_eq_zero] at h
  exact h

/-- `D J + J D = I ∘ (M ⊗^L φ)`. -/
theorem barConeJ_d (z : (barTensor M L).V) :
    (barTensor M (LeftModule.cone φ)).d (barConeJ M φ z) + barConeJ M φ ((barTensor M L).d z) =
      barConeI M φ ((barMap M φ).f z) := by
  have h := barMapV_d true M (coneJ φ) (fun c => coneI φ c ∘ₗ (φ.app c).f)
    (fun a b f x => by
      rw [par_true]
      change ((L.actL a b f x, 0) : (L.obj b).V × (L'.obj b).V) =
        (LeftModule.cone φ).actL a b ((C.Hom a b).sgn f) ((x, 0) : (L.obj a).V × (L'.obj a).V)
      rw [LeftModule.cone_actL, GComplex.sgn_sgn, map_zero])
    (fun c x => by
      rw [sg_true, neg_smul, one_smul, sub_neg_eq_add]
      change (GComplex.cone (φ.app c)).d ((x, 0) : (L.obj c).V × (L'.obj c).V) +
          (((L.obj c).d x, 0) : (L.obj c).V × (L'.obj c).V) =
        ((0, (φ.app c).f x) : (L.obj c).V × (L'.obj c).V)
      rw [GComplex.cone_d_apply]
      simp) z
  rw [sg_true, neg_smul, one_smul, sub_neg_eq_add, Bool.not_true] at h
  rw [barConeI, barMap_f, barMapV_comp]
  exact h

/-- `D P + P D = 0`. -/
theorem barConeP_d (u : (barTensor M (LeftModule.cone φ)).V) :
    (barTensor M L).d (barConeP M φ u) + barConeP M φ ((barTensor M (LeftModule.cone φ)).d u) =
      0 := by
  have h := barMapV_d true M (coneP φ) (fun _ => 0)
    (fun a b f p => by
      obtain ⟨x, y⟩ := p
      rw [par_true]
      change ((LeftModule.cone φ).actL a b f ((x, y) : (L.obj a).V × (L'.obj a).V)).1 =
        L.actL a b ((C.Hom a b).sgn f) x
      rw [LeftModule.cone_actL])
    (fun c p => by
      obtain ⟨x, y⟩ := p
      rw [sg_true, neg_smul, one_smul, sub_neg_eq_add]
      change (L.obj c).d x +
        ((GComplex.cone (φ.app c)).d ((x, y) : (L.obj c).V × (L'.obj c).V)).1 = 0
      rw [GComplex.cone_d_apply]
      simp) u
  rw [sg_true, neg_smul, one_smul, sub_neg_eq_add, barMapV_zero] at h
  exact h

theorem barConeP_J (z : (barTensor M L).V) : barConeP M φ (barConeJ M φ z) = z := by
  rw [barConeP, barConeJ, barMapV_comp]
  exact barMapV_id M z

theorem barConeP_I (w : (barTensor M L').V) : barConeP M φ (barConeI M φ w) = 0 := by
  rw [barConeP, barConeI, barMapV_comp]
  exact barMapV_zero _ M w

theorem barConeI_mem {h q : ℤ} {w : (barTensor M L').V} (hw : w ∈ (barTensor M L').deg h q) :
    barConeI M φ w ∈ (barTensor M (LeftModule.cone φ)).deg h q := by
  have := barMapV_deg false 0 M (coneI φ)
    (fun c h q x hx => by
      rw [add_zero]
      exact (GComplex.mem_cone_deg (φ.app c)).2 ⟨zero_mem _, hx⟩) h q w hw
  rwa [add_zero] at this

theorem barConeJ_mem {h q : ℤ} {z : (barTensor M L).V} (hz : z ∈ (barTensor M L).deg h q) :
    barConeJ M φ z ∈ (barTensor M (LeftModule.cone φ)).deg (h - 1) q := by
  have := barMapV_deg true (-1) M (coneJ φ)
    (fun c h q x hx => by
      refine (GComplex.mem_cone_deg (φ.app c)).2 ⟨?_, zero_mem _⟩
      rwa [neg_add_cancel_right])
    h q z hz
  rwa [← sub_eq_add_neg] at this

/-- **Exactness at `M ⊗^L L`.** If a cocycle `z` of bidegree `(h, q)` maps to a coboundary
under `M ⊗^L φ`, and `H^{h-1,q}(M ⊗^L cone φ) = 0`, then `z` is a coboundary. -/
theorem barCone_exact {h q : ℤ} (hcone : (barTensor M (LeftModule.cone φ)).Hdeg (h - 1) q = ⊥)
    (z : (barTensor M L).V) (hz : (barTensor M L).d z = 0) (hdeg : z ∈ (barTensor M L).deg h q)
    (w : (barTensor M L').V) (hw : (barTensor M L').d w = (barMap M φ).f z) :
    ∃ v, (barTensor M L).d v = z := by
  obtain ⟨w', hw'deg, hw'⟩ := (barTensor M L').exists_primitive_of_mem_deg
    ((barMap M φ).deg_le h q hdeg) w hw
  have hu : (barTensor M (LeftModule.cone φ)).d (barConeJ M φ z - barConeI M φ w') = 0 := by
    have h1 := barConeJ_d M φ z
    rw [hz, map_zero, add_zero] at h1
    rw [map_sub, h1, barConeI_d, hw', sub_self]
  have hmem : (barTensor M (LeftModule.cone φ)).cls _ hu ∈
      (barTensor M (LeftModule.cone φ)).Hdeg (h - 1) q :=
    GComplex.cls_mem_Hdeg _ hu (sub_mem (barConeJ_mem M φ hdeg) (barConeI_mem M φ hw'deg))
  rw [hcone, Submodule.mem_bot, GComplex.cls_eq_zero_iff_exists] at hmem
  obtain ⟨u, hu'⟩ := hmem
  refine ⟨-barConeP M φ u, ?_⟩
  have h2 := barConeP_d M φ u
  rw [hu', map_sub, barConeP_J, barConeP_I, sub_zero] at h2
  rw [map_neg, neg_eq_iff_eq_neg]
  exact eq_neg_of_add_eq_zero_left h2

end DGCat

/-! ### Cones of right modules

For a map `φ : M → M'` of right modules the maps act on the first tensor factor. The action on
`cone φ` carries no sign, so all four maps commute with it, and no twist is needed for the odd
ones (`barMapRL`). -/

namespace DGCat

variable {C : DGCat k} {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule)

/-- The inclusion `M' → cone φ`, objectwise. -/
def coneRI (c : C.Obj) : (M'.obj c).V →ₗ[k] ((RightModule.cone φ).obj c).V :=
  LinearMap.inr k (M.obj c).V (M'.obj c).V

/-- The inclusion `M → cone φ` of the shifted summand, objectwise. -/
def coneRJ (c : C.Obj) : (M.obj c).V →ₗ[k] ((RightModule.cone φ).obj c).V :=
  LinearMap.inl k (M.obj c).V (M'.obj c).V

/-- The projection `cone φ → M`, objectwise. -/
def coneRP (c : C.Obj) : ((RightModule.cone φ).obj c).V →ₗ[k] (M.obj c).V :=
  LinearMap.fst k (M.obj c).V (M'.obj c).V

/-- The projection `cone φ → M'`, objectwise. -/
def coneRQ (c : C.Obj) : ((RightModule.cone φ).obj c).V →ₗ[k] (M'.obj c).V :=
  LinearMap.snd k (M.obj c).V (M'.obj c).V

/-- `I : M' ⊗^L L → cone φ ⊗^L L`. -/
noncomputable def barConeRI : (barTensor M' L).V →ₗ[k] (barTensor (RightModule.cone φ) L).V :=
  barMapRL (coneRI φ) L

/-- `J : M ⊗^L L → cone φ ⊗^L L`, of bidegree `(-1, 0)`. -/
noncomputable def barConeRJ : (barTensor M L).V →ₗ[k] (barTensor (RightModule.cone φ) L).V :=
  barMapRL (coneRJ φ) L

/-- `P : cone φ ⊗^L L → M ⊗^L L`, of bidegree `(1, 0)`. -/
noncomputable def barConeRP : (barTensor (RightModule.cone φ) L).V →ₗ[k] (barTensor M L).V :=
  barMapRL (coneRP φ) L

/-- `Q : cone φ ⊗^L L → M' ⊗^L L`. It need not be a chain map. -/
noncomputable def barConeRQ : (barTensor (RightModule.cone φ) L).V →ₗ[k] (barTensor M' L).V :=
  barMapRL (coneRQ φ) L

/-- `I` is a chain map. -/
theorem barConeRI_d (w : (barTensor M' L).V) :
    (barTensor (RightModule.cone φ) L).d (barConeRI φ L w) =
      barConeRI φ L ((barTensor M' L).d w) := by
  have h := barMapRL_d false (coneRI φ) (fun _ => 0)
    (fun c m => by
      rw [sg_false, one_smul]
      change (GComplex.cone (φ.app c)).sgn ((0, m) : (M.obj c).V × (M'.obj c).V) =
        ((0, (M'.obj c).sgn m) : (M.obj c).V × (M'.obj c).V)
      rw [GComplex.cone_sgn_apply, map_zero, neg_zero])
    (fun a b m f => by
      change ((0, M'.actR a b m f) : (M.obj a).V × (M'.obj a).V) =
        ((M.actR a b 0 f, M'.actR a b m f) : (M.obj a).V × (M'.obj a).V)
      rw [map_zero, LinearMap.zero_apply])
    (fun c m => by
      rw [sg_false, one_smul, LinearMap.zero_apply, sub_eq_zero]
      change (GComplex.cone (φ.app c)).d ((0, m) : (M.obj c).V × (M'.obj c).V) =
        ((0, (M'.obj c).d m) : (M.obj c).V × (M'.obj c).V)
      rw [GComplex.cone_d_apply]
      simp) L w
  rw [sg_false, one_smul, barMapRL_zero, sub_eq_zero] at h
  exact h

/-- `D J + J D = I ∘ (φ ⊗^L L)`. -/
theorem barConeRJ_d (z : (barTensor M L).V) :
    (barTensor (RightModule.cone φ) L).d (barConeRJ φ L z) +
        barConeRJ φ L ((barTensor M L).d z) = barConeRI φ L ((barMapRight φ L).f z) := by
  have h := barMapRL_d true (coneRJ φ) (fun c => coneRI φ c ∘ₗ (φ.app c).f)
    (fun c m => by
      rw [sg_true, neg_smul, one_smul]
      change (GComplex.cone (φ.app c)).sgn ((m, 0) : (M.obj c).V × (M'.obj c).V) =
        -(((M.obj c).sgn m, 0) : (M.obj c).V × (M'.obj c).V)
      rw [GComplex.cone_sgn_apply, map_zero, Prod.neg_mk, neg_zero])
    (fun a b m f => by
      change ((M.actR a b m f, 0) : (M.obj a).V × (M'.obj a).V) =
        ((M.actR a b m f, M'.actR a b 0 f) : (M.obj a).V × (M'.obj a).V)
      rw [map_zero, LinearMap.zero_apply])
    (fun c m => by
      rw [sg_true, neg_smul, one_smul, sub_neg_eq_add]
      change (GComplex.cone (φ.app c)).d ((m, 0) : (M.obj c).V × (M'.obj c).V) +
          (((M.obj c).d m, 0) : (M.obj c).V × (M'.obj c).V) =
        ((0, (φ.app c).f m) : (M.obj c).V × (M'.obj c).V)
      rw [GComplex.cone_d_apply]
      simp) L z
  rw [sg_true, neg_smul, one_smul, sub_neg_eq_add] at h
  rw [barConeRI, barMapRight_f_eq, barMapRL_comp]
  exact h

/-- `D P + P D = 0`. -/
theorem barConeRP_d (u : (barTensor (RightModule.cone φ) L).V) :
    (barTensor M L).d (barConeRP φ L u) + barConeRP φ L ((barTensor (RightModule.cone φ) L).d u) =
      0 := by
  have h := barMapRL_d true (coneRP φ) (fun _ => 0)
    (fun c p => by
      obtain ⟨x, y⟩ := p
      rw [sg_true, neg_smul, one_smul]
      change (M.obj c).sgn x =
        -((GComplex.cone (φ.app c)).sgn ((x, y) : (M.obj c).V × (M'.obj c).V)).1
      rw [GComplex.cone_sgn_apply]
      exact (neg_neg _).symm)
    (fun a b p f => by
      obtain ⟨x, y⟩ := p
      rfl)
    (fun c p => by
      obtain ⟨x, y⟩ := p
      rw [sg_true, neg_smul, one_smul, sub_neg_eq_add]
      change (M.obj c).d x +
        ((GComplex.cone (φ.app c)).d ((x, y) : (M.obj c).V × (M'.obj c).V)).1 = 0
      rw [GComplex.cone_d_apply]
      simp) L u
  rw [sg_true, neg_smul, one_smul, sub_neg_eq_add, barMapRL_zero] at h
  exact h

theorem barConeRP_J (z : (barTensor M L).V) : barConeRP φ L (barConeRJ φ L z) = z := by
  rw [barConeRP, barConeRJ, barMapRL_comp]
  refine barMapRL_id ?_ L z
  intro c m
  rfl

theorem barConeRP_I (w : (barTensor M' L).V) : barConeRP φ L (barConeRI φ L w) = 0 := by
  rw [barConeRP, barConeRI, barMapRL_comp]
  refine (barMapRL_congr ?_ L w).trans (barMapRL_zero L w)
  intro c m
  rfl

theorem barConeRQ_I (w : (barTensor M' L).V) : barConeRQ φ L (barConeRI φ L w) = w := by
  rw [barConeRQ, barConeRI, barMapRL_comp]
  refine barMapRL_id ?_ L w
  intro c m
  rfl

theorem barConeR_decomp (u : (barTensor (RightModule.cone φ) L).V) :
    barConeRJ φ L (barConeRP φ L u) + barConeRI φ L (barConeRQ φ L u) = u := by
  rw [barConeRJ, barConeRP, barConeRI, barConeRQ, barMapRL_comp, barMapRL_comp,
    ← barMapRL_add]
  refine barMapRL_id ?_ L u
  intro c p
  exact Prod.ext (add_zero p.1) (zero_add p.2)

end DGCat

end ExoticS4
