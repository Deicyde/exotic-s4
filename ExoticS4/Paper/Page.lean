/-
Paper X, Part IV, Sections 11 and 13: the page estimate and survival under sewing.
-/
module

public import ExoticS4.Paper.Polygon

/-!
# The page estimate and Theorem 13.1 (paper X, Sections 11 and 13)

`PageEstimate M` is the structure parameter for the four-holed-page analysis of the cap of `O`
(Section 11) and the comparison diagram (13.1) of seam algebras (Section 13). Blueprint nodes
IV.1-IV.12.

Theorem 11.1 is assembled here from the fields by induction on node intersection numbers.
Theorem 13.1 is stated as a theorem about the structure; its proof in the paper
(X l.8137-8155) is pure homological algebra from Theorem 11.1 at the final localization,
strictness of the arrows of (13.1), the sector decomposition and Theorem 10.6.

**Interface warnings.**
* The transfer of Theorem 11.1 from the ordinary to the final localization is one sentence in
  the source: "Its estimate extends across first-jet inversion by restricting the localized
  test module to the ordinary algebra before tensoring" (X l.7962-7964). It is the field
  `thm_11_1_f`, not a theorem, because the two localizations are separate data here.
* The framing and shift table of Section 11.5 (X l.7289-7456, table at l.7449-7452) is read
  off Figures 7 and 8 and cannot be transcribed from the text; `two_intersection` is the
  conclusion of that section.
* Commutativity of diagram (13.1) (X l.7989-8001) is recorded on objects only.
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [Field k] [CharZero k]

/-- **The page estimate and the seam comparison** (nodes IV.1-IV.11). -/
structure PageEstimate {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (M : PolygonModule S) where
  /-- `R'_o`: the boundary algebra with seam 3 omitted, at the ordinary localization
  (node IV.1; X l.6764-6839). -/
  R3o : DGCat k
  /-- Its object. -/
  pt3o : R3o.Obj
  /-- The map `R'_o → R` through which `K_O(e)` is restricted (X l.6736-6737). -/
  omit3o : DGCat.DGFunctor R3o S.R
  /-- The empty filling, as an element of the restricted module. -/
  kO3 : ((omit3o.restrictLeft S.Kmod).obj pt3o).V
  kO3_closed : ((omit3o.restrictLeft S.Kmod).obj pt3o).d kO3 = 0
  kO3_deg : kO3 ∈ ((omit3o.restrictLeft S.Kmod).obj pt3o).deg 0 0
  omit3o_pt : omit3o.obj pt3o = S.pt
  kO3_eq : HEq kO3 S.kO
  /-- Pairs of simple page placements (node IV.1). -/
  PageLabel : Type
  /-- The intersection numbers of the two labels with the node (X l.7153-7160). -/
  nodeInt : PageLabel → ℕ × ℕ
  /-- The test modules (11.3) (node IV.1; X l.6826-6839). -/
  test : PageLabel → R3o.LeftModule
  /-- **Lemma 11.2** (node IV.2; X l.6840-6870): "If every module (11.3) has bound zero over
  `R'_o` then Theorem 11.1 holds." -/
  lemma_11_2 : (∀ l, (test l).HasRelativeBound 0) →
    (omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((omit3o.restrictLeft S.Kmod).ofElement pt3o kO3 kO3_closed
        kO3_deg)).HasRelativeBound 0
  /-- **Lemma 11.3(2)** (node IV.3; X l.6923-6958): a uniform upper bound on `h`, "via an
  invertible torus insertion that is locally nilpotent". Lemma 11.3(1) (X l.6904-6922), the
  case of links disjoint from the nodes, is the case `nodeInt l = (0, 0)` of
  `two_intersection`. -/
  lemma_11_3 : ∀ l, ∃ n : ℤ, ∀ c, ((test l).obj c).CohHLE n
  /-- **The two-intersection test** (nodes IV.3(1), IV.5, IV.6; Lemma 11.5 and Section 11.5,
  X l.7075-7468): "If both simple page labels meet the node at most twice, `D(l)` is in
  `δ ≥ 0` for all lifts." -/
  two_intersection : ∀ l, (nodeInt l).1 ≤ 2 → (nodeInt l).2 ≤ 2 → (test l).HasRelativeBound 0
  /-- **Crossing stacks** (nodes IV.4, IV.7; Lemma 11.4 and Section 11.6, X l.6970-7067,
  7469-7586): the induction step on node intersection numbers through the through-state
  lemma. -/
  crossing_stacks : ∀ l, (2 < (nodeInt l).1 ∨ 2 < (nodeInt l).2) →
    (∀ l', (nodeInt l').1 + (nodeInt l').2 < (nodeInt l).1 + (nodeInt l).2 →
      (test l').HasRelativeBound 0) →
    (test l).HasRelativeBound 0
  /-- `R'_f`: the boundary algebra with seam 3 omitted, at the final localization. -/
  R3f : DGCat k
  /-- Its object. -/
  pt3f : R3f.Obj
  /-- The map `R'_f → R_f`. -/
  omit3f : DGCat.DGFunctor R3f M.Rf
  /-- The empty filling at the final localization. -/
  kO3f : ((omit3f.restrictLeft M.Kf).obj pt3f).V
  kO3f_closed : ((omit3f.restrictLeft M.Kf).obj pt3f).d kO3f = 0
  kO3f_deg : kO3f ∈ ((omit3f.restrictLeft M.Kf).obj pt3f).deg 0 0
  omit3f_pt : omit3f.obj pt3f = M.ptf
  kO3f_eq : HEq kO3f M.kOf
  /-- **"Theorem 11.1_f"** (node IV.9; X l.7624-7632, 7688-7689, 7962-7964; unnumbered): the
  page estimate at the final localization. -/
  thm_11_1_f : (omit3f.restrictLeft M.Kf).HasRelativeBound 0 ∧
    (DGCat.LeftModule.cone ((omit3f.restrictLeft M.Kf).ofElement pt3f kO3f kO3f_closed
      kO3f_deg)).HasRelativeBound 0
  /-- The algebra `F'` at the source of diagram (13.1) (node IV.10; X l.7954-8001). -/
  Fp : DGCat k
  /-- The lower path `F' → R'_f`. -/
  lower : DGCat.DGFunctor Fp R3f
  /-- The upper path `F' → F₁ → F₂ → R_f`. -/
  upper : DGCat.DGFunctor Fp M.Rf
  /-- Diagram (13.1) commutes (X l.7989-8001), on objects. -/
  diagram : ∀ a, omit3f.obj (lower.obj a) = upper.obj a
  /-- "each arrow strict" (node IV.10; X l.8002-8038). -/
  lower_strict : lower.IsStrict
  omit3f_strict : omit3f.IsStrict
  upper_strict : upper.IsStrict
  /-- The seam-volume involution on `H K_f` (node IV.11; X l.8039-8127). -/
  uK : (M.Kf.obj M.ptf).H →ₗ[k] (M.Kf.obj M.ptf).H
  uK_sq : ∀ ξ, uK (uK ξ) = ξ
  /-- "`u_j k_O = k_O`" (X l.8120-8127). -/
  uK_kO : uK ((M.Kf.obj M.ptf).cls M.kOf M.kOf_closed) = (M.Kf.obj M.ptf).cls M.kOf M.kOf_closed

namespace PageEstimate

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
  (P : PageEstimate M)

/-- Section 11.6 (node IV.7; X l.7469-7586): every test module has relative bound zero, by
induction on the node intersection numbers. -/
theorem test_hasRelativeBound (l : P.PageLabel) : (P.test l).HasRelativeBound 0 := by
  induction h : (P.nodeInt l).1 + (P.nodeInt l).2 using Nat.strong_induction_on
    generalizing l with
  | _ n ih =>
    by_cases hl : (P.nodeInt l).1 ≤ 2 ∧ (P.nodeInt l).2 ≤ 2
    · exact P.two_intersection l hl.1 hl.2
    · refine P.crossing_stacks l ?_ (fun l' hl' => ih _ (h ▸ hl') l' rfl)
      rcases not_and_or.mp hl with h1 | h2
      · exact Or.inl (not_le.mp h1)
      · exact Or.inr (not_le.mp h2)

/-- **Theorem 11.1** (node IV.8; X l.6741-6752): "Over `R'_o`, both `K_O(e)_o` and the cofiber
of the map `R'_o → K_O(e)_o` sending the unit to the ordinary empty filling have bound
zero." -/
theorem thm_11_1 :
    (P.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone ((P.omit3o.restrictLeft S.Kmod).ofElement P.pt3o P.kO3 P.kO3_closed
        P.kO3_deg)).HasRelativeBound 0 :=
  P.lemma_11_2 P.test_hasRelativeBound

/-- **Theorem 13.1** (node IV.12; X l.8132-8155): "`W^fin = N_f ⊗_{R_f} K_f` has nonnegative
`δ`-cohomology. Sewing with `k_O` gives an injection `H_δ^0 N_f^+ ↪ H_δ^0 W^fin` at length
zero." -/
theorem thm_13_1 (_P : PageEstimate M) :
    M.Wfin.CohGE 0 ∧
      ∀ ξ ∈ (M.Nf.obj M.ptf).Hδ 0, M.u ξ = ξ → M.sewKO ξ = 0 → ξ = 0 := by
  sorry

/-- Theorem 13.1, last sentence (X l.8135-8136): "In particular the map from the one-color
ring `A_f` of matched scalars to `H_δ^0 W^fin` is injective". -/
theorem scalFin_injective (P : PageEstimate M) : Function.Injective M.scalFin := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := (thm_13_1 P).2 (M.scal a) (M.thm_10_6_degree a) (M.thm_10_6_positive a) ha
  exact (injective_iff_map_eq_zero M.scal).mp M.thm_10_6_injective a h

end PageEstimate

end ExoticS4
