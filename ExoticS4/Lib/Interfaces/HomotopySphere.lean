/-
Recognition of homotopy four-spheres: a closed smooth simply connected four-manifold with
Euler characteristic two is homotopy equivalent to the four-sphere.
-/
module

public import ExoticS4.Lib.Topology.Manifold4

/-!
# Homotopy-sphere recognition

Paper X, proof of Proposition 2.3 (l.889-907): "X(K₀, K₁) is a closed smooth oriented simply
connected 4-manifold with χ = 2, hence a homotopy 4-sphere", by Poincaré duality, universal
coefficients, Hurewicz and Whitehead (l.905-907). The target of the final theorem is a
homotopy equivalence, so Freedman's theorem is not used.

Blueprint node I.11 (recognition half). Nodes here: `T.1`-`T.5` of `PLAN.md`.
-/

@[expose] public section

namespace ExoticS4

open CategoryTheory AlgebraicTopology

/-- Singular homology `H_i(X; ℤ)`. -/
noncomputable def intHomology (X : Type) [TopologicalSpace X] (i : ℕ) : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- Singular homology `H_i(X; ℚ)`. -/
noncomputable def ratHomology (X : Type) [TopologicalSpace X] (i : ℕ) : ModuleCat.{0} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

/-- The Euler characteristic `Σ_{i ≤ 4} (-1)^i dim H_i(X; ℚ)` of a space of dimension four.
(A junk value if some `H_i(X; ℚ)` has infinite rank; for closed manifolds it does not, by
`ratHomology_finite`.) -/
noncomputable def eulerChar4 (X : Type) [TopologicalSpace X] : ℤ :=
  ∑ i ∈ Finset.range 5, (-1 : ℤ) ^ i * (Module.finrank ℚ (ratHomology X i) : ℤ)

/-- An integral homology four-sphere: `H_i(X; ℤ) = 0` for `0 < i < 4`. -/
def IsIntegralHomologySphere4 (X : Type) [TopologicalSpace X] : Prop :=
  ∀ i : ℕ, 0 < i → i < 4 → Limits.IsZero (intHomology X i)

/-- Node T.1. The rational homology of a closed manifold is finite-dimensional, and vanishes
above the dimension. -/
theorem ratHomology_finite (X : ClosedSmooth4) (i : ℕ) :
    Module.Finite ℚ (ratHomology X i) ∧ (4 < i → Limits.IsZero (ratHomology X i)) := by
  sorry

/-- Node T.2 (Hurewicz in degree one). A simply connected space has `H₁(X; ℤ) = 0`. -/
theorem intHomology_one_isZero (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] :
    Limits.IsZero (intHomology X 1) := by
  sorry

/-- Node T.3 (Poincaré duality and universal coefficients; X l.905-906). For a closed simply
connected four-manifold, `H₃(X; ℤ) = 0` and `H₂(X; ℤ)` is free of finite rank. -/
theorem intHomology_three_isZero_and_two_free (X : ClosedSmooth4)
    [SimplyConnectedSpace X] :
    Limits.IsZero (intHomology X 3) ∧ Module.Free ℤ (intHomology X 2) ∧
      Module.Finite ℤ (intHomology X 2) := by
  sorry

/-- Node T.4. For a closed simply connected four-manifold, `χ = 2 + rank H₂(X; ℤ)`. -/
theorem eulerChar4_eq (X : ClosedSmooth4) [SimplyConnectedSpace X] :
    eulerChar4 X = 2 + (Module.finrank ℤ (intHomology X 2) : ℤ) := by
  sorry

/-- A free module of finite rank zero over `ℤ` is a zero object. -/
theorem isZero_of_free_of_finrank_eq_zero (M : ModuleCat.{0} ℤ) [Module.Free ℤ M]
    [Module.Finite ℤ M] (h : Module.finrank ℤ M = 0) : Limits.IsZero M := by
  sorry

/-- A closed simply connected four-manifold with `χ = 2` is an integral homology sphere
(X l.905-906). -/
theorem isIntegralHomologySphere4_of_eulerChar (X : ClosedSmooth4)
    [SimplyConnectedSpace X] (hχ : eulerChar4 X = 2) :
    IsIntegralHomologySphere4 X := by
  obtain ⟨h3, hfree, hfin⟩ := intHomology_three_isZero_and_two_free X
  have h2 : Module.finrank ℤ (intHomology X 2) = 0 := by
    have := eulerChar4_eq X
    omega
  intro i hi hi4
  have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact intHomology_one_isZero X
  · exact isZero_of_free_of_finrank_eq_zero _ h2
  · exact h3

/-- Node T.5 (Hurewicz and Whitehead; X l.906-907). A closed simply connected four-manifold
that is an integral homology sphere is homotopy equivalent to `S⁴`. -/
theorem homotopyEquiv_sphere_of_homologySphere (X : ClosedSmooth4)
    [SimplyConnectedSpace X] (h : IsIntegralHomologySphere4 X) :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) := by
  sorry

/-- **Homotopy-sphere recognition** (X, proof of Proposition 2.3, l.903-907): a closed smooth
simply connected four-manifold with Euler characteristic two is homotopy equivalent to `S⁴`. -/
theorem homotopyEquiv_sphere_of_simplyConnected_of_eulerChar (X : ClosedSmooth4)
    [SimplyConnectedSpace X] (hχ : eulerChar4 X = 2) :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) :=
  homotopyEquiv_sphere_of_homologySphere X (isIntegralHomologySphere4_of_eulerChar X hχ)

end ExoticS4
