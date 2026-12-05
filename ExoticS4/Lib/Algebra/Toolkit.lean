/-
Small algebraic lemmas used repeatedly in papers X and F: local nilpotence, central
involutions, total residues, transcendence, and the linear-algebra form of detection.
-/
module

public import Mathlib

/-!
# Algebraic toolkit

Blueprint nodes: F.19 (Lemma F:4.3), the local nilpotence toolkit (blueprint 4.1 item 11),
the sector algebra of Section 13.1 (item 10, part of IV.11), transcendence (item 12, part of
G.2) and the detection lemma that assembles Theorem 1.2 (G.2).
-/

@[expose] public section

namespace ExoticS4

open Polynomial

/-- **Detection lemma** (the linear algebra of X l.8156-8180; Astra's "detection interface").
If `L (c j) = R (a j)` for linear maps `L : V → W`, `R : A → W` with `R` injective, and the
`a j` are linearly independent, then the `c j` are linearly independent. No injectivity of `L`
is needed ("We need no injectivity assertion for the map from `H^* V(X_i)`", X l.324). -/
theorem linearIndependent_of_detection {k : Type*} [Field k] {ι V W A : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup A] [Module k A]
    (L : V →ₗ[k] W) (R : A →ₗ[k] W) (hR : Function.Injective R)
    (c : ι → V) (a : ι → A) (ha : LinearIndependent k a) (h : ∀ j, L (c j) = R (a j)) :
    LinearIndependent k c := by
  have h1 : LinearIndependent k (R ∘ a) := ha.map' R (LinearMap.ker_eq_bot.mpr hR)
  have h2 : L ∘ c = R ∘ a := funext h
  exact LinearIndependent.of_comp L (h2 ▸ h1)

/-- A family that is linearly independent over a field extension, for the module structure
restricted to the smaller field, is linearly independent over the smaller field. -/
theorem LinearIndependent.restrictScalars_field {k K V ι : Type*} [Field k] [Field K]
    [Algebra k K] [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
    {v : ι → V} (hv : LinearIndependent K v) : LinearIndependent k v := by
  sorry

/-- **Transcendental powers** (X l.8177-8180; blueprint 4.1 item 12). The powers of a
transcendental element are linearly independent. -/
theorem linearIndependent_pow_of_transcendental {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] (t : A) (ht : Transcendental k t) :
    LinearIndependent k (fun j : ℕ => t ^ j) := by
  have h := (Polynomial.basisMonomials k).linearIndependent
  have h2 := h.map' (Polynomial.aeval t).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  convert h2 using 1
  ext j
  simp

/-- In a domain over an algebraically closed field, an element that is algebraic over the
field is a constant (X l.8177-8178: a function with nonzero differential on an integral chart
is therefore transcendental over the constants). -/
theorem algebraMap_surjective_of_isAlgebraic {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] (t : A) (ht : IsAlgebraic k t) :
    ∃ c : k, algebraMap k A c = t := by
  sorry

/-- **Local nilpotence** (blueprint 4.1 item 11; F l.2770-2787; X l.6955-6957). A module with
an endomorphism that is both bijective and locally nilpotent is zero. -/
theorem subsingleton_of_bijective_of_locallyNilpotent {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (f : M →ₗ[R] M) (hf : Function.Injective f)
    (hnil : ∀ x, ∃ n : ℕ, (f ^ n) x = 0) : Subsingleton M := by
  sorry

/-- The sum of two commuting locally nilpotent endomorphisms is locally nilpotent. -/
theorem locallyNilpotent_add {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f g : M →ₗ[R] M) (hfg : Commute f g) (hf : ∀ x, ∃ n : ℕ, (f ^ n) x = 0)
    (hg : ∀ x, ∃ n : ℕ, (g ^ n) x = 0) : ∀ x, ∃ n : ℕ, ((f + g) ^ n) x = 0 := by
  sorry

/-- **Central involutions** (part of node IV.11; X l.8073-8094). If `u² = 1`, `2` is invertible
and `ad u` is locally nilpotent, then `u` is central. -/
theorem central_of_sq_eq_one_of_ad_locallyNilpotent {R : Type*} [Ring R] [Invertible (2 : R)]
    (u : R) (hu : u * u = 1)
    (hnil : ∀ x : R, ∃ n : ℕ, (fun y => u * y - y * u)^[n] x = 0) (x : R) : u * x = x * u := by
  sorry

/-- The idempotent `(1 + u)/2` of a central involution: the projection to the `+1` sector
(node IV.11; X l.8073-8094). -/
theorem isIdempotentElem_half_one_add {R : Type*} [Ring R] [Invertible (2 : R)]
    (u : R) (hu : u * u = 1) : IsIdempotentElem (⅟(2 : R) * (1 + u)) := by
  sorry

/-- The total residue of `F / D^a` (Lemma F:4.3, F l.2418-2421): the coefficient of
`u^{a·deg D - 1}` in the remainder of `F` modulo `D^a`. -/
noncomputable def totalResidue {R : Type*} [CommRing R] (D : R[X]) (a : ℕ) (F : R[X]) : R :=
  (F %ₘ D ^ a).coeff (a * D.natDegree - 1)

/-- **Lemma F:4.3**, independence of the clearing exponent (node F.19; F l.2422, 2428-2430):
"If `A` represents `F` modulo `D^a` with `deg A < n`, then `D A` is the representative of
`D F` modulo `D^{a+1}`. Its top coefficient is the top coefficient of `A`, since `D` is monic." -/
theorem totalResidue_mul {R : Type*} [CommRing R] (D : R[X]) (hD : D.Monic)
    (hdeg : 0 < D.natDegree) (a : ℕ) (ha : 1 ≤ a) (F : R[X]) :
    totalResidue D (a + 1) (D * F) = totalResidue D a F := by
  sorry

/-- **Lemma F:4.3**, the moments determine the principal part (node F.19; F l.2424-2426,
2436-2441): if all moments `Res_D(u^j f du)`, `0 ≤ j < a·deg D`, vanish, then `D^a` divides
`F`. (The paper uses the basis `(u - z)^j`, which is a unitriangular change of the monomial
basis.) -/
theorem dvd_of_totalResidue_eq_zero {R : Type*} [CommRing R] (D : R[X]) (hD : D.Monic)
    (a : ℕ) (F : R[X]) (h : ∀ j < a * D.natDegree, totalResidue D a (X ^ j * F) = 0) :
    D ^ a ∣ F := by
  sorry

end ExoticS4
