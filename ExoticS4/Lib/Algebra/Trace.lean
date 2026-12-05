/-
Explicit `2 × 2` matrix identities used in paper X: the monodromy matrices of Section 2.2
(l.672-700), the trace identities of Section 3 (l.1040-1066, 1117-1152) and the squared trace
of Section 4 (formula (4.2), l.1836-1847).
-/
module

public import Mathlib

/-!
# Trace identities

Blueprint nodes: I.4 (matrix part), I.16, I.20, II.3 (algebraic part). All statements are real;
none depends on a structure parameter.
-/

@[expose] public section

namespace ExoticS4

open Matrix

/-- The matrix `T(k) = [[k, 1], [-1, 0]]` of a match with twist `k` (X l.672-676). -/
def matchMatrix (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![k, 1; -1, 0]

/-- Node I.4 (X l.688-700): `(T(2) T(1))² = -I`. -/
theorem matchMatrix_two_one_sq : (matchMatrix 2 * matchMatrix 1) ^ 2 = -1 := by
  decide

/-- Node I.4 (X l.688-700): `(T(1) T(2))² = -I`. -/
theorem matchMatrix_one_two_sq : (matchMatrix 1 * matchMatrix 2) ^ 2 = -1 := by
  decide

/-- Node I.4 (X l.688-700): `T(1)³ = -I`. -/
theorem matchMatrix_one_cube : matchMatrix 1 ^ 3 = -1 := by
  decide

/-- Node I.4 (X l.688-700): `T(0)² = -I`. -/
theorem matchMatrix_zero_sq : matchMatrix 0 ^ 2 = -1 := by
  decide

section Field

variable {K : Type} [Field K]

/-- The squared trace `t(G) = tr(G) tr(G⁻¹)` of an invertible `2 × 2` matrix (X l.166-170). -/
noncomputable def sqTrace (G : Matrix (Fin 2) (Fin 2) K) : K := G.trace * G⁻¹.trace

/-- Node II.3, algebraic part (formula (4.2), X l.1836-1847): `t(G) = tr(G)² / det G`, so `t`
is invariant under scaling and descends to `PGL₂`. -/
theorem sqTrace_eq (G : Matrix (Fin 2) (Fin 2) K) (hG : G.det ≠ 0) :
    sqTrace G = G.trace ^ 2 / G.det := by
  sorry

/-- `t` is invariant under scaling. -/
theorem sqTrace_smul (G : Matrix (Fin 2) (Fin 2) K) (hG : G.det ≠ 0) (a : K) (ha : a ≠ 0) :
    sqTrace (a • G) = sqTrace G := by
  sorry

/-- Fricke identity (node I.20; X l.1124, 1146-1150):
`tr[A, B] = (tr A)² + (tr B)² + (tr AB)² - tr A tr B tr AB - 2` for determinant-one matrices. -/
theorem trace_commutator (A B : Matrix (Fin 2) (Fin 2) K) (hA : A.det = 1) (hB : B.det = 1) :
    (A * B * A⁻¹ * B⁻¹).trace =
      A.trace ^ 2 + B.trace ^ 2 + (A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace - 2 := by
  sorry

/-- Node I.20 (X l.1124): `tr[a, B] - 2 = -det(aB - Ba)` for determinant-one matrices. -/
theorem trace_commutator_sub_two (A B : Matrix (Fin 2) (Fin 2) K) (hA : A.det = 1)
    (hB : B.det = 1) : (A * B * A⁻¹ * B⁻¹).trace - 2 = -(A * B - B * A).det := by
  sorry

/-- The word `w = (v u⁻¹)² (v⁻¹ u)²` of the double twist knot relation (X l.1036). -/
noncomputable def doubleTwistWord (u v : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (v * u⁻¹) ^ 2 * (v⁻¹ * u) ^ 2

/-- Node I.16, first identity of (3.2) (X l.1040-1045): for determinant-one `u, v` with
`tr u = tr v = c` and `t = tr(u v⁻¹)`, `tr w = 2 + t² (t - 2)(t + 2 - c²)`. -/
theorem trace_doubleTwistWord (u v : Matrix (Fin 2) (Fin 2) K) (hu : u.det = 1) (hv : v.det = 1)
    (c : K) (hcu : u.trace = c) (hcv : v.trace = c) :
    (doubleTwistWord u v).trace =
      2 + (u * v⁻¹).trace ^ 2 * (((u * v⁻¹).trace - 2) * ((u * v⁻¹).trace + 2 - c ^ 2)) := by
  sorry

/-- Node I.16, second identity of (3.2) (X l.1045):
`w u - v w = (1 - t (t - 1)(t + 2 - c²)) (u - v)`. -/
theorem doubleTwistWord_mul_sub (u v : Matrix (Fin 2) (Fin 2) K) (hu : u.det = 1)
    (hv : v.det = 1) (c : K) (hcu : u.trace = c) (hcv : v.trace = c) :
    doubleTwistWord u v * u - v * doubleTwistWord u v =
      (1 - (u * v⁻¹).trace * ((u * v⁻¹).trace - 1) * ((u * v⁻¹).trace + 2 - c ^ 2)) • (u - v) := by
  sorry

/-- The polynomials `S_j` with `S_{-1} = 0`, `S_0 = 1`, `S_{j+1} = s S_j - S_{j-1}`
(X l.1041-1042), for `j ≥ 0`; `chebS s 0 = S_{-1}`, `chebS s (j+1) = S_j`. -/
def chebS (s : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | n + 2 => s * chebS s (n + 1) - chebS s n

/-- Node I.16 (X l.1053): `wⁿ = S_{n-1}(s) w - S_{n-2}(s) I` for a determinant-one matrix `w`
of trace `s`, `n ≥ 1`. -/
theorem pow_eq_chebS (w : Matrix (Fin 2) (Fin 2) K) (hw : w.det = 1) (n : ℕ) :
    w ^ (n + 1) = chebS w.trace (n + 1) • w - chebS w.trace n • (1 : Matrix (Fin 2) (Fin 2) K) := by
  sorry

/-- **The matching equations** (3.6)-(3.7) (node I.20; X l.1140-1146) for knot data
`(c, h)`, `(C, H')` and the traces `x, y, X, Y` of the four polygons, with `Z` twice the
product trace on bar 45 minus `X x`. -/
structure MatchingEquations (c h C H' x y X Y Z : K) : Prop where
  first : x - 2 = h * (x ^ 2 + y ^ 2 + c ^ 2 - c * x * y - 4)
  second : y - 2 = H' * (X ^ 2 + Y ^ 2 + C ^ 2 - C * X * Y - 4)
  fricke : Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2)

end Field

end ExoticS4
