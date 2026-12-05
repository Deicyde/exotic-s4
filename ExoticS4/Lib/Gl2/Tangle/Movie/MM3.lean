/-
Carter–Saito MM3: R2 insertion/removal (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Cancellation

/-!
# MM3: the matching-side R2 round trip

Bar-Natan Figure 11 (`mmA-bn.txt` l.1695–1699) distinguishes MM3
(insertion then removal) from MM4 (removal then insertion). This module
uses the actual antiparallel R2 matrices of PR #190. The circle term's
cup-cap sphere coefficient vanishes, leaving exactly the surviving matching.
Parallel R2, geometric oriented templates and the local Hom bound are still
separate obligations. No arbitrary chain-map pair is declared to be an R2 event.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie.MM3
open CategoryTheory ReidemeisterDiagram
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The actual antiparallel insertion/removal clip. -/
def antiparallel : Movie (ReidemeisterEvent (P := P) (k := k)) r2Strands r2Strands :=
  .then (.event .r2AntiparallelInsert) (.event .r2AntiparallelRemove)

/-- The stationary clip on exactly the same matching. -/
def stationary : Movie (ReidemeisterEvent (P := P) (k := k)) r2Strands r2Strands :=
  .identity r2Strands

/-- The explicit two-event MM3 map is positive identity exactly. -/
theorem antiparallel_map : (antiparallel (P := P) (k := k)).map ReidemeisterEvent.map =
    (stationary (P := P) (k := k)).map ReidemeisterEvent.map :=
  FoamCat.RII.antiparallelInclusion_projection

/-- Antiparallel MM3 is an honest local homotopy in every presented exterior. -/
theorem antiparallel_inContext {C : Type} (H : DiagramContext P k Bool C) :
    Cx.Homotopic ((Movie.inContext H antiparallel).map ReidemeisterEvent.map)
      ((Movie.inContext H stationary).map ReidemeisterEvent.map) :=
  Movie.inContext_homotopic ReidemeisterEvent.map H antiparallel stationary
    (.of_eq antiparallel_map)

end ExoticS4.Gl2.Tangle.Movie.MM3
