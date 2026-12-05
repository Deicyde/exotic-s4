/-
Carter–Saito MM1: curl insertion/removal (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Cancellation

/-!
# MM1: the strand-side R1 round trip

Bar-Natan, Figure 11 and Section 8.3 (local transcription `mmA-bn.txt`
l.1695–1699, 1857–1871): MM1 creates and removes a curl. MM2 is the
opposite order. Both signs use the frozen raw shifted endpoints of F l.1282.
These are actual clips and exact map comparisons in the presented shaded model.
The geometric blue-oriented variants and the rank-one `SimpleLocalHom`
construction are separate obligations; no such instance is assumed below.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie.MM1
open CategoryTheory ReidemeisterDiagram
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- MM1 with a positive curl: insert, then remove. -/
def positive : Movie (ReidemeisterEvent (P := P) (k := k)) positiveStrand positiveStrand :=
  .then (.event .r1PositiveInsert) (.event .r1PositiveRemove)

/-- The other clip is stationary on the identical shifted strand. -/
def positiveIdentity : Movie (ReidemeisterEvent (P := P) (k := k))
    positiveStrand positiveStrand := .identity positiveStrand

/-- MM1 with a negative curl, including its raw shift `-1`. -/
def negative : Movie (ReidemeisterEvent (P := P) (k := k)) negativeStrand negativeStrand :=
  .then (.event .r1NegativeInsert) (.event .r1NegativeRemove)

/-- The stationary negative-shifted strand clip. -/
def negativeIdentity : Movie (ReidemeisterEvent (P := P) (k := k))
    negativeStrand negativeStrand := .identity negativeStrand

/-- Positive MM1 is exactly the identity, with no sign ambiguity. -/
theorem positive_map : (positive (P := P) (k := k)).map ReidemeisterEvent.map =
    (positiveIdentity (P := P) (k := k)).map ReidemeisterEvent.map :=
  FoamCat.positiveCurlInclusion_projection

/-- Negative MM1 is exactly the identity as well. -/
theorem negative_map : (negative (P := P) (k := k)).map ReidemeisterEvent.map =
    (negativeIdentity (P := P) (k := k)).map ReidemeisterEvent.map :=
  FoamCat.negativeCurlInclusion_projection

/-- The positive comparison extends through every one-hole exterior. -/
theorem positive_inContext {C : Type} (H : DiagramContext P k Unit C) :
    Cx.Homotopic ((Movie.inContext H positive).map ReidemeisterEvent.map)
      ((Movie.inContext H positiveIdentity).map ReidemeisterEvent.map) :=
  Movie.inContext_homotopic ReidemeisterEvent.map H positive positiveIdentity
    (.of_eq positive_map)

/-- The negative comparison extends through every one-hole exterior. -/
theorem negative_inContext {C : Type} (H : DiagramContext P k Unit C) :
    Cx.Homotopic ((Movie.inContext H negative).map ReidemeisterEvent.map)
      ((Movie.inContext H negativeIdentity).map ReidemeisterEvent.map) :=
  Movie.inContext_homotopic ReidemeisterEvent.map H negative negativeIdentity
    (.of_eq negative_map)

/-- The constant-false surviving state has coefficient `+1` on positive MM1. -/
theorem positive_coefficient :
    FoamCat.singleCoefficient ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1)
      (fun _ => false) ((positive (P := P) (k := k)).map ReidemeisterEvent.map) = 1 := by
  rw [positive_map]
  simpa only [positiveIdentity, Movie.map, positiveStrand, Diagram.complex] using
    (FoamCat.singleCoefficient_id ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1)
      (fun _ => false) (fun _ _ => rfl))

/-- The constant-false surviving state has coefficient `+1` on negative MM1. -/
theorem negative_coefficient :
    FoamCat.singleCoefficient ((FoamCat.curlStrand (P := P) (k := k)).shiftBy (-1))
      (fun _ => false) ((negative (P := P) (k := k)).map ReidemeisterEvent.map) = 1 := by
  rw [negative_map]
  simpa only [negativeIdentity, Movie.map, negativeStrand, Diagram.complex] using
    (FoamCat.singleCoefficient_id ((FoamCat.curlStrand (P := P) (k := k)).shiftBy (-1))
      (fun _ => false) (fun _ _ => rfl))

end ExoticS4.Gl2.Tangle.Movie.MM1
