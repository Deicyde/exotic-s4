/-
Carter–Saito MM2: curl removal/insertion (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Cancellation

/-!
# MM2: the curl-side R1 round trip

Bar-Natan Figure 11 (`mmA-bn.txt` l.1695–1699, 1857–1860).
These clips use the named maps of PR #155. Unlike MM1, their comparison
needs the curl-side contracting homotopies, supplied by pending PR #177.
The targets below state the actual maps without assuming the comparison or
choosing maps from an admitted equivalence. Both signs and raw framing
shifts are retained. Geometric variants and the Hom-bound certificate remain open.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie.MM2
open CategoryTheory ReidemeisterDiagram
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Remove and reinsert a positive curl. -/
def positive : Movie (ReidemeisterEvent (P := P) (k := k)) positiveCurl positiveCurl :=
  .then (.event .r1PositiveRemove) (.event .r1PositiveInsert)

/-- The stationary positive curl. -/
def positiveIdentity : Movie (ReidemeisterEvent (P := P) (k := k))
    positiveCurl positiveCurl := .identity positiveCurl

/-- Remove and reinsert a negative curl. -/
def negative : Movie (ReidemeisterEvent (P := P) (k := k)) negativeCurl negativeCurl :=
  .then (.event .r1NegativeRemove) (.event .r1NegativeInsert)

/-- The stationary negative curl. -/
def negativeIdentity : Movie (ReidemeisterEvent (P := P) (k := k))
    negativeCurl negativeCurl := .identity negativeCurl

/-- The precise positive MM2 target; this definition asserts no proof. -/
def PositiveComparison : Prop :=
  Cx.Homotopic ((positive (P := P) (k := k)).map ReidemeisterEvent.map)
    (positiveIdentity.map ReidemeisterEvent.map)

/-- The precise negative MM2 target; this definition asserts no proof. -/
def NegativeComparison : Prop :=
  Cx.Homotopic ((negative (P := P) (k := k)).map ReidemeisterEvent.map)
    (negativeIdentity.map ReidemeisterEvent.map)

end ExoticS4.Gl2.Tangle.Movie.MM2
