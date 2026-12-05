/-
The derived gluing theory of paper F ("Gluing, sweep operators and skein width in dimension
four"), Theorem F:1.1, as an interface in the language of dg categories and bar constructions.
-/
module

public import ExoticS4.Lib.Interfaces.Gl2Disk
public import ExoticS4.Lib.Lasagna.Module

/-!
# Derived gluing (paper F)

Theorem F:1.1 (F l.237-287) assigns to an oriented collared three-manifold `M` with endpoint
configuration `p` a stable category `C(M; p)`, to a four-dimensional piece a module (cap) over
its boundary category, and to a pasting a derived tensor product (formula (1.2)); it gives a
linear map from ordinary lasagna fillings to the cohomology of the result.

`DerivedGluingTheory k` is the structure parameter for that theorem. It records the fragment
used for the headline: closed cutting faces, two-piece decompositions, the lifted one-colour
theory. Its construction is node `C3` of `PLAN.md`.

**Interface warning.** The source statement is about homotopy-coherent actions of an operad of
three-balls on stable categories (F Sections 2.3-2.4, l.1307-1546; "we assume a coherent system
of operations on three-balls", F l.288-290, and Theorem F:1.1 is "conditional on the disk data
constructed next", F l.997). Nodes F.4-F.7 and F.10 have no faithful statement in the present
library; `CoherentDiskAlgebra` records only their dg shadow. Faces with boundary, band
bicategories `A(S)` and excision (F:1.1(2),(3)) are represented by `Excision` below, not in
general form.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff
open TensorProduct

variable {k : Type}

/-- A cut of a closed four-manifold along a closed separating smooth hypersurface, presented
as the zero level of a function with regular value `0`. The pieces are `{f ≤ 0}` and
`{f ≥ 0}`. -/
structure Cut (X : ClosedSmooth4) where
  /-- The defining function. -/
  f : X → ℝ
  smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f
  regular : ∀ x, f x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x ≠ 0

/-- **Nodes F.7, F.8(1)**: the lifted one-colour tangle category `C(M)` of a closed cutting face
(F l.231-236, 313-376), with its objects coming from actual links.

* `generate`: Theorem F:1.1(1), "Actual tangles generate `C(M; p)`" (F l.243). -/
structure FaceTheory (k : Type) [Field k] where
  /-- The category `C(M)`. -/
  C : DGCat k
  /-- Framed oriented links in `M` with a lift (F l.218-230). -/
  Link : Type
  /-- The object of a link. -/
  obj : Link → C.Obj
  /-- The empty link with the trivial lift. -/
  vac : Link
  generate : C.Generates (Set.range obj)

/-- The vacuum object. -/
abbrev FaceTheory.vacObj [Field k] (F : FaceTheory k) : F.C.Obj := F.obj F.vac

/-- **Nodes F.9 (Theorem F:1.1(4), first paragraph; F l.267-280)**: the evaluation of a closed
oriented four-manifold cut in two pieces.

* `capNeg`, `capPos`: the caps of the two pieces, a left and a right module over the face
  category ("reflection identifies their actions there as a right and a left action",
  X l.246-248).
* `V = capPos ⊗^L_{C(M)} capNeg`: the pasting formula (1.2) for a closed face (X l.249-262).
* `fromLasagna`: "There is a linear map from ordinary fillings ... to its cohomology"
  (F l.275-277).
* `fromLasagna_torus`: "A transverse filling maps to the length-zero pairing at its actual cut
  tangle" (F l.277), for parallel torus pairs inside a cap on the positive side, where the cut
  tangle is empty. -/
structure ClosedEvaluation (k : Type) [Field k] (L : LasagnaTheory k) (X : ClosedSmooth4)
    (o : X.Orientation) (cut : Cut X) where
  /-- The theory of the cutting face. -/
  face : FaceTheory k
  /-- The cap of `{f ≤ 0}`. -/
  capNeg : face.C.LeftModule
  /-- The cap of `{f ≥ 0}`. -/
  capPos : face.C.RightModule
  /-- The empty filling of `{f ≤ 0}`. -/
  emptyNeg : (capNeg.obj face.vacObj).V
  emptyNeg_closed : (capNeg.obj face.vacObj).d emptyNeg = 0
  emptyNeg_deg : emptyNeg ∈ (capNeg.obj face.vacObj).deg 0 0
  /-- The filling of `{f ≥ 0}` by `j` parallel torus pairs in a cap on that side. -/
  torusPos : ∀ cap : TorusCap X, (∀ p, 0 < cut.f (cap.ι p)) → ℕ → (capPos.obj face.vacObj).V
  torusPos_closed : ∀ cap h j, (capPos.obj face.vacObj).d (torusPos cap h j) = 0
  torusPos_deg : ∀ cap h j, torusPos cap h j ∈ (capPos.obj face.vacObj).deg 0 0
  /-- The map from the ordinary lasagna module. -/
  fromLasagna : L.S X o →ₗ[k] (DGCat.barTensor capPos capNeg).H
  fromLasagna_torus : ∀ cap h j,
    fromLasagna (L.torusPairs X o cap j) =
      DGCat.barClass capPos capNeg face.vacObj (torusPos cap h j) emptyNeg
        (torusPos_closed cap h j) emptyNeg_closed emptyNeg_deg

/-- The complex `V(X)` of a two-piece decomposition (X l.260-262). -/
noncomputable abbrev ClosedEvaluation.V [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4}
    {o : X.Orientation} {cut : Cut X} (E : ClosedEvaluation k L X o cut) : GComplex k :=
  DGCat.barTensor E.capPos E.capNeg

/-- **Nodes F.4-F.6** (F Sections 2.3-2.4, l.1045-1180, 1307-1546): the coherent planar and
spatial disk algebra. Only a dg shadow is recorded: the disk turn (F l.1455-1546) as a dg
functor that is a quasi-equivalence on morphisms. The homotopy-coherent action of framed little
disks and of three-balls with exterior tangles has no statement in the present library. -/
structure CoherentDiskAlgebra (k : Type) [Field k] (T : FunctorialGl2Theory k) where
  /-- The disk turn by one pair of endpoints. -/
  turn : ∀ m : ℕ, DGCat.DGFunctor (T.disk m) (T.disk m)
  turn_ff : ∀ m, (turn m).IsQuasiFullyFaithful

/-- **Node F.8(3)** (Theorem F:1.1(3), F l.249-262), in the form used by paper X: excision for
a closed face `M = M₁ ∪_S M₂` along a closed surface whose band category is restricted to its
vacuum-generated part with endomorphism algebra `band` (X l.2719-2762, Proposition 5.1: "the
vacuum algebra on `Y` is the derived graph tensor of seam vacuum algebras over slot algebras").

`vacEnd` is the endomorphism algebra of the vacuum of `M`; the statement is that it is the
derived tensor product of the two vacuum modules over the band algebra. -/
structure Excision (k : Type) [Field k] (F : FaceTheory k) where
  /-- The band algebra of the cutting surface, as a dg category with one object. -/
  band : DGCat k
  /-- The base object. -/
  pt : band.Obj
  /-- The vacuum module of `M₁`. -/
  left : band.RightModule
  /-- The vacuum module of `M₂`. -/
  right : band.LeftModule
  glue : GComplex.QuasiIsomorphic (DGCat.barTensor left right) (F.C.Hom F.vacObj F.vacObj)

/-- **The derived gluing theory of paper F** (Theorem F:1.1; nodes F.1-F.12).

* `gl2`: the local theory (F.1-F.3).
* `disks`: the coherent disk algebra (F.4-F.6), dg shadow only.
* `lasagna`: the ordinary skein lasagna module (Morrison-Walker-Wedrich), over `k`.
* `eval`: Theorem F:1.1(4), first paragraph, for each cut (F.7-F.9).
* `invariance`: Theorem F:1.1(4), second paragraph (F l.281-287; node F.11): "Any two
  decompositions by product caps and pasting give equivalent boundary functors, by an
  equivalence intertwining the two maps on ordinary fillings." Existence only. Not used by
  `Main.lean`, which takes the ordinary route for the end-game. -/
structure DerivedGluingTheory (k : Type) [Field k] where
  /-- The local gl₂ theory. -/
  gl2 : FunctorialGl2Theory k
  /-- The coherent disk algebra. -/
  disks : CoherentDiskAlgebra k gl2
  /-- The ordinary lasagna module. -/
  lasagna : LasagnaTheory k
  /-- The evaluation of a cut closed four-manifold. -/
  eval : ∀ (X : ClosedSmooth4) (o : X.Orientation) (cut : Cut X),
    ClosedEvaluation k lasagna X o cut
  invariance : ∀ (X : ClosedSmooth4) (o : X.Orientation) (c c' : Cut X),
    ∃ e : (eval X o c).V.H ≃ₗ[k] (eval X o c').V.H,
      ∀ s, e ((eval X o c).fromLasagna s) = (eval X o c').fromLasagna s

/-- **Construct node C3** (paper F, Sections 1-2; nodes F.1-F.12): the derived gluing theory
exists over a field of characteristic zero ("Over a field of characteristic zero the following
assignments exist", F l.238-239). -/
theorem exists_derivedGluingTheory (k : Type) [Field k] [CharZero k] :
    Nonempty (DerivedGluingTheory k) := by
  sorry

/-- The class in `H V(X)` of `j` parallel torus pairs in a cap (X l.8158-8160: "Write `c_j`
for the class in `H^{0,0} V(X_i)` of the `j` parallel pairs on polygon 0, with `c_0` the empty
filling"). -/
noncomputable def DerivedGluingTheory.torusClass [Field k] (G : DerivedGluingTheory k)
    (X : ClosedSmooth4) (o : X.Orientation) (cut : Cut X) (cap : TorusCap X) (j : ℕ) :
    (G.eval X o cut).V.H :=
  (G.eval X o cut).fromLasagna (G.lasagna.torusPairs X o cap j)

/-- **Node G.3a** (Theorem 1.1(1), X l.273-280): "a rational linear relation in the ordinary
module would give the same relation in the derived evaluation". If the classes of the torus
pairs are independent in `H V(X)`, they are independent in the lasagna module. -/
theorem DerivedGluingTheory.torusPairs_linearIndependent [Field k] (G : DerivedGluingTheory k)
    (X : ClosedSmooth4) (o : X.Orientation) (cut : Cut X) (cap : TorusCap X)
    (h : LinearIndependent k (G.torusClass X o cut cap)) :
    LinearIndependent k (G.lasagna.torusPairs X o cap) :=
  LinearIndependent.of_comp (G.eval X o cut).fromLasagna h

end ExoticS4
