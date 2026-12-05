# Lean infrastructure inventory for a Khovanov / skein-lasagna proof of an exotic 4-sphere

Survey date 2026-12-05. Read-only; nothing was built. All claims about "no sorry / no axiom" are
from text scans over the import graph, not from `#print axioms`.

Paths: `L = /home/kim/openai-math/lean`. `lean/.lake/packages` does not exist (deps not fetched),
so the pinned deps were shallow-cloned at the pinned revs to `/tmp/spc4/deps/{TauCeti,SphereEversion,schoenflies-lean,gromov,mathlib}`.
Extra clones: `/tmp/spc4/deps/TauCeti-head` (TauCeti `main` at 1b62601, 2026-12-05) and
`/tmp/spc4/deps/TauCetiRoadmap`. Scripts: `/tmp/spc4/scripts/closure.py` (import closure + scan),
`/tmp/spc4/scripts/docs.py` (module docstring one-liners). Closure listings: `/tmp/spc4/closure_*.txt`.
Docstring indexes: `/tmp/spc4/docs_{DifferentialTopology,GeometricTopology,AlgebraicTopology}.txt`.

## 0. Headline findings

1. **Topological recognition is already a generic, reusable theorem.** OAI contains a proof that a
   closed smooth 4-manifold homotopy equivalent to S^4 is homeomorphic to S^4, with no appeal to an
   axiomatized Freedman theorem:
   `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy`,
   `homeomorphic_of_H2`, `homeomorphic_of_euler`
   (`L/OAI/GeometricTopology/SphereRecognition/{SmoothSphere,EulerCharacteristic}.lean`).
   The Khovanov paper's Proposition 2.3 gives exactly "pi_1 = 1 and chi = 2", which is the
   hypothesis of `homeomorphic_of_euler`. This half of the second proof can be reused as is.
2. **The final statement wrapper is reusable.** Any proof of `OAI.Yamabe.ExoticFourSphereExists`
   (`L/OAI/Yamabe/FourSphere.lean`) feeds `OAI.Geometry.SmoothPoincare.smooth_dimension_four_false`
   (`L/OAI/Geometry/SmoothPoincare.lean`) unchanged.
3. **The pinned TauCeti has no Khovanov homology at all.** The pin (3bed7e3, 2026-10-03, toolchain
   v4.35.0-rc3) has `TauCeti/KnotTheory` with PD codes, Kauffman bracket, Jones polynomial, grid
   homology, and so on, but no `Khovanov` directory. Khovanov homology exists only at TauCeti
   `main` (toolchain v4.37.0-rc1): `TauCeti/KnotTheory/Khovanov/`, 43 files, about 11.4k lines. It
   is Khovanov's original sl2 theory over `R[eps]` for planar PD-code diagrams, invariant under
   Reidemeister I only. No R2/R3, no cobordism maps, no tangles, no Bar-Natan category, no gl2 /
   equivariant version, no skein lasagna modules. Using it means bumping the TauCeti pin across
   two Lean minor versions (OAI is on v4.34.1) or porting the files.
4. **No knot theory in OAI or Mathlib.** `grep` for Khovanov, Bar-Natan, lasagna, Reidemeister,
   Temperley-Lieb finds nothing relevant under `L/OAI`. Mathlib at the pin has no braid group, no
   link diagrams, no handles/surgery/Morse theory.
5. **OAI's differential topology does not use Mathlib manifolds internally.** The handle/Whitney
   machinery works with a private class `SmoothRetract` (a space embedded in a vector space with a
   smooth neighbourhood retraction); the Yamabe surgery works with a private `MeasuredManifold` /
   `Space` / `Model` atlas. Each has one adapter to Mathlib (`exists_retract_of_manifold`,
   `Yamabe.Manifolds.charted`). New constructions must pick one of the three and cross through
   these adapters.

## 1. `filling` and `filling_homeomorphic`

### 1.1 Construction of `filling`

`filling` is the closed 4-manifold the source calls X(3,4,0), built by two torus surgeries (Dehn
fillings along T^2 x D^2) on a closed "block manifold". No handle attachments or Kirby diagram.

| Step | Declaration | File |
|---|---|---|
| Glue two products of pairs of pants along closed-block identifications | `Yamabe.Surgery.blockManifold := BlockQuotient.chosen.manifold` (existence `blockQuotient_exists`) | `L/OAI/Yamabe/Surgery/BlockAssembly.lean`, `BlockQuotientTopology.lean`, `BlockLabels.lean`, `Surgery/Pants/*` |
| Generic torus surgery datum | `structure TorusSurgery (X Z)` with fields `zone axis tube twist`; `SurgeryConditions`; `IsSurgeryMarking`; `structure Operation` (fields `manifold : MeasuredManifold.{0} E`, `compact`, `boundaryless`, `mark : X ≃ manifold`, `isMarking`) | `L/OAI/Yamabe/Surgery/TorusSurgery/OperationData.lean` |
| Existence of the surgered manifold | `SurgeryConditions.exists_operation`, `SurgeryConditions.operate` | `L/OAI/Yamabe/Surgery/TorusSurgery/Operation.lean`, `Gluing.lean` |
| First surgery: arc torus, slope mu + lambda | `ArcTorus.surgery`, `ArcTorus.surgery_good`, `ArcTorus.operation`, `arcFilling`, `arcFillingChart` | `L/OAI/Yamabe/Surgery/ArcTorus/Manifold.lean` (+ `Tube*.lean`, `MeridianTwist.lean`) |
| Second surgery: exceptional corner, slope 3 tau + 4c (p = 3 cap replacing p = 2 cap) | `ExceptionalCap.surgery := Drilling.cornerSurgery ...`, `surgery_good`, `operation`, `filledManifold := operation.manifold` | `L/OAI/Yamabe/Surgery/ExceptionalCap/Filling.lean`, `Drilling/GlueCorner.lean` |
| Final name | `Yamabe.Surgery.filling : MeasuredManifold.{0} (Rn 4) := filledManifold` | `L/OAI/Yamabe/Surgery/FillingCalibration.lean` |
| Explicit attaching formulas, for the record | `structure DoubleFilling`, `doubleFilling_of_surgery` | `L/OAI/Yamabe/Surgery/FillingMarking.lean` |
| Mathlib atlas on it | `Manifolds.charted`, `charted_isManifold`, `charted_match`, `class CompatibleCharts` | `L/OAI/Yamabe/Manifolds/AtlasMathlib.lean`; instances in `L/OAI/Yamabe/ExoticSphere.lean` |

The surgery interface is point-set: the new manifold has the same underlying point set up to the
bijection `mark`, which is a local diffeomorphism off the core, and `mark ∘ tube ∘ twist` is a
local diffeomorphism on the whole tube. The framework is specific to T^2 x D^2 regluing but
`TorusSurgery` itself is parametrized by an arbitrary chart type `Z`, so it is plausibly reusable
for the Khovanov paper's "polygon caps T^2 x D^2".

### 1.2 Proof of `filling_homeomorphic : Nonempty (filling ≃ₜ Yamabe.Sphere4)`

`filling_homeomorphic := recognize Holonomy.simplyConnected_filling`
(`L/OAI/Yamabe/Surgery/FillingCalibration.lean`). Three inputs:

**(a) Simple connectivity.** `Yamabe.Surgery.Holonomy.simplyConnected_filling`
(`L/OAI/Yamabe/Surgery/Holonomy/Relations.lean`).
- Criterion: a connected space is simply connected if every flat discrete connection
  `A : X → X → G` has a horizontal section: `DiscreteConnection.simply`
  (`L/OAI/Yamabe/Surgery/DiscreteConnection/SimpleConnectivity.lean`).
- Reduction through two surgeries to holonomy on the common exterior:
  `TorusSurgery.descent_through_tube`, `TorusSurgery.simply_after_two`
  (`L/OAI/Yamabe/Surgery/TorusSurgery/Descent.lean`), using `Thin` sets
  (`TorusSurgery/OperationConnected.lean`: `thin_corner`, `thin_arc`, `Thin.preconnected_compl`).
- Path presentation of the exterior: `Holonomy/{Exterior,PathWeights,Peripheral,Presentation,PresentationData}.lean`.
- Group theory: `Yamabe.FillingGroup.Presentation`, `FillingGroup.trivial`,
  `fillingGroup_trivial : Subsingleton Presented` (`L/OAI/Yamabe/FillingGroup/{Presentation,Triviality,Cosets,Orbits}.lean`).

**(b) Euler characteristic 2.** `ExceptionalCap.eulerCharacteristic_two := via_surgeries blocks.value`
(`L/OAI/Yamabe/Surgery/EulerCharacteristic/FillingConnected.lean`).
- `EulerCharacteristic.preserve`: torus surgery preserves rational Euler characteristic
  (`Surgery/EulerCharacteristic/SurgeryInvariance.lean`); `via_surgeries` (`DoubleSurgery.lean`);
  block computation in `Blocks.lean`, `Pants.lean`, `HomologicalFormula.lean`, `Valuation.lean`.
- Homology theory used: `AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic`
  (`L/OAI/AlgebraicTopology/AugmentedSingular/*`, `AugmentedComplex/*`).

**(c) Recognition.** `ExceptionalCap.recognize : SimplyConnectedSpace filledManifold → Nonempty (filledManifold ≃ₜ Sphere4)`
calls `GeometricTopology.SphereRecognition.homeomorphic_of_euler`. The chain, all in
`L/OAI/GeometricTopology/SphereRecognition/`:

```
homeomorphic_of_euler  [SimplyConnectedSpace X] (HasEulerCharacteristic ℚ X 2)      EulerCharacteristic.lean
  ← H2_of_euler  via  AugmentedSingular.FourManifold.homology_sphere_of_euler_two   (L/OAI/AlgebraicTopology/AugmentedSingular/FourManifold.lean)
  ← homeomorphic_of_H2  (Subsingleton (SingularChains.Homology ℤ X 2))              SmoothSphere.lean
  ← homotopy_of_H2      via HomotopySphere.BallChart.homotopy_sphere_of_homology     (L/OAI/AlgebraicTopology/HomotopySphere/Recognition.lean)
  ← homeomorphic_of_homotopy (Nonempty (ContinuousMap.HomotopyEquiv X Sphere4))     SmoothSphere.lean
  ← homeomorphic_of_disk_extensions (TwoConnected X)                                 SmoothSphere.lean
  ← recognize_doubled_level : SphereRecognition :=
      sphere_recognition_of_handle_moves handle_slide_principle finger_move_principle
        (WhitneyDisk.whitney_move_of_tower_filling CommonExterior.fill_tower_disk)
```

Standing hypotheses of all of these: `{X : Type} [TopologicalSpace X] [ChartedSpace Yamabe.Coord4 X]
[IsManifold (𝓡 4) ∞ X] [CompactSpace X] [T2Space X]` (universe 0 only; `Coord4 = EuclideanSpace ℝ (Fin 4)`).

**So how is it proven: Freedman, direct, or special?** It is a *general* theorem ("smooth closed
homotopy 4-sphere implies homeomorphic to S^4"), proved from scratch, not a direct construction
for X(3,4,0) and not an axiomatized Freedman. The manuscript cites Freedman [8]; the Lean replaces
the citation with a self-contained argument of the same nature, specialized to smooth homotopy
spheres:
- Morse function on a punctured X, lifted by adding the square of a real coordinate
  (`quadraticLift`, `IndexDecomposition.lean`); regular levels of the lift are doubles of
  sublevels (`Handles/DoubledSublevels.lean`). This yields a 5-dimensional trace from S^4 to a
  compact level, presented by index 2 and 3 handles: `structure SphereTrace`,
  `def SphereRecognition`, `PuncturedSublevel.sphereTrace`, `PuncturedSublevel.liftedTrace`
  (`L/OAI/DifferentialTopology/Handles/IndexDecomposition.lean`, `MiddleHandles.lean`, `SortHandles.lean`, `CancelZeroHandles.lean`).
- Middle-dimensional cancellation in a 4-dimensional level, as three principles defined in
  `Handles/MiddleReduction.lean`: `HandleSlidePrinciple` (proved in `ColumnOperations.lean`),
  `FingerMovePrinciple` (proved in `SimplyConnectedExterior.lean`), `WhitneyMovePrinciple`
  (proved in `WhitneyDisk/Reduction.lean` from `TowerDiskFilling`). The Whitney move produces a
  *homeomorphism* `k : M ≃ₜ M`, not a diffeomorphism.
- `def TowerDiskFilling` (`Handles/DiskFillingCriterion.lean`) is the disc embedding statement: an
  admissible capped tower of surfaces with a prescribed framed attaching circle contains a
  topologically embedded disc with the same boundary germ. Proved as
  `CommonExterior.fill_tower_disk` (`Handles/CommonExterior/Existence.lean`), resting on
  `Handles/{Towers,TowerStage,StackTowers,...}.lean`, `Handles/TowerModel/*`, `Handles/SurfaceSpine/*`
  and the decomposition-space / shrinking machinery in
  `L/OAI/GeometricTopology/{Shrinking,NestedDecomposition,TorusSubdivision,TorusReplacement,TorusInsertion,TorusEmbedding,TorusCompression,BallPair,CubicalShelling,ModelTori}/`
  (`Shrinking/BingCriterion.lean`: "a relative form of Bing's shrinking criterion";
  `Shrinking/Diagram.lean` docstring: "Another component of the disk embedding proof").
- Finish: the upper level is homeomorphic to S^4, then a Schoenflies-type step for a collared
  double (`L/OAI/GeometricTopology/Schoenflies/Recognition.lean`: "When a collared double is a
  four-sphere, each open half is homeomorphic to Euclidean four-space") and Brown-style
  engulfing / one-point compactification
  (`AlgebraicTopology.SphereEngulfing.sphere_iff_sphere_chart`, `OpenCell/*`, `Compactification/Puncture.lean`).

I have not checked the mathematics of this chain beyond reading statements and docstrings; I
report what the declarations say. Given how strong the statement is, it deserves an independent
`#print axioms` and comparator run before a second proof is stacked on it. The repo does ship a
comparator config for the end result: `L/ComparatorChallenges/SmoothPoincare.{lean,json}` with
permitted axioms `propext, Quot.sound, Classical.choice`.

### 1.3 Axiom / sorry scan over the transitive import closure

Method: regex over `import` lines starting from the named modules, restricted to files under `L/`
(`/tmp/spc4/scripts/closure.py`). External imports are Mathlib, Lean, Std only.

| Root module(s) | Local modules | Lines | By area |
|---|---|---|---|
| `OAI.GeometricTopology.SphereRecognition.EulerCharacteristic` (generic recognition) | 603 | 88,056 | DifferentialTopology 371, GeometricTopology 125, AlgebraicTopology 105, Yamabe 1 (`FourSphere`), LinearAlgebra 1 |
| `OAI.Yamabe.Surgery.Holonomy.Relations` (everything `filling_homeomorphic` logically needs) | 808 | 127,959 | adds Yamabe 199, Analysis 6 |
| `OAI.Yamabe.Surgery.FillingCalibration` (the file that states it; also pulls calibration geometry) | 1,149 | 188,203 | Yamabe 540 |
| `OAI.Geometry.SmoothPoincare` (whole first proof) | 2,545 | 417,326 | Yamabe 1,922, DifferentialTopology 371, GeometricTopology 125, AlgebraicTopology 107, Analysis 18 |

Results for all four closures:
- `axiom` declarations: **0**. (Across all of `L/OAI` and `L/ComparatorChallenges`: 6 lines start
  with the word "axiom", all inside docstrings.)
- `sorry` / `sorryAx`: **0**. (Across all of `L/OAI` the word appears in 5 files, all in comments,
  none in these closures.)
- `native_decide`, `ofReduceBool`, `trustCompiler`, `skipKernelTC`, `unsafe` declarations: 0.
- `admit`: only the English verb in docstrings.
- The whole-proof closure has 5 `opaque` definitions with bodies (`Yamabe/Cohomology/CochainComplex.lean:65`,
  `Fredholm/DeterminantOrientation.lean:23`, `Fredholm/Orientation.lean:37`,
  `Manifolds/Density/Integral.lean:62,77`) and two `partial def` metaprograms in
  `Manifolds/SmoothVariants.lean`. None are in the recognition closure.
- No file in any of these closures imports TauCeti, SphereEversion, schoenflies-lean or gromov.

Caveat: a text scan cannot see axioms introduced by Mathlib or by elaborator tricks. Only
`#print axioms` on a built tree settles that.

## 2. Smooth-manifold, surgery, handle, gluing, isotopy infrastructure

### 2.1 OAI

Three manifold languages coexist:

| Language | Core declarations | Adapter to Mathlib |
|---|---|---|
| Mathlib `ChartedSpace` / `IsManifold` | used in final statements only | n/a |
| `SmoothRetract` (compact space embedded in a vector space with smooth neighbourhood retraction); `HasDimension`, `IsDiffeomorphism`, `DiffeoOn`, `EmbeddingOn` | `L/OAI/DifferentialTopology/SmoothRetracts.lean`, `TangentSpaces.lean`, `Differential.lean`, `Diffeomorphisms.lean`, `Embeddings.lean` | `exists_retract_of_manifold` in `L/OAI/DifferentialTopology/ManifoldRetracts.lean` (compact Hausdorff Mathlib manifold gives a `SmoothRetract`) |
| `Yamabe.Manifolds`: `Space`, `Model`, `RegularModel`, `Boundaryless`, `MeasuredManifold`, `Smooth`, `LocalDiffeomorphismAt` | `L/OAI/Yamabe/Manifolds/` (364 files): `MeasuredManifold.lean`, `Atlas*.lean`, `Model.lean`, `Boundary.lean`, `HalfSpace*.lean`, `Submanifolds.lean`, `PartitionOfUnity.lean`, `Orientation/`, `Form/`, `Stokes/`, `Bundle*`, `Riemannian/`, `Tube/`, `Glue/Cut.lean`, `Torus*.lean`, `ThreeTorus.lean` | `charted`, `charted_isManifold`, `CompatibleCharts`, `Smooth.contMDiff`, `Smooth.of_contMDiff` in `AtlasMathlib.lean` |

`L/OAI/DifferentialTopology/` (371 files; 71 top-level + `Handles/` 300):
- Isotopy: `AmbientIsotopies.lean`, `IsotopyExtension.lean` (family of embedding germs extends to an
  ambient isotopy), `HomotopyToIsotopy.lean` (`HomotopicOn.ambient_isotopy`: homotopy of low-dimensional
  embeddings perturbs to an ambient isotopy), `IsotopyConjugation.lean`, `LocalIsotopies.lean`,
  `MatchGerms.lean`, `MatchingFrames.lean`, `MovingPoints.lean`, `Homotheties.lean`.
- Transversality / general position: `Transversality.lean`, `AmbientTransversality.lean`,
  `GeneralPosition.lean`, `ParametricSard.lean`, `GenericImmersions.lean`, `GenericParameters.lean`,
  `DoublePoints.lean`, `TriplePoints.lean`, `PerturbTwoMaps.lean`, `DimensionBounds.lean`,
  `AvoidancePaths.lean`; `Handles/RelativeTransversality.lean`, `ThinSets.lean`, `PushOffThinSets.lean`.
- Tubular data: `Thickenings.lean` ("A thickening extends an immersion to a chart in the normal
  directions"), `ThickeningOperations.lean`, `NormalProjections.lean`, `FramedArcs.lean`, `FramedHandles.lean`.
- Framings / orientations: `Frames.lean`, `FrameLoops.lean`, `Orientations.lean`, `GluedOrientation.lean`,
  `InducedOrientations.lean`, `ExtendOrientation.lean`, `LinearGroupComponents.lean`, `Stabilization.lean`,
  `PlaneRotations.lean`; `Handles/FourFrameLoops.lean` (spin adjustment), `FramingGerms.lean`.
- Gluing: `Gluing.lean`, `GluedTopology.lean`; `Handles/ConstructPushout.lean`, `Pushout.lean`,
  `GluedEmbeddings.lean`, `SitePushout.lean`.
- Morse theory: `MorseLemma.lean`; `Handles/MorsePerturbation.lean`, `MorseCoordinates.lean`,
  `RegularLevels.lean`, `CriticalSurgery.lean` ("Identifying the change of sublevel at a critical
  point with a framed surgery"), `AscendingHandles.lean`, `ShiftCriticalValues.lean`, `SortHandles.lean`.
- Handles and surgery: `Handles/Traces.lean` ("A trace is a compact Hausdorff cospan of injections up
  to homeomorphism fixing the two ends. Traces compose by gluing"), `FramedSurgery.lean`,
  `SurgeryResult.lean`, `SurgeryTraces.lean`, `HandlePresentations.lean`, `HandleModels.lean`,
  `AttachingMaps.lean` (`UniformAttachingMaps`), `Batches.lean`, `CombineBatches.lean`, `SplitBatch.lean`,
  `IntermediateLevels.lean`, `ComposeSurgeries.lean`, `CancellationModel.lean`, `SmoothCancellation.lean`,
  `NormalizePair.lean`, `PrescribeAttachingCircle.lean`.
- Kirby-type moves: handle slides (`MoveSphere.lean`, `SlideArcs.lean`, `RealizeSlides.lean`,
  `ColumnOperations.lean`), handle cancellation (`CancelZeroHandles.lean`, `MiddleHandles.lean`),
  finger moves (`Finger*.lean`, `TwoSheetMove.lean`, `SimultaneousFingers.lean`), Whitney discs
  (`WhitneyDisk/*`, 18 files), intersection numbers (`AlgebraicIntersections.lean`,
  `IntersectionSigns.lean`, `PairIntersections.lean`, `LocalDegree.lean`).
  There is **no Kirby calculus on framed link diagrams**: handles are attached along abstract
  families `FramedTwoSpheres I M` / `UniformAttachingMaps`, in the 5-dimensional trace, not along
  framed links in S^3.
- Embedded surfaces: `Handles/FramedSurface.lean`, `StandardSurface.lean` (closed oriented surface
  from punctured tori), `AssembleSurface.lean`, `SurfaceGluing.lean`, `DiskSystems.lean`, `Towers.lean`,
  `SurfaceSpine/*`; group-valued `PathTransport` on complements (`PathTransport.lean`, `Meridians.lean`,
  `NormalCrossings.lean`, `SeparatingTransport.lean`).

`L/OAI/GeometricTopology/` (125 files): `AmbientIsotopy/{Basic,CompactSupport}.lean`,
`EmbeddedArc/*`, `SmoothEmbedding/*`, `InvarianceOfDomain/*` (own proof via odd maps),
`Schoenflies/*` (collared double), `Shrinking/*`, `NestedDecomposition/*`, `Torus*/*`, `BallPair/*`,
`FaceAttachment/Gluing.lean`, `SphereRecognition/*`.

`L/OAI/Yamabe/Surgery/` (265 files): generic part is `TorusSurgery/*` (section 1.1),
`DiscreteConnection/*`, `EulerCharacteristic/SurgeryInvariance.lean`, `Pants/*` (pair of pants
surface: `Surface*.lean`, `Collar*.lean`), `Klein/`, `Seam/`, `ToricCorner/`, `CornerCoord/`. The rest
(`Calibration*`, `Coframe*`, `Hardy*`, `Drilling/Taper*`, `Reference*`) is metric geometry for the
monopole count and is not reusable for Khovanov.

Elsewhere in OAI: `L/OAI/Geometry/SurfaceImmersion/Whitney/RelativeImmersionHPrinciple.lean`
(imports SphereEversion); `L/OAI/Geometry/Manifold/ProjectiveSphere.lean`.

### 2.2 Mathlib at d13f23b (Lean v4.34.1)

`/tmp/spc4/deps/mathlib/Mathlib/Geometry/Manifold/`: `ChartedSpace`, `IsManifold/{Basic,ExtChartAt,InteriorBoundary}`,
`Diffeomorph`, `ContMDiff/*`, `MFDeriv/*`, `LocalDiffeomorph`, `Immersion`, `ImmersionDiff`, `Submersion`,
`SmoothEmbedding`, `WhitneyEmbedding`, `PartitionOfUnity`, `SmoothApprox`, `BumpFunction`,
`VectorBundle/*`, `VectorField/*`, `IntegralCurve/*`, `Riemannian/*`,
`Instances/{Sphere,Real,Icc,Quotient}`, `Bordism.lean` (only singular manifolds, no bordism
relation yet), `PoincareConjecture.lean` (statements). Topology: `AlgebraicTopology/FundamentalGroupoid/{Basic,FundamentalGroup,SimplyConnected,Product}`,
`AlgebraicTopology/SingularHomology/{Basic,HomologyZero,HomotopyInvariance}`, `Topology/Homotopy/*`.
Absent: surgery, handles, Morse theory, tubular neighbourhood theorem, isotopy extension,
transversality, Sard, van Kampen, orientations of manifolds, connected sum, knots.

### 2.3 TauCeti at the pin 3bed7e3 (2026-10-03; 9,994 Lean files; toolchain v4.35.0-rc3)

No patch for TauCeti exists in `L/patches/` although its toolchain is newer than OAI's; OAI imports
it in only 5 files (`L/OAI/Probability/SLE/**`, complex analysis modules). Whether the modules
below compile under v4.34.1 with Mathlib d13f23b is untested.

- `TauCeti/Geometry/Manifold/`: `Gluing.lean` (`chartedSpaceOfIsOpenEmbedding`, C^n manifold glued from
  open pieces), `TubularNeighborhood.lean` (data interface only; existence not proved here),
  `Boundary/{Basic,Charts,Model,Collar/*}`, `Morse/{Basic,Index,Prod,Sphere/*}` (`IsMorseOn`),
  `SmoothEmbedding/{Basic,Concordance,NormalSpace,SmoothAmbientIsotopy/*,ContinuousAmbientIsotopy/*}`,
  `SmoothAmbientIsotopic/Basic.lean`, `LocallyFlat/{Basic,Bicollar,Annulus,Neat,Smooth,Sphere,Concordance/*}`,
  `Immersion.lean`, `LocalDiffeomorph.lean`, `Foliation/`, `Haken.lean`, `Incompressible.lean`, `Irreducible.lean`.
- `TauCeti/Analysis/Calculus/Morse/*` (21 files: normal form, gradient flow, regular levels).
- `TauCeti/Topology/Homotopy/{Isotopy/*,AmbientIsotopic/*,CollaredTrack.lean}`.
- `TauCeti/LowDimTopology/`: `DehnSurgery/Slope.lean` (slope arithmetic on a framed torus only),
  `Heegaard/*` (5 files, combinatorial), `Plumbing/*` (lattice-level: `E8.lean`, `IntersectionForm.lean`, ...).
- `TauCeti/AlgebraicTopology/Singular/*` (excision, Mayer-Vietoris, relative, reduced, spheres,
  Alexander-Whitney), `FundamentalGroup/`, `UniversalCover/`, `Cellular/`, `EilenbergSteenrod.lean`.
- `TauCeti/KnotTheory/{SmoothCircle,UnorientedSmoothCircle}.lean`, `SmoothLink/{Basic,Isotopy,AmbientIsotopy}.lean`
  (`SmoothLinkEmbedding`), `Slice.lean` (`IsSmoothSliceDisc`, topological sliceness).

At TauCeti `main` (not pinned) there is more: `Geometry/Manifold/{ConnectedSum,Gluing,Boundary/Collar/Existence (nonempty_smoothCollar),TubularNeighborhood,Transversality,Sard,Degree,PontryaginThom,Orientation,SmoothIsotopy,MayerVietoris.lean,HomologyCobordism.lean,PoincareConjecture.lean}`,
`Topology/Schoenflies/*` (generalized Schoenflies `IsLocallyFlat.exists_homeomorph_sphere_eq_equatorInclusion`),
`LowDimTopology/{Handlebody,Surface,SolidTorusNeighborhood,Bordered,Instanton}`,
`KnotTheory/Cobordism/{Basic,Trans}.lean` (`KnotCobordism`, surfaces in S^n x R in collared form),
`KnotTheory/Slice/{Basic,Concordance,Genus,ShakeGenus,TopologicalGenus,Freedman}.lean`
(`FreedmanSliceTheorem` is a `def ... : Prop`, stated, not proved). Roadmap status
(`/tmp/spc4/deps/TauCetiRoadmap/TauCetiRoadmap/{GeometricTopology,FourManifolds}/STATUS.md`): handle
attachment, gluing along the boundary, framed-link handlebodies, Lickorish-Wallace and
Reidemeister's theorem "have not begun".

### 2.4 SphereEversion at 9c53f91 (65 files; patched via `L/patches/SphereEversion-lean4341.patch`)

h-principle for open ample relations: `SphereEversion/Local/{HPrinciple,ParametricHPrinciple,AmpleRelation,Corrugation}.lean`,
`Global/{Gromov,Immersion,OneJetBundle,Relation,SmoothEmbedding}.lean`, `Main.lean` (`theorem Smale`).
Useful bits: `Global/SmoothEmbedding.lean` (open smooth embeddings), `ToMathlib/Geometry/Manifold/*`
(smooth germs, immersion, metrizability), `ToMathlib/Analysis/CutOff.lean`. Nothing on surgery,
handles, knots.

### 2.5 schoenflies-lean at 05a43d2 (133 files) and gromov at 8db79f1 (75 files)

schoenflies-lean: planar Jordan curve and Jordan-Schoenflies only
(`Schoenflies.jordan_schoenflies_of_homeomorph`, `Schoenflies/JordanSchoenflies.lean`). One
commented "axiom" word; no real axioms. Possibly useful for planar-diagram geometry (faces of a
link diagram), not for 4-manifolds. gromov: Gromov's polynomial growth theorem; irrelevant here.

## 3. Khovanov homology and link-diagram infrastructure

### 3.1 OAI: nothing.

### 3.2 TauCeti at the pin: diagrams yes, Khovanov no

`/tmp/spc4/deps/TauCeti/TauCeti/KnotTheory/` (about 49k lines, of which grid homology about 36k):
- `PDCode/Basic.lean` (`PDCode`, `OrientedPDCode`, `FramedOrientedPDCode`; code-level, planarity
  separate), `PDCode/Planar.lean` (`facePerm`, `IsPlanar` via permutation triple / Euler
  characteristic), `PDCode/Circle.lean`, `PDCode/Components.lean`, `PDCode/Kauffman.lean` (states,
  `statePerm`, Kauffman bracket), `PDCode/Jones.lean` (`OrientedPDCode.jonesPolynomial`),
  `PDCode/ReidemeisterOne.lean` (`PDCode.reidemeisterOne`; the move as an operation on codes),
  `PDCode/ClaspInsertion.lean`, `PDCode/Trefoil.lean`, `PDCode/Oriented/*`.
- `GaussCode/*`, `BraidWord/{Kink,PDCode}.lean`, `Markov.lean`, `Burau/*`, `Alexander.lean`,
  `SeifertMatrix/SEquivalence.lean`, `Signature.lean`, `TristramLevine/*`.
- `KnotTheory/TemperleyLieb.lean` (`TemperleyLieb.jones`: Jones representation of the braid group
  in TL units; Markov trace not built) on top of `Algebra/TemperleyLieb.lean` (`TemperleyLieb R δ n`
  by generators and relations).
- `Grid/*`: combinatorial knot Floer (grid) homology with commutation and stabilization invariance.
  Not Khovanov, but a worked example in this library of a bigraded link homology with move
  invariance proved by explicit chain homotopies.
- No Reidemeister II/III on PD codes at the pin, no Reidemeister theorem, no tangles.

Algebra available at the pin: `Algebra/Algebra/Frobenius/{Basic,Casimir,Field,Matrix,AdjoinRoot}.lean`
(Frobenius functionals on algebras), `Algebra/Bigraded/{Basic,Stabilization}.lean` (bigraded Poincare
series), `Algebra/Homology/{HomotopyCofiber,Homotopy,Contractible,Contraction/*,HomotopyCategory/*,Monoidal/*,EulerCharacteristic/*,Curved/*,Periodic/*,AInfinity/*,DG/*,DerivedCategory/*}`,
`CommutativeAlgebra/MatrixFactorization/*` (Khovanov-Rozansky-style ingredients, citing
Frenkel-Khovanov-Schiffmann), `RepresentationTheory/Quiver/Zigzag/*` including
`Zigzag/Braid/Basic.lean` (Khovanov-Seidel two-term complexes). The only occurrences of the string
"Khovanov" at the pin are bibliography lines in these files.

### 3.3 TauCeti `main` (1b62601, 2026-12-05): the "tiny bit" of Khovanov homology

`/tmp/spc4/deps/TauCeti-head/TauCeti/KnotTheory/Khovanov/` (43 files, 11,415 lines; no `sorry`).
Roadmap: `/tmp/spc4/deps/TauCetiRoadmap/TauCetiRoadmap/KhovanovHomology/{README,STATUS,PROGRESS}.md`.

Defined:
- Frobenius algebra `R[eps]` (dual numbers, X^2 = 0): `Khovanov.coalgebra`, `Khovanov.isFrobenius`
  (`Frobenius.lean`); `Khovanov.quantumGrading` (`QuantumGrading.lean`).
- `Khovanov.CircleTensor` over finite circle sets, merge `PiTensorProduct.fiberwiseMul`, split
  `fiberwiseSplit`, `circlePieceDuality` (`CircleTensor.lean`, `Merge.lean`, `Split.lean`,
  `DisjointUnion.lean`: `insertCircle`, `deleteCircle`, `disjointUnionCircleTensorEquiv`).
- Resolution cube and bracket: `Resolution/{Cube,Edge,Face,Reindex,ResolveCrossing,AdjoinCircle,Split,Support,Mirror,BaseChange}.lean`;
  generic signed cube totalization `CategoryTheory.Functor.cubeComplex`, `cubeComplexMappingConeIso`
  in `TauCeti/Algebra/Homology/Cube/{Basic,MappingCone,Reindex,EulerCharacteristic,Dual/*}.lean`.
- `OrientedPDCode.khovanovComplex` (`Complex.lean`), `OrientedPDCode.khovanovHomology` (`Homology.lean`),
  enhanced states (`EnhancedState/*`), reduced complex (`Reduced.lean`), marks (`Mark.lean`).

Proved:
- Khovanov's theorem: `OrientedPDCode.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial` (`EulerCharacteristic.lean`).
- Nonvanishing: `OrientedPDCode.exists_not_isZero_khovanovHomology_int`, `enhancedStateEulerSum_eq_two_pow_componentCount` (`Nonvanishing.lean`).
- Skein long exact sequence with saddle connecting map: `PDCode.khovanovBracketMappingConeIso`
  (`Resolution/Skein.lean`), `khovanovHomologySkein_exact₂`, `khovanovHomologySkeinδ_eq` (`SkeinSequence.lean`).
- Mirror duality at chain level: `khovanovComplexMirrorIso` (`Mirror.lean`, `Duality.lean`).
- Neck-cutting and handle identities on resolution tensors: `resolutionSplitMap_resolutionMergeMap`,
  `resolutionMergeMap_resolutionSplitMap` (`Resolution/NeckCutting.lean`).
- **Reidemeister I only**: `PDCode.khovanovBracketReidemeisterOne{True,False}HomotopyEquiv`,
  `khovanovBracketAdjoinKink*HomotopyEquiv` (`Resolution/ReidemeisterOne.lean`),
  `OrientedPDCode.khovanovComplexReidemeisterOneHomotopyEquiv`, `khovanovComplexAdjoinKinkHomotopyEquiv`
  (`ReidemeisterOne.lean`), via Gaussian elimination (`TauCeti/Algebra/Homology/Contraction/Linear/GaussianElimination.lean`).
- Computations: unlinks (`Unlink.lean`), adequate diagrams in extreme degrees
  (`khovanovHomologyAllAIso`, `not_isZero_khovanovHomology_of_isAAdequate`, `Adequate.lean`), `Rank.lean`, `BaseChange.lean`, `Computational.lean`.
- Planarity: `PDCode.isPlanar_iff_isNoncrossingMatching` (`PDCode/ChordDiagram.lean`),
  `IsPlanar.card_circlesAt_eq_two_or_card_circlesAt_eq_two` (`PDCode/ResolvedCircle/Planar.lean`).

Not there (per STATUS.md and by grep): Reidemeister II and III invariance, so `Kh` is an invariant
of diagrams, not of links; the formal surface / Bar-Natan cobordism category (S, T, 4Tu, `Mat`);
open diagrams, tangles, planar algebra / canopolis; cobordism maps and functoriality (signs);
gl2 / equivariant / Lee deformations; Kunneth and universal coefficients for `Kh`; plane
realizations and the Reidemeister theorem; anything about links in S^3 as geometric objects being
connected to PD codes; skein lasagna modules; Khovanov homology of links in other 3-manifolds.

Adjacent at `main`: PD-code Reidemeister moves II and III as operations
(`KnotTheory/PDCode/Reidemeister/{One,Two,Three}/*`, `PDCode/Oriented/Reidemeister/*` incl.
`Equivalence.lean`), Kauffman-bracket R3 (`Reidemeister/Three/Kauffman.lean`), HOMFLY
(`KnotTheory/{Hecke,Homfly,Jimbo}/*`), foams Layer 0 (`KnotTheory/Foam/{ClosedWeb,CircleAlgebra,NilPreFoam,WebExpr,WebWithBoundary}/*`;
`LinearMap.frobeniusCoalgebra`, `existsUnique_frobeniusCoalgebra` in `Algebra/Algebra/Frobenius/Coalgebra/*`),
nilHecke (`Algebra/NilHecke/*`). Roadmaps `Foams`, `KhovanovHomology`, `DiagrammaticCoherence`,
`HopfologicalAlgebra`, `KLRAlgebras`, `FourManifolds` describe planned work; Foams Layers 1 to 7
(closed foam evaluation, Bar-Natan instance, canopolis) are untouched.

### 3.4 Mathlib homological algebra at the pin (`/tmp/spc4/deps/mathlib/Mathlib`)

- `Algebra/Homology/`: `HomologicalComplex`, `ComplexShape`, `Homotopy`, `HomotopyEquiv`,
  `HomotopyCategory.lean`, `HomotopyCategory/{Shift,MappingCone,MappingCocone,Pretriangulated,Triangulated,HomComplex,HomComplexShift,HomComplexCohomology,HomologicalFunctor,DegreewiseSplit,ShortExact,KInjective,KProjective,Plus}.lean`,
  `HomotopyCofiber.lean`, `HomotopyFiber.lean`, `QuasiIso.lean`, `Localization.lean`,
  `DerivedCategory/{Basic,Ext/*,TStructure,HomologySequence,...}`, `HomologySequence.lean`,
  `ShortComplex/*`, `HomologicalBicomplex.lean`, `TotalComplex*.lean`, `Bifunctor*.lean`,
  `Monoidal.lean` (monoidal structure on `HomologicalComplex C c` for a tensor-compatible shape),
  `EulerCharacteristic.lean`, `Embedding/*` (truncations), `SpectralObject/*`, `SpectralSequence/*`, `Opposite.lean`, `Additive.lean`, `Linear.lean`.
- `CategoryTheory/`: `Triangulated/*`, `Monoidal/{Braided,Rigid,Mon_,Comon_,Bimon_,Hopf_,Linear,Preadditive}`,
  `Bicategory/*`, `GradedObject/*` (with monoidal structure and braiding), `Preadditive/Mat` (matrix envelope), `Shift/*`.
- `RingTheory/{Coalgebra,Bialgebra,HopfAlgebra}/*`, `LinearAlgebra/PiTensorProduct`. No Frobenius
  algebra object, no TQFT, no cobordism category.
- OAI adds some homological lemmas in `L/OAI/Algebra/Homology/` (22 files: `MappingConeQuasiIso.lean`,
  `MappingConeMapNaturality.lean`, `HomComplexPrecomp.lean`, `StupidTruncation.lean`, `LinearDual*.lean`, derived-category naturality).

Assessment: complexes up to homotopy, mapping cones, the triangulated homotopy category, and
tensor products of complexes exist in Mathlib and suffice for the chain-level side. Everything
specific to Khovanov theory beyond the diagram-level definition must be written, and the paper
needs far more than the classical theory (gl2 functoriality in S^3, lasagna modules, the derived
gluing complexes of the companion paper).

## 4. Generic (non-monopole) topology results in OAI

All in the 603-module recognition closure unless marked otherwise; none depend on gauge theory.

Homotopy sphere recognition:
- `AlgebraicTopology.HomotopySphere.BallChart.homotopy_sphere_of_homology`: simply connected,
  second countable, locally path connected, Euclidean 4-atlas, `H_i(X; ℤ) = 0` for `i + 1 ≠ 4`
  gives `X ≃ₕ S^4` (`L/OAI/AlgebraicTopology/HomotopySphere/Recognition.lean`). Supporting:
  `AcyclicPuncture.lean` (`structure BallChart`, `acyclic_puncture`, `simplyConnected_puncture`),
  `Collapse.lean` (`exterior_contracts`), `Contraction.lean` (`nullHomotopic_of_acyclic`),
  `PolyhedralExtension.lean` (`LocallyEuclidean`, `exists_extension`), `PuncturedManifold.lean`
  (`simplyConnected_union`, `simplyConnected_of_union`); `SimplexHomotopy/*` (13 files: "Every based
  simplex of a simply connected acyclic space is null-homotopic relative to its boundary", a
  Hurewicz/Whitehead substitute).
- `AugmentedSingular.FourManifold.homology_sphere_of_euler_two`, `structure IntegralHomologySphere`
  (`L/OAI/AlgebraicTopology/AugmentedSingular/FourManifold.lean`): simply connected closed
  4-manifold with chi = 2 is an integral homology sphere.

Singular homology built from scratch (elementwise, not Mathlib's):
- `L/OAI/AlgebraicTopology/SingularChains/*` (15 files; `SingularChains.Homology R X n`),
  `AugmentedComplex/*` (8; Euler characteristic, exact sequences, homotopy), `AugmentedSingular/*`
  (22; barycentric subdivision, small chains, excision, prism, relative chains, `HasEulerCharacteristic`,
  `EulerOpenCover.lean`, `UnionInduction.lean`, `LocalOrientations.lean`, `TopDegree.lean`),
  `FaceSystem/*` (5), `SimplexGeometry/`.

Local homology and orientation:
- `L/OAI/AlgebraicTopology/LocalHomology/*` (30 files, 9 in the closure): `HasEuclideanAtlas X n`,
  `EuclideanAtlas`, `atlas_of_chartedSpace`, `Orientation.vanishes_below_top`,
  `Orientation.vanishes_above_dimension`.

Fundamental group:
- `L/OAI/AlgebraicTopology/VanKampen/*` (8 files) and `PathDescent/*` (10 files; "A van Kampen
  theorem via subdivision of the square ... unrestricted descent over an open cover" for
  group-valued transports).

General position:
- `L/OAI/AlgebraicTopology/GeneralPosition/Parametric.lean`: `measure_projection_nonregular`,
  `measure_projection_avoid`, `ae_slices_regular` (parametric transversality / Sard in measure form).
  Smooth versions: section 2.1.

Engulfing and open-cell recognition:
- `L/OAI/AlgebraicTopology/OpenCell/CompactEngulfing.lean` (`push`, `extends_of_compact_support`,
  `chart_compress`, `recenter`, `engulf`), `OpenCell/Recognition.lean`
  (`homeomorphic_of_compact_engulfing`: a sigma-compact space in which compacta engulf into charts is
  an open cell; Brown), `OpenCell/PuncturedSphere.lean` (`punct_engulf_iff`), `OpenCell/RadialCompression.lean`.
- `Engulfing/HomeomorphismLimit.lean` (`homeoOfSeries`), `ChartEngulfing/SingleCore.lean`
  (`single_core_suffices`, `sphere_iff_single_core`), `SphereEngulfing/ChartBoundary.lean`
  (`chart_surjective`, `connectedRemainder`, `core_engulfed_of_boundary_in_chart`, `sphere_iff_sphere_chart`),
  `Compactification/Puncture.lean` (`reclose`, `extend`, `punct_iff`).

Point-set geometric topology (`L/OAI/GeometricTopology/`): invariance of domain
(`InvarianceOfDomain/Embeddings.lean`, `ManifoldPoints.lean`), Schoenflies for a collared double
(`Schoenflies/{Double,CollarCollapse,ProperQuotient,CellNeighborhood,Recognition}.lean`), Bing
shrinking (`Shrinking/BingCriterion.lean`), ambient isotopies with compact support.

Disc embedding and h-cobordism-type machinery (section 1.2): `HandleSlidePrinciple`,
`FingerMovePrinciple`, `WhitneyMovePrinciple`, `TowerDiskFilling`, `SphereRecognition`,
`sphere_recognition_of_handle_moves` (`L/OAI/DifferentialTopology/Handles/MiddleReduction.lean`). These are stated for `SmoothRetract` spaces of dimension 4
and are generic, but the top-level theorem is only assembled for the sphere recognition use.

In `L/OAI/AlgebraicTopology` but **outside** the first proof's closure (629 of 732 files; built for
other papers, with their own conventions): `Cohomology/` (119), `DeRham/` (155), `Duality/` (92),
`Kunneth/` (45), `Singular/` (46), `IntegralHomology/` (31), `Support/` (29), `FundamentalClass/` (25),
`Products/` (25, cap products), `Sheaf/` (22), `Cubical/` (7), `CWComplex/` (5). Poincare duality,
Kunneth and cap products there would be needed for intersection forms or for homology of the
pieces O, Y, Z in the Khovanov construction, but they use a different chain model from
`SingularChains` and were not scanned for axioms here.

## 5. What this means for the second proof (short)

Reusable now: final statement and wrapper (`ExoticFourSphere`, `smooth_dimension_four_false`);
topological recognition from pi_1 = 1 and chi = 2; torus surgery (`TorusSurgery.Operation`) with
Euler characteristic invariance and the flat-connection pi_1 criterion; isotopy, transversality and
thickening lemmas (in `SmoothRetract` language).

Missing entirely: a diffeomorphism invariant. Every layer from "Khovanov homology is a link
invariant" upward (R2/R3, functoriality under cobordisms in S^3 x I including the sign fix and
the gl2 version, sweep-around move, lasagna module definition and its invariance under
diffeomorphism, the paper's gluing complexes and vanishing/independence computations) has no Lean
counterpart in any pinned dependency. The closest starting point is TauCeti `main`, which is not
the pinned revision and is two Lean versions ahead.
