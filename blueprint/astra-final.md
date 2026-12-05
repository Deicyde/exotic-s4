codex
My assessment is that this is **a substantial proposed proof whose decisive steps are new categorical and geometric theorems—not a calculation that follows from established Khovanov theory once the definitions are formalized**. I would begin with a targeted verification project, rather than commit immediately to formalizing the entire manuscript.

I did not find a short, decisive counterexample to the argument. I also would not regard the proof as independently validated: the coherent integration theorem, the annular reconstruction, and the relative page estimates remain substantial verification obligations. I independently recomputed the numerical certificate in Proposition 3.2; its printed coefficients and Euclidean-algorithm data agree.

Below, **X** denotes [the main manuscript](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt), and **F** denotes [the companion](/tmp/spc4/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt). Line numbers refer to those text files.

**1. The proof architecture**

The construction and the detection argument use different decompositions of the same four-manifold.

First, X builds an exterior from a four-holed-sphere bundle, a corner filling, and four “bars.” Two bars incorporate knot exteriors. Its boundary consists of four three-tori, subsequently filled by \(T^2\times D^2\).

The topological calculation is intended to establish
\[
\pi_1(W)\cong F_4,
\]
with the four filling meridians a free basis, and with each boundary torus’s fiber subgroup mapping trivially. Filling therefore kills the fundamental group. The Euler characteristic is \(2\), so duality and Hurewicz–Whitehead identify the result as a homotopy four-sphere. This is X, Lemma 2.1 through Proposition 2.3, lines 761–908.

For detection, the manifold is instead written
\[
X=O\cup_Y Z.
\]
The polygon caps stay on the \(Z\)-side. Their core tori can be transported to various boundary interfaces. This forces their corresponding trace functions to agree around each polygon.

The representation-theoretic construction deliberately has two properties:

- The matched characters admit **formal variation**: after fixing the knot characters, a smooth matching surface remains, and each relevant trace varies.
- They admit **no rational variation through the chosen generic point** in the external coordinates being tested.

The first supplies nonconstant trace functions. The second eliminates unwanted links crossing the cutting tori.

The mechanism connecting these facts to Khovanov theory is the companion’s derived evaluation. An ordinary lasagna filling maps into a complex assembled by derived tensor products of boundary categories and cap modules. Sweeping an auxiliary colored curve produces Laurent-series operators. At positive intersection width, a leading pole coefficient is invertible modulo smaller-width objects. But the character rigidity argument says such a pole cannot occur on the relevant support. Consequently the positive-width portion vanishes after localization.

Width zero is still insufficient: links can carry charges along the cutting tori. X constructs charge decompositions and an actual projection onto a vacuum-generated summand. It then evaluates the knot-exterior portions at fixed local systems, obtaining
\[
W^{\mathrm{clv}}=N\otimes_R^{\mathbf L}K.
\]
Here \(N\) is the polygon/handle side and \(K\) is the \(O\)-side.

The last major task is to prove that the trace functions survive this tensor product:

1. Identify the annular heart with graded representations of \(PGL_2[[u]]\).
2. Compare skein vacuum algebras with functions on arc-character spaces.
3. Show that a localized matching ring \(A_f\) injects into \(H_\delta^0N_f\).
4. Prove relative lower bounds for \(K\) and its vacuum cofiber.
5. Restore the omitted boundary seam, controlling the resulting sign sectors.
6. Obtain
   \[
   A_f\hookrightarrow H_\delta^0N_f^+
       \hookrightarrow H_\delta^0(N_f\otimes_{R_f}^{\mathbf L}K_f).
   \]

An oppositely oriented torus pair maps to
\[
t(G)=\operatorname{tr}(G)\operatorname{tr}(G^{-1})
     =\frac{\operatorname{tr}(G)^2}{\det G}.
\]
Parallel pairs map to its powers. Nonconstant \(t\) on the integral characteristic-zero matching chart is transcendental over the constant field, so these powers are independent. The final identification is X, lines 8157–8181.

This does **not** require injectivity of the whole map from ordinary lasagna homology into the derived recipient. It requires compatibility on the specified torus classes and injectivity of the scalar map into the recipient.

The stronger conclusions then separate cleanly:

- Ordinary lasagna homology of standard \(S^4\) is a scalar line, so independence obstructs standardness.
- Puncture evaluations tensor under boundary connected sum. A puncture with cohomology of dimension at least two cannot tensor with another vector-space complex to give the standard vacuum line: the result is either zero or has dimension at least two.
- F’s no-one-handles theorem additionally obstructs handle decompositions. Duality gives the three-handle obstruction.
- A hypothetical embedding of the puncture in standard \(S^4\) would supply a complementary homotopy sphere whose connected sum restores \(S^4\), contradicting the connected-sum obstruction.

The horizontal-profile results in X §§12, 14–15 serve the additional connected-sum separation results in another manuscript. They are not needed for the basic torus detection theorem.

**2. External black boxes: what is actually needed**

There is no canonical “minimal” list independent of how much infrastructure one chooses to prove. The useful distinction is between established external inputs and the manuscripts’ own proposed theorems.

| Input | Precise form needed | Scope and qualification |
|---|---|---|
| Four-dimensional topology | A closed smooth simply connected four-manifold with \(\chi=2\) is a homotopy sphere, using integral duality, UCT, Hurewicz and Whitehead. | This is separate from constructing the manifold and correctly computing its group. |
| Freedman | Every closed smooth homotopy four-sphere is homeomorphic to \(S^4\). | Needed for the homeomorphism claim, not for the contradiction to the homotopy formulation of smooth Poincaré. |
| Brown’s generalized Schoenflies theorem | A locally flat \(S^3\subset S^4\) bounds topological four-balls on both sides. | Used for punctures and complements, X 299–306. No smooth Schoenflies theorem is assumed. |
| Functorial framed \(\mathfrak{gl}_2\) link/tangle theory | Bigraded complexes, composition-compatible cobordism maps, planar operations, specified framing normalization, and sign-correct movie relations. | Ordinary projective functoriality “up to sign” is insufficient for the linear maps used here. |
| MWW’s sphere-link extension and lasagna construction | Link theory in \(S^3\), ball substitution, diffeomorphism invariance, and \(\mathcal S(B^4;L)\cong KhR_2(L)\). In particular \(\mathcal S(S^4)\cong k\). | These provide the ordinary invariant and its local relations. |
| Smooth decomposition technology | Relative Morse/Cerf comparisons, handle cancellation, isotopy extension, and the required facts about orientation-preserving diffeomorphisms of \(S^3\). | Used in F 859–920 to compare arbitrary decompositions. |

The distinction concerning functoriality is essential. Ehrig–Tubbenhauer–Wedrich prove functorial colored link and tangle invariants, while MWW establish the sweep-around property needed for \(S^3\). Those results support the ordinary input theory. They do not, by themselves, supply the particular homotopy-coherent spatial action and derived cap theory asserted in F. [ETW](https://arxiv.org/abs/1703.06691), [MWW](https://arxiv.org/abs/1907.12194).

The grading interface deserves an explicit formal theorem. The Manolescu–Neithalath erratum corrects both a normalization and a statement whose use of \(Kh\), rather than \(KhR_2\), reverses cobordism-map directions. F 1272–1305 addresses mirrored diagrams and framing shifts, but a formalization must reproduce that identification exactly. [Erratum](https://web.stanford.edu/~cm5/lasagna_errata.pdf).

**The established handle formulas do not supply F’s determinant theorem.** The published formulas express ordinary lasagna modules through cables, handle attachments and quotient relations. Cornered skein theory supplies ordinary categorical gluing. Neither statement automatically identifies the full cohomology of F’s derived puncture evaluation. [Handle decompositions](https://www.sciencedirect.com/science/article/pii/S0001870823002141), [Cornered theory](https://arxiv.org/html/2512.05861v1).

For the handle conclusion, the new input actually required is only:
\[
A\in GL_r(\mathbb Z)
\quad\Longrightarrow\quad
H^*K_{W^\circ}(e)=k\cdot\mathrm{vac}
\]
for the specified loop surgeries. The general formula with dimension \(|\det A|\) is stronger than necessary.

There are also indispensable external inputs outside topology and Khovanov theory:

- **Character varieties:** the relevant projective character curve of \(J(4,2n)\) is geometrically irreducible with genus \(|n|-1\), together with the explicit identification of its function field. X 1073–1087 uses Macasieb–Petersen–van Luijk. [Their paper](https://arxiv.org/abs/0902.2195).
- **Peripheral variation:** hyperbolic deformation theory supplies nonconstant longitude trace, X 1090–1102.
- **Algebraic surfaces:** binary-quartic Jacobians, elliptic-surface invariants, resolution, and pullback of regular two-forms under generically finite separable maps. These turn the degree-36 computation into non-uniruledness, X 1243–1265.
- **Representation theory:** invariant theory for \(SL_2\), highest-weight and tilting theory, neutral Tannaka reconstruction for affine group schemes, and faithful flatness over Hopf subalgebras.
- **For the current marking proof:** Lang–Weil, finite subgroup classification, automorphisms of \(PSL_2(q)\), and Goursat-type arguments. These appear in Proposition 3.4 even when the eventual target is characteristic zero.
- **For the full arithmetic family:** Dirichlet, cyclotomic disjointness and valuation/good-reduction arguments in Proposition 3.3.

Conversely, Donaldson theory, the gauge-theoretic companion claims, Rasmussen’s invariant, and the other proposed exotic-sphere constructions are not dependencies of this detection proof.

The principal places where the argument needs **more than its cited precedents provide** are:

- F Theorem 1.1: coherent derived integration and decomposition invariance.
- F Theorem 4.4: sweep coefficients and invertibility in width quotients.
- X Theorem 7.1: the full arc-group annular heart and its derived comparison.
- X Theorem 8.5: relative handle-page bounds.
- X Theorem 11.1: the four-holed-page vacuum-cofiber estimate.
- F Theorems 6.1 and 6.9: the derived surgery and handle obstruction.

The manuscripts generally present these as their own results. The problem would be treating them during formalization as already available “MWW properties.”

**3. Weakest points and possible gaps**

I distinguish verification risks from demonstrated errors. The following are the places I would try to falsify or repair first; I have not established that each contains a gap.

**A. Coherent enhancement is the foundational risk.**

See [F 1313–1418](/tmp/spc4/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt:1313), 1455–1546, and 1686–1723.

The argument repeatedly upgrades prescribed movie classes to coherent natural transformations by computing transformation spaces on generators, establishing discreteness or truncation, and then extending through subdivision and rotation descent.

The required checks are stronger than checking movie relations:

- Are the specified generators sufficient for the relevant **functor categories**, including variable inputs and compositions?
- Do the asserted Hom bounds survive the ends and totalizations computing transformations?
- Does agreement on the geometric marking determine all comparison data?
- Are the rotation and reflection structures compatible with the same marking and disk turns?

The paper supplies arguments for these points; they should not be replaced by a general assertion that movie functoriality implies higher coherence. A failure here affects the map from ordinary fillings and the invariant’s decomposition independence.

**B. The planar Hom estimate has a combinatorial core that should be checked independently.**

See [X 3980–4199](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:3980), especially 4059–4114.

The proof isolates track-respecting matchings and argues that cancellation of an outermost flip forces another word in the cycle’s support, propagating the matching along the track. This controls degree-zero cycles in a quotient complex.

The vulnerable point is the classification of **all** ways to produce the same boundary basis word, including signs, repeated configurations and normalization degeneracies. An omitted contribution could invalidate the propagation argument.

The subsequent passage from powers to pure labels uses padding subcomplexes and simplex contractions, X 4140–4199. Those intersections and erasure operations are another concrete verification target.

This is a better early target than attempting all of Tannakian reconstruction: it can be expressed using finite combinatorial data.

**C. The arc-group identification is a major theorem with a separate geometric dependency.**

See [X 4755–4930](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:4755).

Producing elementary root groups proves a surjectivity statement. It does not alone eliminate an additional prounipotent kernel. The proof eliminates that kernel through flag reflection, weight arguments and
\[
H^{>0}(PGL_2[[u]],k)=0.
\]

Lemma 7.9 proves the last statement through lattice varieties, polynomial loop groups and inverse limits. In particular, X 4887–4909 needs a precise comparison between:

- derived functions on ind-scheme quotients;
- inverse limits of functions on finite stages;
- totalized group cochains;
- fixed-weight pieces;
- rational cochains on the arc group.

Finite-jet kernels are unipotent and can have higher cohomology. Thus finite-jet calculations alone do not establish this limit statement. The transition maps and fixed-weight stabilization are essential.

I would isolate Lemma 7.9 as a separate project or explicit hypothesis, rather than regard it as routine representation theory.

**D. Width reduction combines several delicate notions of support.**

See [X 2032–2243](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:2032), especially 2143–2220, and F 3001–3050.

The required implication is roughly:
\[
\text{support point with a pole}
\Longrightarrow
\text{nonconstant rational family through the pin}
\Longrightarrow
\text{contradiction}.
\]

A formal statement must retain the exact denominator set, grading, coefficient field and permitted extension of that field. In particular:

- Ordinary localization support cannot silently be replaced by nonvanishing of residue-field fibers for arbitrary modules.
- A Laurent-series family is not itself a rational curve.
- Passing to a ramified parameter cover would undermine the rational-rigidity argument.
- The assertion must persist after the Verdier quotient and Kan extensions used to remove widths.

The manuscript explicitly attempts to address these issues through compatible primes, valuation rescaling and rational recovery of trace coordinates. Those are substantive proof steps, not bookkeeping.

**E. The four-holed-page estimate is the most sensitive geometric calculation.**

See [X 7192–7467](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:7192) and 7470–7596.

The two-intersection case uses four positive half twists whose product is trivial, a map
\[
l\langle2,-2\rangle\longrightarrow l,
\]
and explicit bounds for all terms of its cone.

The identity of braids alone does not establish the needed identity of **framed, lifted, graded** objects. The closure calculations and their framing shifts must also be correct. The text itself acknowledges that one framing twist can change whether the estimate holds.

The higher-intersection induction additionally requires that the final comparison target remain fixed up to lift as the crossing number grows, so its uniform upper bound in \(h\) applies. X 7538–7596 is the critical place to check that condition.

I would demand explicit combinatorial diagrams or movie certificates for this portion. The pdftotext is inadequate for independently certifying all its framing claims.

**F. Relative bounds, rather than ordinary nonnegativity, carry the final injection.**

See [X 5454–5716](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:5454), 6741–6870, and 8018–8155.

Two complexes with nonnegative cohomology can have a derived tensor product with negative cohomology. For example, discrete modules over \(k[\epsilon]/(\epsilon^2)\) already exhibit this phenomenon.

The needed assertion is therefore genuinely:
\[
H_\delta^{<d}(M\otimes_A^{\mathbf L}L)=0
\quad\text{for every }M\text{ with }H_\delta^{<0}(M)=0.
\]

The paper recognizes this. Its arguments must establish the quantifier over arbitrary test modules, especially after joint localization and sewing. The full three-cuff comparison also needs first-jet localization to eliminate invariant coefficients, X 5580–5636.

Do not weaken these statements to bounds on the underlying complexes in a Lean interface: the final theorem would no longer follow.

**G. Uniform good reduction needs a separate audit.**

See F 1547–1577; X 1959–1974, 3900–3905, and 8458–8497.

A finite collection of rational identities can be spread out after excluding finitely many primes. A theorem quantified over all tensor powers, all bar lengths and all necessary comparisons requires a uniform argument.

The finite local-model explanation is plausible for local movie maps. Its extension to the entire annular reconstruction and all subsequent bounds deserves separate treatment. This concern can mostly be postponed for the characteristic-zero detection target.

There are also two positive findings:

- The argument does not confuse “nonconstant formal arcs” with “rational curves.” Their distinction is intentional and central.
- The numerical certificate at [X 1222–1242](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:1222) checks out. I recomputed both polynomial coefficient lists modulo \(101\), their coprimality, and every printed Euclidean leading coefficient. This was an ordinary computation, not a Lean proof.

**4. Recommended formalization strategy**

Start with a **single characteristic-zero example and two independent classes**. Two classes suffice for exoticity, the connected-sum obstruction and nonembedding. Infinite independence can then follow from the same scalar-detection machinery.

Keep the arithmetic family, collision theory and horizontal profiles outside the initial dependency chain. The existing Heegaard-marking proof still requires its finite-field input unless replaced.

**First, formalize the conclusion from an explicit detection interface.**

Use actual modules and linear maps, with hypotheses of the following form:
\[
E:\mathcal S(X)\to H,\qquad
j:A\hookrightarrow H,\qquad
E(\tau_n)=j(t^n).
\]
Prove that transcendence of \(t\) implies linear independence of the \(\tau_n\). Separately prove the dimension obstruction against the standard-sphere module.

For punctures, state the tensor-product comparison and vacuum normalization explicitly, then derive the connected-sum consequences by linear algebra.

Keep the sources of assumptions distinct:

- established external topology;
- established ordinary link/lasagna theory;
- new claims of X and F.

Use theorem parameters or named structures for the third category. An opaque axiom named `mww_gluing` containing all of F would hide the central mathematical risk.

**Second, verify the finite algebra and combinatorics.**

| Target | Concrete formal work |
|---|---|
| Group calculation | Prove the group identities in Lemma 2.1 from an explicit presentation, the subsequent triviality argument, and the Nielsen basis change for the four meridians. Separately retain the geometric presentation theorem. |
| Boundary data | Encode slope matrices, polygon circuits, monodromy products, meridian words and parity constraints. |
| Trace identities | Prove the \(2\times2\) determinant-one identities, Fricke relation, longitude-commutator formula, and equations (3.6)–(3.7). |
| Quartic certificate | Recompute the invariants over \(\mathbb Q\), reduce to `ZMod 101`, and produce a checked coprimality certificate and degree calculation. |
| Matching algebra | Build crossingless matchings, dotted-circle bases, multiplication and normalized bars; test the track and padding arguments. |
| First-jet calculation | Verify the curved two-by-two matrix and supertrace nullhomotopy in Lemma 7.4, X 4399–4445. |
| Sector algebra | Verify the involutions, centrality-from-local-nilpotence lemma and idempotent decomposition used in §13. |

External computation should produce certificates that Lean checks. A successful program run is not a substitute for a theorem.

**Third, build the homological algebra actually used.**

Prioritize:

- bigraded complexes with separate \(h,q,\delta=h+q\);
- Koszul signs governed by the original \(h\), including the centered-shift conventions;
- direct-sum bar totalizations and finite skeletal filtrations;
- local-nilpotence arguments by lowering filtration;
- relative lower bounds and their behavior under tensor products;
- the “strict extension” lemmas;
- localization comparisons with their exact hypotheses.

A particularly valuable early theorem is the abstract result underlying X 8132–8155: relative bounds on the normalized bar layers imply injectivity of the length-zero map on \(H_\delta^0\).

This work is reusable and tests the final argument without requiring embedded surfaces.

**Fourth, build a small, explicit Khovanov/foam foundation.**

I would use a sign-correct framed \(\mathfrak{gl}_2\) model aligned with F, rather than begin with unsigned ordinary Khovanov homology and retrofit functoriality.

Build the Frobenius algebra, diagram complexes, crossing maps, grading conventions and local relations first. Then add tangle composition and cobordism maps. Keep the ordinary movie theorem separate from the coherent enhancement theorem.

Initially, F’s integration theorem should be an explicit hypothesis with a documented interface. Discharging that hypothesis is a major project in its own right.

**Fifth, prove the characteristic-zero detection chain in dependency order.**

A useful order is:

1. Planar Hom bounds and exact stacking.
2. The minimum annular representation comparison needed for the handle estimates.
3. Matching-chart algebra and nonvanishing of first jets.
4. Sweep operators and width reduction.
5. Charge-zero projection and fixed-local-system evaluation.
6. Polygon scalar injection.
7. Four-holed-page relative estimate.
8. Full-seam comparison and survival of torus classes.
9. Geometric realization of the presentation and the ordinary-lasagna comparison.

For the annular step, investigate whether the proof needs the entire equivalence with all graded arc-group representations, or only a realization functor with the stated cofiber bounds and invariant vanishing. A smaller theorem could substantially reduce the formalization burden.

For the handle obstruction, specialize F’s surgery calculation to unimodular \(A\). Once the relevant Hopf-algebra model is established, an integral inverse matrix gives an inverse group operation. The general rational-power construction and arbitrary Smith divisors are unnecessary for that application.

I also checked the supplied Mathlib checkout, commit `d13f23b`. It already contains derived categories, \(t\)-structures, spectral sequences, Hopf algebras, free/presented groups and substantial polynomial and tensor-product infrastructure. However, its [Tannaka file](/tmp/spc4/deps/mathlib/Mathlib/RepresentationTheory/Tannaka.lean:10) proves reconstruction for **finite groups**, not the neutral affine-group-scheme reconstruction needed here. Existing infrastructure helps, but does not make the arc-group and coherent-category portions routine.

My recommended first deliverable is therefore a **conditional detection theorem, a checked group-presentation calculation, a checked quartic certificate, and an executable model of the planar matching estimates**. That would provide meaningful evidence about this proof while leaving its central unverified geometric and categorical claims visible.
tokens used
194,377
My assessment is that this is **a substantial proposed proof whose decisive steps are new categorical and geometric theorems—not a calculation that follows from established Khovanov theory once the definitions are formalized**. I would begin with a targeted verification project, rather than commit immediately to formalizing the entire manuscript.

I did not find a short, decisive counterexample to the argument. I also would not regard the proof as independently validated: the coherent integration theorem, the annular reconstruction, and the relative page estimates remain substantial verification obligations. I independently recomputed the numerical certificate in Proposition 3.2; its printed coefficients and Euclidean-algorithm data agree.

Below, **X** denotes [the main manuscript](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt), and **F** denotes [the companion](/tmp/spc4/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt). Line numbers refer to those text files.

**1. The proof architecture**

The construction and the detection argument use different decompositions of the same four-manifold.

First, X builds an exterior from a four-holed-sphere bundle, a corner filling, and four “bars.” Two bars incorporate knot exteriors. Its boundary consists of four three-tori, subsequently filled by \(T^2\times D^2\).

The topological calculation is intended to establish
\[
\pi_1(W)\cong F_4,
\]
with the four filling meridians a free basis, and with each boundary torus’s fiber subgroup mapping trivially. Filling therefore kills the fundamental group. The Euler characteristic is \(2\), so duality and Hurewicz–Whitehead identify the result as a homotopy four-sphere. This is X, Lemma 2.1 through Proposition 2.3, lines 761–908.

For detection, the manifold is instead written
\[
X=O\cup_Y Z.
\]
The polygon caps stay on the \(Z\)-side. Their core tori can be transported to various boundary interfaces. This forces their corresponding trace functions to agree around each polygon.

The representation-theoretic construction deliberately has two properties:

- The matched characters admit **formal variation**: after fixing the knot characters, a smooth matching surface remains, and each relevant trace varies.
- They admit **no rational variation through the chosen generic point** in the external coordinates being tested.

The first supplies nonconstant trace functions. The second eliminates unwanted links crossing the cutting tori.

The mechanism connecting these facts to Khovanov theory is the companion’s derived evaluation. An ordinary lasagna filling maps into a complex assembled by derived tensor products of boundary categories and cap modules. Sweeping an auxiliary colored curve produces Laurent-series operators. At positive intersection width, a leading pole coefficient is invertible modulo smaller-width objects. But the character rigidity argument says such a pole cannot occur on the relevant support. Consequently the positive-width portion vanishes after localization.

Width zero is still insufficient: links can carry charges along the cutting tori. X constructs charge decompositions and an actual projection onto a vacuum-generated summand. It then evaluates the knot-exterior portions at fixed local systems, obtaining
\[
W^{\mathrm{clv}}=N\otimes_R^{\mathbf L}K.
\]
Here \(N\) is the polygon/handle side and \(K\) is the \(O\)-side.

The last major task is to prove that the trace functions survive this tensor product:

1. Identify the annular heart with graded representations of \(PGL_2[[u]]\).
2. Compare skein vacuum algebras with functions on arc-character spaces.
3. Show that a localized matching ring \(A_f\) injects into \(H_\delta^0N_f\).
4. Prove relative lower bounds for \(K\) and its vacuum cofiber.
5. Restore the omitted boundary seam, controlling the resulting sign sectors.
6. Obtain
   \[
   A_f\hookrightarrow H_\delta^0N_f^+
       \hookrightarrow H_\delta^0(N_f\otimes_{R_f}^{\mathbf L}K_f).
   \]

An oppositely oriented torus pair maps to
\[
t(G)=\operatorname{tr}(G)\operatorname{tr}(G^{-1})
     =\frac{\operatorname{tr}(G)^2}{\det G}.
\]
Parallel pairs map to its powers. Nonconstant \(t\) on the integral characteristic-zero matching chart is transcendental over the constant field, so these powers are independent. The final identification is X, lines 8157–8181.

This does **not** require injectivity of the whole map from ordinary lasagna homology into the derived recipient. It requires compatibility on the specified torus classes and injectivity of the scalar map into the recipient.

The stronger conclusions then separate cleanly:

- Ordinary lasagna homology of standard \(S^4\) is a scalar line, so independence obstructs standardness.
- Puncture evaluations tensor under boundary connected sum. A puncture with cohomology of dimension at least two cannot tensor with another vector-space complex to give the standard vacuum line: the result is either zero or has dimension at least two.
- F’s no-one-handles theorem additionally obstructs handle decompositions. Duality gives the three-handle obstruction.
- A hypothetical embedding of the puncture in standard \(S^4\) would supply a complementary homotopy sphere whose connected sum restores \(S^4\), contradicting the connected-sum obstruction.

The horizontal-profile results in X §§12, 14–15 serve the additional connected-sum separation results in another manuscript. They are not needed for the basic torus detection theorem.

**2. External black boxes: what is actually needed**

There is no canonical “minimal” list independent of how much infrastructure one chooses to prove. The useful distinction is between established external inputs and the manuscripts’ own proposed theorems.

| Input | Precise form needed | Scope and qualification |
|---|---|---|
| Four-dimensional topology | A closed smooth simply connected four-manifold with \(\chi=2\) is a homotopy sphere, using integral duality, UCT, Hurewicz and Whitehead. | This is separate from constructing the manifold and correctly computing its group. |
| Freedman | Every closed smooth homotopy four-sphere is homeomorphic to \(S^4\). | Needed for the homeomorphism claim, not for the contradiction to the homotopy formulation of smooth Poincaré. |
| Brown’s generalized Schoenflies theorem | A locally flat \(S^3\subset S^4\) bounds topological four-balls on both sides. | Used for punctures and complements, X 299–306. No smooth Schoenflies theorem is assumed. |
| Functorial framed \(\mathfrak{gl}_2\) link/tangle theory | Bigraded complexes, composition-compatible cobordism maps, planar operations, specified framing normalization, and sign-correct movie relations. | Ordinary projective functoriality “up to sign” is insufficient for the linear maps used here. |
| MWW’s sphere-link extension and lasagna construction | Link theory in \(S^3\), ball substitution, diffeomorphism invariance, and \(\mathcal S(B^4;L)\cong KhR_2(L)\). In particular \(\mathcal S(S^4)\cong k\). | These provide the ordinary invariant and its local relations. |
| Smooth decomposition technology | Relative Morse/Cerf comparisons, handle cancellation, isotopy extension, and the required facts about orientation-preserving diffeomorphisms of \(S^3\). | Used in F 859–920 to compare arbitrary decompositions. |

The distinction concerning functoriality is essential. Ehrig–Tubbenhauer–Wedrich prove functorial colored link and tangle invariants, while MWW establish the sweep-around property needed for \(S^3\). Those results support the ordinary input theory. They do not, by themselves, supply the particular homotopy-coherent spatial action and derived cap theory asserted in F. [ETW](https://arxiv.org/abs/1703.06691), [MWW](https://arxiv.org/abs/1907.12194).

The grading interface deserves an explicit formal theorem. The Manolescu–Neithalath erratum corrects both a normalization and a statement whose use of \(Kh\), rather than \(KhR_2\), reverses cobordism-map directions. F 1272–1305 addresses mirrored diagrams and framing shifts, but a formalization must reproduce that identification exactly. [Erratum](https://web.stanford.edu/~cm5/lasagna_errata.pdf).

**The established handle formulas do not supply F’s determinant theorem.** The published formulas express ordinary lasagna modules through cables, handle attachments and quotient relations. Cornered skein theory supplies ordinary categorical gluing. Neither statement automatically identifies the full cohomology of F’s derived puncture evaluation. [Handle decompositions](https://www.sciencedirect.com/science/article/pii/S0001870823002141), [Cornered theory](https://arxiv.org/html/2512.05861v1).

For the handle conclusion, the new input actually required is only:
\[
A\in GL_r(\mathbb Z)
\quad\Longrightarrow\quad
H^*K_{W^\circ}(e)=k\cdot\mathrm{vac}
\]
for the specified loop surgeries. The general formula with dimension \(|\det A|\) is stronger than necessary.

There are also indispensable external inputs outside topology and Khovanov theory:

- **Character varieties:** the relevant projective character curve of \(J(4,2n)\) is geometrically irreducible with genus \(|n|-1\), together with the explicit identification of its function field. X 1073–1087 uses Macasieb–Petersen–van Luijk. [Their paper](https://arxiv.org/abs/0902.2195).
- **Peripheral variation:** hyperbolic deformation theory supplies nonconstant longitude trace, X 1090–1102.
- **Algebraic surfaces:** binary-quartic Jacobians, elliptic-surface invariants, resolution, and pullback of regular two-forms under generically finite separable maps. These turn the degree-36 computation into non-uniruledness, X 1243–1265.
- **Representation theory:** invariant theory for \(SL_2\), highest-weight and tilting theory, neutral Tannaka reconstruction for affine group schemes, and faithful flatness over Hopf subalgebras.
- **For the current marking proof:** Lang–Weil, finite subgroup classification, automorphisms of \(PSL_2(q)\), and Goursat-type arguments. These appear in Proposition 3.4 even when the eventual target is characteristic zero.
- **For the full arithmetic family:** Dirichlet, cyclotomic disjointness and valuation/good-reduction arguments in Proposition 3.3.

Conversely, Donaldson theory, the gauge-theoretic companion claims, Rasmussen’s invariant, and the other proposed exotic-sphere constructions are not dependencies of this detection proof.

The principal places where the argument needs **more than its cited precedents provide** are:

- F Theorem 1.1: coherent derived integration and decomposition invariance.
- F Theorem 4.4: sweep coefficients and invertibility in width quotients.
- X Theorem 7.1: the full arc-group annular heart and its derived comparison.
- X Theorem 8.5: relative handle-page bounds.
- X Theorem 11.1: the four-holed-page vacuum-cofiber estimate.
- F Theorems 6.1 and 6.9: the derived surgery and handle obstruction.

The manuscripts generally present these as their own results. The problem would be treating them during formalization as already available “MWW properties.”

**3. Weakest points and possible gaps**

I distinguish verification risks from demonstrated errors. The following are the places I would try to falsify or repair first; I have not established that each contains a gap.

**A. Coherent enhancement is the foundational risk.**

See [F 1313–1418](/tmp/spc4/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt:1313), 1455–1546, and 1686–1723.

The argument repeatedly upgrades prescribed movie classes to coherent natural transformations by computing transformation spaces on generators, establishing discreteness or truncation, and then extending through subdivision and rotation descent.

The required checks are stronger than checking movie relations:

- Are the specified generators sufficient for the relevant **functor categories**, including variable inputs and compositions?
- Do the asserted Hom bounds survive the ends and totalizations computing transformations?
- Does agreement on the geometric marking determine all comparison data?
- Are the rotation and reflection structures compatible with the same marking and disk turns?

The paper supplies arguments for these points; they should not be replaced by a general assertion that movie functoriality implies higher coherence. A failure here affects the map from ordinary fillings and the invariant’s decomposition independence.

**B. The planar Hom estimate has a combinatorial core that should be checked independently.**

See [X 3980–4199](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:3980), especially 4059–4114.

The proof isolates track-respecting matchings and argues that cancellation of an outermost flip forces another word in the cycle’s support, propagating the matching along the track. This controls degree-zero cycles in a quotient complex.

The vulnerable point is the classification of **all** ways to produce the same boundary basis word, including signs, repeated configurations and normalization degeneracies. An omitted contribution could invalidate the propagation argument.

The subsequent passage from powers to pure labels uses padding subcomplexes and simplex contractions, X 4140–4199. Those intersections and erasure operations are another concrete verification target.

This is a better early target than attempting all of Tannakian reconstruction: it can be expressed using finite combinatorial data.

**C. The arc-group identification is a major theorem with a separate geometric dependency.**

See [X 4755–4930](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:4755).

Producing elementary root groups proves a surjectivity statement. It does not alone eliminate an additional prounipotent kernel. The proof eliminates that kernel through flag reflection, weight arguments and
\[
H^{>0}(PGL_2[[u]],k)=0.
\]

Lemma 7.9 proves the last statement through lattice varieties, polynomial loop groups and inverse limits. In particular, X 4887–4909 needs a precise comparison between:

- derived functions on ind-scheme quotients;
- inverse limits of functions on finite stages;
- totalized group cochains;
- fixed-weight pieces;
- rational cochains on the arc group.

Finite-jet kernels are unipotent and can have higher cohomology. Thus finite-jet calculations alone do not establish this limit statement. The transition maps and fixed-weight stabilization are essential.

I would isolate Lemma 7.9 as a separate project or explicit hypothesis, rather than regard it as routine representation theory.

**D. Width reduction combines several delicate notions of support.**

See [X 2032–2243](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:2032), especially 2143–2220, and F 3001–3050.

The required implication is roughly:
\[
\text{support point with a pole}
\Longrightarrow
\text{nonconstant rational family through the pin}
\Longrightarrow
\text{contradiction}.
\]

A formal statement must retain the exact denominator set, grading, coefficient field and permitted extension of that field. In particular:

- Ordinary localization support cannot silently be replaced by nonvanishing of residue-field fibers for arbitrary modules.
- A Laurent-series family is not itself a rational curve.
- Passing to a ramified parameter cover would undermine the rational-rigidity argument.
- The assertion must persist after the Verdier quotient and Kan extensions used to remove widths.

The manuscript explicitly attempts to address these issues through compatible primes, valuation rescaling and rational recovery of trace coordinates. Those are substantive proof steps, not bookkeeping.

**E. The four-holed-page estimate is the most sensitive geometric calculation.**

See [X 7192–7467](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:7192) and 7470–7596.

The two-intersection case uses four positive half twists whose product is trivial, a map
\[
l\langle2,-2\rangle\longrightarrow l,
\]
and explicit bounds for all terms of its cone.

The identity of braids alone does not establish the needed identity of **framed, lifted, graded** objects. The closure calculations and their framing shifts must also be correct. The text itself acknowledges that one framing twist can change whether the estimate holds.

The higher-intersection induction additionally requires that the final comparison target remain fixed up to lift as the crossing number grows, so its uniform upper bound in \(h\) applies. X 7538–7596 is the critical place to check that condition.

I would demand explicit combinatorial diagrams or movie certificates for this portion. The pdftotext is inadequate for independently certifying all its framing claims.

**F. Relative bounds, rather than ordinary nonnegativity, carry the final injection.**

See [X 5454–5716](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:5454), 6741–6870, and 8018–8155.

Two complexes with nonnegative cohomology can have a derived tensor product with negative cohomology. For example, discrete modules over \(k[\epsilon]/(\epsilon^2)\) already exhibit this phenomenon.

The needed assertion is therefore genuinely:
\[
H_\delta^{<d}(M\otimes_A^{\mathbf L}L)=0
\quad\text{for every }M\text{ with }H_\delta^{<0}(M)=0.
\]

The paper recognizes this. Its arguments must establish the quantifier over arbitrary test modules, especially after joint localization and sewing. The full three-cuff comparison also needs first-jet localization to eliminate invariant coefficients, X 5580–5636.

Do not weaken these statements to bounds on the underlying complexes in a Lean interface: the final theorem would no longer follow.

**G. Uniform good reduction needs a separate audit.**

See F 1547–1577; X 1959–1974, 3900–3905, and 8458–8497.

A finite collection of rational identities can be spread out after excluding finitely many primes. A theorem quantified over all tensor powers, all bar lengths and all necessary comparisons requires a uniform argument.

The finite local-model explanation is plausible for local movie maps. Its extension to the entire annular reconstruction and all subsequent bounds deserves separate treatment. This concern can mostly be postponed for the characteristic-zero detection target.

There are also two positive findings:

- The argument does not confuse “nonconstant formal arcs” with “rational curves.” Their distinction is intentional and central.
- The numerical certificate at [X 1222–1242](/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt:1222) checks out. I recomputed both polynomial coefficient lists modulo \(101\), their coprimality, and every printed Euclidean leading coefficient. This was an ordinary computation, not a Lean proof.

**4. Recommended formalization strategy**

Start with a **single characteristic-zero example and two independent classes**. Two classes suffice for exoticity, the connected-sum obstruction and nonembedding. Infinite independence can then follow from the same scalar-detection machinery.

Keep the arithmetic family, collision theory and horizontal profiles outside the initial dependency chain. The existing Heegaard-marking proof still requires its finite-field input unless replaced.

**First, formalize the conclusion from an explicit detection interface.**

Use actual modules and linear maps, with hypotheses of the following form:
\[
E:\mathcal S(X)\to H,\qquad
j:A\hookrightarrow H,\qquad
E(\tau_n)=j(t^n).
\]
Prove that transcendence of \(t\) implies linear independence of the \(\tau_n\). Separately prove the dimension obstruction against the standard-sphere module.

For punctures, state the tensor-product comparison and vacuum normalization explicitly, then derive the connected-sum consequences by linear algebra.

Keep the sources of assumptions distinct:

- established external topology;
- established ordinary link/lasagna theory;
- new claims of X and F.

Use theorem parameters or named structures for the third category. An opaque axiom named `mww_gluing` containing all of F would hide the central mathematical risk.

**Second, verify the finite algebra and combinatorics.**

| Target | Concrete formal work |
|---|---|
| Group calculation | Prove the group identities in Lemma 2.1 from an explicit presentation, the subsequent triviality argument, and the Nielsen basis change for the four meridians. Separately retain the geometric presentation theorem. |
| Boundary data | Encode slope matrices, polygon circuits, monodromy products, meridian words and parity constraints. |
| Trace identities | Prove the \(2\times2\) determinant-one identities, Fricke relation, longitude-commutator formula, and equations (3.6)–(3.7). |
| Quartic certificate | Recompute the invariants over \(\mathbb Q\), reduce to `ZMod 101`, and produce a checked coprimality certificate and degree calculation. |
| Matching algebra | Build crossingless matchings, dotted-circle bases, multiplication and normalized bars; test the track and padding arguments. |
| First-jet calculation | Verify the curved two-by-two matrix and supertrace nullhomotopy in Lemma 7.4, X 4399–4445. |
| Sector algebra | Verify the involutions, centrality-from-local-nilpotence lemma and idempotent decomposition used in §13. |

External computation should produce certificates that Lean checks. A successful program run is not a substitute for a theorem.

**Third, build the homological algebra actually used.**

Prioritize:

- bigraded complexes with separate \(h,q,\delta=h+q\);
- Koszul signs governed by the original \(h\), including the centered-shift conventions;
- direct-sum bar totalizations and finite skeletal filtrations;
- local-nilpotence arguments by lowering filtration;
- relative lower bounds and their behavior under tensor products;
- the “strict extension” lemmas;
- localization comparisons with their exact hypotheses.

A particularly valuable early theorem is the abstract result underlying X 8132–8155: relative bounds on the normalized bar layers imply injectivity of the length-zero map on \(H_\delta^0\).

This work is reusable and tests the final argument without requiring embedded surfaces.

**Fourth, build a small, explicit Khovanov/foam foundation.**

I would use a sign-correct framed \(\mathfrak{gl}_2\) model aligned with F, rather than begin with unsigned ordinary Khovanov homology and retrofit functoriality.

Build the Frobenius algebra, diagram complexes, crossing maps, grading conventions and local relations first. Then add tangle composition and cobordism maps. Keep the ordinary movie theorem separate from the coherent enhancement theorem.

Initially, F’s integration theorem should be an explicit hypothesis with a documented interface. Discharging that hypothesis is a major project in its own right.

**Fifth, prove the characteristic-zero detection chain in dependency order.**

A useful order is:

1. Planar Hom bounds and exact stacking.
2. The minimum annular representation comparison needed for the handle estimates.
3. Matching-chart algebra and nonvanishing of first jets.
4. Sweep operators and width reduction.
5. Charge-zero projection and fixed-local-system evaluation.
6. Polygon scalar injection.
7. Four-holed-page relative estimate.
8. Full-seam comparison and survival of torus classes.
9. Geometric realization of the presentation and the ordinary-lasagna comparison.

For the annular step, investigate whether the proof needs the entire equivalence with all graded arc-group representations, or only a realization functor with the stated cofiber bounds and invariant vanishing. A smaller theorem could substantially reduce the formalization burden.

For the handle obstruction, specialize F’s surgery calculation to unimodular \(A\). Once the relevant Hopf-algebra model is established, an integral inverse matrix gives an inverse group operation. The general rational-power construction and arbitrary Smith divisors are unnecessary for that application.

I also checked the supplied Mathlib checkout, commit `d13f23b`. It already contains derived categories, \(t\)-structures, spectral sequences, Hopf algebras, free/presented groups and substantial polynomial and tensor-product infrastructure. However, its [Tannaka file](/tmp/spc4/deps/mathlib/Mathlib/RepresentationTheory/Tannaka.lean:10) proves reconstruction for **finite groups**, not the neutral affine-group-scheme reconstruction needed here. Existing infrastructure helps, but does not make the arc-group and coherent-category portions routine.

My recommended first deliverable is therefore a **conditional detection theorem, a checked group-presentation calculation, a checked quartic certificate, and an executable model of the planar matching estimates**. That would provide meaningful evidence about this proof while leaving its central unverified geometric and categorical claims visible.
