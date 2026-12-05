module

public import ExoticS4.Lib.HomotopySphere.SingularChains.Singular
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# Comparison with Mathlib's singular homology

The recognition library in this directory (ported from the OpenAI mathematics library) has its
own singular chain complex `OAI.AlgebraicTopology.SingularChains.Chains.singular`. This file
identifies its homology with Mathlib's `AlgebraicTopology.singularHomologyFunctor`.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology Simplicial
open OAI OAI.AlgebraicTopology OAI.AlgebraicTopology.SimplexGeometry
open OAI.AlgebraicTopology.SingularChains

namespace ExoticS4.HomotopySphere

noncomputable section

/-- The simplex of the recognition library is homeomorphic to Mathlib's standard simplex. -/
def simplexHomeomorph (I : Type) [Fintype I] : Convexity.StdSimplex ℝ I ≃ₜ simplexSet I :=
  (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ I).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (weights_range I))

theorem simplexHomeomorph_apply {I : Type} [Fintype I] (t : Convexity.StdSimplex ℝ I) (i : I) :
    simplexHomeomorph I t i = t.weights i := rfl

theorem simplexHomeomorph_map {I J : Type} [Fintype I] [Fintype J] (f : I → J)
    (t : Convexity.StdSimplex ℝ I) :
    simplexHomeomorph J (t.map f) = simplexSet.map f (simplexHomeomorph I t) := by
  apply DFunLike.coe_injective
  funext j
  change (Finsupp.mapDomain f t.weights) j = Finsupp.equivFunOnFinite
    (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm ⇑t.weights)) j
  rw [Finsupp.equivFunOnFinite_symm_coe]
  rfl

variable {X : Type} [TopologicalSpace X]

/-- Singular simplices of Mathlib's singular simplicial set correspond to the singular simplices
of the recognition library. -/
def simplexEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ ≃ SingularSimplex X n :=
  ((TopCat.of X).toSSetObjEquiv (.op ⦋n⦌)).trans
    ((simplexHomeomorph (Fin (n + 1))).continuousMapCongr (Homeomorph.refl X))

theorem simplexEquiv_δ {n : ℕ} (i : Fin (n + 2)) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    simplexEquiv X n ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      (simplexEquiv X (n + 1) σ).comp (facet i) := by
  ext x
  change (TopCat.of X).toSSetObjEquiv _ σ
      (Convexity.StdSimplex.map i.succAbove ((simplexHomeomorph _).symm x)) =
    (TopCat.of X).toSSetObjEquiv _ σ ((simplexHomeomorph _).symm (facet i x))
  congr 1
  apply (simplexHomeomorph _).injective
  rw [Homeomorph.apply_symm_apply, simplexHomeomorph_map, Homeomorph.apply_symm_apply]
  rfl

variable (R : Type) [CommRing R]

/-- Mathlib's singular chains, mapped to the chains of the recognition library. -/
def toChains (X : Type) [TopologicalSpace X] (n : ℕ) :
    ((TauCeti.singularChains R).obj (TopCat.of X)).X n →ₗ[R] Chains R X n :=
  TauCeti.chainsDesc fun σ ↦ Chains.generator (simplexEquiv X n σ)

/-- The chains of the recognition library, mapped to Mathlib's singular chains. -/
def ofChains (X : Type) [TopologicalSpace X] (n : ℕ) :
    Chains R X n →ₗ[R] ((TauCeti.singularChains R).obj (TopCat.of X)).X n :=
  Chains.linearExtend fun f ↦ TauCeti.simplexChain ((simplexEquiv X n).symm f) 1

theorem toChains_simplexChain (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    toChains R X n (TauCeti.simplexChain σ 1) = Chains.generator (simplexEquiv X n σ) :=
  TauCeti.chainsDesc_simplexChain_one _ σ

theorem ofChains_generator (n : ℕ) (f : SingularSimplex X n) :
    ofChains R X n (Chains.generator f) = TauCeti.simplexChain ((simplexEquiv X n).symm f) 1 :=
  Chains.linearExtend_generator _ f

/-- The chain groups of Mathlib's singular complex and of the recognition library agree. -/
def chainsEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    ((TauCeti.singularChains R).obj (TopCat.of X)).X n ≃ₗ[R] Chains R X n :=
  LinearEquiv.ofLinearMap (toChains R X n) (ofChains R X n)
    (Chains.ext fun f ↦ by
      rw [LinearMap.comp_apply, ofChains_generator, toChains_simplexChain,
        Equiv.apply_symm_apply, LinearMap.id_apply])
    (TauCeti.singularChains_linearMap_ext fun σ ↦ by
      rw [LinearMap.comp_apply, toChains_simplexChain, ofChains_generator,
        Equiv.symm_apply_apply, LinearMap.id_apply])

theorem chainsEquiv_simplexChain (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    chainsEquiv R X n (TauCeti.simplexChain σ 1) = Chains.generator (simplexEquiv X n σ) :=
  toChains_simplexChain R n σ

theorem chainsEquiv_d (n : ℕ) (x : ((TauCeti.singularChains R).obj (TopCat.of X)).X (n + 1)) :
    chainsEquiv R X n
        (HomologicalComplex.d ((TauCeti.singularChains R).obj (TopCat.of X)) (n + 1) n x) =
      Chains.boundary R n (chainsEquiv R X (n + 1) x) := by
  have := TauCeti.singularChains_linearMap_ext
    (L := (chainsEquiv R X n).toLinearMap ∘ₗ
      (HomologicalComplex.d ((TauCeti.singularChains R).obj (TopCat.of X)) (n + 1) n).hom)
    (L' := Chains.boundary R n ∘ₗ (chainsEquiv R X (n + 1)).toLinearMap) fun σ ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, TauCeti.singularChains_d_simplexChain, map_sum,
        chainsEquiv_simplexChain, Chains.boundary_generator]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, chainsEquiv_simplexChain, simplexEquiv_δ, ← Int.cast_smul_eq_zsmul R]
      simp
  exact LinearMap.congr_fun this x

section LinearAlgebra

variable {R} {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A linear equivalence matching cycles with cycles and boundaries with boundaries induces a
linear equivalence of the subquotients. -/
def subquotientEquiv (ψ : M ≃ₗ[R] N) (Z B : Submodule R M) (Z' B' : Submodule R N)
    (hZ : ∀ x, x ∈ Z ↔ ψ x ∈ Z') (hB : ∀ x, x ∈ B ↔ ψ x ∈ B') :
    (Z ⧸ B.comap Z.subtype) ≃ₗ[R] (Z' ⧸ B'.comap Z'.subtype) :=
  Submodule.Quotient.equiv _ _
    (ψ.ofSubmodules Z Z' (by
      ext y
      rw [Submodule.mem_map_equiv, hZ, LinearEquiv.apply_symm_apply]))
    (by
      ext y
      rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap, hB]
      simp)

end LinearAlgebra

theorem range_moduleCatToCycles (S : ShortComplex (ModuleCat.{0} R)) :
    LinearMap.range S.moduleCatToCycles =
      (LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype := by
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.subtype_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

theorem mem_cycles_iff (n : ℕ) (x : ((TauCeti.singularChains R).obj (TopCat.of X)).X n) :
    x ∈ LinearMap.ker (HomologicalComplex.d ((TauCeti.singularChains R).obj (TopCat.of X)) n
        ((ComplexShape.down ℕ).next n)).hom ↔
      chainsEquiv R X n x ∈ (singularComplex R X).Z n := by
  cases n with
  | zero =>
    have h : HomologicalComplex.d ((TauCeti.singularChains R).obj (TopCat.of X)) 0
        ((ComplexShape.down ℕ).next 0) = 0 :=
      HomologicalComplex.shape _ _ _ (by rw [_root_.ChainComplex.next_nat_zero]; simp)
    rw [h]
    simp only [ModuleCat.hom_zero, LinearMap.ker_zero, Submodule.mem_top, true_iff]
    exact (singularComplex R X).cycle_zero _
  | succ n =>
    have key : ∀ k, k = n →
        (x ∈ LinearMap.ker (HomologicalComplex.d ((TauCeti.singularChains R).obj (TopCat.of X))
          (n + 1) k).hom ↔ chainsEquiv R X (n + 1) x ∈ (singularComplex R X).Z (n + 1)) := by
      rintro k rfl
      rw [LinearMap.mem_ker]
      refine Iff.trans ?_ ((singularComplex R X).cycle_succ_iff k _).symm
      change _ ↔ Chains.boundary R k (chainsEquiv R X (k + 1) x) = 0
      rw [← chainsEquiv_d, LinearEquiv.map_eq_zero_iff]
    exact key _ (_root_.ChainComplex.next_nat_succ n)

theorem mem_boundaries_iff (n : ℕ) (x : ((TauCeti.singularChains R).obj (TopCat.of X)).X n) :
    x ∈ LinearMap.range (HomologicalComplex.d ((TauCeti.singularChains R).obj (TopCat.of X))
        (n + 1) n).hom ↔
      chainsEquiv R X n x ∈ (singularComplex R X).boundarySubmodule n := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨chainsEquiv R X (n + 1) y, (chainsEquiv_d R n y).symm⟩
  · rintro ⟨(y : Chains R X (n + 1)), hy⟩
    refine ⟨(chainsEquiv R X (n + 1)).symm y, (chainsEquiv R X n).injective ?_⟩
    exact (chainsEquiv_d R n _).trans
      ((congrArg (Chains.boundary R n) ((chainsEquiv R X (n + 1)).apply_symm_apply y)).trans hy)

/-- Mathlib's singular homology agrees with the singular homology of the recognition library. -/
def homologyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    ((TauCeti.singularChains R).obj (TopCat.of X)).homology n ≃ₗ[R] Homology R X n :=
  ((((TauCeti.singularChains R).obj (TopCat.of X)).homologyIsoSc' (n + 1) n
      ((ComplexShape.down ℕ).next n) (_root_.ChainComplex.prev ℕ n) rfl ≪≫
    ShortComplex.moduleCatHomologyIso _).toLinearEquiv ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (range_moduleCatToCycles R _)) ≪≫ₗ
  subquotientEquiv (chainsEquiv R X n) _ _ _ _ (mem_cycles_iff R n) (mem_boundaries_iff R n)

end

end ExoticS4.HomotopySphere
