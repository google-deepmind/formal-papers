/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-!
# Excisive Small-Chain Approximation and Excisive Mayer–Vietoris Sequences

This module extends (under standard Lean axioms) the singular small-chain barycentric-subdivision
homology isomorphism and the Mayer–Vietoris long exact sequence from open covers to arbitrary
excisive covers `U : ι → Set X` whose interiors cover `X` (`⋃ i, interior (U i) = Set.univ`), and
in particular to pairs of subsets `A, B : Set X` satisfying `interior A ∪ interior B = Set.univ`.

## Main definitions

- `TopCat.excisiveSmallSingularRetraction`: retraction of the singular chain complex of
  `X` onto the subcomplex of chains subordinate to an excisive cover `U`.
- `TopCat.excisiveSmallSingularChainHomotopyEquiv`: chain homotopy equivalence between
  chains subordinate to an excisive cover `U` and the full singular chain complex of `X`.
- `TopCat.excisiveSmallSingularHomologyIso`: homology isomorphism induced by the
  small-chain inclusion for an excisive cover `U`.
- `TopCat.excisiveMayerVietorisδ`: connecting morphism `Hₙ(X) ⟶ Hₘ(A ∩ B)` (`m + 1 = n`)
  for an excisive pair `A, B : Set X` with `interior A ∪ interior B = Set.univ`.
- `TopCat.excisiveMayerVietorisIso`: direct-sum homology isomorphism
  `H_k(A ∩ B) ≅ H_k(A) ⊞ H_k(B)` when `H_{k+1}(X)` and `H_k(X)` vanish.

## Main results

- `TopCat.isIso_homologyMap_smallSingularChainι_of_interior_cover`: the small-chain
  inclusion for an excisive cover `U` induces an isomorphism on homology in every degree.
- `TopCat.excisiveMayerVietoris_exact₁`,
  `TopCat.excisiveMayerVietoris_exact₂`,
  `TopCat.excisiveMayerVietoris_exact₃`,
  `TopCat.epi_excisiveMayerVietorisFromBiprod_zero`: long exact Mayer–Vietoris sequence
  and degree-zero epimorphism for an excisive pair `(A, B)`.
- `TopCat.isIso_mayerVietorisToBiprod_of_interior_cover`,
  `TopCat.mayerVietorisToBiprod_inclusion_naturality`: direct-sum criterion and
  naturality under subspace inclusions `A₁ ⊆ A₂` and `B₁ ⊆ B₂`.

## References

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §2.1 & §2.2,
  ISBN 0-521-79540-0.
- Samuel Eilenberg and Norman Steenrod, *Foundations of Algebraic Topology*, Princeton University
  Press, 1952, doi:10.1515/9781400877492.
* Qingsong Wang, Jiaxing He, Bingzhe Hou, Tieru Wu, Yang Cao, et al., *G-LoG Bi-filtration for
  Medical Image Classification*, arXiv:2602.18329 (2026) (source licensed under CC BY 4.0).

## Tags

singular homology, barycentric subdivision, excisive cover, Mayer-Vietoris sequence
-/

public section

open CategoryTheory Limits Topology

universe w v u

namespace TopCat

section ExcisiveSmallChains

open scoped Simplicial

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} {ι : Type*} (U : ι → Set X)

private local instance instMonoSmallSingularChainMap (n : ℕ) :
    Mono ((SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f n) :=
  inferInstanceAs (Mono ((sigmaConst.obj R).map
    ((X.smallSingularSubcomplex U).ι.app (Opposite.op ⦋n⦌))))

private lemma smallSingularChains_interior_le {R : C} {U : ι → Set X} (n : ℕ) :
    TauCeti.chainRange R (X.smallSingularSubcomplex (fun i ↦ interior (U i))).ι n ≤
      TauCeti.chainRange R (X.smallSingularSubcomplex U).ι n := by
  intro f hf
  obtain ⟨g, rfl⟩ := (TauCeti.mem_chainRange_iff _).1 hf
  have hmaps : ∀ i, Set.MapsTo (𝟙 X) (interior (U i)) (U (id i)) :=
    fun _ _ hx ↦ interior_subset hx
  refine (TauCeti.mem_chainRange_iff _).2
    ⟨g ≫ (SSet.chainComplexMap
      (X.smallSingularSubcomplexMap (fun i ↦ interior (U i)) U (𝟙 X) id hmaps) R).f n, ?_⟩
  rw [Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp,
    TopCat.smallSingularSubcomplexMap_ι, TopCat.toSSet.map_id, Category.comp_id]

private noncomputable def excisiveSubdivisionOrder {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) : ℕ :=
  sInf {m | (TopCat.toSSet.obj X).ιChainComplex σ ≫
    (End.of (TauCeti.singularSubdivisionChainMap R X) ^ m).asHom.f n ∈
    TauCeti.chainRange R (X.smallSingularSubcomplex U).ι n}

private lemma excisiveSubdivisionOrder_eq_zero {n : ℕ} {σ : TopCat.toSSet.obj X _⦋n⦌}
    (hσ : σ ∈ (X.smallSingularSubcomplex U).obj (Opposite.op ⦋n⦌)) :
    excisiveSubdivisionOrder R U σ = 0 :=
  Nat.le_zero.1 (Nat.sInf_le (by
    simpa using TauCeti.ιChainComplex_app_mem_chainRange
      (R := R) (i := (X.smallSingularSubcomplex U).ι) ⟨σ, hσ⟩))

private noncomputable def excisiveSubdivisionDepth (n : ℕ) (σ : TopCat.toSSet.obj X _⦋n⦌) : ℕ :=
  match n, σ with
  | 0, σ => excisiveSubdivisionOrder R U σ
  | n + 1, σ => max (excisiveSubdivisionOrder R U σ)
      (Finset.univ.sup fun j : Fin (n + 2) ↦
        excisiveSubdivisionDepth n ((TopCat.toSSet.obj X).δ j σ))

private lemma excisiveSubdivisionOrder_le_excisiveSubdivisionDepth (n : ℕ)
    (σ : TopCat.toSSet.obj X _⦋n⦌) :
    excisiveSubdivisionOrder R U σ ≤ excisiveSubdivisionDepth R U n σ := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

private lemma excisiveSubdivisionDepth_δ_le (n : ℕ) (σ : TopCat.toSSet.obj X _⦋n + 1⦌)
    (j : Fin (n + 2)) :
    excisiveSubdivisionDepth R U n ((TopCat.toSSet.obj X).δ j σ) ≤
      excisiveSubdivisionDepth R U (n + 1) σ := by
  rw [excisiveSubdivisionDepth]
  exact le_max_of_le_right (Finset.le_sup (f := fun j : Fin (n + 2) ↦
    excisiveSubdivisionDepth R U n ((TopCat.toSSet.obj X).δ j σ)) (Finset.mem_univ j))

private lemma excisiveSubdivisionDepth_eq_zero : ∀ (n : ℕ) (σ : TopCat.toSSet.obj X _⦋n⦌),
    σ ∈ (X.smallSingularSubcomplex U).obj (Opposite.op ⦋n⦌) →
      excisiveSubdivisionDepth R U n σ = 0 := by
  intro n
  induction n with
  | zero => exact fun σ hσ ↦ excisiveSubdivisionOrder_eq_zero R U hσ
  | succ n ih =>
    intro σ hσ
    rw [excisiveSubdivisionDepth, excisiveSubdivisionOrder_eq_zero R U hσ,
      Nat.max_eq_right (Nat.zero_le _)]
    exact Nat.le_zero.1 (Finset.sup_le fun j _ ↦
      (ih _ ((X.smallSingularSubcomplex U).map (SimplexCategory.δ j).op hσ)).le)

private noncomputable def excisiveSmallApproxHom (i j : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex R).X i ⟶ ((TopCat.toSSet.obj X).chainComplex R).X j :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R i) fun σ ↦
    (TopCat.toSSet.obj X).ιChainComplex σ ≫
      ((TauCeti.singularSubdivisionHomotopy R X).idPow
        (excisiveSubdivisionDepth R U i σ)).hom i j

private lemma ιChainComplex_excisiveSmallApproxHom {i j : ℕ} (σ : TopCat.toSSet.obj X _⦋i⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ excisiveSmallApproxHom R U i j =
      (TopCat.toSSet.obj X).ιChainComplex σ ≫
        ((TauCeti.singularSubdivisionHomotopy R X).idPow
          (excisiveSubdivisionDepth R U i σ)).hom i j :=
  Cofan.IsColimit.fac _ _ σ

private lemma excisiveSmallApproxHom_eq_zero (i j : ℕ) (hij : ¬ (ComplexShape.down ℕ).Rel j i) :
    excisiveSmallApproxHom R U i j = 0 := by
  ext σ
  rw [ιChainComplex_excisiveSmallApproxHom,
    ((TauCeti.singularSubdivisionHomotopy R X).idPow
      (excisiveSubdivisionDepth R U i σ)).zero i j hij]

private noncomputable def excisiveSmallApprox :
    (TopCat.toSSet.obj X).chainComplex R ⟶ (TopCat.toSSet.obj X).chainComplex R :=
  𝟙 _ - Homotopy.nullHomotopicMap (excisiveSmallApproxHom R U)

private lemma excisiveSmallApprox_f (n : ℕ) :
    (excisiveSmallApprox R U).f n = 𝟙 _ -
      (dNext n (excisiveSmallApproxHom R U) + prevD n (excisiveSmallApproxHom R U)) := by
  rw [excisiveSmallApprox, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
    (Homotopy.nullHomotopy _ (excisiveSmallApproxHom_eq_zero R U)).comm n]
  simp [Homotopy.nullHomotopy]

private noncomputable def excisiveSmallApproxHomotopy :
    _root_.Homotopy (𝟙 ((TopCat.toSSet.obj X).chainComplex R)) (excisiveSmallApprox R U) where
  hom := excisiveSmallApproxHom R U
  zero := excisiveSmallApproxHom_eq_zero R U
  comm n := by rw [excisiveSmallApprox_f]; abel

private lemma ι_comp_excisiveSmallApproxHom (i j : ℕ) :
    (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f i ≫
      excisiveSmallApproxHom R U i j = 0 := by
  ext τ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, ιChainComplex_excisiveSmallApproxHom]
  simp [excisiveSubdivisionDepth_eq_zero R U i τ.val τ.property]

private lemma ι_comp_excisiveSmallApprox :
    SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R ≫ excisiveSmallApprox R U =
      SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R := by
  ext n : 1
  have hd : (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f n ≫
      dNext n (excisiveSmallApproxHom R U) = 0 := by
    rw [dNext, AddMonoidHom.mk'_apply, ← Category.assoc, HomologicalComplex.Hom.comm,
      Category.assoc, ι_comp_excisiveSmallApproxHom, comp_zero]
  have hp : (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f n ≫
      prevD n (excisiveSmallApproxHom R U) = 0 := by
    rw [prevD, AddMonoidHom.mk'_apply, ← Category.assoc, ι_comp_excisiveSmallApproxHom, zero_comp]
  rw [HomologicalComplex.comp_f, excisiveSmallApprox_f, Preadditive.comp_sub, Category.comp_id,
    Preadditive.comp_add, hd, hp, add_zero, sub_zero]

variable (hcov : ⋃ i, interior (U i) = Set.univ)

include hcov

private theorem mem_smallSingularChains_ιChainComplex_comp_pow_of_interior_cover
    {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) {m : ℕ} (hm : excisiveSubdivisionOrder R U σ ≤ m) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫
      (End.of (TauCeti.singularSubdivisionChainMap R X) ^ m).asHom.f n ∈
      TauCeti.chainRange R (X.smallSingularSubcomplex U).ι n := by
  obtain ⟨n₀, hn₀⟩ := TauCeti.exists_iterate_singularSubdivision_factor_small R
    (fun i ↦ interior (U i)) (fun _ ↦ isOpen_interior) hcov σ
  have hn₀_mem : (TopCat.toSSet.obj X).ιChainComplex σ ≫
      (End.of (TauCeti.singularSubdivisionChainMap R X) ^ n₀).asHom.f n ∈
      TauCeti.chainRange R (X.smallSingularSubcomplex U).ι n :=
    smallSingularChains_interior_le n ((TauCeti.mem_chainRange_iff _).2 (hn₀ n₀ le_rfl))
  exact TauCeti.comp_pow_f_mem_chainRange_of_le
    (fun _ _ hf ↦ by simpa only [TauCeti.singularSubdivisionChainMap_f] using
      TauCeti.comp_singularSubdivisionX_mem_chainRange hf) hm
    (Nat.sInf_mem (s := {k | (TopCat.toSSet.obj X).ιChainComplex σ ≫
      (End.of (TauCeti.singularSubdivisionChainMap R X) ^ k).asHom.f n ∈
      TauCeti.chainRange R (X.smallSingularSubcomplex U).ι n}) ⟨n₀, hn₀_mem⟩)

private lemma mem_smallSingularChains_ιChainComplex_comp_idPow_hom_sub_of_interior_cover
    {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) {m m' : ℕ}
    (hm' : excisiveSubdivisionOrder R U σ ≤ m') (hmm : m' ≤ m) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫
        (((TauCeti.singularSubdivisionHomotopy R X).idPow m).hom n (n + 1) -
          ((TauCeti.singularSubdivisionHomotopy R X).idPow m').hom n (n + 1)) ∈
      TauCeti.chainRange R (X.smallSingularSubcomplex U).ι (n + 1) := by
  have hsum : ((TauCeti.singularSubdivisionHomotopy R X).idPow m).hom n (n + 1) -
      ((TauCeti.singularSubdivisionHomotopy R X).idPow m').hom n (n + 1) =
      ∑ k ∈ Finset.Ico m' m,
        (End.of (TauCeti.singularSubdivisionChainMap R X) ^ k).asHom.f n ≫
          TauCeti.singularPrismX R X n := by
    rw [Finset.sum_Ico_eq_sub _ hmm]; simp
  rw [hsum, Preadditive.comp_sum]
  refine AddSubgroup.sum_mem _ fun k hk ↦ ?_
  rw [← Category.assoc]
  exact TauCeti.comp_singularPrismX_mem_chainRange
    (mem_smallSingularChains_ιChainComplex_comp_pow_of_interior_cover R U hcov σ
      (hm'.trans (Finset.mem_Ico.1 hk).1))

private theorem mem_smallSingularChains_ιChainComplex_comp_excisiveSmallApprox_of_interior_cover
    {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (excisiveSmallApprox R U).f n ∈
      TauCeti.chainRange R (X.smallSingularSubcomplex U).ι n := by
  set m := excisiveSubdivisionDepth R U n σ
  -- Step 1: cancel the `prevD` terms using depth equality on `σ`.
  have hprev : (TopCat.toSSet.obj X).ιChainComplex σ ≫
      (prevD n ((TauCeti.singularSubdivisionHomotopy R X).idPow m).hom -
        prevD n (excisiveSmallApproxHom R U)) = 0 := by
    rw [Preadditive.comp_sub, Homotopy.prevD_chainComplex, Homotopy.prevD_chainComplex,
      ← Category.assoc, ← Category.assoc, ιChainComplex_excisiveSmallApproxHom, sub_self]
  -- Step 2: show the `dNext` difference lands in small chains via face-monotonicity of depth.
  have hdnext : (TopCat.toSSet.obj X).ιChainComplex σ ≫
      (dNext n ((TauCeti.singularSubdivisionHomotopy R X).idPow m).hom -
        dNext n (excisiveSmallApproxHom R U)) ∈
      TauCeti.chainRange R (X.smallSingularSubcomplex U).ι n := by
    cases n with
    | zero => simp
    | succ k =>
      rw [Preadditive.comp_sub, Homotopy.dNext_succ_chainComplex,
        Homotopy.dNext_succ_chainComplex, ← Category.assoc, ← Category.assoc,
        SSet.ιChainComplex_d, Preadditive.sum_comp, Preadditive.sum_comp,
        ← Finset.sum_sub_distrib]
      refine AddSubgroup.sum_mem _ fun j _ ↦ ?_
      rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, ← smul_sub,
        ιChainComplex_excisiveSmallApproxHom, ← Preadditive.comp_sub]
      exact AddSubgroup.zsmul_mem _
        (mem_smallSingularChains_ιChainComplex_comp_idPow_hom_sub_of_interior_cover R U hcov _
          (excisiveSubdivisionOrder_le_excisiveSubdivisionDepth R U k _)
          (excisiveSubdivisionDepth_δ_le R U k σ j)) _
  -- Step 3: combine the `m`-th subdivision with the `dNext` correction term.
  have hf : (TopCat.toSSet.obj X).ιChainComplex σ ≫ (excisiveSmallApprox R U).f n =
      (TopCat.toSSet.obj X).ιChainComplex σ ≫
          (End.of (TauCeti.singularSubdivisionChainMap R X) ^ m).asHom.f n +
        (TopCat.toSSet.obj X).ιChainComplex σ ≫
          (dNext n ((TauCeti.singularSubdivisionHomotopy R X).idPow m).hom -
            dNext n (excisiveSmallApproxHom R U)) := by
    have hsplit : (excisiveSmallApprox R U).f n =
        (End.of (TauCeti.singularSubdivisionChainMap R X) ^ m).asHom.f n +
          (dNext n ((TauCeti.singularSubdivisionHomotopy R X).idPow m).hom -
            dNext n (excisiveSmallApproxHom R U)) +
          (prevD n ((TauCeti.singularSubdivisionHomotopy R X).idPow m).hom -
            prevD n (excisiveSmallApproxHom R U)) := by
      rw [excisiveSmallApprox_f, ← HomologicalComplex.id_f,
        ((TauCeti.singularSubdivisionHomotopy R X).idPow m).comm n]
      abel
    rw [hsplit, Preadditive.comp_add, Preadditive.comp_add, hprev, add_zero]
  rw [hf]
  exact AddSubgroup.add_mem _
    (mem_smallSingularChains_ιChainComplex_comp_pow_of_interior_cover R U hcov σ
      (excisiveSubdivisionOrder_le_excisiveSubdivisionDepth R U n σ))
    hdnext

private theorem exists_comp_eq_ιChainComplex_comp_excisiveSmallApprox_of_interior_cover
    {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    ∃ g : R ⟶ ((X.smallSingularSubcomplex U : SSet).chainComplex R).X n,
      g ≫ (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f n =
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ (excisiveSmallApprox R U).f n :=
  (TauCeti.mem_chainRange_iff _).1
    (mem_smallSingularChains_ιChainComplex_comp_excisiveSmallApprox_of_interior_cover R U hcov σ)

private noncomputable def excisiveSmallSingularRetractionX (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex R).X n ⟶
      ((X.smallSingularSubcomplex U : SSet).chainComplex R).X n :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n) fun σ ↦
    (exists_comp_eq_ιChainComplex_comp_excisiveSmallApprox_of_interior_cover R U hcov σ).choose

private lemma ιChainComplex_excisiveSmallSingularRetractionX {n : ℕ}
    (σ : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ excisiveSmallSingularRetractionX R U hcov n =
      (exists_comp_eq_ιChainComplex_comp_excisiveSmallApprox_of_interior_cover
        R U hcov σ).choose :=
  Cofan.IsColimit.fac _ _ σ

private lemma excisiveSmallSingularRetractionX_comp_ι (n : ℕ) :
    excisiveSmallSingularRetractionX R U hcov n ≫
        (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f n =
      (excisiveSmallApprox R U).f n := by
  ext σ
  rw [← Category.assoc, ιChainComplex_excisiveSmallSingularRetractionX]
  exact (exists_comp_eq_ιChainComplex_comp_excisiveSmallApprox_of_interior_cover
    R U hcov σ).choose_spec

/-- Retraction of the singular chain complex of `X` onto the subcomplex of chains subordinate to
an excisive cover `U` satisfying `⋃ i, interior (U i) = Set.univ`. -/
noncomputable def excisiveSmallSingularRetraction :
    (TopCat.toSSet.obj X).chainComplex R ⟶
      (X.smallSingularSubcomplex U : SSet).chainComplex R where
  f := excisiveSmallSingularRetractionX R U hcov
  comm' i j _ := by
    apply (cancel_mono ((SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f j)).1
    rw [Category.assoc, ← HomologicalComplex.Hom.comm, ← Category.assoc,
      excisiveSmallSingularRetractionX_comp_ι, Category.assoc,
      excisiveSmallSingularRetractionX_comp_ι, HomologicalComplex.Hom.comm]

private lemma excisiveSmallSingularRetraction_comp_ι :
    excisiveSmallSingularRetraction R U hcov ≫
      SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R = excisiveSmallApprox R U := by
  ext n : 1
  exact excisiveSmallSingularRetractionX_comp_ι R U hcov n

private lemma ι_comp_excisiveSmallSingularRetraction :
    SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R ≫
      excisiveSmallSingularRetraction R U hcov = 𝟙 _ := by
  have : Mono (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R) :=
    HomologicalComplex.mono_of_mono_f _ inferInstance
  apply (cancel_mono (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R)).1
  rw [Category.assoc, excisiveSmallSingularRetraction_comp_ι,
    ι_comp_excisiveSmallApprox, Category.id_comp]

/-- Chain homotopy equivalence between the singular chains subordinate to an excisive cover `U`
(`⋃ i, interior (U i) = Set.univ`) and the full singular chain complex of `X`. -/
noncomputable def excisiveSmallSingularChainHomotopyEquiv :
    HomotopyEquiv ((X.smallSingularSubcomplex U : SSet).chainComplex R)
      ((TopCat.toSSet.obj X).chainComplex R) where
  hom := SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R
  inv := excisiveSmallSingularRetraction R U hcov
  homotopyHomInvId := Homotopy.ofEq (ι_comp_excisiveSmallSingularRetraction R U hcov)
  homotopyInvHomId := (Homotopy.ofEq (excisiveSmallSingularRetraction_comp_ι R U hcov)).trans
    (excisiveSmallApproxHomotopy R U).symm

@[simp]
lemma excisiveSmallSingularChainHomotopyEquiv_hom :
    (excisiveSmallSingularChainHomotopyEquiv R U hcov).hom =
      SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R := by
  rfl

/-- Homology isomorphism induced by the inclusion of the singular chains subordinate to an excisive
cover `U` satisfying `⋃ i, interior (U i) = Set.univ`. -/
noncomputable def excisiveSmallSingularHomologyIso [CategoryWithHomology C] (n : ℕ) :
    ((X.smallSingularSubcomplex U : SSet).chainComplex R).homology n ≅
      ((TopCat.toSSet.obj X).chainComplex R).homology n :=
  (excisiveSmallSingularChainHomotopyEquiv R U hcov).toHomologyIso n

@[simp]
lemma excisiveSmallSingularHomologyIso_hom [CategoryWithHomology C] (n : ℕ) :
    (excisiveSmallSingularHomologyIso R U hcov n).hom =
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R) n := by
  rfl

/-- The inclusion of the chains subordinate to an excisive cover `U` (`⋃ i, interior (U i) =
Set.univ`) induces an isomorphism on homology in every degree. -/
theorem isIso_homologyMap_smallSingularChainι_of_interior_cover [CategoryWithHomology C] (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R) n) := by
  rw [← excisiveSmallSingularHomologyIso_hom R U hcov n]
  infer_instance

end ExcisiveSmallChains

section ExcisiveMayerVietoris

/-- For a pair of subsets `A, B` of a topological space, the indexed union of
`interior (![A, B] i)` over `i : Fin 2` equals `interior A ∪ interior B`. -/
lemma iUnion_interior_vecCons_pair {α : Type*} [TopologicalSpace α] (A B : Set α) :
    (⋃ i : Fin 2, interior (![A, B] i)) = interior A ∪ interior B := by
  have hfun : (fun i : Fin 2 ↦ interior (![A, B] i)) = ![interior A, interior B] := by
    ext i
    fin_cases i <;> rfl
  rw [hfun, Set.iUnion_vecCons_pair]

private lemma union_eq_univ_of_interior_union_eq_univ {α : Type*} [TopologicalSpace α]
    {A B : Set α} (hAB : interior A ∪ interior B = Set.univ) : A ∪ B = Set.univ :=
  Set.eq_univ_of_subset (Set.union_subset_union interior_subset interior_subset) hAB

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : TopCat.{w}} {A B : Set X}

/-- The excisive Mayer–Vietoris connecting morphism `Hₙ(X) ⟶ Hₘ(A ∩ B)` (`m + 1 = n`) for an
excisive pair of subsets `A, B ⊆ X` satisfying `interior A ∪ interior B = Set.univ`. -/
noncomputable def excisiveMayerVietorisδ (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    (TopCat.toSSet.obj X).homology R n ⟶
      (TopCat.toSSet.obj (TopCat.of ↥(A ∩ B))).homology R m :=
  (excisiveSmallSingularHomologyIso R ![A, B]
    ((iUnion_interior_vecCons_pair A B).trans hAB) n).inv ≫
    SSet.mayerVietorisδ R (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n m h

/-- Definitional unfolding of `TopCat.excisiveMayerVietorisδ`. -/
lemma excisiveMayerVietorisδ_def (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    excisiveMayerVietorisδ R hAB n m h =
      (excisiveSmallSingularHomologyIso R ![A, B]
        ((iUnion_interior_vecCons_pair A B).trans hAB) n).inv ≫
        SSet.mayerVietorisδ R
          (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n m h := by
  rfl

@[reassoc (attr := simp)]
lemma homologyMap_ι_comp_excisiveMayerVietorisδ (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n ≫
      excisiveMayerVietorisδ R hAB n m h =
      SSet.mayerVietorisδ R
        (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n m h := by
  rw [excisiveMayerVietorisδ, SSet.homologyMap,
    ← excisiveSmallSingularHomologyIso_hom R ![A, B]
      ((iUnion_interior_vecCons_pair A B).trans hAB) n, Iso.hom_inv_id_assoc]

private lemma excisiveMayerVietorisFromBiprod_comp_homologyMap_ι (A B : Set X) (n : ℕ) :
    SSet.mayerVietorisFromBiprod R
        (TopCat.toSmallSingularSubcomplex ![A, B] (Matrix.cons_val_zero A ![B]).superset)
        (TopCat.toSmallSingularSubcomplex ![A, B]
          ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset) n ≫
      SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n =
    SSet.mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal B))) n := by
  ext <;> simp [← SSet.homologyMap_comp]

@[reassoc (attr := simp)]
lemma excisiveMayerVietorisδ_toBiprod (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    excisiveMayerVietorisδ R hAB n m h ≫
      SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A))))) m = 0 := by
  simp [excisiveMayerVietorisδ]

@[reassoc (attr := simp)]
lemma excisiveMayerVietorisFromBiprod_δ (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    SSet.mayerVietorisFromBiprod R
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A)))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal B))) n ≫
      excisiveMayerVietorisδ R hAB n m h = 0 := by
  rw [← excisiveMayerVietorisFromBiprod_comp_homologyMap_ι, Category.assoc,
    homologyMap_ι_comp_excisiveMayerVietorisδ R hAB n m h,
    SSet.mayerVietorisFromBiprod_δ R _ n m h]

/-- Exactness of the excisive Mayer–Vietoris sequence at `Hₘ(A ∩ B)`. -/
theorem excisiveMayerVietoris_exact₁ (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (excisiveMayerVietorisδ_toBiprod R hAB n m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSet.mayerVietoris_exact₁ R
      (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n m h)
  refine ShortComplex.isoMk
    (excisiveSmallSingularHomologyIso R ![A, B]
      ((iUnion_interior_vecCons_pair A B).trans hAB) n)
    (Iso.refl _) (Iso.refl _) ?_ (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
  dsimp only
  rw [Iso.refl_hom, Category.comp_id, excisiveSmallSingularHomologyIso_hom,
    homologyMap_ι_comp_excisiveMayerVietorisδ R hAB n m h]

/-- Exactness of the excisive Mayer–Vietoris sequence at `Hₙ(A) ⊞ Hₙ(B)`. -/
theorem excisiveMayerVietoris_exact₂ (hAB : interior A ∪ interior B = Set.univ) (n : ℕ) :
    (ShortComplex.mk _ _
      (SSet.mayerVietorisToBiprod_fromBiprod R
        ((TopCat.commSq_ofHom_inter A B).map TopCat.toSSet) n)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSet.mayerVietoris_exact₂ R
      (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (excisiveSmallSingularHomologyIso R ![A, B]
      ((iUnion_interior_vecCons_pair A B).trans hAB) n)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]) ?_
  dsimp only
  rw [excisiveSmallSingularHomologyIso_hom, Iso.refl_hom, Category.id_comp,
    excisiveMayerVietorisFromBiprod_comp_homologyMap_ι]

/-- Exactness of the excisive Mayer–Vietoris sequence at `Hₙ(X)`. -/
theorem excisiveMayerVietoris_exact₃ (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (excisiveMayerVietorisFromBiprod_δ R hAB n m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSet.mayerVietoris_exact₃ R
      (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n m h)
  refine ShortComplex.isoMk (Iso.refl _)
    (excisiveSmallSingularHomologyIso R ![A, B]
      ((iUnion_interior_vecCons_pair A B).trans hAB) n)
    (Iso.refl _) ?_ ?_
  · dsimp only
    rw [excisiveSmallSingularHomologyIso_hom, Iso.refl_hom, Category.id_comp,
      excisiveMayerVietorisFromBiprod_comp_homologyMap_ι]
  · dsimp only
    rw [Iso.refl_hom, Category.comp_id, excisiveSmallSingularHomologyIso_hom,
      homologyMap_ι_comp_excisiveMayerVietorisδ R hAB n m h]

/-- Surjectivity of `H₀(A) ⊞ H₀(B) ⟶ H₀(X)` at the degree-zero endpoint of the excisive
Mayer–Vietoris sequence. -/
theorem epi_excisiveMayerVietorisFromBiprod_zero (hAB : interior A ∪ interior B = Set.univ) :
    Epi (SSet.mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal B))) 0) :=
  TopCat.epi_mayerVietorisFromBiprod_zero R (union_eq_univ_of_interior_union_eq_univ hAB)

/-- If `interior A ∪ interior B = Set.univ` and `H_{k+1}(X)` and `H_k(X)` vanish, the Mayer–Vietoris
morphism `H_k(A ∩ B) ⟶ H_k(A) ⊞ H_k(B)` is an isomorphism. -/
theorem isIso_mayerVietorisToBiprod_of_interior_cover
    (hAB : interior A ∪ interior B = Set.univ) (k : ℕ)
    (h₁ : IsZero ((TopCat.toSSet.obj X).homology R (k + 1)))
    (h₀ : IsZero ((TopCat.toSSet.obj X).homology R k)) :
    IsIso (SSet.mayerVietorisToBiprod R
      (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
      (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A))))) k) := by
  have := (excisiveMayerVietoris_exact₁ R hAB (k + 1) k).mono_g (h₁.eq_of_src _ _)
  have := (excisiveMayerVietoris_exact₂ R hAB k).epi_f (h₀.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Canonical Mayer–Vietoris isomorphism `H_k(A ∩ B) ≅ H_k(A) ⊞ H_k(B)` for an excisive cover
`interior A ∪ interior B = Set.univ` when `H_{k+1}(X)` and `H_k(X)` vanish. -/
noncomputable def excisiveMayerVietorisIso
    (hAB : interior A ∪ interior B = Set.univ) (k : ℕ)
    (h₁ : IsZero ((TopCat.toSSet.obj X).homology R (k + 1)))
    (h₀ : IsZero ((TopCat.toSSet.obj X).homology R k)) :
    (TopCat.toSSet.obj (TopCat.of ↥(A ∩ B))).homology R k ≅
      (TopCat.toSSet.obj (TopCat.of ↥A)).homology R k ⊞
        (TopCat.toSSet.obj (TopCat.of ↥B)).homology R k :=
  @asIso _ _ _ _
    (SSet.mayerVietorisToBiprod R
      (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
      (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A))))) k)
    (isIso_mayerVietorisToBiprod_of_interior_cover R hAB k h₁ h₀)

@[simp]
lemma excisiveMayerVietorisIso_hom
    (hAB : interior A ∪ interior B = Set.univ) (k : ℕ)
    (h₁ : IsZero ((TopCat.toSSet.obj X).homology R (k + 1)))
    (h₀ : IsZero ((TopCat.toSSet.obj X).homology R k)) :
    (excisiveMayerVietorisIso R hAB k h₁ h₀).hom =
      SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A))))) k := by
  rfl

/-- Naturality of the Mayer–Vietoris morphism `H_k(A ∩ B) ⟶ H_k(A) ⊞ H_k(B)` under subspace
inclusions `A₁ ⊆ A₂` and `B₁ ⊆ B₂`. -/
@[reassoc]
theorem mayerVietorisToBiprod_inclusion_naturality {A₁ A₂ B₁ B₂ : Set X}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (k : ℕ) :
    SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B₁)))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A₁))))) k ≫
      Limits.biprod.map
        (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hA))) R k)
        (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hB))) R k) =
      SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_inter hA hB))))
        R k ≫
      SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B₂)))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A₂))))) k := by
  refine SSet.mayerVietorisToBiprod_naturality R
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_inter hA hB))))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hA)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hB))) ?_ ?_ k <;>
  · rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

end ExcisiveMayerVietoris

end TopCat
