module

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Order.Floor.Div
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Subcode Support Weight Distributions, $r$-Griesmer Codes, and Column Counting

This module develops subcode support weight distributions ($r$-SSWD), the $r$-Griesmer length
bound and defect, $r$-Griesmer, almost Griesmer, and distance-optimal linear codes, and the
generator-matrix column-subspace counting correspondence:

1. **Subcode support weight distributions (`InformationTheory.subcodeSupportWeightDist`)**: counts
   $r$-dimensional subcodes $U \le C$ with $|\mathrm{Supp}(U)| = j$, proving finite-filter
   reductions, vanishing above block length, above code dimension, or below $d_r(C)$, the
   $q$-binomial partition sum $\sum_{j=0}^n A_j^r(C) = \binom{k}{r}_q$, the $1$-dimensional
   relation $A_j(C) = (q - 1) A_j^1(C)$ for $j \ge 1$, injective-map transfer, and invariance
   under monomial equivalence
   (`InformationTheory.subcodeSupportWeightDist_eq_of_isMonomialEquivalent`,
   `InformationTheory.generalizedHammingWeight_eq_of_isMonomialEquivalent`).
2. **$r$-Griesmer bound, defect, almost Griesmer, and distance-optimal codes**: defines
   `InformationTheory.rGriesmerBound`, proves the Griesmer bound for generalized Hamming weights
   `InformationTheory.rGriesmerBound_le_card` ($d_r(C) + \sum_{i=1}^{k-r} \lceil (q - 1) d_r(C) /
   (q^i (q^r - 1)) \rceil \le n$) via hyperplane averaging and residual reduction, defines
   `InformationTheory.rGriesmerDefect`, `InformationTheory.IsRGriesmerCode`,
   `InformationTheory.IsAlmostGriesmerCode`, and `InformationTheory.IsDistanceOptimalCode`, and
   proves distance optimality from Griesmer-bound exceedance and for even-distance / $q$-divisible
   almost Griesmer codes of dimension $\ge 2$.
3. **Generator-matrix column counting (`InformationTheory.colMemSubspaceCount`)**: counts
   generator-matrix columns lying in a dual subspace $W \le \mathbb{F}_q^k$, proving
   $|\mathrm{Supp}(V G)| = n - m_G(V^{\perp})$
   (`InformationTheory.ncard_subcodeSupport_map_vecMulLinear`), the dual-subspace filter formula for
   $A_j^r(C)$, and the maximum-column-intersection formula for $d_r(C)$.

## Main declarations

* `InformationTheory.subcodeSupportWeightDist`, `InformationTheory.subcodeSupportWeightDist_def`,
  `InformationTheory.subcodeSupportWeightDist_eq_card_filter`,
  `InformationTheory.subcodeSupportWeightDist_eq_zero_of_card_lt`,
  `InformationTheory.subcodeSupportWeightDist_eq_zero_of_finrank_lt`,
  `InformationTheory.subcodeSupportWeightDist_eq_zero_of_lt_generalizedHammingWeight`,
  `InformationTheory.sum_subcodeSupportWeightDist`,
  `InformationTheory.weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one`,
  `InformationTheory.subcodeSupportWeightDist_eq_card_submodules_map`,
  `InformationTheory.generalizedHammingWeight_eq_sInf_map`,
  `InformationTheory.subcodeSupportWeightDist_eq_of_isMonomialEquivalent`,
  `InformationTheory.generalizedHammingWeight_eq_of_isMonomialEquivalent`: $r$-SSWD API, sum rule,
  weight distribution link, and monomial-equivalence invariance.
* `InformationTheory.rGriesmerBound`, `InformationTheory.rGriesmerBound_def`,
  `InformationTheory.rGriesmerBound_self`, `InformationTheory.rGriesmerBound_one_eq_griesmerBound`,
  `InformationTheory.rGriesmerBound_le_card`: $r$-Griesmer bound and proof for all linear codes
  over finite fields.
* `InformationTheory.rGriesmerDefect`, `InformationTheory.rGriesmerDefect_def`,
  `InformationTheory.rGriesmerDefect_eq_zero_iff`, `InformationTheory.IsRGriesmerCode`,
  `InformationTheory.isRGriesmerCode_iff`, `InformationTheory.isRGriesmerCode_one_iff`,
  `InformationTheory.IsAlmostGriesmerCode`, `InformationTheory.isAlmostGriesmerCode_iff`,
  `InformationTheory.IsDistanceOptimalCode`,
  `InformationTheory.le_hammingMinDist_of_isDistanceOptimalCode`,
  `InformationTheory.isDistanceOptimalCode_iff_of_card_eq`,
  `InformationTheory.isDistanceOptimalCode_of_isPermutationEquivalent`,
  `InformationTheory.isDistanceOptimalCode_of_lt_griesmerBound_succ`,
  `InformationTheory.isDistanceOptimalCode_of_isAlmostGriesmerCode_of_dvd`: $r$-Griesmer defect,
  $r$-Griesmer and almost Griesmer codes, and distance optimality criteria.
* `InformationTheory.colMemSubspaceCount`, `InformationTheory.colMemSubspaceCount_def`,
  `InformationTheory.colMemSubspaceCount_eq_card_filter`,
  `InformationTheory.colMemSubspaceCount_le_card`, `InformationTheory.colMemSubspaceCount_fromCols`,
  `InformationTheory.colMemSubspaceCount_submatrix_equiv`,
  `InformationTheory.colMemSubspaceCount_submatrix_subtype_add_compl`,
  `InformationTheory.ncard_subcodeSupport_map_vecMulLinear`,
  `InformationTheory.subcodeSupportWeightDist_eq_card_filter_euclideanDual`,
  `InformationTheory.le_generalizedHammingWeight_of_forall_colMemSubspaceCount_le`,
  `InformationTheory.generalizedHammingWeight_eq_of_colMemSubspaceCount_witness`: column-subspace
  counting and dual-subspace formulas for subcode support weights and $r$-GHWs.

## References

* Xu Pan, Hao Chen, Hongwei Liu, Shengwei Liu, *Optimal Few-GHW Linear Codes and Their Subcode
  Support Weight Distributions*, arXiv:2408.10005 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Function Matrix TauCeti

namespace InformationTheory

/-! ### Subcode support weight distributions -/

section SubcodeSupportWeightDist

/-- The $r$-subcode support weight distribution ($r$-SSWD) entry $A_j^r(C)$ of a linear code $C$:
the number of $r$-dimensional subcodes $U \le C$ whose coordinate support has cardinality $j$. -/
noncomputable def subcodeSupportWeightDist {F ι : Type*} [DivisionRing F]
    (C : LinearCode F ι) (r j : ℕ) : ℕ :=
  Nat.card {U : LinearCode F ι //
    U ≤ C ∧ Module.finrank F U = r ∧ (subcodeSupport U).ncard = j}

/-- Defining equation for `subcodeSupportWeightDist`. -/
theorem subcodeSupportWeightDist_def {F ι : Type*} [DivisionRing F]
    (C : LinearCode F ι) (r j : ℕ) :
    subcodeSupportWeightDist C r j =
      Nat.card {U : LinearCode F ι //
        U ≤ C ∧ Module.finrank F U = r ∧ (subcodeSupport U).ncard = j} :=
  rfl

/-- Over a finite division ring and finite coordinate set with decidable equality,
`subcodeSupportWeightDist C r j` equals the cardinality of the corresponding `Finset.filter`. -/
theorem subcodeSupportWeightDist_eq_card_filter {F ι : Type*} [DivisionRing F]
    [Fintype F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) (r j : ℕ)
    [DecidablePred fun U : LinearCode F ι ↦
      U ≤ C ∧ Module.finrank F U = r ∧ (subcodeSupport U).ncard = j] :
    subcodeSupportWeightDist C r j =
      (Finset.univ.filter fun U : LinearCode F ι ↦
        U ≤ C ∧ Module.finrank F U = r ∧ (subcodeSupport U).ncard = j).card :=
  Nat.subtype_card _ fun U ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ U))

/-- No subcode can have coordinate support larger than the ambient length, so
`subcodeSupportWeightDist C r j = 0` whenever `Fintype.card ι < j`. -/
theorem subcodeSupportWeightDist_eq_zero_of_card_lt {F ι : Type*} [DivisionRing F]
    [Fintype ι] (C : LinearCode F ι) {r j : ℕ} (hj : Fintype.card ι < j) :
    subcodeSupportWeightDist C r j = 0 := by
  rw [subcodeSupportWeightDist_def, Nat.card_eq_zero]
  exact .inl ⟨fun U ↦ (Nat.lt_of_le_of_lt
      (ncard_subcodeSupport_le_card U.val) hj).ne U.property.2.2⟩

/-- No subcode of `C` can have dimension exceeding `Module.finrank F C`, so
`subcodeSupportWeightDist C r j = 0` whenever `Module.finrank F C < r`. -/
theorem subcodeSupportWeightDist_eq_zero_of_finrank_lt {F ι : Type*} [DivisionRing F]
    [Finite ι] (C : LinearCode F ι) {r j : ℕ} (hr : Module.finrank F C < r) :
    subcodeSupportWeightDist C r j = 0 := by
  rw [subcodeSupportWeightDist_def, Nat.card_eq_zero]
  refine .inl ⟨fun U ↦ ?_⟩
  have hle : Module.finrank F U.val ≤ Module.finrank F C := Submodule.finrank_mono U.property.1
  omega

/-- By definition of the $r$-th generalized Hamming weight $d_r(C)$, no $r$-dimensional subcode of
$C$ has support cardinality strictly less than $d_r(C)$. -/
theorem subcodeSupportWeightDist_eq_zero_of_lt_generalizedHammingWeight
    {F ι : Type*} [Field F] (C : LinearCode F ι) {r j : ℕ}
    (hj : j < generalizedHammingWeight C r) :
    subcodeSupportWeightDist C r j = 0 := by
  rw [subcodeSupportWeightDist_def, Nat.card_eq_zero]
  refine .inl ⟨fun U ↦ ?_⟩
  have hle := generalizedHammingWeight_le_ncard_subcodeSupport U.property.1 U.property.2.1
  omega

/-- The zero code has `subcodeSupportWeightDist ⊥ r j = 1` when `r = 0 ∧ j = 0`, and `0`
otherwise. -/
@[simp, grind =]
theorem subcodeSupportWeightDist_bot_left {F ι : Type*} [DivisionRing F] (r j : ℕ) :
    subcodeSupportWeightDist (⊥ : LinearCode F ι) r j = if r = 0 ∧ j = 0 then 1 else 0 := by
  rw [subcodeSupportWeightDist_def]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⊥, le_rfl, finrank_bot F _, by simp⟩, fun U ↦ Subtype.ext ?_⟩
    exact le_bot_iff.mp U.property.1
  · rw [Nat.card_eq_zero]
    refine .inl ⟨fun U ↦ h ?_⟩
    have hU : U.val = ⊥ := le_bot_iff.mp U.property.1
    exact ⟨by rw [← U.property.2.1, hU, finrank_bot], by rw [← U.property.2.2, hU]; simp⟩

/-- For `r = 0`, `subcodeSupportWeightDist C 0 j` equals `1` if `j = 0` and `0` otherwise. -/
@[simp, grind =]
theorem subcodeSupportWeightDist_zero_left {F ι : Type*} [DivisionRing F] [Finite ι]
    (C : LinearCode F ι) (j : ℕ) :
    subcodeSupportWeightDist C 0 j = if j = 0 then 1 else 0 := by
  rw [subcodeSupportWeightDist_def]
  split_ifs with hj
  · subst hj
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⊥, bot_le, finrank_bot F _, by simp⟩, fun U ↦ Subtype.ext ?_⟩
    exact Submodule.finrank_eq_zero.mp U.property.2.1
  · rw [Nat.card_eq_zero]
    refine .inl ⟨fun U ↦ hj ?_⟩
    have hU : U.val = ⊥ := Submodule.finrank_eq_zero.mp U.property.2.1
    rw [← U.property.2.2, hU]
    simp

/-- Partitioning $r$-dimensional subcodes of $C$ by support size yields
$\sum_{j=0}^{|\iota|} A_j^r(C) = \binom{\dim_F C}{r}_q$. -/
theorem sum_subcodeSupportWeightDist {F ι : Type*} [DivisionRing F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (r : ℕ) :
    ∑ j ∈ Finset.range (Fintype.card ι + 1), subcodeSupportWeightDist C r j =
      qBinom (Fintype.card F) (Module.finrank F C) r := by
  classical
  simp_rw [subcodeSupportWeightDist_eq_card_filter]
  let S : Finset (LinearCode F ι) :=
    Finset.univ.filter fun U : LinearCode F ι ↦ U ≤ C ∧ Module.finrank F U = r
  have hcard : S.card = qBinom (Fintype.card F) (Module.finrank F C) r :=
    Submodule.card_le_and_finrank_eq C r
  rw [← hcard, Finset.card_eq_sum_card_fiberwise (f := fun U : LinearCode F ι ↦
    (subcodeSupport U).ncard) (t := Finset.range (Fintype.card ι + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card ?_
    ext U
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  · intro U _
    exact Finset.mem_range_succ_iff.mpr (ncard_subcodeSupport_le_card U)

private lemma span_singleton_eq_iff_exists_unit_smul {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {u c : V} (hu0 : u ≠ 0) :
    Submodule.span F ({c} : Set V) = Submodule.span F ({u} : Set V) ↔
      ∃ a : Fˣ, (a : F) • u = c := by
  constructor
  · intro h
    have hc_mem : c ∈ Submodule.span F ({u} : Set V) :=
      h ▸ Submodule.subset_span (Set.mem_singleton c)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hc_mem
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      rw [← ha, Set.singleton_zero, Submodule.span_zero] at h
      have hu_mem : u ∈ (⊥ : Submodule F V) :=
        h.symm ▸ Submodule.subset_span (Set.mem_singleton u)
      exact hu0 ((Submodule.mem_bot F).mp hu_mem)
    exact ⟨Units.mk0 a ha0, ha⟩
  · rintro ⟨a, rfl⟩
    exact Submodule.span_singleton_smul_eq a.isUnit u

/-- For every positive weight $1 \le j$, the Hamming weight distribution $A_j(C)$ equals
$(q - 1) A_j^1(C)$, since each $1$-dimensional subcode of support size $j$ contains exactly
$q - 1$ nonzero codewords of Hamming weight $j$. -/
theorem weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) {j : ℕ} (hj : 1 ≤ j) :
    (C : Set (ι → F)).weightDistribution j =
      (Fintype.card F - 1) * subcodeSupportWeightDist C 1 j := by
  classical
  let Swords : Finset (ι → F) :=
    Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ hammingNorm c = j
  let Ssubs : Finset (LinearCode F ι) :=
    Finset.univ.filter fun U : LinearCode F ι ↦
      U ≤ C ∧ Module.finrank F U = 1 ∧ (subcodeSupport U).ncard = j
  have hw_eq : (C : Set (ι → F)).weightDistribution j = Swords.card := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite (C : Set (ι → F)))]
    congr 1
    ext c
    simp [Swords]
  have hs_eq : subcodeSupportWeightDist C 1 j = Ssubs.card :=
    subcodeSupportWeightDist_eq_card_filter C 1 j
  have hmaps : ∀ c ∈ Swords, Submodule.span F ({c} : Set (ι → F)) ∈ Ssubs := by
    intro c hc
    simp only [Swords, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨hcC, hcw⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [hammingNorm_zero] at hcw
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hcC),
      finrank_span_singleton hc0, ?_⟩
    rw [subcodeSupport_span_singleton, ← hammingNorm_eq_ncard_support, hcw]
  have hfib : ∀ U ∈ Ssubs,
      (Swords.filter fun c ↦ Submodule.span F ({c} : Set (ι → F)) = U).card =
        Fintype.card F - 1 := by
    intro U hU
    simp only [Ssubs, Finset.mem_filter, Finset.mem_univ, true_and] at hU
    rcases hU with ⟨hUC, hUdim, hUsupp⟩
    obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank F U)
    have hv_val : (v : ι → F) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    have hUspan : Submodule.span F ({(v : ι → F)} : Set (ι → F)) = U :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property))
        (by rw [finrank_span_singleton hv_val, hUdim])
    have himg : (Swords.filter fun c ↦ Submodule.span F ({c} : Set (ι → F)) = U) =
        Finset.univ.image (fun a : Fˣ ↦ (a : F) • (v : ι → F)) := by
      ext c
      simp only [Swords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, _⟩, hspan⟩
        exact (span_singleton_eq_iff_exists_unit_smul hv_val).mp (hspan.trans hUspan.symm)
      · rintro ⟨a, rfl⟩
        have hspan : Submodule.span F ({(a : F) • (v : ι → F)} : Set (ι → F)) = U :=
          (span_singleton_eq_iff_exists_unit_smul hv_val).mpr ⟨a, rfl⟩ |>.trans hUspan
        refine ⟨⟨C.smul_mem _ (hUC v.property), ?_⟩, hspan⟩
        rw [hammingNorm_eq_ncard_support, ← subcodeSupport_span_singleton, hspan, hUsupp]
    rw [himg, Finset.card_image_of_injective _ (fun a b hab ↦
      Units.ext (smul_left_injective F hv_val hab)), Finset.card_univ, Fintype.card_units]
  rw [hw_eq, hs_eq, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm]

private def mapSubmoduleEquiv {F κ ι : Type*} [DivisionRing F]
    {C : LinearCode F ι} {φ : (κ → F) →ₗ[F] (ι → F)}
    (hinj : Function.Injective φ) (hC : LinearMap.range φ = C) :
    Submodule F (κ → F) ≃ {U : LinearCode F ι // U ≤ C} where
  toFun W := ⟨W.map φ, LinearMap.map_le_range.trans hC.le⟩
  invFun U := U.val.comap φ
  left_inv W := Submodule.comap_map_eq_of_injective hinj W
  right_inv U := Subtype.ext (Submodule.map_comap_eq_self (U.property.trans hC.symm.le))

private lemma finrank_mapSubmoduleEquiv {F κ ι : Type*} [DivisionRing F]
    {C : LinearCode F ι} {φ : (κ → F) →ₗ[F] (ι → F)}
    (hinj : Function.Injective φ) (hC : LinearMap.range φ = C)
    (W : Submodule F (κ → F)) :
    Module.finrank F (mapSubmoduleEquiv hinj hC W).val = Module.finrank F W :=
  (Submodule.equivMapOfInjective φ hinj W).symm.finrank_eq

/-- Under any injective linear map `φ : (κ → F) →ₗ[F] (ι → F)` with range `C`,
`subcodeSupportWeightDist C r j` counts `r`-dimensional subspaces `W ≤ (κ → F)` whose image
`W.map φ` has support cardinality `j`. -/
theorem subcodeSupportWeightDist_eq_card_submodules_map
    {F κ ι : Type*} [DivisionRing F]
    {C : LinearCode F ι} {φ : (κ → F) →ₗ[F] (ι → F)}
    (hinj : Function.Injective φ) (hC : LinearMap.range φ = C) (r j : ℕ) :
    subcodeSupportWeightDist C r j =
      Nat.card {W : Submodule F (κ → F) //
        Module.finrank F W = r ∧ (subcodeSupport (W.map φ)).ncard = j} := by
  rw [subcodeSupportWeightDist_def]
  let e := mapSubmoduleEquiv hinj hC
  refine (Nat.card_congr ?_).symm
  exact
    { toFun := fun W ↦ ⟨(e W.val).val, (e W.val).property,
        (finrank_mapSubmoduleEquiv hinj hC W.val).trans W.property.1, W.property.2⟩
      invFun := fun U ↦ ⟨e.symm ⟨U.val, U.property.1⟩,
        by
          have h := finrank_mapSubmoduleEquiv hinj hC (e.symm ⟨U.val, U.property.1⟩)
          have heq : (e (e.symm ⟨U.val, U.property.1⟩)).val = U.val :=
            congrArg Subtype.val (e.apply_symm_apply ⟨U.val, U.property.1⟩)
          rw [heq] at h
          exact h.symm.trans U.property.2.1,
        by
          have heq : (e.symm ⟨U.val, U.property.1⟩).map φ = U.val :=
            congrArg Subtype.val (e.apply_symm_apply ⟨U.val, U.property.1⟩)
          rw [heq]
          exact U.property.2.2⟩
      left_inv := fun W ↦ Subtype.ext (e.left_inv W.val)
      right_inv := fun U ↦ Subtype.ext (by simp) }

/-- Under any injective linear map `φ : (κ → F) →ₗ[F] (ι → F)` with range `C`, the $r$-th
generalized Hamming weight $d_r(C)$ is the infimum of `(subcodeSupport (W.map φ)).ncard` over all
$r$-dimensional subspaces `W ≤ (κ → F)`. -/
theorem generalizedHammingWeight_eq_sInf_map
    {F κ ι : Type*} [Field F]
    {C : LinearCode F ι} {φ : (κ → F) →ₗ[F] (ι → F)}
    (hinj : Function.Injective φ) (hC : LinearMap.range φ = C) (r : ℕ) :
    generalizedHammingWeight C r =
      sInf {w : ℕ | ∃ W : Submodule F (κ → F),
        Module.finrank F W = r ∧ (subcodeSupport (W.map φ)).ncard = w} := by
  rw [generalizedHammingWeight_def]
  congr 1
  ext w
  let e := mapSubmoduleEquiv hinj hC
  constructor
  · rintro ⟨U, hUC, hUdim, rfl⟩
    refine ⟨e.symm ⟨U, hUC⟩, ?_, ?_⟩
    · have h := finrank_mapSubmoduleEquiv hinj hC (e.symm ⟨U, hUC⟩)
      have heq : (e (e.symm ⟨U, hUC⟩)).val = U :=
        congrArg Subtype.val (e.apply_symm_apply ⟨U, hUC⟩)
      rw [heq] at h
      exact h.symm.trans hUdim
    · have heq : (e.symm ⟨U, hUC⟩).map φ = U :=
        congrArg Subtype.val (e.apply_symm_apply ⟨U, hUC⟩)
      rw [heq]
  · rintro ⟨W, hWdim, rfl⟩
    exact ⟨(e W).val, (e W).property, (finrank_mapSubmoduleEquiv hinj hC W).trans hWdim, rfl⟩

private lemma ncard_subcodeSupport_map_monomialEquiv {F ι κ : Type*} [Field F]
    (u : ι → Fˣ) (e : ι ≃ κ) (W : LinearCode F ι) :
    (subcodeSupport (W.map (monomialEquiv u e : (ι → F) →ₗ[F] (κ → F)))).ncard =
      (subcodeSupport W).ncard := by
  have hset : subcodeSupport (W.map (monomialEquiv u e : (ι → F) →ₗ[F] (κ → F))) =
      e '' subcodeSupport W := by
    ext k
    simp only [mem_subcodeSupport, Submodule.mem_map, LinearEquiv.coe_toLinearMap, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hxW, rfl⟩, hxk⟩
      rw [monomialEquiv_apply] at hxk
      exact ⟨e.symm k, ⟨x, hxW, right_ne_zero_of_mul hxk⟩, e.apply_symm_apply k⟩
    · rintro ⟨i, ⟨x, hxW, hxi⟩, rfl⟩
      refine ⟨monomialEquiv u e x, ⟨x, hxW, rfl⟩, ?_⟩
      rw [monomialEquiv_apply, e.symm_apply_apply]
      exact mul_ne_zero (Units.ne_zero _) hxi
  rw [hset, Set.ncard_image_of_injective _ e.injective]

/-- Monomially equivalent linear codes have identical subcode support weight distributions. -/
theorem subcodeSupportWeightDist_eq_of_isMonomialEquivalent {F ι κ : Type*} [Field F]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) (r j : ℕ) :
    subcodeSupportWeightDist C r j = subcodeSupportWeightDist D r j := by
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
  let f : (ι → F) ≃ₗ[F] (κ → F) := monomialEquiv u e
  have hmap_symm : ∀ S : Submodule F (κ → F),
      (S.map f.symm.toLinearMap).map f.toLinearMap = S := fun S ↦ by ext x; simp
  have hsymm_map : ∀ S : Submodule F (ι → F),
      (S.map f.toLinearMap).map f.symm.toLinearMap = S := fun S ↦ by ext x; simp
  rw [subcodeSupportWeightDist_def, subcodeSupportWeightDist_def]
  refine Nat.card_congr ?_
  exact
    { toFun := fun U ↦ ⟨U.val.map f.toLinearMap,
        Submodule.map_mono U.property.1,
        (LinearEquiv.finrank_map_eq f U.val).trans U.property.2.1,
        (ncard_subcodeSupport_map_monomialEquiv u e U.val).trans U.property.2.2⟩
      invFun := fun V ↦ ⟨V.val.map f.symm.toLinearMap,
        by
          have hle := Submodule.map_mono (f := f.symm.toLinearMap) V.property.1
          rwa [hsymm_map] at hle,
        (LinearEquiv.finrank_map_eq f.symm V.val).trans V.property.2.1,
        by
          have h1 := ncard_subcodeSupport_map_monomialEquiv u e (V.val.map f.symm.toLinearMap)
          have h2 : (V.val.map f.symm.toLinearMap).map
              (monomialEquiv u e : (ι → F) →ₗ[F] (κ → F)) = V.val := hmap_symm V.val
          rw [h2] at h1
          exact h1.symm.trans V.property.2.2⟩
      left_inv := fun U ↦ Subtype.ext (hsymm_map U.val)
      right_inv := fun V ↦ Subtype.ext (hmap_symm V.val) }

/-- Monomially equivalent linear codes have the same generalized Hamming weight hierarchy. -/
theorem generalizedHammingWeight_eq_of_isMonomialEquivalent {F ι κ : Type*} [Field F]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) (r : ℕ) :
    generalizedHammingWeight C r = generalizedHammingWeight D r := by
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
  let f : (ι → F) ≃ₗ[F] (κ → F) := monomialEquiv u e
  have hmap_symm : ∀ S : Submodule F (κ → F),
      (S.map f.symm.toLinearMap).map f.toLinearMap = S := fun S ↦ by ext x; simp
  have hsymm_map : ∀ S : Submodule F (ι → F),
      (S.map f.toLinearMap).map f.symm.toLinearMap = S := fun S ↦ by ext x; simp
  rw [generalizedHammingWeight_def, generalizedHammingWeight_def]
  congr 1
  ext w
  constructor
  · rintro ⟨U, hUC, hUdim, rfl⟩
    exact ⟨U.map f.toLinearMap, Submodule.map_mono hUC,
      (LinearEquiv.finrank_map_eq f U).trans hUdim,
      ncard_subcodeSupport_map_monomialEquiv u e U⟩
  · rintro ⟨V, hVC, hVdim, rfl⟩
    refine ⟨V.map f.symm.toLinearMap, ?_, (LinearEquiv.finrank_map_eq f.symm V).trans hVdim, ?_⟩
    · have hle := Submodule.map_mono (f := f.symm.toLinearMap) hVC
      rwa [hsymm_map] at hle
    · have h1 := ncard_subcodeSupport_map_monomialEquiv u e (V.map f.symm.toLinearMap)
      have h2 : (V.map f.symm.toLinearMap).map
          (monomialEquiv u e : (ι → F) →ₗ[F] (κ → F)) = V := hmap_symm V
      rw [h2] at h1
      exact h1.symm

end SubcodeSupportWeightDist

/-! ### $r$-Griesmer bound, defect, almost Griesmer, and distance-optimal codes -/

section RGriesmer

/-- The Griesmer length bound for the $r$-th generalized Hamming weight of an $[n, k]_q$ linear
code with $d_r = d$:
$$g_q^{(r)}(k, d) := d + \sum_{i=1}^{k - r} \left\lceil \frac{(q - 1) d}{q^i (q^r - 1)}
\right\rceil.$$ -/
def rGriesmerBound (q k r d : ℕ) : ℕ :=
  d + ∑ i ∈ Finset.Icc 1 (k - r), ((q - 1) * d) ⌈/⌉ (q ^ i * (q ^ r - 1))

/-- Defining equation for `rGriesmerBound`. -/
theorem rGriesmerBound_def (q k r d : ℕ) :
    rGriesmerBound q k r d =
      d + ∑ i ∈ Finset.Icc 1 (k - r), ((q - 1) * d) ⌈/⌉ (q ^ i * (q ^ r - 1)) :=
  rfl

/-- Whenever `k ≤ r`, the sum in `rGriesmerBound q k r d` is empty and
`rGriesmerBound q k r d = d`. -/
theorem rGriesmerBound_self {q k r d : ℕ} (h : k ≤ r) :
    rGriesmerBound q k r d = d := by
  rw [rGriesmerBound_def, Nat.sub_eq_zero_of_le h, Finset.Icc_eq_empty_of_lt (by omega),
    Finset.sum_empty, add_zero]

/-- Diagonal evaluation `rGriesmerBound q r r d = d`. -/
@[simp, grind =]
theorem rGriesmerBound_self_diag (q r d : ℕ) :
    rGriesmerBound q r r d = d :=
  rGriesmerBound_self le_rfl

/-- For `d = 0`, `rGriesmerBound q k r 0 = 0`. -/
@[simp, grind =]
theorem rGriesmerBound_zero_right (q k r : ℕ) :
    rGriesmerBound q k r 0 = 0 := by
  rw [rGriesmerBound_def, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mul_zero, zero_ceilDiv]

private lemma ceilDiv_ceilDiv_nat (a b c : ℕ) :
    (a ⌈/⌉ b) ⌈/⌉ c = a ⌈/⌉ (b * c) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · apply le_antisymm
      · rw [ceilDiv_le_iff_le_mul hc, ceilDiv_le_iff_le_mul hb, ← mul_assoc]
        exact (ceilDiv_le_iff_le_mul (Nat.mul_pos hb hc)).mp le_rfl
      · rw [ceilDiv_le_iff_le_mul (Nat.mul_pos hb hc), mul_assoc]
        exact ((ceilDiv_le_iff_le_mul hb).mp le_rfl).trans
          (Nat.mul_le_mul_left b ((ceilDiv_le_iff_le_mul hc).mp le_rfl))

private lemma mul_ceilDiv_self_cancel (a b : ℕ) (ha : 0 < a) :
    (a * b) ⌈/⌉ a = b := by
  apply le_antisymm
  · rw [ceilDiv_le_iff_le_mul ha]
  · by_contra hlt
    push Not at hlt
    have h1 : (a * b) ⌈/⌉ a ≤ b - 1 := Nat.le_pred_of_lt hlt
    rw [ceilDiv_le_iff_le_mul ha] at h1
    have hlt2 : a * (b - 1) < a * b := Nat.mul_lt_mul_of_pos_left (by omega) ha
    omega

/-- For `r = 1`, `1 ≤ k`, and `2 ≤ q`, `rGriesmerBound q k 1 d` coincides with the classical
Griesmer bound `griesmerBound q k d`. -/
theorem rGriesmerBound_one_eq_griesmerBound
    {q k d : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) :
    rGriesmerBound q k 1 d = griesmerBound q k d := by
  rw [rGriesmerBound_def, griesmerBound_def]
  have hq1 : 0 < q - 1 := by omega
  have hterm : ∀ i : ℕ,
      ((q - 1) * d) ⌈/⌉ (q ^ i * (q ^ 1 - 1)) = (d + q ^ i - 1) / q ^ i := by
    intro i
    rw [pow_one, mul_comm (q ^ i) (q - 1), ← ceilDiv_ceilDiv_nat,
      mul_ceilDiv_self_cancel (q - 1) d hq1, Nat.ceilDiv_eq_add_pred_div]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [add_tsub_cancel_right, Finset.sum_range_succ']
  have h0 : (d + q ^ 0 - 1) / q ^ 0 = d := by simp
  rw [h0, add_comm, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

private lemma card_hyperplanes_sub_one_mul_sub_one {F W : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W] {r : ℕ} (hW : Module.finrank F W = r + 1) :
    ((Finset.univ.filter fun H : Submodule F W ↦ Module.finrank F H = r).card - 1) *
      (Fintype.card F - 1) = Fintype.card F * (Fintype.card F ^ r - 1) := by
  classical
  set q := Fintype.card F
  rw [Submodule.card_finrank_eq (F := F) (V := W) r, hW]
  change (qBinom q (r + 1) r - 1) * (q - 1) = q * (q ^ r - 1)
  rw [← qBinom_symm q (by omega : r ≤ r + 1), show r + 1 - r = 1 by omega, qBinom_one_right,
    Finset.sum_range_succ']
  simp only [pow_zero]
  have hsum : ∑ x ∈ Finset.range r, q ^ (x + 1) = q * qBinom q r 1 := by
    rw [qBinom_one_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pow_succ']
  rw [hsum, Nat.add_sub_cancel, mul_assoc, qBinom_one_right_mul_sub_one]

/-- **The $r$-Griesmer Bound**: for any linear code $C$ over a finite field $\mathbb{F}_q$ and
any $1 \le r \le \dim_F C$,
$$d_r(C) + \sum_{i=1}^{\dim_F C - r} \left\lceil \frac{(q - 1) d_r(C)}{q^i (q^r - 1)}
\right\rceil \le |\iota|.$$ -/
theorem rGriesmerBound_le_card {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    {C : LinearCode F ι} {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ Module.finrank F C) :
    rGriesmerBound (Fintype.card F) (Module.finrank F C) r (generalizedHammingWeight C r) ≤
      Fintype.card ι := by
  classical
  set q := Fintype.card F
  set k := Module.finrank F C
  set dr := generalizedHammingWeight C r
  rcases eq_or_lt_of_le hrk with rfl | hr_lt
  · rw [rGriesmerBound_self le_rfl]
    exact generalizedHammingWeight_le_card C le_rfl
  · obtain ⟨U, hUC, hUdim, hUsupp⟩ := exists_subcode_ncard_subcodeSupport_eq C hrk
    set S : Set ι := subcodeSupport U
    have hshorten_le : Module.finrank F (shorten C S) ≤ r := by
      by_contra hgt
      push Not at hgt
      obtain ⟨D, hDC, hDdim, hDS⟩ :=
        exists_subcode_finrank_eq_and_subcodeSupport_subset (C := C) (S := S)
          (by omega : r + 1 ≤ Module.finrank F (shorten C S))
      have hlt := generalizedHammingWeight_lt_succ C (by omega : r + 1 ≤ Module.finrank F C)
      have h1 := generalizedHammingWeight_le_ncard_subcodeSupport hDC hDdim
      have h2 := Set.ncard_le_ncard hDS
      omega
    have hshorten_ge : r ≤ Module.finrank F (shorten C S) := by
      have hle : Module.finrank F U ≤ Module.finrank F (shorten C S) :=
        finrank_le_finrank_shorten_of_subcodeSupport_subset (C := C) (D := U) (S := S) hUC le_rfl
      omega
    have hshorten_eq : Module.finrank F (shorten C S) = r := le_antisymm hshorten_le hshorten_ge
    set C' : LinearCode F ↥Sᶜ := puncture C Sᶜ
    have hC'dim : Module.finrank F C' = k - r := by
      have hrn := finrank_shorten_add_finrank_puncture_compl C S
      rw [hshorten_eq] at hrn
      change r + Module.finrank F C' = k at hrn
      omega
    have hC'_ne : C' ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hC'dim
      omega
    have hC'_add : C'.toAddSubgroup ≠ ⊥ := fun h ↦ hC'_ne (Submodule.toAddSubgroup_injective h)
    obtain ⟨c', hc', hc'0, hc'w⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC'_add
    rw [Submodule.coe_toAddSubgroup] at hc'w
    set d' := (C' : Set (↥Sᶜ → F)).hammingMinDist
    obtain ⟨c, hcC, hcc'⟩ := mem_puncture.mp hc'
    have hcU : c ∉ U := by
      intro hc_in
      apply hc'0
      funext j
      rw [← hcc' j]
      by_contra hcj
      exact j.property (mem_subcodeSupport.mpr ⟨c, hc_in, hcj⟩)
    set W : LinearCode F ι := U ⊔ Submodule.span F ({c} : Set (ι → F))
    have hWC : W ≤ C := sup_le hUC (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hcC))
    have hWdim : Module.finrank F W = r + 1 := by
      rw [Submodule.finrank_sup_span_singleton hcU, hUdim]
    have hWsupp : (subcodeSupport W).ncard = dr + d' := by
      have hsup : subcodeSupport W = S ∪ Function.support c := by
        rw [subcodeSupport_sup, subcodeSupport_span_singleton]
      have hdiff_eq : S ∪ Function.support c = S ∪ (Function.support c \ S) :=
        Set.union_sdiff_self.symm
      have hdisj : Disjoint S (Function.support c \ S) := disjoint_sdiff_self_right
      have hbij : (Function.support c \ S).ncard = d' := by
        rw [← hc'w, hammingNorm_eq_ncard_support]
        refine (Set.ncard_congr (fun j _ ↦ j.val) ?_ ?_ ?_).symm
        · intro j hj
          rw [Function.mem_support] at hj
          exact ⟨by rw [Function.mem_support, hcc' j]; exact hj, j.property⟩
        · intro j₁ _ j₂ _ h
          exact Subtype.ext h
        · rintro i ⟨hi_supp, hiS⟩
          refine ⟨⟨i, hiS⟩, ?_, rfl⟩
          rw [Function.mem_support, ← hcc' ⟨i, hiS⟩]
          exact hi_supp
      rw [hsup, hdiff_eq, Set.ncard_union_eq hdisj (Set.toFinite S) (Set.toFinite _),
        hUsupp, hbij]
    let ℋ : Finset (Submodule F W) :=
      Finset.univ.filter fun H : Submodule F W ↦ Module.finrank F H = r
    have hℋ_le : ∀ H ∈ ℋ, dr ≤ (subcodeSupport (H.map W.subtype)).ncard := by
      intro H hH
      rw [Finset.mem_filter] at hH
      refine generalizedHammingWeight_le_ncard_subcodeSupport
        ((Submodule.map_subtype_le W H).trans hWC) ?_
      rw [Submodule.finrank_map_subtype_eq, hH.2]
    let T : Finset ι := (subcodeSupport W).toFinset
    have hTcard : T.card = dr + d' := by
      rw [← Set.ncard_eq_toFinset_card', hWsupp]
    have hfiber : ∀ i ∈ T,
        (ℋ.filter fun H : Submodule F W ↦ i ∈ subcodeSupport (H.map W.subtype)).card =
          ℋ.card - 1 := by
      intro i hi
      have hiW : i ∈ subcodeSupport W := Set.mem_toFinset.mp hi
      obtain ⟨w₀, hw₀W, hw₀i⟩ := mem_subcodeSupport.mp hiW
      let ev : W →ₗ[F] F := (LinearMap.proj i).comp W.subtype
      have hrange : LinearMap.range ev = ⊤ := eq_top_iff.mpr fun a _ ↦
        ⟨(a / w₀ i) • ⟨w₀, hw₀W⟩, by simp [ev, div_mul_cancel₀ a hw₀i]⟩
      have hker_dim : Module.finrank F (LinearMap.ker ev) = r := by
        have hrn := ev.finrank_range_add_finrank_ker
        rw [hrange, finrank_top, Module.finrank_self, hWdim] at hrn
        omega
      have hiff_ker : ∀ H : Submodule F W,
          H ∈ ℋ → (i ∉ subcodeSupport (H.map W.subtype) ↔ H = LinearMap.ker ev) := by
        intro H hH
        rw [Finset.mem_filter] at hH
        have hsub_iff : i ∉ subcodeSupport (H.map W.subtype) ↔ H ≤ LinearMap.ker ev := by
          rw [mem_subcodeSupport]
          push Not
          exact ⟨fun h w hw ↦ by simpa [ev] using h (w : ι → F) ⟨w, hw, rfl⟩,
            fun h _ ⟨w, hw, hwx⟩ ↦ by rw [← hwx]; exact h hw⟩
        rw [hsub_iff]
        exact ⟨fun hle ↦ Submodule.eq_of_le_of_finrank_eq hle (hH.2.trans hker_dim.symm),
          fun heq ↦ heq.le⟩
      have hnot_eq : (ℋ.filter fun H : Submodule F W ↦
          i ∉ subcodeSupport (H.map W.subtype)) = {LinearMap.ker ev} := by
        ext H
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hH, hnot⟩
          exact (hiff_ker H hH).mp hnot
        · rintro rfl
          have hmem : LinearMap.ker ev ∈ ℋ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker_dim⟩
          exact ⟨hmem, (hiff_ker _ hmem).mpr rfl⟩
      have hpart := Finset.card_filter_add_card_filter_not (s := ℋ)
        (p := fun H : Submodule F W ↦ i ∈ subcodeSupport (H.map W.subtype))
      have hnot_card : (ℋ.filter fun H : Submodule F W ↦
          ¬ i ∈ subcodeSupport (H.map W.subtype)).card = 1 := by
        rw [hnot_eq, Finset.card_singleton]
      omega
    have hsum_eq : ∑ H ∈ ℋ, (subcodeSupport (H.map W.subtype)).ncard =
        (dr + d') * (ℋ.card - 1) := by
      have hterm : ∀ H ∈ ℋ, (subcodeSupport (H.map W.subtype)).ncard =
          ∑ i ∈ T, if i ∈ subcodeSupport (H.map W.subtype) then 1 else 0 := by
        intro H _
        have hsub : subcodeSupport (H.map W.subtype) ⊆ subcodeSupport W :=
          subcodeSupport_mono (Submodule.map_subtype_le W H)
        rw [← Finset.card_filter, ← Set.ncard_coe_finset]
        refine Set.ncard_congr (fun i _ ↦ i)
          (fun i hi ↦ Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (hsub hi), hi⟩))
          (fun _ _ _ _ h ↦ h)
          (fun i hi ↦ ⟨i, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2, rfl⟩)
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hinner : ∀ i ∈ T,
          (∑ H ∈ ℋ, if i ∈ subcodeSupport (H.map W.subtype) then 1 else 0) = ℋ.card - 1 := by
        intro i hi
        rw [← Finset.card_filter, hfiber i hi]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hTcard]
    have havg : ℋ.card * dr ≤ (dr + d') * (ℋ.card - 1) := by
      calc
        ℋ.card * dr = ∑ _H ∈ ℋ, dr := by simp
        _ ≤ ∑ H ∈ ℋ, (subcodeSupport (H.map W.subtype)).ncard := Finset.sum_le_sum hℋ_le
        _ = (dr + d') * (ℋ.card - 1) := hsum_eq
    have hℋ_pos : 1 ≤ ℋ.card := by
      obtain ⟨H₀, -, hH₀⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F W)
        (by rw [finrank_top, hWdim]; omega : r ≤ Module.finrank F (⊤ : Submodule F W))
      exact Finset.card_pos.mpr ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₀⟩⟩
    have hdr_le_mul : dr ≤ d' * (ℋ.card - 1) := by
      have h1 : (ℋ.card - 1) * dr + dr ≤ (ℋ.card - 1) * dr + d' * (ℋ.card - 1) := by
        calc
          (ℋ.card - 1) * dr + dr = (ℋ.card - 1 + 1) * dr := by ring
          _ = ℋ.card * dr := by rw [Nat.sub_add_cancel hℋ_pos]
          _ ≤ (dr + d') * (ℋ.card - 1) := havg
          _ = (ℋ.card - 1) * dr + d' * (ℋ.card - 1) := by ring
      omega
    have hq1 : 2 ≤ q := Fintype.one_lt_card
    have hmul_le : (q - 1) * dr ≤ (q * (q ^ r - 1)) * d' := by
      calc
        (q - 1) * dr ≤ (q - 1) * (d' * (ℋ.card - 1)) := Nat.mul_le_mul_left _ hdr_le_mul
        _ = d' * ((ℋ.card - 1) * (q - 1)) := by ring
        _ = d' * (q * (q ^ r - 1)) := by
          rw [card_hyperplanes_sub_one_mul_sub_one hWdim]
        _ = (q * (q ^ r - 1)) * d' := mul_comm _ _
    have hqr_pos : 0 < q * (q ^ r - 1) := by
      have hpow : 1 < q ^ r := Nat.one_lt_pow (by omega : r ≠ 0) hq1
      exact Nat.mul_pos (by omega) (by omega)
    have hd'_ge : ((q - 1) * dr) ⌈/⌉ (q * (q ^ r - 1)) ≤ d' :=
      (ceilDiv_le_iff_le_mul hqr_pos).mpr hmul_le
    have hgries := griesmerBound_le_card (C := C') hC'_ne
    have hcard_compl : Fintype.card ↥Sᶜ = Fintype.card ι - dr := by
      have hsum := Set.ncard_add_ncard_compl S
      rw [Nat.card_eq_fintype_card, hUsupp, Set.ncard_eq_toFinset_card', Set.toFinset_card] at hsum
      omega
    rw [hC'dim, hcard_compl] at hgries
    change griesmerBound q (k - r) d' ≤ Fintype.card ι - dr at hgries
    have hsum_le : ∑ i ∈ Finset.Icc 1 (k - r), ((q - 1) * dr) ⌈/⌉ (q ^ i * (q ^ r - 1)) ≤
        griesmerBound q (k - r) d' := by
      rw [griesmerBound_def, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Nat.add_comm 1 j, pow_succ', mul_assoc, mul_comm (q ^ j) (q ^ r - 1), ← mul_assoc,
        ← ceilDiv_ceilDiv_nat, ← Nat.ceilDiv_eq_add_pred_div]
      have hq_pow : 0 < q ^ j := Nat.pow_pos (by omega)
      rw [ceilDiv_le_iff_le_mul hq_pow]
      exact hd'_ge.trans ((ceilDiv_le_iff_le_mul hq_pow).mp le_rfl)
    have hdr_le_n : dr ≤ Fintype.card ι := generalizedHammingWeight_le_card C hrk
    rw [rGriesmerBound_def]
    omega

/-- The $r$-Griesmer defect $\delta_r(C) := |\iota| - g_q^{(r)}(\dim_F C, d_r(C))$ of a linear code
$C \le (\iota \to F)$ over a finite field $F$. -/
noncomputable def rGriesmerDefect {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (r : ℕ) : ℕ :=
  Fintype.card ι -
    rGriesmerBound (Fintype.card F) (Module.finrank F C) r (generalizedHammingWeight C r)

/-- Defining equation for `rGriesmerDefect`. -/
theorem rGriesmerDefect_def {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (r : ℕ) :
    rGriesmerDefect C r =
      Fintype.card ι -
        rGriesmerBound (Fintype.card F) (Module.finrank F C) r (generalizedHammingWeight C r) :=
  rfl

/-- For `1 ≤ r ≤ Module.finrank F C`, `rGriesmerDefect C r = 0` iff `C` attains the $r$-Griesmer
bound with equality. -/
theorem rGriesmerDefect_eq_zero_iff {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    {C : LinearCode F ι} {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ Module.finrank F C) :
    rGriesmerDefect C r = 0 ↔
      rGriesmerBound (Fintype.card F) (Module.finrank F C) r (generalizedHammingWeight C r) =
        Fintype.card ι := by
  have hle := rGriesmerBound_le_card hr1 hrk
  rw [rGriesmerDefect_def]
  omega

/-- A linear code $C$ over a finite field is an *$r$-Griesmer code* if $1 \le r \le \dim_F C$,
$\delta_r(C) = 0$, and $\delta_j(C) \neq 0$ for all $1 \le j < r$. -/
def IsRGriesmerCode {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (r : ℕ) : Prop :=
  1 ≤ r ∧ r ≤ Module.finrank F C ∧ rGriesmerDefect C r = 0 ∧
    ∀ j, 1 ≤ j → j < r → rGriesmerDefect C j ≠ 0

/-- Defining equation for `IsRGriesmerCode`. -/
theorem isRGriesmerCode_def {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (r : ℕ) :
    IsRGriesmerCode C r =
      (1 ≤ r ∧ r ≤ Module.finrank F C ∧ rGriesmerDefect C r = 0 ∧
        ∀ j, 1 ≤ j → j < r → rGriesmerDefect C j ≠ 0) :=
  rfl

/-- Unfolding characterization of `IsRGriesmerCode`. -/
@[simp, grind =]
theorem isRGriesmerCode_iff {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (r : ℕ) :
    IsRGriesmerCode C r ↔
      1 ≤ r ∧ r ≤ Module.finrank F C ∧ rGriesmerDefect C r = 0 ∧
        ∀ j, 1 ≤ j → j < r → rGriesmerDefect C j ≠ 0 :=
  Iff.rfl

/-- A linear code $C$ is a $1$-Griesmer code if and only if $C \neq \perp$ and $C$ attains the
classical Griesmer bound with equality. -/
theorem isRGriesmerCode_one_iff {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : LinearCode F ι) :
    IsRGriesmerCode C 1 ↔
      C ≠ ⊥ ∧
        griesmerBound (Fintype.card F) (Module.finrank F C)
          (C : Set (ι → F)).hammingMinDist = Fintype.card ι := by
  rw [isRGriesmerCode_iff]
  have hne_iff : 1 ≤ Module.finrank F C ↔ C ≠ ⊥ := by
    rw [← not_iff_not, not_le, Nat.lt_one_iff, not_not]
    exact Submodule.finrank_eq_zero
  constructor
  · rintro ⟨_, hk1, hdef, _⟩
    have hC : C ≠ ⊥ := hne_iff.mp hk1
    rw [rGriesmerDefect_eq_zero_iff le_rfl hk1,
      rGriesmerBound_one_eq_griesmerBound hk1 Fintype.one_lt_card,
      generalizedHammingWeight_one_eq_hammingMinDist hC] at hdef
    exact ⟨hC, hdef⟩
  · rintro ⟨hC, hg⟩
    have hk1 : 1 ≤ Module.finrank F C := hne_iff.mpr hC
    refine ⟨le_rfl, hk1, ?_, fun j hj1 hjlt ↦ by omega⟩
    rw [rGriesmerDefect_eq_zero_iff le_rfl hk1,
      rGriesmerBound_one_eq_griesmerBound hk1 Fintype.one_lt_card,
      generalizedHammingWeight_one_eq_hammingMinDist hC]
    exact hg

/-- A linear code $C$ over a finite field is an *almost Griesmer code* if $\dim_F C \ge 1$ and
$\delta_1(C) = 1$. -/
def IsAlmostGriesmerCode {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) : Prop :=
  1 ≤ Module.finrank F C ∧ rGriesmerDefect C 1 = 1

/-- Defining equation for `IsAlmostGriesmerCode`. -/
theorem isAlmostGriesmerCode_def {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) :
    IsAlmostGriesmerCode C = (1 ≤ Module.finrank F C ∧ rGriesmerDefect C 1 = 1) :=
  rfl

/-- Unfolding characterization of `IsAlmostGriesmerCode`. -/
@[simp, grind =]
theorem isAlmostGriesmerCode_iff {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) :
    IsAlmostGriesmerCode C ↔ 1 ≤ Module.finrank F C ∧ rGriesmerDefect C 1 = 1 :=
  Iff.rfl

/-- Equivalent characterization of `IsAlmostGriesmerCode` in terms of `griesmerBound`:
$C \neq \perp$ and $g_q(\dim_F C, d_{\min}(C)) + 1 = |\iota|$. -/
theorem isAlmostGriesmerCode_iff_griesmerBound {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] (C : LinearCode F ι) :
    IsAlmostGriesmerCode C ↔
      C ≠ ⊥ ∧
        griesmerBound (Fintype.card F) (Module.finrank F C)
          (C : Set (ι → F)).hammingMinDist + 1 = Fintype.card ι := by
  rw [isAlmostGriesmerCode_iff, rGriesmerDefect_def]
  have hne_iff : 1 ≤ Module.finrank F C ↔ C ≠ ⊥ := by
    rw [← not_iff_not, not_le, Nat.lt_one_iff, not_not]
    exact Submodule.finrank_eq_zero
  constructor
  · rintro ⟨hk1, hdef⟩
    have hC : C ≠ ⊥ := hne_iff.mp hk1
    have hle := rGriesmerBound_le_card le_rfl hk1
    rw [rGriesmerBound_one_eq_griesmerBound hk1 Fintype.one_lt_card,
      generalizedHammingWeight_one_eq_hammingMinDist hC] at hle hdef
    exact ⟨hC, by omega⟩
  · rintro ⟨hC, hg⟩
    have hk1 : 1 ≤ Module.finrank F C := hne_iff.mpr hC
    refine ⟨hk1, ?_⟩
    rw [rGriesmerBound_one_eq_griesmerBound hk1 Fintype.one_lt_card,
      generalizedHammingWeight_one_eq_hammingMinDist hC]
    omega

/-- A linear code $C \le (\iota \to F)$ is *distance-optimal* if no linear code
$C' \le (\iota \to F)$ of the same dimension over $F$ has strictly larger minimum Hamming distance
(equivalently, by permutation equivalence, no linear code on any finite coordinate type $\kappa$
with $|\kappa| = |\iota|$ and $\dim_F C' = \dim_F C$ has strictly larger minimum Hamming distance;
see `isDistanceOptimalCode_iff_of_card_eq`). -/
def IsDistanceOptimalCode {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) : Prop :=
  ∀ C' : LinearCode F ι, Module.finrank F C' = Module.finrank F C →
    (C' : Set (ι → F)).hammingMinDist ≤ (C : Set (ι → F)).hammingMinDist

/-- Defining equation for `IsDistanceOptimalCode`. -/
theorem isDistanceOptimalCode_def {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] (C : LinearCode F ι) :
    IsDistanceOptimalCode C =
      (∀ C' : LinearCode F ι, Module.finrank F C' = Module.finrank F C →
        (C' : Set (ι → F)).hammingMinDist ≤ (C : Set (ι → F)).hammingMinDist) :=
  rfl

private lemma exists_permutationEquivalent_of_card_eq {F ι κ : Type*} [Field F]
    [Fintype ι] [Fintype κ] (hcard : Fintype.card κ = Fintype.card ι) (C : LinearCode F κ) :
    ∃ D : LinearCode F ι, IsPermutationEquivalent C D := by
  let e := Fintype.equivOfCardEq hcard
  exact ⟨C.map (LinearEquiv.funCongrLeft F F e.symm : (κ → F) →ₗ[F] (ι → F)),
    isPermutationEquivalent_iff.mpr ⟨e, rfl⟩⟩

/-- Universe-polymorphic comparison property of a distance-optimal code across any finite
coordinate type `κ` of the same cardinality `Fintype.card κ = Fintype.card ι`. -/
theorem le_hammingMinDist_of_isDistanceOptimalCode {F ι κ : Type*} [Field F]
    [DecidableEq F] [Fintype ι] [Fintype κ] {C : LinearCode F ι}
    (hopt : IsDistanceOptimalCode C) (hcard : Fintype.card κ = Fintype.card ι)
    (C' : LinearCode F κ) (hdim : Module.finrank F C' = Module.finrank F C) :
    (C' : Set (κ → F)).hammingMinDist ≤ (C : Set (ι → F)).hammingMinDist := by
  obtain ⟨D, hperm⟩ := exists_permutationEquivalent_of_card_eq hcard C'
  rw [hperm.hammingMinDist_eq]
  exact hopt D (hperm.finrank_eq.symm.trans hdim)

/-- Universe-polymorphic characterization of `IsDistanceOptimalCode` against all linear codes on
any finite coordinate type `κ` of the same cardinality `Fintype.card κ = Fintype.card ι`. -/
theorem isDistanceOptimalCode_iff_of_card_eq {F ι κ : Type*} [Field F]
    [DecidableEq F] [Fintype ι] [Fintype κ] {C : LinearCode F ι}
    (hcard : Fintype.card κ = Fintype.card ι) :
    IsDistanceOptimalCode C ↔
      ∀ C' : LinearCode F κ, Module.finrank F C' = Module.finrank F C →
        (C' : Set (κ → F)).hammingMinDist ≤ (C : Set (ι → F)).hammingMinDist := by
  constructor
  · exact fun hopt C' hdim ↦ le_hammingMinDist_of_isDistanceOptimalCode hopt hcard C' hdim
  · intro h C' hdim
    obtain ⟨D, hperm⟩ := exists_permutationEquivalent_of_card_eq hcard.symm C'
    rw [hperm.hammingMinDist_eq]
    exact h D (hperm.finrank_eq.symm.trans hdim)

/-- Permutation equivalence preserves `IsDistanceOptimalCode` across arbitrary universes. -/
theorem isDistanceOptimalCode_of_isPermutationEquivalent {F ι κ : Type*} [Field F]
    [DecidableEq F] [Fintype ι] [Fintype κ] {C : LinearCode F ι} {D : LinearCode F κ}
    (h : IsPermutationEquivalent C D) (hopt : IsDistanceOptimalCode C) :
    IsDistanceOptimalCode D := by
  have hcard : Fintype.card κ = Fintype.card ι := by
    obtain ⟨e, -⟩ := isPermutationEquivalent_iff.mp h
    exact (Fintype.card_congr e).symm
  intro D' hdim
  rw [← h.hammingMinDist_eq]
  exact le_hammingMinDist_of_isDistanceOptimalCode hopt hcard D' (hdim.trans h.finrank_eq.symm)

/-- Any linear code whose length is strictly smaller than `griesmerBound q k (d + 1)` is
distance-optimal. -/
theorem isDistanceOptimalCode_of_lt_griesmerBound_succ {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    (hlt : Fintype.card ι <
      griesmerBound (Fintype.card F) (Module.finrank F C)
        ((C : Set (ι → F)).hammingMinDist + 1)) :
    IsDistanceOptimalCode C := by
  intro C' hdim
  rcases Nat.eq_zero_or_pos (Module.finrank F C) with hk0 | hkpos
  · rw [hk0, griesmerBound_zero_middle] at hlt
    omega
  · have hC'ne : C' ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      omega
    have hg := griesmerBound_le_card (ι := ι) hC'ne
    rw [hdim] at hg
    by_contra hbad
    push Not at hbad
    have hmono := griesmerBound_mono_right
      (by omega : (C : Set (ι → F)).hammingMinDist + 1 ≤ (C' : Set (ι → F)).hammingMinDist)
      (Fintype.card F) (Module.finrank F C)
    omega

/-- Every almost Griesmer code of dimension at least `2` whose minimum distance is divisible by
`Fintype.card F` is distance-optimal. -/
theorem isDistanceOptimalCode_of_isAlmostGriesmerCode_of_dvd {F ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    (hAG : IsAlmostGriesmerCode C) (hk2 : 2 ≤ Module.finrank F C)
    (hdvd : Fintype.card F ∣ (C : Set (ι → F)).hammingMinDist) :
    IsDistanceOptimalCode C := by
  rcases (isAlmostGriesmerCode_iff_griesmerBound C).mp hAG with ⟨_, hg⟩
  set q := Fintype.card F
  set k := Module.finrank F C
  set d := (C : Set (ι → F)).hammingMinDist
  have hq_pos : 0 < q := Fintype.card_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk2
  obtain ⟨t, ht⟩ := hdvd
  have hstep : griesmerBound q (m + 2) d + 2 ≤ griesmerBound q (m + 2) (d + 1) := by
    rw [griesmerBound_def, griesmerBound_def]
    have hsplit : ∀ x : ℕ,
        ∑ j ∈ Finset.range (m + 2), (x + q ^ j - 1) / q ^ j =
          ((x + q ^ 0 - 1) / q ^ 0 + (x + q ^ 1 - 1) / q ^ 1) +
            ∑ j ∈ Finset.range m, (x + q ^ (j + 2) - 1) / q ^ (j + 2) := by
      intro x
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp [add_assoc, add_comm, add_left_comm]
    rw [hsplit d, hsplit (d + 1)]
    have h0_d : (d + q ^ 0 - 1) / q ^ 0 = d := by simp
    have h0_d1 : (d + 1 + q ^ 0 - 1) / q ^ 0 = d + 1 := by simp
    have h1_d : (d + q ^ 1 - 1) / q ^ 1 = t := by
      rw [pow_one, ht, show q * t + q - 1 = (q - 1) + q * t by omega,
        Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt (by omega), zero_add]
    have h1_d1 : (d + 1 + q ^ 1 - 1) / q ^ 1 = t + 1 := by
      have hnum : d + 1 + q ^ 1 - 1 = q * (t + 1) := by
        rw [pow_one, ht, mul_add, mul_one]
        omega
      rw [hnum, pow_one, Nat.mul_div_cancel_left _ hq_pos]
    have hrest : ∑ j ∈ Finset.range m, (d + q ^ (j + 2) - 1) / q ^ (j + 2) ≤
        ∑ j ∈ Finset.range m, (d + 1 + q ^ (j + 2) - 1) / q ^ (j + 2) :=
      Finset.sum_le_sum fun j _ ↦ Nat.div_le_div_right (by omega)
    omega
  rw [hm] at hg
  have hlt : Fintype.card ι < griesmerBound q (m + 2) (d + 1) := by omega
  rw [← hm] at hlt
  exact isDistanceOptimalCode_of_lt_griesmerBound_succ hlt

end RGriesmer

/-! ### Generator-matrix column counting -/

section ColumnCounting

/-- The number of columns of a matrix `G : Matrix κ ι F` lying in a subspace
`V : Submodule F (κ → F)`. -/
noncomputable def colMemSubspaceCount {F κ ι : Type*} [Semiring F]
    (G : Matrix κ ι F) (V : Submodule F (κ → F)) : ℕ :=
  Nat.card {i : ι // G.col i ∈ V}

/-- Defining equation for `colMemSubspaceCount`. -/
theorem colMemSubspaceCount_def {F κ ι : Type*} [Semiring F]
    (G : Matrix κ ι F) (V : Submodule F (κ → F)) :
    colMemSubspaceCount G V = Nat.card {i : ι // G.col i ∈ V} :=
  rfl

/-- All columns of `G` belong to `⊤`, so `colMemSubspaceCount G ⊤ = Fintype.card ι`. -/
@[simp, grind =]
theorem colMemSubspaceCount_top {F κ ι : Type*} [Semiring F] [Fintype ι]
    (G : Matrix κ ι F) :
    colMemSubspaceCount G (⊤ : Submodule F (κ → F)) = Fintype.card ι := by
  rw [colMemSubspaceCount_def]
  simp

/-- Finite-filter expression for `colMemSubspaceCount G V`. -/
theorem colMemSubspaceCount_eq_card_filter {F κ ι : Type*} [Semiring F] [Fintype ι]
    (G : Matrix κ ι F) (V : Submodule F (κ → F)) [DecidablePred (· ∈ V)] :
    colMemSubspaceCount G V = (Finset.univ.filter fun i : ι ↦ G.col i ∈ V).card :=
  Nat.subtype_card _ fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- `colMemSubspaceCount G V` is at most the number of columns `Fintype.card ι`. -/
theorem colMemSubspaceCount_le_card {F κ ι : Type*} [Semiring F] [Fintype ι]
    (G : Matrix κ ι F) (V : Submodule F (κ → F)) :
    colMemSubspaceCount G V ≤ Fintype.card ι := by
  classical
  rw [colMemSubspaceCount_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- Column counting is additive under horizontal concatenation `Matrix.fromCols`. -/
@[simp, grind =]
theorem colMemSubspaceCount_fromCols {F κ ι₁ ι₂ : Type*} [Semiring F]
    [Finite ι₁] [Finite ι₂] (G₁ : Matrix κ ι₁ F) (G₂ : Matrix κ ι₂ F)
    (V : Submodule F (κ → F)) :
    colMemSubspaceCount (Matrix.fromCols G₁ G₂) V =
      colMemSubspaceCount G₁ V + colMemSubspaceCount G₂ V := by
  rw [colMemSubspaceCount_def, colMemSubspaceCount_def, colMemSubspaceCount_def, ← Nat.card_sum]
  have h1 : ∀ i₁, (Matrix.fromCols G₁ G₂).col (Sum.inl i₁) = G₁.col i₁ := fun _ ↦ rfl
  have h2 : ∀ i₂, (Matrix.fromCols G₁ G₂).col (Sum.inr i₂) = G₂.col i₂ := fun _ ↦ rfl
  refine Nat.card_congr ?_
  exact
    { toFun := fun i ↦ match i with
        | ⟨.inl i₁, hi⟩ => Sum.inl ⟨i₁, h1 i₁ ▸ hi⟩
        | ⟨.inr i₂, hi⟩ => Sum.inr ⟨i₂, h2 i₂ ▸ hi⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨i₁, hi⟩ => ⟨.inl i₁, (h1 i₁).symm ▸ hi⟩
        | Sum.inr ⟨i₂, hi⟩ => ⟨.inr i₂, (h2 i₂).symm ▸ hi⟩
      left_inv := fun i ↦ by rcases i with ⟨i₁ | i₂, _⟩ <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨i₁, _⟩ | ⟨i₂, _⟩ <;> rfl }

/-- Reindexing columns along an equivalence preserves `colMemSubspaceCount`. -/
@[simp, grind =]
theorem colMemSubspaceCount_submatrix_equiv {F κ ι ι' : Type*} [Semiring F]
    (G : Matrix κ ι F) (e : ι' ≃ ι) (V : Submodule F (κ → F)) :
    colMemSubspaceCount (G.submatrix id e) V = colMemSubspaceCount G V := by
  rw [colMemSubspaceCount_def, colMemSubspaceCount_def]
  have hcol : ∀ i', (G.submatrix id e).col i' = G.col (e i') := fun _ ↦ rfl
  refine Nat.card_congr ?_
  exact
    { toFun := fun i ↦ ⟨e i.val, hcol i.val ▸ i.property⟩
      invFun := fun j ↦ ⟨e.symm j.val, (hcol (e.symm j.val)).symm ▸
          (e.apply_symm_apply j.val).symm ▸ j.property⟩
      left_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun j ↦ Subtype.ext (e.apply_symm_apply j.val) }

/-- Splitting the columns of `G` into a subset `S : Set ι` and its complement `Sᶜ` decomposes
`colMemSubspaceCount G V` into the sum of the two submatrix column counts. -/
theorem colMemSubspaceCount_submatrix_subtype_add_compl {F κ ι : Type*} [Semiring F]
    [Finite ι] (G : Matrix κ ι F) (S : Set ι) (V : Submodule F (κ → F)) :
    colMemSubspaceCount (G.submatrix id (Subtype.val : S → ι)) V +
      colMemSubspaceCount (G.submatrix id (Subtype.val : ↥Sᶜ → ι)) V =
        colMemSubspaceCount G V := by
  classical
  rw [colMemSubspaceCount_def, colMemSubspaceCount_def, colMemSubspaceCount_def, ← Nat.card_sum]
  have h1 : ∀ i : S, (G.submatrix id (Subtype.val : S → ι)).col i = G.col i.val := fun _ ↦ rfl
  have h2 : ∀ i : ↥Sᶜ, (G.submatrix id (Subtype.val : ↥Sᶜ → ι)).col i = G.col i.val := fun _ ↦ rfl
  refine Nat.card_congr ?_
  exact
    { toFun := fun s ↦ match s with
        | Sum.inl ⟨i, hi⟩ => ⟨i.val, h1 i ▸ hi⟩
        | Sum.inr ⟨i, hi⟩ => ⟨i.val, h2 i ▸ hi⟩
      invFun := fun i ↦ if hi : i.val ∈ S then
        Sum.inl ⟨⟨i.val, hi⟩, (h1 ⟨i.val, hi⟩).symm ▸ i.property⟩
        else Sum.inr ⟨⟨i.val, hi⟩, (h2 ⟨i.val, hi⟩).symm ▸ i.property⟩
      left_inv := fun s ↦ by
        rcases s with ⟨⟨i, hi⟩, hmem⟩ | ⟨⟨i, hi⟩, hmem⟩ <;>
          dsimp <;> split_ifs <;> first | rfl | contradiction
      right_inv := fun i ↦ by
        dsimp
        split_ifs <;> rfl }

/-- **Generator-Matrix Subcode Support Formula**: for any matrix $G \in F^{\kappa \times \iota}$
and any subspace $V \le (\kappa \to F)$, the support cardinality of the subcode
$\{y G \mid y \in V\}$ equals $|\iota| - m_G(V^{\perp})$. -/
theorem ncard_subcodeSupport_map_vecMulLinear {F κ ι : Type*} [Field F]
    [Fintype κ] [Fintype ι] (G : Matrix κ ι F) (V : Submodule F (κ → F)) :
    (subcodeSupport (V.map G.vecMulLinear)).ncard =
      Fintype.card ι - colMemSubspaceCount G (Submodule.euclideanDual V) := by
  have hcompl : (subcodeSupport (V.map G.vecMulLinear))ᶜ =
      {i : ι | G.col i ∈ Submodule.euclideanDual V} := by
    ext i
    simp only [Set.mem_compl_iff, mem_subcodeSupport, Submodule.mem_map, not_exists, not_and,
      Set.mem_ofPred_eq, Submodule.mem_euclideanDual]
    constructor
    · intro h y hy
      have hi0 := h (G.vecMulLinear y) ⟨y, hy, rfl⟩
      rw [Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum] at hi0
      simpa [dotProduct, mul_comm] using hi0
    · rintro h _ ⟨y, hy, rfl⟩
      rw [Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum]
      simpa [dotProduct, mul_comm] using h y hy
  have hnc_compl : ((subcodeSupport (V.map G.vecMulLinear))ᶜ).ncard =
      colMemSubspaceCount G (Submodule.euclideanDual V) := by
    rw [hcompl, colMemSubspaceCount_def, Set.ncard_def]
    rfl
  have hsum := Set.ncard_add_ncard_compl (subcodeSupport (V.map G.vecMulLinear))
  rw [Nat.card_eq_fintype_card, hnc_compl] at hsum
  omega

private lemma injective_vecMulLinear_of_linearIndependent {F κ ι : Type*} [Field F] [Fintype κ]
    {G : Matrix κ ι F} (hli : LinearIndependent F G.row) :
    Function.Injective (G.vecMulLinear : (κ → F) →ₗ[F] (ι → F)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum] at ha
  exact funext (Fintype.linearIndependent_iff.mp hli a ha)

private lemma range_vecMulLinear_of_isGeneratorMatrix {F κ ι : Type*} [Field F] [Fintype κ]
    {C : LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) :
    LinearMap.range G.vecMulLinear = C := by
  rw [← Matrix.generatedBy_def]
  exact (LinearCode.isGeneratorMatrix_def C G).mp hG

/-- Dual-subspace filter formula for $A_j^r(C)$: if $G \in F^{\kappa \times \iota}$ is a
full-row-rank generator matrix for $C$ and $r \le \dim_F C$, then $A_j^r(C)$ equals the number of
$(|\kappa| - r)$-dimensional subspaces $W \le (\kappa \to F)$ satisfying $|\iota| - m_G(W) = j$. -/
theorem subcodeSupportWeightDist_eq_card_filter_euclideanDual
    {F κ ι : Type*} [Field F] [Fintype F] [Fintype κ] [DecidableEq κ] [Fintype ι]
    {C : LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) {r : ℕ} (hr : r ≤ Module.finrank F C) (j : ℕ)
    [DecidablePred fun W : Submodule F (κ → F) ↦
      Module.finrank F W = Fintype.card κ - r ∧
        Fintype.card ι - colMemSubspaceCount G W = j] :
    subcodeSupportWeightDist C r j =
      (Finset.univ.filter fun W : Submodule F (κ → F) ↦
        Module.finrank F W = Fintype.card κ - r ∧
          Fintype.card ι - colMemSubspaceCount G W = j).card := by
  have hinj := injective_vecMulLinear_of_linearIndependent hli
  have hrange := range_vecMulLinear_of_isGeneratorMatrix hG
  have hk := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  rw [subcodeSupportWeightDist_eq_card_submodules_map hinj hrange r j]
  simp_rw [ncard_subcodeSupport_map_vecMulLinear]
  rw [← Nat.subtype_card _ fun W ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ W))]
  refine Nat.card_congr ?_
  exact
    { toFun := fun V ↦ ⟨Submodule.euclideanDual V.val,
        by
          have hsum := Submodule.finrank_add_finrank_euclideanDual V.val
          omega,
        V.property.2⟩
      invFun := fun W ↦ ⟨Submodule.euclideanDual W.val,
        by
          have hsum := Submodule.finrank_add_finrank_euclideanDual W.val
          omega,
        by simpa using W.property.2⟩
      left_inv := fun V ↦ Subtype.ext (Submodule.euclideanDual_euclideanDual V.val)
      right_inv := fun W ↦ Subtype.ext (Submodule.euclideanDual_euclideanDual W.val) }

/-- Lower bound on the $r$-th generalized Hamming weight from a uniform upper bound on
$m_G(W)$ over all $(|\kappa| - r)$-dimensional subspaces $W \le (\kappa \to F)$. -/
theorem le_generalizedHammingWeight_of_forall_colMemSubspaceCount_le
    {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    {C : LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) {r m : ℕ} (hr : r ≤ Module.finrank F C)
    (hmax : ∀ W : Submodule F (κ → F),
      Module.finrank F W = Fintype.card κ - r → colMemSubspaceCount G W ≤ m) :
    Fintype.card ι - m ≤ generalizedHammingWeight C r := by
  have hinj := injective_vecMulLinear_of_linearIndependent hli
  have hrange := range_vecMulLinear_of_isGeneratorMatrix hG
  have hk := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  obtain ⟨U, hUC, hUdim, hUsupp⟩ := exists_subcode_ncard_subcodeSupport_eq C hr
  let e := mapSubmoduleEquiv hinj hrange
  let V := e.symm ⟨U, hUC⟩
  have hV_eq : V.map G.vecMulLinear = U :=
    congrArg Subtype.val (e.apply_symm_apply ⟨U, hUC⟩)
  have hVdim : Module.finrank F V = r := by
    have h := finrank_mapSubmoduleEquiv hinj hrange V
    have h' : (e V).val = U := hV_eq
    rw [h', hUdim] at h
    exact h.symm
  have hWdim : Module.finrank F (Submodule.euclideanDual V) = Fintype.card κ - r := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual V
    omega
  have hm := hmax (Submodule.euclideanDual V) hWdim
  have hsupp := ncard_subcodeSupport_map_vecMulLinear G V
  rw [hV_eq, hUsupp] at hsupp
  omega

/-- Exact characterization of the $r$-th generalized Hamming weight as
$d_r(C) = |\iota| - \max \{m_G(W) \mid \dim_F W = |\kappa| - r\}$. -/
theorem generalizedHammingWeight_eq_of_colMemSubspaceCount_witness
    {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    {C : LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) {r m : ℕ} (hr : r ≤ Module.finrank F C)
    (hmax : ∀ W : Submodule F (κ → F),
      Module.finrank F W = Fintype.card κ - r → colMemSubspaceCount G W ≤ m)
    (hwit : ∃ W : Submodule F (κ → F),
      Module.finrank F W = Fintype.card κ - r ∧ colMemSubspaceCount G W = m) :
    generalizedHammingWeight C r = Fintype.card ι - m := by
  refine le_antisymm ?_
    (le_generalizedHammingWeight_of_forall_colMemSubspaceCount_le hG hli hr hmax)
  have hinj := injective_vecMulLinear_of_linearIndependent hli
  have hrange := range_vecMulLinear_of_isGeneratorMatrix hG
  have hk := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  obtain ⟨W, hWdim, hWm⟩ := hwit
  have hVdim : Module.finrank F (Submodule.euclideanDual W) = r := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual W
    omega
  have hUC : (Submodule.euclideanDual W).map G.vecMulLinear ≤ C :=
    LinearMap.map_le_range.trans hrange.le
  have hUdim : Module.finrank F ((Submodule.euclideanDual W).map G.vecMulLinear) = r :=
    (Submodule.equivMapOfInjective G.vecMulLinear hinj
      (Submodule.euclideanDual W)).symm.finrank_eq.trans hVdim
  have hle := generalizedHammingWeight_le_ncard_subcodeSupport hUC hUdim
  have hsupp := ncard_subcodeSupport_map_vecMulLinear G (Submodule.euclideanDual W)
  rw [Submodule.euclideanDual_euclideanDual, hWm] at hsupp
  exact hsupp ▸ hle

end ColumnCounting

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

local instance instFactPrimeTwoSSWD : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThreeSSWD : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Nontrivial witness on `Fin 3 → ZMod 2`: the `[3, 1, 3]_2` repetition code is a $1$-Griesmer
code, is distance-optimal, and has $A_3^1(C) = 1$. -/
theorem repetitionCode_fin_three_witness :
    IsRGriesmerCode (repetitionCode (ZMod 2) (Fin 3)) 1 ∧
      IsDistanceOptimalCode (repetitionCode (ZMod 2) (Fin 3)) ∧
      subcodeSupportWeightDist (repetitionCode (ZMod 2) (Fin 3)) 1 3 = 1 := by
  have hg := griesmerBound_repetitionCode (ZMod 2) (Fin 3)
  have h1G : IsRGriesmerCode (repetitionCode (ZMod 2) (Fin 3)) 1 :=
    (isRGriesmerCode_one_iff _).mpr hg
  have hdim : Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 3)) = 1 := by
    have h1 := h1G.2.1
    have hle : Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 3)) ≤ 3 := by
      simp
    rcases (isMDS_def _).mp (isMDS_repetitionCode (F := ZMod 2) (ι := Fin 3)) with ⟨_, hsing⟩
    have hd : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
      simp
    rw [hd, Fintype.card_fin] at hsing
    omega
  have hopt : IsDistanceOptimalCode (repetitionCode (ZMod 2) (Fin 3)) := by
    apply isDistanceOptimalCode_of_lt_griesmerBound_succ
    rw [hdim, hammingMinDist_repetitionCode, ZMod.card, Fintype.card_fin, griesmerBound_one_middle]
    omega
  have hsum := sum_subcodeSupportWeightDist (repetitionCode (ZMod 2) (Fin 3)) 1
  rw [Fintype.card_fin, ZMod.card, hdim, qBinom_self] at hsum
  have hd1 : generalizedHammingWeight (repetitionCode (ZMod 2) (Fin 3)) 1 = 3 := by
    rw [generalizedHammingWeight_one_eq_hammingMinDist hg.1, hammingMinDist_repetitionCode,
      Fintype.card_fin]
  have h0 : subcodeSupportWeightDist (repetitionCode (ZMod 2) (Fin 3)) 1 0 = 0 :=
    subcodeSupportWeightDist_eq_zero_of_lt_generalizedHammingWeight _ (by omega)
  have h1 : subcodeSupportWeightDist (repetitionCode (ZMod 2) (Fin 3)) 1 1 = 0 :=
    subcodeSupportWeightDist_eq_zero_of_lt_generalizedHammingWeight _ (by omega)
  have h2 : subcodeSupportWeightDist (repetitionCode (ZMod 2) (Fin 3)) 1 2 = 0 :=
    subcodeSupportWeightDist_eq_zero_of_lt_generalizedHammingWeight _ (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  exact ⟨h1G, hopt, by omega⟩

/-- Nontrivial ternary witness on `Fin 4 → ZMod 3`: the `[4, 2, 3]_3` tetracode is a $1$-Griesmer
code, is distance-optimal, and has $A_3^1(\mathrm{tetracode}) = 4$. -/
theorem tetracode_witness :
    IsRGriesmerCode tetracode 1 ∧
      IsDistanceOptimalCode tetracode ∧
      subcodeSupportWeightDist tetracode 1 3 = 4 := by
  have hg := griesmerBound_tetracode
  have h1G : IsRGriesmerCode tetracode 1 := (isRGriesmerCode_one_iff tetracode).mpr hg
  have hopt : IsDistanceOptimalCode tetracode := by
    apply isDistanceOptimalCode_of_lt_griesmerBound_succ
    rw [finrank_tetracode, hammingMinDist_tetracode, ZMod.card, Fintype.card_fin]
    have hval : griesmerBound 3 2 (3 + 1) = 6 := by
      rw [griesmerBound_def]
      decide
    omega
  have hwd : (tetracode : Set (Fin 4 → ZMod 3)).weightDistribution 3 =
      Nat.card (tetracode : Set (Fin 4 → ZMod 3)) - 1 := by
    rw [weightDistribution_eq_of_constant_weight (Set.toFinite _) tetracode.zero_mem
      (fun x hx hx0 ↦ hammingNorm_eq_three_of_mem_tetracode_of_ne_zero hx hx0) 3]
    simp
  have hrel := weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one
    tetracode (by decide : 1 ≤ 3)
  rw [hwd, SetLike.coe_sort_coe, natCard_tetracode, ZMod.card] at hrel
  exact ⟨h1G, hopt, by omega⟩

end Witnesses

end InformationTheory
