module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Weight Distribution of Maximum Distance Separable Linear Codes

This module formalizes the exact MacWilliams–Sloane closed-form weight distribution of any
Maximum Distance Separable (`TauCeti.IsMDS`) linear code $C \le \iota \to F$ over a finite field
$F$ of cardinality $q = |F|$, coordinate length $n = |\iota|$, and minimum Hamming distance
$d = d_{\mathrm{H}}(C) = n - k + 1$:
$$A_w(C) = \binom{n}{w} \sum_{j = 0}^{w - d} (-1)^j \binom{w}{j} \bigl(q^{w - d + 1 - j} - 1\bigr)
\qquad (d \le w \le n),$$
together with $A_0(C) = 1$, $A_w(C) = 0$ for $1 \le w < d$ or $w > n$, the sharp support-counting
upper bound $A_w(C) \le \binom{n}{w}(q^{w - d + 1} - 1) \le \binom{n}{w} q^{w - d + 1}$ for
$d \le w$, and a concrete verification on the $[5, 3, 3]_5$ Reed–Solomon code over $\mathbb{F}_5$.

## Main declarations

* `InformationTheory.mdsWeightCount`, `InformationTheory.mdsWeightCount_def`,
  `InformationTheory.mdsWeightCount_eq_zero_of_lt`,
  `InformationTheory.mdsWeightCount_eq_zero_of_card_lt`, `InformationTheory.mdsWeightCount_self`:
  closed-form integer weight count for MDS parameters $(q, n, d, w)$ and its boundary regimes.
* `TauCeti.LinearCode.weightDistribution_eq_zero_of_lt_of_isMDS`,
  `TauCeti.LinearCode.int_weightDistribution_eq_of_isMDS`,
  `TauCeti.LinearCode.weightDistribution_le_choose_mul_pow_sub_one_of_isMDS`,
  `TauCeti.LinearCode.weightDistribution_le_choose_mul_pow_of_isMDS`:
  exact weight distribution and upper bounds for any MDS linear code over a finite field.
* `TauCeti.LinearCode.weightDistribution_reedSolomonCode_zmod_five`:
  concrete weight enumerator $(1, 0, 0, 40, 60, 24)$ of the $[5, 3, 3]_5$ Reed–Solomon code.

## References

* Samin Riasat, Hessam Mahdavifar, *Efficient Covering Using Reed--Solomon Codes*,
  arXiv:2502.01984 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace InformationTheory

/-- Closed-form integer expression for the number $A_w$ of codewords of nonzero Hamming weight $w$
in a $q$-ary MDS linear code of length $n$ and minimum distance $d$:
$$A_w = \binom{n}{w} \sum_{j = 0}^{w - d} (-1)^j \binom{w}{j} \bigl(q^{w - d + 1 - j} - 1\bigr)$$
for $d \le w$, and $0$ for $w < d$. -/
def mdsWeightCount (q n d w : ℕ) : ℤ :=
  if d ≤ w then
    (n.choose w : ℤ) *
      ∑ j ∈ Finset.range (w - d + 1),
        (-1 : ℤ) ^ j * (w.choose j : ℤ) * ((q : ℤ) ^ (w - d + 1 - j) - 1)
  else 0

/-- Definitional expansion of `InformationTheory.mdsWeightCount`. -/
theorem mdsWeightCount_def (q n d w : ℕ) :
    mdsWeightCount q n d w =
      if d ≤ w then
        (n.choose w : ℤ) *
          ∑ j ∈ Finset.range (w - d + 1),
            (-1 : ℤ) ^ j * (w.choose j : ℤ) * ((q : ℤ) ^ (w - d + 1 - j) - 1)
      else 0 := (rfl)

/-- `mdsWeightCount q n d w` vanishes whenever `w < d`. -/
@[simp]
theorem mdsWeightCount_eq_zero_of_lt (q n : ℕ) {d w : ℕ} (hw : w < d) :
    mdsWeightCount q n d w = 0 := by
  simp [mdsWeightCount_def, not_le.mpr hw]

/-- `mdsWeightCount q n d w` vanishes whenever `n < w`. -/
@[simp]
theorem mdsWeightCount_eq_zero_of_card_lt (q d : ℕ) {n w : ℕ} (hw : n < w) :
    mdsWeightCount q n d w = 0 := by
  simp [mdsWeightCount_def, Nat.choose_eq_zero_of_lt hw]

/-- At the minimum distance `w = d`, `mdsWeightCount q n d d = (n.choose d : ℤ) * ((q : ℤ) - 1)`. -/
@[simp]
theorem mdsWeightCount_self (q n d : ℕ) :
    mdsWeightCount q n d d = (n.choose d : ℤ) * ((q : ℤ) - 1) := by
  simp [mdsWeightCount_def]

end InformationTheory

namespace TauCeti.LinearCode

section Helpers

private noncomputable def supportBoundedSubspace {F ι : Type*} [Field F]
    (C : LinearCode F ι) (T : Finset ι) : Submodule F (ι → F) :=
  C ⊓ Submodule.pi (Tᶜ : Set ι) fun _ ↦ (⊥ : Submodule F F)

private lemma mem_supportBoundedSubspace_iff {F ι : Type*} [Field F]
    {C : LinearCode F ι} {T : Finset ι} {c : ι → F} :
    c ∈ supportBoundedSubspace C T ↔ c ∈ C ∧ ∀ i ∉ T, c i = 0 := by
  simp [supportBoundedSubspace, Submodule.mem_pi]

private noncomputable def exactSupportFinset {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (S : Finset ι) : Finset (ι → F) := by
  classical
  let _ := Classical.decEq ι
  exact Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ (Finset.univ.filter fun i ↦ c i ≠ 0) = S

private lemma mem_exactSupportFinset_iff {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} {S : Finset ι} {c : ι → F} :
    c ∈ exactSupportFinset C S ↔ c ∈ C ∧ (Finset.univ.filter fun i ↦ c i ≠ 0) = S := by
  classical
  let _ := Classical.decEq ι
  simp [exactSupportFinset]

private lemma weightDistribution_eq_sum_powersetCard {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] (C : LinearCode F ι) (w : ℕ) :
    (C : Set (ι → F)).weightDistribution w =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard w, (exactSupportFinset C S).card := by
  classical
  let _ := Classical.decEq ι
  have hC_fin : (C : Set (ι → F)).Finite := Set.toFinite _
  rw [Set.weightDistribution_eq_card_filter hC_fin]
  have hpart :
      (hC_fin.toFinset.filter fun c : ι → F ↦ hammingNorm c = w) =
        ((Finset.univ : Finset ι).powersetCard w).biUnion (exactSupportFinset C) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, mem_exactSupportFinset_iff, Set.Finite.mem_toFinset]
    change (c ∈ C ∧ hammingNorm c = w) ↔ ∃ a, a.card = w ∧ c ∈ C ∧
      (Finset.univ.filter fun i ↦ c i ≠ 0) = a
    constructor
    · rintro ⟨hcC, hwt⟩
      exact ⟨Finset.univ.filter fun i ↦ c i ≠ 0, hwt, hcC, rfl⟩
    · rintro ⟨S, hScard, hcC, rfl⟩
      exact ⟨hcC, hScard⟩
  rw [hpart, Finset.card_biUnion]
  intro S₁ _ S₂ _ hne
  refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne ?_
  rw [mem_exactSupportFinset_iff] at hc₁ hc₂
  exact hc₁.2.symm.trans hc₂.2

private lemma natCard_supportBoundedSubspace_eq_sum_powerset {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] (C : LinearCode F ι) (S : Finset ι) :
    Nat.card (supportBoundedSubspace C S) =
      ∑ T ∈ S.powerset, (exactSupportFinset C T).card := by
  classical
  let _ := Classical.decEq ι
  have hfin : (supportBoundedSubspace C S : Set (ι → F)).Finite := Set.toFinite _
  have hsub_eq : Nat.card (supportBoundedSubspace C S) =
      (supportBoundedSubspace C S : Set (ι → F)).ncard := rfl
  rw [hsub_eq, Set.ncard_eq_toFinset_card _ hfin]
  have hpart : hfin.toFinset = S.powerset.biUnion (exactSupportFinset C) := by
    ext c
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_supportBoundedSubspace_iff,
      Finset.mem_biUnion, Finset.mem_powerset, mem_exactSupportFinset_iff]
    constructor
    · rintro ⟨hcC, hsupp⟩
      refine ⟨Finset.univ.filter fun i ↦ c i ≠ 0, fun i hi ↦ ?_, hcC, rfl⟩
      by_contra hiS
      exact (Finset.mem_filter.mp hi).2 (hsupp i hiS)
    · rintro ⟨T, hTS, hcC, rfl⟩
      refine ⟨hcC, fun i hiS ↦ ?_⟩
      by_contra hci
      exact hiS (hTS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩))
  rw [hpart, Finset.card_biUnion]
  intro T₁ _ T₂ _ hne
  refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne ?_
  rw [mem_exactSupportFinset_iff] at hc₁ hc₂
  exact hc₁.2.symm.trans hc₂.2

private lemma alternating_powerset_indicator {ι : Type*} (S U : Finset ι) (hUS : U ⊆ S) :
    by
      classical
      exact ∑ T ∈ S.powerset.filter (fun T ↦ U ⊆ T), (-1 : ℤ) ^ (S.card - T.card) =
        if U = S then 1 else 0 := by
  classical
  have hbij :
      ∑ T ∈ S.powerset.filter (fun T ↦ U ⊆ T), (-1 : ℤ) ^ (S.card - T.card) =
        ∑ R ∈ (S \ U).powerset, (-1 : ℤ) ^ ((S \ U).card - R.card) := by
    refine Finset.sum_bij (fun T _ ↦ T \ U) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 le_rfl)
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_filter] at hT₁ hT₂
      rw [← Finset.sdiff_union_of_subset hT₁.2, ← Finset.sdiff_union_of_subset hT₂.2, heq]
    · intro R hR
      rw [Finset.mem_powerset] at hR
      refine ⟨R ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (hR.trans Finset.sdiff_subset) hUS),
        Finset.subset_union_right⟩, ?_⟩
      rw [Finset.union_sdiff_cancel_right]
      exact Finset.disjoint_left.mpr fun x hxR hxU ↦ (Finset.mem_sdiff.mp (hR hxR)).2 hxU
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      have hSU : (S \ U).card = S.card - U.card := Finset.card_sdiff_of_subset hUS
      have hTU : (T \ U).card = T.card - U.card := Finset.card_sdiff_of_subset hT.2
      have hcard_le : U.card ≤ T.card := Finset.card_le_card hT.2
      have hTS_le : T.card ≤ S.card := Finset.card_le_card hT.1
      congr 1
      omega
  rw [hbij]
  have hgroup :
      ∑ R ∈ (S \ U).powerset, (-1 : ℤ) ^ ((S \ U).card - R.card) =
        ∑ m ∈ Finset.range ((S \ U).card + 1),
          ((S \ U).card.choose m : ℤ) * (-1 : ℤ) ^ ((S \ U).card - m) := by
    rw [Finset.sum_powerset]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc
      ∑ t ∈ (S \ U).powersetCard m, (-1 : ℤ) ^ ((S \ U).card - t.card)
        = ∑ _t ∈ (S \ U).powersetCard m, (-1 : ℤ) ^ ((S \ U).card - m) :=
          Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_powersetCard.mp ht).2]
      _ = ((S \ U).card.choose m : ℤ) * (-1 : ℤ) ^ ((S \ U).card - m) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  rw [hgroup]
  have hrefl :
      ∑ m ∈ Finset.range ((S \ U).card + 1),
        ((S \ U).card.choose m : ℤ) * (-1 : ℤ) ^ ((S \ U).card - m) =
      ∑ j ∈ Finset.range ((S \ U).card + 1),
        (-1 : ℤ) ^ j * ((S \ U).card.choose j : ℤ) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ (S \ U).card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_sub_self hjle, Nat.choose_symm hjle, mul_comm]
  rw [hrefl, Int.alternating_sum_range_choose]
  have hsdiff_iff : (S \ U).card = 0 ↔ U = S := by
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun hSU ↦ Finset.Subset.antisymm hUS hSU, fun hEq ↦ hEq ▸ le_rfl⟩
  by_cases hEq : U = S
  · have hzero : (S \ U).card = 0 := hsdiff_iff.mpr hEq
    rw [hzero]
    simp [hEq]
  · have hne0 : (S \ U).card ≠ 0 := fun h0 ↦ hEq (hsdiff_iff.mp h0)
    simp [hne0, hEq]

private lemma int_card_exactSupportFinset_eq_alternating_sum
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] (C : LinearCode F ι) (S : Finset ι) :
    ((exactSupportFinset C S).card : ℤ) =
      ∑ T ∈ S.powerset,
        (-1 : ℤ) ^ (S.card - T.card) * (Nat.card (supportBoundedSubspace C T) : ℤ) := by
  classical
  simp_rw [natCard_supportBoundedSubspace_eq_sum_powerset, Nat.cast_sum, Finset.mul_sum]
  have hexp : ∀ T ∈ S.powerset,
      ∑ U ∈ T.powerset,
        (-1 : ℤ) ^ (S.card - T.card) * ((exactSupportFinset C U).card : ℤ) =
      ∑ U ∈ S.powerset,
        (if U ⊆ T then (-1 : ℤ) ^ (S.card - T.card) * ((exactSupportFinset C U).card : ℤ)
        else 0) := by
    intro T hT
    have hsub : T.powerset ⊆ S.powerset := Finset.powerset_mono.mpr (Finset.mem_powerset.mp hT)
    symm
    have hmem :
        (∑ U ∈ S.powerset,
          if U ⊆ T then (-1 : ℤ) ^ (S.card - T.card) * ((exactSupportFinset C U).card : ℤ)
          else 0) =
        ∑ U ∈ S.powerset,
          if U ∈ T.powerset then
            (-1 : ℤ) ^ (S.card - T.card) * ((exactSupportFinset C U).card : ℤ)
          else 0 := Finset.sum_congr rfl fun U _ ↦ by simp [Finset.mem_powerset]
    rw [hmem, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hinner : ∀ U ∈ S.powerset,
      ∑ T ∈ S.powerset,
        (if U ⊆ T then (-1 : ℤ) ^ (S.card - T.card) * ((exactSupportFinset C U).card : ℤ) else 0) =
      if U = S then ((exactSupportFinset C U).card : ℤ) else 0 := by
    intro U hU
    rw [← Finset.sum_filter, ← Finset.sum_mul,
      alternating_powerset_indicator S U (Finset.mem_powerset.mp hU)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' S.powerset S]
  simp

private lemma natCard_supportBoundedSubspace_eq_one_of_lt
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    (hT : ∀ T : Finset ι, T.card < (C : Set (ι → F)).hammingMinDist →
      ∀ c ∈ supportBoundedSubspace C T, c = 0)
    {T : Finset ι} (hTlt : T.card < (C : Set (ι → F)).hammingMinDist) :
    Nat.card (supportBoundedSubspace C T) = 1 := by
  have hsub : Subsingleton (supportBoundedSubspace C T) :=
    ⟨fun a b ↦ Subtype.ext ((hT T hTlt a.val a.property).trans (hT T hTlt b.val b.property).symm)⟩
  exact Nat.card_unique

private lemma natCard_supportBoundedSubspace_eq_pow_of_isMDS
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : IsMDS C) {T : Finset ι}
    (hTd : (C : Set (ι → F)).hammingMinDist ≤ T.card) :
    Nat.card (supportBoundedSubspace C T) =
      Fintype.card F ^ (T.card - (C : Set (ι → F)).hammingMinDist + 1) := by
  classical
  let _ := Classical.decEq ι
  have hd_eq : (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C + 1 :=
    hC.hammingMinDist_eq
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hT_le : T.card ≤ Fintype.card ι := T.card_le_univ
  have hTc_le : (Finset.univ \ T).card ≤ Module.finrank F C := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
    omega
  obtain ⟨I, hTcI, hIcard⟩ := Finset.exists_superset_card_eq hTc_le hk_le
  have hIinfo : IsInformationSet C (I : Set ι) :=
    (isMDS_iff_forall_isInformationSet hC.ne_bot).mp hC (I : Set ι)
      (by rwa [Set.ncard_coe_finset])
  let restSet : Submodule F (I → F) :=
    Submodule.pi {j : I | j.val ∉ T} fun _ ↦ (⊥ : Submodule F F)
  have hbij : Set.BijOn (fun c : C ↦ (hIinfo.equiv c : I → F))
      {c : C | c.val ∈ supportBoundedSubspace C T} (restSet : Set (I → F)) := by
    refine ⟨fun c hc ↦ ?_, fun c₁ _ c₂ _ h ↦ hIinfo.equiv.injective (by ext i; exact congrFun h i),
      fun y hy ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, mem_supportBoundedSubspace_iff] at hc
      rw [SetLike.mem_coe, Submodule.mem_pi]
      intro j hj
      dsimp only
      rw [Submodule.mem_bot, hIinfo.equiv_apply]
      exact hc.2 j.val hj
    · rw [SetLike.mem_coe, Submodule.mem_pi] at hy
      refine ⟨hIinfo.equiv.symm y, ?_, by simp⟩
      rw [Set.mem_ofPred_eq, mem_supportBoundedSubspace_iff]
      refine ⟨(hIinfo.equiv.symm y).property, fun i hiT ↦ ?_⟩
      have hiI : i ∈ I := hTcI (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiT⟩)
      have hval := hIinfo.equiv_symm_apply y ⟨i, hiI⟩
      have hy0 : y ⟨i, hiI⟩ = 0 := by
        simpa using hy ⟨i, hiI⟩ hiT
      rw [hval, hy0]
  have hcard1 :
      Nat.card (supportBoundedSubspace C T) =
        Nat.card {c : C | c.val ∈ supportBoundedSubspace C T} := by
    refine Nat.card_congr ⟨fun x ↦ ⟨⟨x.val,
        (mem_supportBoundedSubspace_iff.mp x.property).1⟩, x.property⟩,
      fun x ↦ ⟨x.val.val, x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard1, Nat.card_congr hbij.equiv]
  let J := {j : I // j.val ∈ T}
  have hlin : restSet ≃ₗ[F] (J → F) :=
    { toFun := fun y j ↦ y.val j.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨fun j ↦ if hj : j.val ∈ T then z ⟨j, hj⟩ else 0, by
        rw [Submodule.mem_pi]
        intro j hj
        have hnotT : ¬ j.val ∈ T := hj
        simp [hnotT]⟩
      left_inv := fun y ↦ by
        ext j
        by_cases hj : j.val ∈ T
        · simp [hj]
        · have hy0 : y.val j = 0 := by
            have hmem := y.property
            rw [Submodule.mem_pi] at hmem
            simpa using hmem j hj
          simp [hj, hy0]
      right_inv := fun z ↦ by
        ext ⟨j, hj⟩
        simp [hj] }
  have hrest_eq : Nat.card (restSet : Set (I → F)) = Nat.card restSet := rfl
  rw [hrest_eq, Nat.card_congr hlin.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun]
  have hJcard : Fintype.card J = T.card - (C : Set (ι → F)).hammingMinDist + 1 := by
    have hfilter : Fintype.card J = (I.filter fun i ↦ i ∈ T).card := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
      · intro a _ b _ h
        exact Subtype.ext h
      · intro i hi
        obtain ⟨hiI, hiT⟩ := Finset.mem_filter.mp hi
        exact ⟨⟨i, hiI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩, rfl⟩
    have hIT : I.filter (fun i ↦ i ∈ T) = I \ (Finset.univ \ T) := by
      ext i
      simp
    rw [hfilter, hIT, Finset.card_sdiff_of_subset hTcI,
      Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hIcard]
    omega
  rw [hJcard]

end Helpers

/-! ### Main theorems for MDS code weight distributions -/

section MDSWeightDistribution

/-- For any linear code `C` (in particular, any MDS code), `weightDistribution w` vanishes whenever
`1 ≤ w` and `w < (C : Set (ι → F)).hammingMinDist`. -/
theorem weightDistribution_eq_zero_of_lt_of_isMDS
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (_hC : IsMDS C) {w : ℕ} (hw1 : 1 ≤ w)
    (hwd : w < (C : Set (ι → F)).hammingMinDist) :
    (C : Set (ι → F)).weightDistribution w = 0 := by
  by_contra hne
  rw [Set.weightDistribution_def] at hne
  obtain ⟨⟨x, hxC, hwt⟩⟩ := Nat.card_ne_zero.mp hne
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hwt
    omega
  have hdle := Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0
  omega

/-- **MacWilliams–Sloane MDS weight distribution formula**: for any Maximum Distance Separable
linear code `C : LinearCode F ι` over a finite field `F` of size `q = Fintype.card F`, length
`n = Fintype.card ι`, and minimum distance `d = (C : Set (ι → F)).hammingMinDist`, the number
`A_w` of codewords of weight `w ≥ 1` satisfies
$$A_w = \binom{n}{w} \sum_{j = 0}^{w - d} (-1)^j \binom{w}{j} (q^{w - d + 1 - j} - 1)$$
for `d ≤ w`, and `0` for `1 ≤ w < d`. -/
theorem int_weightDistribution_eq_of_isMDS
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (hC : IsMDS C) {w : ℕ} (hw1 : 1 ≤ w) :
    ((C : Set (ι → F)).weightDistribution w : ℤ) =
      InformationTheory.mdsWeightCount (Fintype.card F) (Fintype.card ι)
        (C : Set (ι → F)).hammingMinDist w := by
  classical
  let _ := Classical.decEq ι
  set q := Fintype.card F
  set n := Fintype.card ι
  set d := (C : Set (ι → F)).hammingMinDist
  by_cases hwd : w < d
  · rw [weightDistribution_eq_zero_of_lt_of_isMDS C hC hw1 hwd,
      InformationTheory.mdsWeightCount_eq_zero_of_lt q n hwd, Nat.cast_zero]
  · push Not at hwd
    by_cases hwn : n < w
    · rw [Set.weightDistribution_eq_zero_of_card_lt hwn,
        InformationTheory.mdsWeightCount_eq_zero_of_card_lt q d hwn, Nat.cast_zero]
    · push Not at hwn
      have hlt_zero : ∀ T : Finset ι, T.card < d → ∀ c ∈ supportBoundedSubspace C T, c = 0 := by
        intro T hTlt c hc
        rw [mem_supportBoundedSubspace_iff] at hc
        by_contra hc0
        have hsupp : (Finset.univ.filter fun i ↦ c i ≠ 0) ⊆ T := fun i hi ↦ by
          by_contra hiT
          exact (Finset.mem_filter.mp hi).2 (hc.2 i hiT)
        have hwt : hammingNorm c ≤ T.card := Finset.card_le_card hsupp
        have hdle : d ≤ hammingNorm c := Set.hammingMinDist_le_hammingNorm C.zero_mem hc.1 hc0
        omega
      have hS_formula : ∀ S ∈ (Finset.univ : Finset ι).powersetCard w,
          ((exactSupportFinset C S).card : ℤ) =
            ∑ j ∈ Finset.range (w - d + 1),
              (-1 : ℤ) ^ j * (w.choose j : ℤ) * ((q : ℤ) ^ (w - d + 1 - j) - 1) := by
        intro S hS
        have hScard : S.card = w := (Finset.mem_powersetCard.mp hS).2
        rw [int_card_exactSupportFinset_eq_alternating_sum, Finset.sum_powerset, hScard]
        have hsplit :
            ∑ t ∈ Finset.range (w + 1), ∑ T ∈ S.powersetCard t,
              (-1 : ℤ) ^ (w - T.card) * (Nat.card (supportBoundedSubspace C T) : ℤ) =
            ∑ t ∈ Finset.range (w + 1),
              (w.choose t : ℤ) * (-1 : ℤ) ^ (w - t) *
                (if d ≤ t then (q : ℤ) ^ (t - d + 1) else 1) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hterm : ∀ T ∈ S.powersetCard t,
              (-1 : ℤ) ^ (w - T.card) * (Nat.card (supportBoundedSubspace C T) : ℤ) =
                (-1 : ℤ) ^ (w - t) * (if d ≤ t then (q : ℤ) ^ (t - d + 1) else 1) := by
            intro T hT
            have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
            rw [hTcard]
            congr 1
            by_cases hdt : d ≤ t
            · rw [natCard_supportBoundedSubspace_eq_pow_of_isMDS hC (hTcard ▸ hdt), hTcard]
              simp only [hdt, ↓reduceIte, Nat.cast_pow]
              rfl
            · rw [natCard_supportBoundedSubspace_eq_one_of_lt hlt_zero (hTcard ▸ not_le.mp hdt)]
              simp [hdt]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hScard,
            nsmul_eq_mul, mul_assoc]
        rw [hsplit]
        have hbin_zero :
            ∑ t ∈ Finset.range (w + 1), (w.choose t : ℤ) * (-1 : ℤ) ^ (w - t) = 0 := by
          have hrefl :
              ∑ t ∈ Finset.range (w + 1), (w.choose t : ℤ) * (-1 : ℤ) ^ (w - t) =
                ∑ j ∈ Finset.range (w + 1), (-1 : ℤ) ^ j * (w.choose j : ℤ) := by
            rw [← Finset.sum_range_reflect]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjle : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [Nat.add_sub_cancel]
            rw [Nat.sub_sub_self hjle, Nat.choose_symm hjle, mul_comm]
          rw [hrefl, Int.alternating_sum_range_choose]
          simp [show w ≠ 0 by omega]
        have hdecomp :
            ∑ t ∈ Finset.range (w + 1),
              (w.choose t : ℤ) * (-1 : ℤ) ^ (w - t) *
                (if d ≤ t then (q : ℤ) ^ (t - d + 1) else 1) =
            ∑ t ∈ Finset.Ico d (w + 1),
              (w.choose t : ℤ) * (-1 : ℤ) ^ (w - t) * ((q : ℤ) ^ (t - d + 1) - 1) := by
          have hsub_sum :
              ∑ t ∈ Finset.range (w + 1),
                (w.choose t : ℤ) * (-1 : ℤ) ^ (w - t) *
                  (if d ≤ t then (q : ℤ) ^ (t - d + 1) else 1) =
              (∑ t ∈ Finset.range (w + 1),
                (w.choose t : ℤ) * (-1 : ℤ) ^ (w - t) *
                  (if d ≤ t then (q : ℤ) ^ (t - d + 1) else 1)) -
                ∑ t ∈ Finset.range (w + 1), (w.choose t : ℤ) * (-1 : ℤ) ^ (w - t) := by
            rw [hbin_zero, sub_zero]
          rw [hsub_sum, ← Finset.sum_sub_distrib]
          have hrange_split :=
            (Finset.sum_range_add_sum_Ico
              (fun t ↦ (w.choose t : ℤ) * (-1 : ℤ) ^ (w - t) *
                  (if d ≤ t then (q : ℤ) ^ (t - d + 1) else 1) -
                (w.choose t : ℤ) * (-1 : ℤ) ^ (w - t))
              (Nat.le_succ_of_le hwd)).symm
          rw [hrange_split]
          have hlow :
              ∑ t ∈ Finset.range d,
                ((w.choose t : ℤ) * (-1 : ℤ) ^ (w - t) *
                    (if d ≤ t then (q : ℤ) ^ (t - d + 1) else 1) -
                  (w.choose t : ℤ) * (-1 : ℤ) ^ (w - t)) = 0 := by
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            have htd : ¬ d ≤ t := not_le.mpr (Finset.mem_range.mp ht)
            simp [htd]
          rw [hlow, zero_add]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hdt : d ≤ t := (Finset.mem_Ico.mp ht).1
          simp only [hdt, ↓reduceIte]
          ring
        rw [hdecomp]
        refine Finset.sum_bij (fun t _ ↦ w - t) ?_ ?_ ?_ ?_
        · intro t ht
          have hbounds := Finset.mem_Ico.mp ht
          exact Finset.mem_range.mpr (by omega)
        · intro t₁ ht₁ t₂ ht₂ heq
          have hb₁ := Finset.mem_Ico.mp ht₁
          have hb₂ := Finset.mem_Ico.mp ht₂
          omega
        · intro j hj
          have hjlt : j < w - d + 1 := Finset.mem_range.mp hj
          refine ⟨w - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht
          have hbounds := Finset.mem_Ico.mp ht
          have htw : t ≤ w := by omega
          rw [Nat.choose_symm htw]
          have hexp : t - d + 1 = w - d + 1 - (w - t) := by omega
          rw [hexp]
          ring
      rw [weightDistribution_eq_sum_powersetCard, Nat.cast_sum,
        Finset.sum_congr rfl hS_formula, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, nsmul_eq_mul, InformationTheory.mdsWeightCount_def]
      simp only [hwd, ↓reduceIte]
      rfl

/-- **Support-counting upper bound on MDS weight distribution**: for an MDS linear code `C` of
length `n = Fintype.card ι` and minimum distance `d = (C : Set (ι → F)).hammingMinDist` over a
finite field `F` of size `q = Fintype.card F`, every weight `w ≥ d` satisfies
`A_w(C) ≤ n.choose w * (q ^ (w - d + 1) - 1)`. -/
theorem weightDistribution_le_choose_mul_pow_sub_one_of_isMDS
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (hC : IsMDS C) {w : ℕ}
    (hwd : (C : Set (ι → F)).hammingMinDist ≤ w) :
    (C : Set (ι → F)).weightDistribution w ≤
      (Fintype.card ι).choose w *
        (Fintype.card F ^ (w - (C : Set (ι → F)).hammingMinDist + 1) - 1) := by
  classical
  let _ := Classical.decEq ι
  by_cases hwn : Fintype.card ι < w
  · rw [Set.weightDistribution_eq_zero_of_card_lt hwn]
    exact Nat.zero_le _
  · push Not at hwn
    have hS_le : ∀ S ∈ (Finset.univ : Finset ι).powersetCard w,
        (exactSupportFinset C S).card ≤
          Fintype.card F ^ (w - (C : Set (ι → F)).hammingMinDist + 1) - 1 := by
      intro S hS
      have hScard : S.card = w := (Finset.mem_powersetCard.mp hS).2
      have hfin : (supportBoundedSubspace C S : Set (ι → F)).Finite := Set.toFinite _
      have hsub : exactSupportFinset C S ⊆ hfin.toFinset.erase 0 := by
        intro c hc
        rw [mem_exactSupportFinset_iff] at hc
        rw [Finset.mem_erase, Set.Finite.mem_toFinset, SetLike.mem_coe,
          mem_supportBoundedSubspace_iff]
        refine ⟨?_, hc.1, fun i hiS ↦ ?_⟩
        · intro hc0
          have hS_empty : S = ∅ := by
            ext i
            simpa [hc0] using congrArg (fun t : Finset ι ↦ i ∈ t) hc.2.symm
          rw [hS_empty, Finset.card_empty] at hScard
          have hd_pos : 0 < (C : Set (ι → F)).hammingMinDist := by
            rw [hC.hammingMinDist_eq]
            omega
          omega
        · by_contra hci
          exact hiS (hc.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)
      have h0mem : (0 : ι → F) ∈ hfin.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact (supportBoundedSubspace C S).zero_mem
      have hcard_le : (exactSupportFinset C S).card ≤ hfin.toFinset.card - 1 := by
        simpa [Finset.card_erase_of_mem h0mem] using Finset.card_le_card hsub
      have hfin_card : hfin.toFinset.card =
          Fintype.card F ^ (w - (C : Set (ι → F)).hammingMinDist + 1) := by
        rw [← Set.ncard_eq_toFinset_card _ hfin, Set.ncard_def]
        exact (natCard_supportBoundedSubspace_eq_pow_of_isMDS hC (hScard ▸ hwd)).trans
          (by rw [hScard])
      omega
    rw [weightDistribution_eq_sum_powersetCard]
    calc
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard w, (exactSupportFinset C S).card
        ≤ ∑ _S ∈ (Finset.univ : Finset ι).powersetCard w,
            (Fintype.card F ^ (w - (C : Set (ι → F)).hammingMinDist + 1) - 1) :=
          Finset.sum_le_sum hS_le
      _ = (Fintype.card ι).choose w *
            (Fintype.card F ^ (w - (C : Set (ι → F)).hammingMinDist + 1) - 1) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

/-- Power-only upper bound `A_w(C) ≤ n.choose w * q ^ (w - d + 1)` for an MDS linear code `C` and
`d ≤ w`. -/
theorem weightDistribution_le_choose_mul_pow_of_isMDS
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (hC : IsMDS C) {w : ℕ} (hwd : (C : Set (ι → F)).hammingMinDist ≤ w) :
    (C : Set (ι → F)).weightDistribution w ≤
      (Fintype.card ι).choose w * Fintype.card F ^ (w - (C : Set (ι → F)).hammingMinDist + 1) :=
  (weightDistribution_le_choose_mul_pow_sub_one_of_isMDS C hC hwd).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))

end MDSWeightDistribution

/-! ### Non-vacuity witness: weight distribution of the `[5, 3, 3]_5` Reed–Solomon code -/

section ConcreteWitness

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Exact weight distribution `(1, 0, 0, 40, 40, 44)` of the `[5, 3, 3]_5` Reed–Solomon code over
`ZMod 5`. -/
theorem weightDistribution_reedSolomonCode_zmod_five :
    let C := reedSolomonCode (id : ZMod 5 → ZMod 5) 3
    (C : Set (ZMod 5 → ZMod 5)).weightDistribution 0 = 1 ∧
      (C : Set (ZMod 5 → ZMod 5)).weightDistribution 1 = 0 ∧
      (C : Set (ZMod 5 → ZMod 5)).weightDistribution 2 = 0 ∧
      (C : Set (ZMod 5 → ZMod 5)).weightDistribution 3 = 40 ∧
      (C : Set (ZMod 5 → ZMod 5)).weightDistribution 4 = 40 ∧
      (C : Set (ZMod 5 → ZMod 5)).weightDistribution 5 = 44 := by
  intro C
  have hmds : IsMDS C := isMDS_reedSolomonCode_zmod_five
  have hd : (C : Set (ZMod 5 → ZMod 5)).hammingMinDist = 3 :=
    hammingMinDist_reedSolomonCode_zmod_five
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have hc54 : Nat.choose 5 4 = 5 := by decide
  have hc55 : Nat.choose 5 5 = 1 := by decide
  have hc41 : Nat.choose 4 1 = 4 := by decide
  have hc51 : Nat.choose 5 1 = 5 := by decide
  have hc52 : Nat.choose 5 2 = 10 := by decide
  refine ⟨Set.weightDistribution_zero C.zero_mem, ?_, ?_, ?_, ?_, ?_⟩
  · exact weightDistribution_eq_zero_of_lt_of_isMDS C hmds (by omega) (by omega)
  · exact weightDistribution_eq_zero_of_lt_of_isMDS C hmds (by omega) (by omega)
  · have h3 := int_weightDistribution_eq_of_isMDS C hmds (w := 3) (by omega)
    rw [hd, InformationTheory.mdsWeightCount_def] at h3
    norm_num [ZMod.card, hc53] at h3
    omega
  · have h4 := int_weightDistribution_eq_of_isMDS C hmds (w := 4) (by omega)
    rw [hd, InformationTheory.mdsWeightCount_def, ZMod.card] at h4
    change ((C : Set (ZMod 5 → ZMod 5)).weightDistribution 4 : ℤ) =
      (Nat.choose 5 4 : ℤ) *
        ∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j * (Nat.choose 4 j : ℤ) * ((5 : ℤ) ^ (2 - j) - 1) at h4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc54, hc41, Nat.reduceSub] at h4
    norm_num at h4
    exact_mod_cast h4
  · have h5 := int_weightDistribution_eq_of_isMDS C hmds (w := 5) (by omega)
    rw [hd, InformationTheory.mdsWeightCount_def, ZMod.card] at h5
    change ((C : Set (ZMod 5 → ZMod 5)).weightDistribution 5 : ℤ) =
      (Nat.choose 5 5 : ℤ) *
        ∑ j ∈ Finset.range 3, (-1 : ℤ) ^ j * (Nat.choose 5 j : ℤ) * ((5 : ℤ) ^ (3 - j) - 1) at h5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc55, hc51, hc52,
      Nat.reduceSub] at h5
    norm_num at h5
    exact_mod_cast h5

end ConcreteWitness

end TauCeti.LinearCode
