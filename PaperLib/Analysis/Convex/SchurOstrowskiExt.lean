/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Data.Fin.MonomialCalculus
public import TauCeti.Analysis.Convex.StdSimplex

import PaperLib.Analysis.Calculus.ScalarDiffOp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Mul

/-!
# Subset-Averaging Majorization and the Schur–Ostrowski Criterion

Building on `PaperLib.Analysis.Convex.SchurConcave` (`TauCeti.IsSymmetricSet`,
`TauCeti.IsPermInvariantOn`, `TauCeti.IsSchurConvexOn`, `TauCeti.IsSchurConcaveOn`,
`TauCeti.MajorizedBy`, `TauCeti.incSort`, `TauCeti.decSort`,
`TauCeti.exists_monotone_robinHood_chain_of_majorizedBy`), `PaperLib.Data.Fin.MonomialCalculus`
(`MultiIndex.coordDeriv`), and `TauCeti.Analysis.Convex.StdSimplex`, this module provides:

1. **Coordinate-update partial derivatives**: `MultiIndex.coordDeriv_real_eq_deriv_update`.
2. **Standard-simplex symmetry and majorization convexity**: `Convex.isSymmetricSet_stdSimplex`,
   `Convex.majorizedBy_convex_left`, and unsorted `Convex.majorizedBy_robinHood`.
3. **Subset-averaging majorization**: `Convex.subsetAvg`, `Convex.sum_subsetAvg`,
   `Convex.majorizedBy_subsetAvg`, `Convex.subsetAvg_mem_of_convex_of_isSymmetricSet`,
   `Convex.subsetAvg_mem_stdSimplex`, `Convex.subsetAvg_compl_subsetAvg`,
   `Convex.majorizedBy_twoBlockAvg`, `Convex.majorizedBy_twoBlockSimplex`,
   `Convex.majorizedBy_twoBlockOfSumEqOne`, `Convex.uniform_mem_stdSimplex`,
   `Convex.uniform_majorizedBy_of_sum_eq_one`, and `Convex.uniform_majorizedBy_of_mem_stdSimplex`.
4. **The Schur–Ostrowski first-order criterion**: `Convex.isSchurConvexOn_iff_schurOstrowski`,
   `Convex.isSchurConvex_iff_schurOstrowski`, `Convex.isSchurConcaveOn_iff_schurOstrowski`, and
   `Convex.isSchurConcave_iff_schurOstrowski`.
5. **Non-vacuity and separation witnesses**: `Convex.isSchurConvexOn_neg_mul_fin2`,
   `Convex.not_convexOn_neg_mul_fin2`, `Convex.isSchurConvex_sum_sq_fin3`,
   `Convex.convexOn_asymmetric_fin2`, and `Convex.not_isSchurConvex_asymmetric_fin2`.

## Main declarations

* `MultiIndex.coordDeriv_real_eq_deriv_update`
* `Convex.isSymmetricSet_stdSimplex`, `Convex.majorizedBy_convex_left`,
  `Convex.majorizedBy_robinHood`
* `Convex.subsetAvg`, `Convex.subsetAvg_def`, `Convex.subsetAvg_apply`, `Convex.sum_subsetAvg`,
  `Convex.majorizedBy_subsetAvg`, `Convex.subsetAvg_mem_of_convex_of_isSymmetricSet`,
  `Convex.subsetAvg_mem_stdSimplex`, `Convex.subsetAvg_compl_subsetAvg`,
  `Convex.majorizedBy_twoBlockAvg`, `Convex.majorizedBy_twoBlockSimplex`,
  `Convex.majorizedBy_twoBlockOfSumEqOne`, `Convex.uniform_mem_stdSimplex`,
  `Convex.uniform_majorizedBy_of_sum_eq_one`, `Convex.uniform_majorizedBy_of_mem_stdSimplex`
* `Convex.isSchurConvexOn_iff_schurOstrowski`, `Convex.isSchurConvex_iff_schurOstrowski`,
  `Convex.isSchurConcaveOn_iff_schurOstrowski`, `Convex.isSchurConcave_iff_schurOstrowski`
* `Convex.isSchurConvexOn_neg_mul_fin2`, `Convex.not_convexOn_neg_mul_fin2`,
  `Convex.isSchurConvex_sum_sq_fin3`, `Convex.convexOn_asymmetric_fin2`,
  `Convex.not_isSchurConvex_asymmetric_fin2`

## References

* Nicolas Resch, Chen Yuan, Yihan Zhang, *Zero-Rate Thresholds and New Capacity Bounds for
  List-Decoding and List-Recovery*, arXiv:2210.07754 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

/-! ### 1. Coordinate partial derivative via one-variable coordinate updates -/

namespace MultiIndex

/-- At any point `x : Fin n → ℝ` where `f : (Fin n → ℝ) → E` is Fréchet differentiable over `ℝ`,
the `i`-th coordinate partial derivative `MultiIndex.coordDeriv ℝ i f x` coincides with the
one-variable derivative `deriv (fun t ↦ f (Function.update x i t)) (x i)`. -/
theorem coordDeriv_real_eq_deriv_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {i : Fin n} {f : (Fin n → ℝ) → E} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) :
    coordDeriv ℝ i f x = deriv (fun t ↦ f (Function.update x i t)) (x i) := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  refine ((hf'.comp (x i) (hasFDerivAt_update x (x i))).hasDerivAt.deriv.trans ?_).symm
  rw [coordDeriv_apply, ContinuousLinearMap.comp_apply]
  congr 1
  ext j
  by_cases hj : j = i <;> simp [hj]

end MultiIndex

/-! ### 2. Standard-simplex symmetry, Robin Hood majorization, and subset averaging -/

namespace Convex

open TauCeti

section SubsetAveraging

variable {n : ℕ}

/-- The standard simplex (the range of weight vectors of `Convexity.StdSimplex ℝ (Fin n)`) is
permutation-symmetric in the sense of `TauCeti.IsSymmetricSet`. -/
theorem isSymmetricSet_stdSimplex (n : ℕ) :
    IsSymmetricSet
      (Set.range fun t : Convexity.StdSimplex ℝ (Fin n) ↦ (t.weights : Fin n → ℝ)) := by
  rw [isSymmetricSet_iff]
  rintro _ ⟨t, rfl⟩ σ
  refine ⟨⟨t.weights.embDomain σ.symm.toEmbedding, fun i ↦ ?_, ?_⟩, ?_⟩
  · rw [show i = σ.symm.toEmbedding (σ i) by simp, Finsupp.embDomain_apply_self]
    exact t.nonneg (σ i)
  · rw [Finsupp.sum_embDomain]
    exact t.total
  · ext i
    simpa using Finsupp.embDomain_apply_self σ.symm.toEmbedding t.weights (σ i)

/-- **Left convexity of majorization:** if `x₁ ≺ y` and `x₂ ≺ y`, then any convex combination
`a • x₁ + b • x₂` (`0 ≤ a`, `0 ≤ b`, `a + b = 1`) satisfies `a • x₁ + b • x₂ ≺ y`. -/
theorem majorizedBy_convex_left {x₁ x₂ y : Fin n → ℝ} {a b : ℝ}
    (hx₁ : MajorizedBy x₁ y) (hx₂ : MajorizedBy x₂ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    MajorizedBy (a • x₁ + b • x₂) y :=
  (convex_setOf_majorizedBy y) hx₁ hx₂ ha hb hab

/-- Any unsorted Robin Hood transfer moving mass `δ ∈ [0, u i - u j]` from coordinate `i` to
coordinate `j` is majorized by `u`. -/
theorem majorizedBy_robinHood (u : Fin n → ℝ) (i j : Fin n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ u i - u j) : MajorizedBy (robinHood u i j δ) u :=
  (convex_setOf_majorizedBy u).robinHood_mem (MajorizedBy.refl u)
    ((MajorizedBy.refl u).comp_perm_left (Equiv.swap i j)) hδ hδ'

private lemma card_filter_val_lt' {m : ℕ} (hm : m ≤ n) :
    #(univ.filter fun i : Fin n ↦ i.val < m) = m := by
  have hbij : (univ.filter fun i : Fin n ↦ i.val < m) = univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]

private lemma prefixSum_decSort_eq_sum_card' {m : ℕ} (hm : m ≤ n) (z : Fin n → ℝ) :
    ∃ S : Finset (Fin n), S.card = m ∧ prefixSum m (decSort z) = ∑ i ∈ S, z i := by
  refine ⟨(univ.filter fun i : Fin n ↦ i.val < m).map (Tuple.sortDesc z).toEmbedding,
    by rw [card_map, card_filter_val_lt' hm], ?_⟩
  rw [prefixSum_def, sum_map]
  exact sum_congr rfl fun i _ ↦ by rw [decSort_eq_comp_sortDesc]; rfl

/-- **Coordinate-subset averaging operator** `subsetAvg T x` on `Fin n → ℝ`: replaces every
coordinate `i ∈ T` by the arithmetic mean `(∑ j ∈ T, x j) / T.card` while leaving coordinates
`i ∉ T` unchanged (in particular `subsetAvg ∅ x = x`). -/
noncomputable def subsetAvg (T : Finset (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ T then (∑ j ∈ T, x j) / (T.card : ℝ) else x i

/-- Definitional expansion of `Convex.subsetAvg`. -/
theorem subsetAvg_def (T : Finset (Fin n)) (x : Fin n → ℝ) :
    subsetAvg T x = fun i ↦ if i ∈ T then (∑ j ∈ T, x j) / (T.card : ℝ) else x i := by rfl

/-- Pointwise evaluation of `Convex.subsetAvg`. -/
theorem subsetAvg_apply (T : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    subsetAvg T x i = if i ∈ T then (∑ j ∈ T, x j) / (T.card : ℝ) else x i := by rfl

/-- On coordinates `i ∈ T`, `subsetAvg T x i` equals the arithmetic mean over `T`. -/
@[simp, grind =]
theorem subsetAvg_apply_of_mem {T : Finset (Fin n)} (x : Fin n → ℝ) {i : Fin n} (hi : i ∈ T) :
    subsetAvg T x i = (∑ j ∈ T, x j) / (T.card : ℝ) := by
  simp [subsetAvg_apply, hi]

/-- Off `T`, `subsetAvg T x i` coincides with `x i`. -/
@[simp, grind =]
theorem subsetAvg_apply_of_notMem {T : Finset (Fin n)} (x : Fin n → ℝ) {i : Fin n} (hi : i ∉ T) :
    subsetAvg T x i = x i := by
  simp [subsetAvg_apply, hi]

/-- Averaging over the empty coordinate set acts as the identity. -/
@[simp, grind =]
theorem subsetAvg_empty (x : Fin n → ℝ) : subsetAvg ∅ x = x := by
  ext i
  simp

/-- Coordinate-subset averaging preserves the total coordinate sum `∑ i, x i`. -/
@[simp, grind =]
theorem sum_subsetAvg (T : Finset (Fin n)) (x : Fin n → ℝ) :
    ∑ i, subsetAvg T x i = ∑ i, x i := by
  rw [← sum_add_sum_compl T (subsetAvg T x), ← sum_add_sum_compl T x]
  congr 1
  · rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    · have hne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
      calc ∑ i ∈ T, subsetAvg T x i
          = ∑ _i ∈ T, (∑ j ∈ T, x j) / (T.card : ℝ) :=
              sum_congr rfl fun i hi ↦ subsetAvg_apply_of_mem x hi
        _ = (T.card : ℝ) * ((∑ j ∈ T, x j) / (T.card : ℝ)) := by simp
        _ = ∑ j ∈ T, x j := mul_div_cancel₀ _ hne
  · exact sum_congr rfl fun i hi ↦ subsetAvg_apply_of_notMem x (mem_compl.mp hi)

private lemma card_powersetCard_mem {T : Finset (Fin n)} {j : Fin n} (hj : j ∈ T)
    {r : ℕ} (hr : 0 < r) :
    #((T.powersetCard r).filter fun U ↦ j ∈ U) = (T.card - 1).choose (r - 1) := by
  rw [← card_erase_of_mem hj, ← card_powersetCard (r - 1) (T.erase j)]
  refine card_bij (fun U _ ↦ U.erase j) (fun U hU ↦ ?_) (fun U₁ hU₁ U₂ hU₂ heq ↦ ?_)
    (fun V hV ↦ ?_)
  · obtain ⟨hUT, hjU⟩ := mem_filter.mp hU
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hUT
    exact mem_powersetCard.mpr ⟨erase_subset_erase j hsub, by rw [card_erase_of_mem hjU, hcard]⟩
  · have hj₁ : j ∈ U₁ := (mem_filter.mp hU₁).2
    have hj₂ : j ∈ U₂ := (mem_filter.mp hU₂).2
    rw [← insert_erase hj₁, heq, insert_erase hj₂]
  · obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hV
    have hjV : j ∉ V := fun h ↦ notMem_erase j T (hsub h)
    refine ⟨insert j V, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hj
      (hsub.trans (erase_subset j T)), ?_⟩, mem_insert_self j V⟩, erase_insert hjV⟩
    rw [card_insert_of_notMem hjV, hcard, Nat.sub_add_cancel hr]

/-- **Subset-averaging majorization:** replacing the coordinates of `x` on any subset `T` by their
arithmetic mean produces a tuple majorized by `x`. -/
theorem majorizedBy_subsetAvg (T : Finset (Fin n)) (x : Fin n → ℝ) :
    MajorizedBy (subsetAvg T x) x := by
  rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨weaklySubmajorizedBy_def.mpr fun k ↦ ?_, sum_subsetAvg T x⟩
  rw [← prefixSum_min k, ← prefixSum_min k (decSort x)]
  set m := min k n
  obtain ⟨S, hScard, hps⟩ := prefixSum_decSort_eq_sum_card' (min_le_right k n) (subsetAvg T x)
  rw [hps]
  have hsplit : ∑ i ∈ S, subsetAvg T x i =
      (∑ i ∈ S \ T, x i) + ((S ∩ T).card : ℝ) * ((∑ j ∈ T, x j) / (T.card : ℝ)) := by
    calc ∑ i ∈ S, subsetAvg T x i
        = ∑ i ∈ (S \ T) ∪ (S ∩ T), subsetAvg T x i := by rw [sdiff_union_inter]
      _ = (∑ i ∈ S \ T, subsetAvg T x i) + (∑ i ∈ S ∩ T, subsetAvg T x i) :=
            sum_union (disjoint_sdiff_inter S T)
      _ = (∑ i ∈ S \ T, x i) + ((S ∩ T).card : ℝ) * ((∑ j ∈ T, x j) / (T.card : ℝ)) := by
            congr 1
            · exact sum_congr rfl fun i hi ↦ subsetAvg_apply_of_notMem x (mem_sdiff.mp hi).2
            · calc ∑ i ∈ S ∩ T, subsetAvg T x i
                  = ∑ _i ∈ S ∩ T, (∑ j ∈ T, x j) / (T.card : ℝ) :=
                      sum_congr rfl fun i hi ↦ subsetAvg_apply_of_mem x (mem_inter.mp hi).2
                _ = ((S ∩ T).card : ℝ) * ((∑ j ∈ T, x j) / (T.card : ℝ)) := by simp
  set r := (S ∩ T).card
  set t := T.card
  have hr_le_t : r ≤ t := card_le_card inter_subset_right
  have hm_split : (S \ T).card + r = m := (card_sdiff_add_card_inter S T).trans hScard
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hST : S \ T = S := by
      have hempty : S ∩ T = ∅ := card_eq_zero.mp hr0
      simpa [hempty] using sdiff_union_inter S T
    rw [hsplit, hr0, Nat.cast_zero, zero_mul, add_zero, hST]
    simpa only [hScard] using sum_le_prefixSum_decSort x S
  · have ht_pos : 0 < t := lt_of_lt_of_le hr_pos hr_le_t
    set Ω := T.powersetCard r
    have hΩ_card : Ω.card = t.choose r := card_powersetCard r T
    have hchoose_pos : 0 < (t.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr_le_t)
    have hU_bound : ∀ U ∈ Ω, (∑ i ∈ S \ T, x i) + (∑ j ∈ U, x j) ≤ prefixSum m (decSort x) := by
      intro U hU
      obtain ⟨hUT, hUcard⟩ := mem_powersetCard.mp hU
      have hdisj : Disjoint (S \ T) U := disjoint_sdiff_self_left.mono_right hUT
      have hcard_union : ((S \ T) ∪ U).card = m := by
        rw [card_union_of_disjoint hdisj, hUcard, hm_split]
      rw [← sum_union hdisj]
      simpa only [hcard_union] using sum_le_prefixSum_decSort x ((S \ T) ∪ U)
    have hsum_Ω_le :
        ∑ U ∈ Ω, ((∑ i ∈ S \ T, x i) + (∑ j ∈ U, x j)) ≤
          (t.choose r : ℝ) * prefixSum m (decSort x) := by
      calc ∑ U ∈ Ω, ((∑ i ∈ S \ T, x i) + (∑ j ∈ U, x j))
          ≤ ∑ _U ∈ Ω, prefixSum m (decSort x) := sum_le_sum hU_bound
        _ = (t.choose r : ℝ) * prefixSum m (decSort x) := by simp [hΩ_card]
    have hdouble :
        ∑ U ∈ Ω, ∑ j ∈ U, x j = ((t - 1).choose (r - 1) : ℝ) * ∑ j ∈ T, x j := by
      have hsub_sum : ∀ U ∈ Ω, ∑ j ∈ U, x j = ∑ j ∈ T, if j ∈ U then x j else 0 := fun U hU ↦ by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hU).1]
      rw [sum_congr rfl hsub_sum, sum_comm]
      calc ∑ j ∈ T, ∑ U ∈ Ω, (if j ∈ U then x j else 0)
          = ∑ j ∈ T, ((Ω.filter fun U ↦ j ∈ U).card : ℝ) * x j :=
              sum_congr rfl fun j _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ = ∑ j ∈ T, ((t - 1).choose (r - 1) : ℝ) * x j :=
              sum_congr rfl fun j hj ↦ by rw [card_powersetCard_mem hj hr_pos]
        _ = ((t - 1).choose (r - 1) : ℝ) * ∑ j ∈ T, x j := (mul_sum T x _).symm
    have hbinom_nat : t * (t - 1).choose (r - 1) = t.choose r * r := by
      have h := Nat.add_one_mul_choose_eq (t - 1) (r - 1)
      rwa [Nat.sub_add_cancel ht_pos, Nat.sub_add_cancel hr_pos] at h
    have hbinom : (t : ℝ) * ((t - 1).choose (r - 1) : ℝ) = (t.choose r : ℝ) * (r : ℝ) := by
      exact_mod_cast hbinom_nat
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
    have hratio : ((t - 1).choose (r - 1) : ℝ) = (t.choose r : ℝ) * ((r : ℝ) / (t : ℝ)) := by
      rw [mul_div_assoc', eq_div_iff ht_ne, mul_comm]
      exact hbinom
    rw [sum_add_distrib, sum_const, hΩ_card, nsmul_eq_mul, hdouble, hratio] at hsum_Ω_le
    have hdiv :
        (t.choose r : ℝ) *
            ((∑ i ∈ S \ T, x i) + (r : ℝ) * ((∑ j ∈ T, x j) / (t : ℝ))) ≤
          (t.choose r : ℝ) * prefixSum m (decSort x) := by
      linarith [show (t.choose r : ℝ) * ((r : ℝ) / (t : ℝ)) * ∑ j ∈ T, x j =
        (t.choose r : ℝ) * ((r : ℝ) * ((∑ j ∈ T, x j) / (t : ℝ))) by ring]
    rw [hsplit]
    exact le_of_mul_le_mul_left hdiv hchoose_pos

/-- Any convex symmetric set `s ⊆ ℝ^n` is closed under `subsetAvg T`. -/
theorem subsetAvg_mem_of_convex_of_isSymmetricSet {s : Set (Fin n → ℝ)} (hs_conv : Convex ℝ s)
    (hs_sym : IsSymmetricSet s) (T : Finset (Fin n)) {x : Fin n → ℝ} (hx : x ∈ s) :
    subsetAvg T x ∈ s :=
  (majorizedBy_subsetAvg T x).mem_of_convex_of_isSymmetricSet hs_conv hs_sym hx

/-- The standard simplex is closed under `subsetAvg T` for every `T : Finset (Fin n)`. -/
theorem subsetAvg_mem_stdSimplex (T : Finset (Fin n)) {x : Fin n → ℝ}
    (hx : x ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ (s.weights : Fin n → ℝ)) :
    subsetAvg T x ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ (s.weights : Fin n → ℝ) :=
  subsetAvg_mem_of_convex_of_isSymmetricSet
    (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin n))
    (isSymmetricSet_stdSimplex n) T hx

/-- Explicit coordinate formula for iterated two-block averaging `subsetAvg Tᶜ (subsetAvg T x)`. -/
theorem subsetAvg_compl_subsetAvg (T : Finset (Fin n)) (x : Fin n → ℝ) :
    subsetAvg Tᶜ (subsetAvg T x) =
      fun i ↦ if i ∈ T then (∑ j ∈ T, x j) / (T.card : ℝ)
        else (∑ j ∈ Tᶜ, x j) / (Tᶜ.card : ℝ) := by
  ext i
  by_cases hi : i ∈ T
  · have hni : i ∉ Tᶜ := by simp [hi]
    simp [hi, hni]
  · have hci : i ∈ Tᶜ := mem_compl.mpr hi
    simp only [subsetAvg_apply_of_mem _ hci, hi, ↓reduceIte]
    congr 1
    exact sum_congr rfl fun j hj ↦ subsetAvg_apply_of_notMem x (mem_compl.mp hj)

/-- **Two-block averaging majorization:** averaging `x` over `T` and then over `Tᶜ` yields the
two-level vector taking `(∑ j ∈ T, x j) / T.card` on `T` and `(∑ j ∈ Tᶜ, x j) / Tᶜ.card` on `Tᶜ`,
which is majorized by `x`. -/
theorem majorizedBy_twoBlockAvg (T : Finset (Fin n)) (x : Fin n → ℝ) :
    subsetAvg Tᶜ (subsetAvg T x) =
        (fun i ↦ if i ∈ T then (∑ j ∈ T, x j) / (T.card : ℝ)
          else (∑ j ∈ Tᶜ, x j) / (Tᶜ.card : ℝ)) ∧
      MajorizedBy
        (fun i ↦ if i ∈ T then (∑ j ∈ T, x j) / (T.card : ℝ)
          else (∑ j ∈ Tᶜ, x j) / (Tᶜ.card : ℝ)) x := by
  refine ⟨subsetAvg_compl_subsetAvg T x, ?_⟩
  rw [← subsetAvg_compl_subsetAvg T x]
  exact (majorizedBy_subsetAvg Tᶜ (subsetAvg T x)).trans (majorizedBy_subsetAvg T x)

/-- **Two-block simplex averaging:** if `x` lies in the standard simplex on `Fin q`,
`T : Finset (Fin q)` has cardinality `ℓ` with `1 ≤ ℓ < q`, and `∑ j ∈ T, x j = 1 - w`, then the
two-level vector equal to `(1 - w) / ℓ` on `T` and `w / (q - ℓ)` off `T` belongs to the standard
simplex and is majorized by `x`. -/
theorem majorizedBy_twoBlockSimplex {q ℓ : ℕ} {x : Fin q → ℝ}
    (hx : x ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin q) ↦ (s.weights : Fin q → ℝ))
    {T : Finset (Fin q)} (hT : T.card = ℓ) (hℓ₁ : 1 ≤ ℓ) (hℓ₂ : ℓ < q)
    {w : ℝ} (hw : ∑ j ∈ T, x j = 1 - w) :
    ((fun i : Fin q ↦ if i ∈ T then (1 - w) / (ℓ : ℝ) else w / ((q - ℓ : ℕ) : ℝ)) ∈
        Set.range fun s : Convexity.StdSimplex ℝ (Fin q) ↦ (s.weights : Fin q → ℝ)) ∧
      MajorizedBy
        (fun i : Fin q ↦ if i ∈ T then (1 - w) / (ℓ : ℝ) else w / ((q - ℓ : ℕ) : ℝ)) x := by
  obtain ⟨hx_nonneg, hx_sum⟩ :=
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
  have hTc_card : Tᶜ.card = q - ℓ := by
    rw [card_compl, Fintype.card_fin, hT]
  have hTc_sum : ∑ j ∈ Tᶜ, x j = w := by
    have htot := sum_add_sum_compl T x
    linarith
  have h1w_nonneg : 0 ≤ 1 - w := hw ▸ sum_nonneg fun j _ ↦ hx_nonneg j
  have hw_nonneg : 0 ≤ w := hTc_sum ▸ sum_nonneg fun j _ ↦ hx_nonneg j
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ₁
  have hqℓ_pos : (0 : ℝ) < ((q - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hℓ₂)
  set u : Fin q → ℝ := fun i ↦ if i ∈ T then (1 - w) / (ℓ : ℝ) else w / ((q - ℓ : ℕ) : ℝ)
  have hu_eq : u = subsetAvg Tᶜ (subsetAvg T x) := by
    rw [subsetAvg_compl_subsetAvg, hT, hTc_card, hw, hTc_sum]
  refine ⟨Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · dsimp only [u]
    split_ifs
    · exact div_nonneg h1w_nonneg hℓ_pos.le
    · exact div_nonneg hw_nonneg hqℓ_pos.le
  · rw [← sum_add_sum_compl T u]
    have hsum1 : ∑ i ∈ T, u i = 1 - w := by
      calc ∑ i ∈ T, u i
          = ∑ _i ∈ T, (1 - w) / (ℓ : ℝ) := sum_congr rfl fun i hi ↦ by simp [u, hi]
        _ = (ℓ : ℝ) * ((1 - w) / (ℓ : ℝ)) := by simp [hT]
        _ = 1 - w := mul_div_cancel₀ _ hℓ_pos.ne'
    have hsum2 : ∑ i ∈ Tᶜ, u i = w := by
      calc ∑ i ∈ Tᶜ, u i
          = ∑ _i ∈ Tᶜ, w / ((q - ℓ : ℕ) : ℝ) :=
              sum_congr rfl fun i hi ↦ by simp [u, mem_compl.mp hi]
        _ = ((q - ℓ : ℕ) : ℝ) * (w / ((q - ℓ : ℕ) : ℝ)) := by simp [hTc_card]
        _ = w := mul_div_cancel₀ _ hqℓ_pos.ne'
    linarith
  · rw [hu_eq]
    exact (majorizedBy_subsetAvg Tᶜ (subsetAvg T x)).trans (majorizedBy_subsetAvg T x)

/-- Coordinatewise `(∀ i, 0 ≤ x i)` / `∑ i, x i = 1` form of `majorizedBy_twoBlockSimplex`. -/
theorem majorizedBy_twoBlockOfSumEqOne {q ℓ : ℕ} {x : Fin q → ℝ}
    (hx₀ : ∀ i, 0 ≤ x i) (hx₁ : ∑ i, x i = 1)
    {T : Finset (Fin q)} (hT : T.card = ℓ) (hℓ₁ : 1 ≤ ℓ) (hℓ₂ : ℓ < q)
    {w : ℝ} (hw : ∑ j ∈ T, x j = 1 - w) :
    (∀ i : Fin q, 0 ≤ (if i ∈ T then (1 - w) / (ℓ : ℝ) else w / ((q - ℓ : ℕ) : ℝ))) ∧
      (∑ i : Fin q, (if i ∈ T then (1 - w) / (ℓ : ℝ) else w / ((q - ℓ : ℕ) : ℝ)) = 1) ∧
      MajorizedBy
        (fun i : Fin q ↦ if i ∈ T then (1 - w) / (ℓ : ℝ) else w / ((q - ℓ : ℕ) : ℝ)) x := by
  obtain ⟨hmem, hmaj⟩ := majorizedBy_twoBlockSimplex
    (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hx₀, hx₁⟩) hT hℓ₁ hℓ₂ hw
  obtain ⟨hu₀, hu₁⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hmem
  exact ⟨hu₀, hu₁, hmaj⟩

/-- For `0 < n`, the uniform vector `fun _ : Fin n ↦ (1 : ℝ) / n` belongs to the standard
simplex. -/
theorem uniform_mem_stdSimplex (hn : 0 < n) :
    (fun _ : Fin n ↦ (1 : ℝ) / n) ∈
      Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ (s.weights : Fin n → ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun _ ↦ div_nonneg zero_le_one hn_pos.le, ?_⟩
  simp [hn_pos.ne']

/-- Every tuple `x : Fin n → ℝ` (`0 < n`) with `∑ i, x i = 1` majorizes `fun _ ↦ (1 : ℝ) / n`. -/
theorem uniform_majorizedBy_of_sum_eq_one (hn : 0 < n) {x : Fin n → ℝ} (hx_sum : ∑ i, x i = 1) :
    MajorizedBy (fun _ : Fin n ↦ (1 : ℝ) / n) x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have huniv : subsetAvg Finset.univ x = fun _ : Fin n ↦ (1 : ℝ) / n := by
    ext i
    rw [subsetAvg_apply_of_mem x (mem_univ i), card_univ, Fintype.card_fin, hx_sum]
  rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨?_, ?_⟩
  · rw [← huniv]
    exact (majorizedBy_subsetAvg Finset.univ x).weaklySubmajorizedBy
  · calc ∑ _i : Fin n, (1 : ℝ) / n
        = (n : ℝ) * ((1 : ℝ) / n) := by simp
      _ = 1 := mul_one_div_cancel hn_ne
      _ = ∑ i, x i := hx_sum.symm

/-- **Majorization of the uniform distribution:** every vector `x` in the standard simplex on
`Fin n` (`0 < n`) majorizes the uniform probability vector `fun _ ↦ (1 : ℝ) / n`. -/
theorem uniform_majorizedBy_of_mem_stdSimplex (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ (s.weights : Fin n → ℝ)) :
    MajorizedBy (fun _ : Fin n ↦ (1 : ℝ) / n) x :=
  uniform_majorizedBy_of_sum_eq_one hn
    (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx).2

end SubsetAveraging

/-! ### 3. The Schur–Ostrowski first-order criterion -/

section SchurOstrowski

variable {n : ℕ}

private lemma schurOstrowski_necessity {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hs_conv : Convex ℝ s) (hs_sym : IsSymmetricSet s)
    (hf_diff : ∀ x ∈ s, DifferentiableAt ℝ f x) (hf : IsSchurConvexOn s f) :
    ∀ x ∈ s, ∀ i j : Fin n,
      0 ≤ (x i - x j) * (MultiIndex.coordDeriv ℝ i f x - MultiIndex.coordDeriv ℝ j f x) := by
  intro x hx i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  set v : Fin n → ℝ := x ∘ Equiv.swap i j - x
  set γ : ℝ → Fin n → ℝ := fun t ↦ x + t • v
  have hγ_conv : ∀ t : ℝ, γ t = (1 - t) • x + t • (x ∘ Equiv.swap i j) := fun t ↦ by
    ext k
    simp only [γ, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, comp_apply]
    ring
  have hγ_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f (γ t) ≤ f x := fun t ht ↦ by
    have hmem : γ t ∈ s := by
      rw [hγ_conv]
      exact hs_conv hx ((isSymmetricSet_iff.mp hs_sym) hx (Equiv.swap i j))
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmaj : MajorizedBy (γ t) x := by
      rw [hγ_conv]
      exact majorizedBy_convex_left (MajorizedBy.refl x)
        ((MajorizedBy.refl x).comp_perm_left (Equiv.swap i j))
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    exact (isSchurConvexOn_iff.mp hf) hmem hx hmaj
  have hγ_deriv : HasDerivAt γ v 0 := by
    simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by
    simpa [γ] using (hf_diff x hx).hasFDerivAt
  have hcomp_deriv : HasDerivAt (f ∘ γ) (fderiv ℝ f x v) 0 :=
    hf0.comp_hasDerivAt 0 hγ_deriv
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ • ((f ∘ γ) (0 + t) - (f ∘ γ) 0) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hle : f (γ t) - f x ≤ 0 := sub_nonpos.mpr (hγ_le t ht)
    have h0 : γ 0 = x := by simp [γ]
    simp only [comp_apply, zero_add, h0, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) hle
  have hd_nonpos : fderiv ℝ f x v ≤ 0 :=
    le_of_tendsto hcomp_deriv.tendsto_slope_zero_right hev
  have hv_eq : v = (x i - x j) • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) := by
    ext k
    simp only [v, Pi.sub_apply, comp_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  have hdf : fderiv ℝ f x v =
      -((x i - x j) * (MultiIndex.coordDeriv ℝ i f x - MultiIndex.coordDeriv ℝ j f x)) := by
    rw [hv_eq, map_smul, map_sub, smul_eq_mul, MultiIndex.coordDeriv_apply,
      MultiIndex.coordDeriv_apply]
    ring
  linarith

private lemma schurOstrowski_step_le {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hs_conv : Convex ℝ s) (hs_sym : IsSymmetricSet s)
    (hf_diff : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hf_ost : ∀ x ∈ s, ∀ i j : Fin n,
      0 ≤ (x i - x j) * (MultiIndex.coordDeriv ℝ i f x - MultiIndex.coordDeriv ℝ j f x))
    {u v : Fin n → ℝ} (hu : u ∈ s) (hstep : IsMonotoneRobinHoodStep u v) :
    v ∈ s ∧ f v ≤ f u := by
  rcases isMonotoneRobinHoodStep_iff.mp hstep with ⟨_, hv_mono, i, j, δ, hij, hδ, hδ', rfl⟩
  have hv_mem : robinHood u j i δ ∈ s :=
    hs_conv.robinHood_mem hu ((isSymmetricSet_iff.mp hs_sym) hu (Equiv.swap j i)) hδ hδ'
  refine ⟨hv_mem, ?_⟩
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have h0 : robinHood u j i 0 = u := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [hij.ne']
      · by_cases hki : k = i
        · subst hki; simp [hij.ne']
        · simp [robinHood_apply_of_ne u hkj hki]
    rw [h0]
  · have h2δ : 2 * δ ≤ u j - u i := by
      have hord := hv_mono hij.le
      rw [robinHood_apply_right u hij.ne', robinHood_apply_left u hij.ne'] at hord
      linarith
    set d : Fin n → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
    set γ : ℝ → Fin n → ℝ := fun t ↦ robinHood u j i t
    have hγ_aff : γ = fun t ↦ u + t • d := by
      ext t k
      simp only [γ, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hkj : k = j
      · subst hkj
        simp only [robinHood_apply_left u hij.ne', Pi.single_eq_of_ne hij.ne', Pi.single_eq_same]
        ring
      · by_cases hki : k = i
        · subst hki
          simp only [robinHood_apply_right u hij.ne', Pi.single_eq_same, Pi.single_eq_of_ne hij.ne]
          ring
        · simp only [robinHood_apply_of_ne u hkj hki, Pi.single_eq_of_ne hki,
            Pi.single_eq_of_ne hkj]
          ring
    have hγ_mem : ∀ t ∈ Set.Icc 0 δ, γ t ∈ s := fun t ht ↦
      hs_conv.robinHood_mem hu ((isSymmetricSet_iff.mp hs_sym) hu (Equiv.swap j i)) ht.1
        (ht.2.trans hδ')
    have hγ_deriv : ∀ t ∈ Set.Icc 0 δ,
        HasDerivAt (f ∘ γ)
          (MultiIndex.coordDeriv ℝ i f (γ t) - MultiIndex.coordDeriv ℝ j f (γ t)) t := by
      intro t ht
      have hd_γ : HasDerivAt γ d t := by
        rw [hγ_aff]
        simpa [one_smul] using ((hasDerivAt_id t).smul_const d).const_add u
      have hdf_t : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
        (hf_diff (γ t) (hγ_mem t ht)).hasFDerivAt
      refine (hdf_t.comp_hasDerivAt t hd_γ).congr_deriv ?_
      simp [d, map_sub, MultiIndex.coordDeriv_apply]
    have hbound : ∀ t ∈ Set.Ico 0 δ,
        MultiIndex.coordDeriv ℝ i f (γ t) - MultiIndex.coordDeriv ℝ j f (γ t) ≤ 0 := by
      intro t ht
      have hgap_pos : 0 < γ t j - γ t i := by
        simp only [γ, robinHood_apply_left u hij.ne', robinHood_apply_right u hij.ne']
        linarith [ht.2]
      have host := hf_ost (γ t) (hγ_mem t (Set.Ico_subset_Icc_self ht)) j i
      have hnonneg : 0 ≤ MultiIndex.coordDeriv ℝ j f (γ t) - MultiIndex.coordDeriv ℝ i f (γ t) :=
        (mul_nonneg_iff_of_pos_left hgap_pos).mp host
      linarith
    have hle := image_le_of_deriv_right_le_deriv_boundary
      (f := f ∘ γ)
      (f' := fun t ↦ MultiIndex.coordDeriv ℝ i f (γ t) - MultiIndex.coordDeriv ℝ j f (γ t))
      (B := fun _ ↦ (f ∘ γ) 0) (B' := fun _ ↦ 0)
      (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hγ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      le_rfl continuousOn_const
      (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici t) ((f ∘ γ) 0)) hbound
      (⟨hδ_pos.le, le_rfl⟩ : δ ∈ Set.Icc 0 δ)
    have hγ0 : γ 0 = u := by simp [hγ_aff]
    simpa [comp_apply, γ, hγ0] using hle

/-- **Schur–Ostrowski first-order criterion on symmetric convex domains:** if `s ⊆ ℝ^n` is convex
and permutation-symmetric (`TauCeti.IsSymmetricSet`) and `f : (Fin n → ℝ) → ℝ` is differentiable
at every point of `s`, then `TauCeti.IsSchurConvexOn s f` holds if and only if `f` is
permutation-invariant on `s` (`TauCeti.IsPermInvariantOn s f`) and
`0 ≤ (x i - x j) * (∂_i f(x) - ∂_j f(x))` for all `x ∈ s` and `i, j : Fin n`. -/
theorem isSchurConvexOn_iff_schurOstrowski {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hs_conv : Convex ℝ s) (hs_sym : IsSymmetricSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    IsSchurConvexOn s f ↔
      IsPermInvariantOn s f ∧
        ∀ x ∈ s, ∀ i j : Fin n,
          0 ≤ (x i - x j) * (MultiIndex.coordDeriv ℝ i f x - MultiIndex.coordDeriv ℝ j f x) := by
  refine ⟨fun hschur ↦ ⟨hschur.isPermInvariantOn hs_sym,
    schurOstrowski_necessity hs_conv hs_sym hf hschur⟩, ?_⟩
  rintro ⟨hperm, host⟩
  rw [isSchurConvexOn_iff]
  intro x hx y hy hxy
  have hx_inc : incSort x ∈ s := hs_sym.incSort_mem hx
  have hy_inc : incSort y ∈ s := hs_sym.incSort_mem hy
  have hfx : f (incSort x) = f x := hperm.apply_incSort_eq hx
  have hfy : f (incSort y) = f y := hperm.apply_incSort_eq hy
  have hxy_inc : MajorizedBy (incSort x) (incSort y) := by
    rw [incSort_def, incSort_def]
    exact (hxy.comp_perm_left (Tuple.sort x)).comp_perm_right (Tuple.sort y)
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    exists_monotone_robinHood_chain_of_majorizedBy (incSort_monotone x) (incSort_monotone y) hxy_inc
  suffices ∀ k : Fin (m + 1), u k ∈ s ∧ f (u k) ≤ f (u 0) by
    have hlast := (this (Fin.last m)).2
    rwa [hulast, hu0, hfx, hfy] at hlast
  intro k
  induction k using Fin.induction with
  | zero => exact ⟨hu0 ▸ hy_inc, le_rfl⟩
  | succ k ih =>
    obtain ⟨hmem, hstep_le⟩ :=
      schurOstrowski_step_le hs_conv hs_sym hf host ih.1 (hustep k)
    exact ⟨hmem, hstep_le.trans ih.2⟩

/-- **Global Schur–Ostrowski criterion on `ℝ^n`:** a globally differentiable function
`f : (Fin n → ℝ) → ℝ` is Schur-convex (`TauCeti.IsSchurConvex f`) if and only if it is
permutation-invariant (`TauCeti.IsPermInvariant f`) and satisfies
`0 ≤ (x i - x j) * (∂_i f(x) - ∂_j f(x))` everywhere. -/
theorem isSchurConvex_iff_schurOstrowski {f : (Fin n → ℝ) → ℝ} (hf : Differentiable ℝ f) :
    IsSchurConvex f ↔
      IsPermInvariant f ∧
        ∀ (x : Fin n → ℝ) (i j : Fin n),
          0 ≤ (x i - x j) * (MultiIndex.coordDeriv ℝ i f x - MultiIndex.coordDeriv ℝ j f x) := by
  rw [isSchurConvex_iff_isSchurConvexOn_univ,
    isSchurConvexOn_iff_schurOstrowski convex_univ isSymmetricSet_univ (fun x _ ↦ hf x),
    ← isPermInvariant_iff_isPermInvariantOn_univ]
  simp

/-- **Schur–Ostrowski criterion for Schur-concave functions on symmetric convex domains.** -/
theorem isSchurConcaveOn_iff_schurOstrowski {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hs_conv : Convex ℝ s) (hs_sym : IsSymmetricSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    IsSchurConcaveOn s f ↔
      IsPermInvariantOn s f ∧
        ∀ x ∈ s, ∀ i j : Fin n,
          (x i - x j) * (MultiIndex.coordDeriv ℝ i f x - MultiIndex.coordDeriv ℝ j f x) ≤ 0 := by
  rw [isSchurConcaveOn_iff_neg_isSchurConvexOn,
    isSchurConvexOn_iff_schurOstrowski hs_conv hs_sym (fun x hx ↦ (hf x hx).neg)]
  refine ⟨fun ⟨hperm, host⟩ ↦
      ⟨isPermInvariantOn_iff.mpr fun x hx σ ↦ neg_inj.mp (isPermInvariantOn_iff.mp hperm hx σ),
        fun x hx i j ↦ ?_⟩,
    fun ⟨hperm, host⟩ ↦
      ⟨isPermInvariantOn_iff.mpr fun x hx σ ↦
          congr_arg Neg.neg (isPermInvariantOn_iff.mp hperm hx σ),
        fun x hx i j ↦ ?_⟩⟩
  · have h := host x hx i j
    simp only [MultiIndex.coordDeriv_neg, Pi.neg_apply] at h
    linarith
  · have h := host x hx i j
    simp only [MultiIndex.coordDeriv_neg, Pi.neg_apply]
    linarith

/-- **Global Schur–Ostrowski criterion for Schur-concave functions on `ℝ^n`.** -/
theorem isSchurConcave_iff_schurOstrowski {f : (Fin n → ℝ) → ℝ} (hf : Differentiable ℝ f) :
    IsSchurConcave f ↔
      IsPermInvariant f ∧
        ∀ (x : Fin n → ℝ) (i j : Fin n),
          (x i - x j) * (MultiIndex.coordDeriv ℝ i f x - MultiIndex.coordDeriv ℝ j f x) ≤ 0 := by
  rw [isSchurConcave_iff_isSchurConcaveOn_univ,
    isSchurConcaveOn_iff_schurOstrowski convex_univ isSymmetricSet_univ (fun x _ ↦ hf x),
    ← isPermInvariant_iff_isPermInvariantOn_univ]
  simp

end SchurOstrowski

/-! ### 4. Concrete Schur-convexity and separation witnesses -/

section Witnesses

/-- On the nonnegative quadrant `{x : Fin 2 → ℝ | ∀ i, 0 ≤ x i}`, the negative product
`x ↦ -(x 0 * x 1)` is Schur-convex (verified via the Schur–Ostrowski criterion). -/
theorem isSchurConvexOn_neg_mul_fin2 :
    IsSchurConvexOn {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} (fun x ↦ -(x 0 * x 1)) := by
  set s : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i}
  set f : (Fin 2 → ℝ) → ℝ := fun x ↦ -(x 0 * x 1)
  have hs_conv : Convex ℝ s := fun x hx y hy a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hs_sym : IsSymmetricSet s := isSymmetricSet_nonneg
  have hf_diff : Differentiable ℝ f := by fun_prop
  rw [isSchurConvexOn_iff_schurOstrowski hs_conv hs_sym (fun x _ ↦ hf_diff x)]
  refine ⟨isPermInvariantOn_iff.mpr fun x _ σ ↦ ?_, fun x _ i j ↦ ?_⟩
  · have hprod := Equiv.prod_comp σ x
    simp only [Fin.prod_univ_two] at hprod
    simp [f, hprod]
  · have hd0 : MultiIndex.coordDeriv ℝ 0 f x = -x 1 := by
      rw [MultiIndex.coordDeriv_real_eq_deriv_update (hf_diff x)]
      have hupd : (fun t : ℝ ↦ f (Function.update x 0 t)) = fun t ↦ -(t * x 1) := by
        ext t; simp [f]
      rw [hupd]
      exact (((hasDerivAt_id (x 0)).mul_const (x 1)).neg).deriv.trans (by ring)
    have hd1 : MultiIndex.coordDeriv ℝ 1 f x = -x 0 := by
      rw [MultiIndex.coordDeriv_real_eq_deriv_update (hf_diff x)]
      have hupd : (fun t : ℝ ↦ f (Function.update x 1 t)) = fun t ↦ -(x 0 * t) := by
        ext t; simp [f]
      rw [hupd]
      exact (((hasDerivAt_id (x 1)).const_mul (x 0)).neg).deriv.trans (by ring)
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp
    · rw [hd0, hd1]; nlinarith [sq_nonneg (x 0 - x 1)]
    · rw [hd0, hd1]; nlinarith [sq_nonneg (x 1 - x 0)]
    · simp

/-- On the nonnegative quadrant `{x : Fin 2 → ℝ | ∀ i, 0 ≤ x i}`, `x ↦ -(x 0 * x 1)` fails to be
convex (witnessing that Schur-convexity is strictly weaker than convexity even on symmetric convex
cones). -/
theorem not_convexOn_neg_mul_fin2 :
    ¬ ConvexOn ℝ {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} (fun x : Fin 2 → ℝ ↦ -(x 0 * x 1)) := by
  intro hconv
  have hx : (![0, 0] : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} :=
    fun i ↦ by fin_cases i <;> norm_num
  have hy : (![2, 2] : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} :=
    fun i ↦ by fin_cases i <;> norm_num
  have hmid := @hconv.2 _ hx _ hy ((1 : ℝ) / 2) ((1 : ℝ) / 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hmid
  norm_num at hmid

/-- On `Fin 3 → ℝ`, the separable quadratic `x ↦ ∑ i, x i ^ 2` is globally Schur-convex. -/
theorem isSchurConvex_sum_sq_fin3 :
    IsSchurConvex (fun x : Fin 3 → ℝ ↦ ∑ i, x i ^ 2) :=
  (Even.convexOn_pow (n := 2) (by decide)).isSchurConvex_sum

/-- The asymmetric linear functional `x ↦ x 0 + 2 * x 1` on `Fin 2 → ℝ` is globally convex. -/
theorem convexOn_asymmetric_fin2 :
    ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ x 0 + 2 * x 1) :=
  ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith⟩

/-- The asymmetric linear functional `x ↦ x 0 + 2 * x 1` on `Fin 2 → ℝ` is not Schur-convex
(witnessing that convexity does not imply Schur-convexity without permutation invariance). -/
theorem not_isSchurConvex_asymmetric_fin2 :
    ¬ IsSchurConvex (fun x : Fin 2 → ℝ ↦ x 0 + 2 * x 1) := by
  intro hschur
  have hmaj : MajorizedBy (![0, 2] : Fin 2 → ℝ) ![2, 0] := by
    rw [majorizedBy_fin2_iff]
    norm_num
  have hle := isSchurConvex_iff.mp hschur hmaj
  norm_num at hle

end Witnesses

end Convex
