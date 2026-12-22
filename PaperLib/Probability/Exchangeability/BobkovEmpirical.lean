/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Exchangeability.Randomization

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.ViaEmbedding
import TauCeti.Probability.UniformSampling

/-!
# Bobkov's Empirical CDF Product Approximation for Exchangeable Vectors

This module develops Bobkov's finite-sample empirical CDF product approximation for finite
exchangeable coordinate vectors $\xi : \Omega \to \mathrm{Fin}\,n \to \alpha$, including the
underlying deterministic product-vs-falling-ratio bound, subset-constrained permutation and
injection counts, empirical proportion calculus, and concrete `[Nontrivial]` separation and
counterexample witnesses. All definitions and theorems are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.empiricalCountProp`: empirical proportion
  `((Finset.univ.filter fun m : Fin n ↦ x m ∈ A).card : ℝ) / n` of coordinates of `x : Fin n → α`
  lying in `A : Set α` (totalized to `0` at `n = 0`).

## Main results

- `ProbabilityTheory.abs_prod_div_sub_prod_sub_div_le`: deterministic `2 * k / n` bound between the
  empirical product `∏ j, (a j : ℝ) / n` and the falling-ratio product
  `∏ j, ((a j - j.1 : ℕ) : ℝ) / (n - j.1)` for a monotone family `a : Fin k → ℕ` bounded by `n`.
- `ProbabilityTheory.card_filter_injective_forall_mem`,
  `ProbabilityTheory.card_filter_perm_forall_mem`: exact descending-product counts for injective
  maps `Fin k → Fin n` and permutations `Equiv.Perm (Fin n)` landing in a monotone family of
  subsets `S : Fin k → Finset (Fin n)`.
- `ProbabilityTheory.empiricalCountProp_eq_sum_indicator`,
  `ProbabilityTheory.empiricalCountProp_univ_of_pos`,
  `ProbabilityTheory.empiricalCountProp_comp_perm`,
  `ProbabilityTheory.empiricalCountProp_nonneg`, `ProbabilityTheory.empiricalCountProp_le_one`,
  `ProbabilityTheory.empiricalCountProp_mono`, `ProbabilityTheory.measurable_empiricalCountProp`:
  indicator-sum formula, boundary evaluations, permutation invariance, `[0, 1]` bounds, set
  monotonicity, and measurability of `ProbabilityTheory.empiricalCountProp`.
- `ProbabilityTheory.IsExchangeable.abs_measureReal_forall_mem_sub_integral_prod_le`,
  `ProbabilityTheory.IsExchangeable.abs_measureReal_forall_le_sub_integral_prod_le`: Bobkov's
  `2 * k / n` empirical CDF product approximation for finite exchangeable vectors on monotone
  measurable set families and arbitrary cutoffs in a linearly ordered measurable space.
- `ProbabilityTheory.bobkovEmpirical_unitCube_finTwo_witness`,
  `ProbabilityTheory.exists_bobkovEmpirical_finTwo_strict_gap`,
  `ProbabilityTheory.exists_not_isExchangeable_bobkovEmpirical_violated`: concrete `[Nontrivial]`
  unit-cube non-vacuity witness, strict-gap witness, and non-exchangeable counterexample.

## References

- P. Diaconis and D. Freedman, *Finite Exchangeable Sequences*, Ann. Probab. **8** (1980), no. 4,
  745–764, `doi:10.1214/aop/1176994663`.
- L. Davezies, X. D'Haultfœuille, and Y. Guyonvarch, *Empirical process results for exchangeable
  arrays*, Ann. Statist. **49** (2021), no. 2, 845–862, `doi:10.1214/20-aos1981`.
- O. Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Springer, New York, 2005,
  `doi:10.1007/0-387-28861-9`.
- A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer,
  New York, 1996, `doi:10.1007/978-1-4757-2545-2`.
* Etienne Bellin, *Asymptotic behaviour of the first positions of uniform parking functions*,
  arXiv:2108.08661 (2021) (source licensed under CC BY 4.0).

## Tags

exchangeability, empirical CDF, empirical measure, permutation randomization, falling factorial
-/

public section

open MeasureTheory

namespace ProbabilityTheory

section DeterministicProductFallingBound

private lemma div_sub_natSub_div_bounds {n j b : ℕ} (hn : 0 < n) (hjn : j < n) (hb : b ≤ n) :
    0 ≤ (((b - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) ∧
      (((b - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) ≤ (b : ℝ) / n ∧ (b : ℝ) / n ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjn)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hnj_pos.le, ?_,
    (div_le_one hn_pos).mpr (Nat.cast_le.mpr hb)⟩
  rcases le_or_gt b j with hbj | hjb
  · rw [Nat.sub_eq_zero_of_le hbj, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) hn_pos.le
  · rw [div_le_div_iff₀ hnj_pos hn_pos, Nat.cast_sub hjb.le, Nat.cast_sub hjn.le]
    have hb_le : (b : ℝ) ≤ n := Nat.cast_le.mpr hb
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

private lemma pow_mul_div_sub_natSub_div_le {n k b : ℕ} (hn : 0 < n) (hk : 2 * (k + 1) ≤ n)
    (hb : b ≤ n) :
    ((b : ℝ) / n) ^ k *
        ((b : ℝ) / n - (((b - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ))) ≤ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkn : k < n := by omega
  have hu_nonneg : 0 ≤ (b : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hu_le_one : (b : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hb)
  have htwo_k : 2 * (k : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
  rcases le_or_gt b k with hbk | hkb
  · -- Step 1: When `b ≤ k`, the falling factor vanishes and `(b / n)^(k + 1) ≤ 2 / n`.
    rw [Nat.sub_eq_zero_of_le hbk, Nat.cast_zero, zero_div, sub_zero, ← pow_succ]
    have hpow1 : ((b : ℝ) / n) ^ (k + 1) ≤ ((k : ℝ) / n) ^ (k + 1) :=
      pow_le_pow_left₀ hu_nonneg
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbk) hn_pos.le) (k + 1)
    have hk_half : (k : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hpow2 : ((k : ℝ) / n) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hn_pos.le) hk_half k
    have hk_pow2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hstep : ((k : ℝ) / n) ^ (k + 1) ≤ ((k : ℝ) / (2 : ℝ) ^ k) * (1 / n) := by
      rw [pow_succ]
      calc ((k : ℝ) / n) ^ k * ((k : ℝ) / n) ≤ (1 / 2 : ℝ) ^ k * ((k : ℝ) / n) :=
            mul_le_mul_of_nonneg_right hpow2 (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        _ = ((k : ℝ) / (2 : ℝ) ^ k) * (1 / n) := by rw [one_div, inv_pow]; ring
    have hle_one : (k : ℝ) / (2 : ℝ) ^ k ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mpr hk_pow2
    have hle_inv : ((k : ℝ) / (2 : ℝ) ^ k) * (1 / n) ≤ 1 / n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle_one (one_div_nonneg.mpr hn_pos.le)
    exact hpow1.trans (hstep.trans (hle_inv.trans
      (div_le_div_of_nonneg_right (by norm_num) hn_pos.le)))
  · -- Step 2: When `k < b`, bound `k * u^k * (1 - u) ≤ 1` and `n - k ≥ n / 2`.
    have hnk_ne : (n : ℝ) - k ≠ 0 := by
      rw [← Nat.cast_sub hkn.le]; exact_mod_cast (Nat.sub_pos_of_lt hkn).ne'
    have h_diff : (b : ℝ) / n - (((b - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) =
        (k : ℝ) * (1 - (b : ℝ) / n) / ((n : ℝ) - k) := by
      rw [Nat.cast_sub hkb.le, Nat.cast_sub hkn.le]; field_simp [hn_pos.ne', hnk_ne]; ring
    set u : ℝ := (b : ℝ) / n
    rw [h_diff, show u ^ k * ((k : ℝ) * (1 - u) / ((n : ℝ) - k)) =
      ((k : ℝ) * (u ^ k * (1 - u))) / ((n : ℝ) - k) from by ring]
    have h_term_nonneg : 0 ≤ u ^ k * (1 - u) :=
      mul_nonneg (pow_nonneg hu_nonneg k) (sub_nonneg.mpr hu_le_one)
    have h_sum_ge : ((k : ℝ) + 1) * u ^ k ≤ ∑ i ∈ Finset.range (k + 1), u ^ i := by
      calc ((k : ℝ) + 1) * u ^ k = ∑ _i ∈ Finset.range (k + 1), u ^ k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ ≤ ∑ i ∈ Finset.range (k + 1), u ^ i := Finset.sum_le_sum fun i hi ↦
            pow_le_pow_of_le_one hu_nonneg hu_le_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have h_geom : (∑ i ∈ Finset.range (k + 1), u ^ i) * (1 - u) = 1 - u ^ (k + 1) := by
      have h := geom_sum_mul u (k + 1)
      linarith [show (u - 1) * ∑ i ∈ Finset.range (k + 1), u ^ i =
        -((∑ i ∈ Finset.range (k + 1), u ^ i) * (1 - u)) from by ring]
    have h_num_le : (k : ℝ) * (u ^ k * (1 - u)) ≤ 1 := by
      calc (k : ℝ) * (u ^ k * (1 - u)) ≤ ((k : ℝ) + 1) * (u ^ k * (1 - u)) :=
            mul_le_mul_of_nonneg_right (by linarith) h_term_nonneg
        _ ≤ (∑ i ∈ Finset.range (k + 1), u ^ i) * (1 - u) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h_sum_ge (sub_nonneg.mpr hu_le_one)
        _ = 1 - u ^ (k + 1) := h_geom
        _ ≤ 1 := sub_le_self 1 (pow_nonneg hu_nonneg (k + 1))
    calc ((k : ℝ) * (u ^ k * (1 - u))) / ((n : ℝ) - k) ≤ 1 / ((n : ℝ) - k) :=
          div_le_div_of_nonneg_right h_num_le (by linarith)
      _ ≤ 1 / ((n : ℝ) / 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 2 / (n : ℝ) := by ring

private lemma prod_div_sub_prod_sub_div_nonneg {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    {a : Fin k → ℕ} (ha_le : ∀ j, a j ≤ n) :
    0 ≤ ∏ j : Fin k, ((a j : ℝ) / n) -
        ∏ j : Fin k, (((a j - j.val : ℕ) : ℝ) / ((n - j.val : ℕ) : ℝ)) :=
  sub_nonneg.mpr <| Finset.prod_le_prod₀
    (fun j _ ↦ (div_sub_natSub_div_bounds hn (lt_of_lt_of_le j.isLt hkn) (ha_le j)).1)
    (fun j _ ↦ (div_sub_natSub_div_bounds hn (lt_of_lt_of_le j.isLt hkn) (ha_le j)).2.1)

private lemma prod_div_sub_prod_sub_div_le_of_two_mul {n k : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n)
    {a : Fin k → ℕ} (ha_mono : Monotone a) (ha_le : ∀ j, a j ≤ n) :
    ∏ j : Fin k, ((a j : ℝ) / n) -
        ∏ j : Fin k, (((a j - j.val : ℕ) : ℝ) / ((n - j.val : ℕ) : ℝ)) ≤
      2 * (k : ℝ) / n := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a' : Fin k → ℕ := fun j ↦ a j.castSucc
    have ha'_mono : Monotone a' := fun i j hij ↦ ha_mono (Fin.castSucc_le_castSucc_iff.mpr hij)
    have ha'_le : ∀ j, a' j ≤ n := fun j ↦ ha_le j.castSucc
    have h_ih := ih (by omega) ha'_mono ha'_le
    have h_nonneg := prod_div_sub_prod_sub_div_nonneg hn (by omega : k ≤ n) ha'_le
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set P_u : ℝ := ∏ j : Fin k, ((a' j : ℝ) / n)
    set P_v : ℝ := ∏ j : Fin k, (((a' j - j.val : ℕ) : ℝ) / ((n - j.val : ℕ) : ℝ))
    set u_last : ℝ := (a (Fin.last k) : ℝ) / n
    set v_last : ℝ := ((a (Fin.last k) - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)
    have h_last_bds := div_sub_natSub_div_bounds hn (by omega : k < n) (ha_le (Fin.last k))
    have h_Pu_le : P_u ≤ u_last ^ k := by
      calc P_u ≤ ∏ _j : Fin k, u_last := Finset.prod_le_prod₀
            (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.mpr hn).le)
            (fun j _ ↦ div_le_div_of_nonneg_right
              (Nat.cast_le.mpr (ha_mono (Fin.le_last j.castSucc))) (Nat.cast_pos.mpr hn).le)
        _ = u_last ^ k := by rw [Finset.prod_const, Finset.card_fin]
    have h_term1 : (P_u - P_v) * v_last ≤ 2 * (k : ℝ) / n := by
      calc (P_u - P_v) * v_last ≤ (P_u - P_v) * 1 :=
            mul_le_mul_of_nonneg_left (h_last_bds.2.1.trans h_last_bds.2.2) h_nonneg
        _ = P_u - P_v := mul_one _
        _ ≤ 2 * (k : ℝ) / n := h_ih
    have h_term2 : P_u * (u_last - v_last) ≤ 2 / (n : ℝ) := by
      calc P_u * (u_last - v_last) ≤ u_last ^ k * (u_last - v_last) :=
            mul_le_mul_of_nonneg_right h_Pu_le (sub_nonneg.mpr h_last_bds.2.1)
        _ ≤ 2 / (n : ℝ) := pow_mul_div_sub_natSub_div_le hn hk (ha_le (Fin.last k))
    calc P_u * u_last - P_v * v_last = (P_u - P_v) * v_last + P_u * (u_last - v_last) := by ring
      _ ≤ 2 * (k : ℝ) / n + 2 / (n : ℝ) := add_le_add h_term1 h_term2
      _ = 2 * ((k + 1 : ℕ) : ℝ) / n := by push_cast; ring

/-- Deterministic product-vs-falling-ratio bound: for `0 < n`, `k ≤ n`, and a monotone sequence
`a : Fin k → ℕ` bounded above by `n`, the difference between `∏ j, (a j : ℝ) / n` and the falling
product `∏ j, ((a j - j.1 : ℕ) : ℝ) / (n - j.1)` is bounded in absolute value by `2 * k / n`. -/
theorem abs_prod_div_sub_prod_sub_div_le {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    {a : Fin k → ℕ} (ha_mono : Monotone a) (ha_le : ∀ j, a j ≤ n) :
    |∏ j : Fin k, ((a j : ℝ) / n) -
        ∏ j : Fin k, (((a j - j.val : ℕ) : ℝ) / ((n - j.val : ℕ) : ℝ))| ≤
      2 * (k : ℝ) / n := by
  rw [abs_of_nonneg (prod_div_sub_prod_sub_div_nonneg hn hkn ha_le)]
  rcases le_or_gt (2 * k) n with hk | hk
  · exact prod_div_sub_prod_sub_div_le_of_two_mul hn hk ha_mono ha_le
  · have h_prod_u_le : ∏ j : Fin k, ((a j : ℝ) / n) ≤ 1 := Finset.prod_le_one₀
      (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.mpr hn).le)
      (fun j _ ↦ (div_sub_natSub_div_bounds hn (lt_of_lt_of_le j.isLt hkn) (ha_le j)).2.2)
    have h_prod_v_nonneg : 0 ≤ ∏ j : Fin k, (((a j - j.val : ℕ) : ℝ) / ((n - j.val : ℕ) : ℝ)) :=
      Finset.prod_nonneg fun j _ ↦
        (div_sub_natSub_div_bounds hn (lt_of_lt_of_le j.isLt hkn) (ha_le j)).1
    have h_one_le : (1 : ℝ) ≤ 2 * (k : ℝ) / n := by
      rw [one_le_div (Nat.cast_pos.mpr hn)]; exact_mod_cast hk.le
    exact (show _ ≤ (1 : ℝ) by linarith).trans h_one_le

end DeterministicProductFallingBound

section PermutationSubsetInjectionCount

private lemma card_filter_injective_forall_mem_succ {n k : ℕ} {S : Fin (k + 1) → Finset (Fin n)}
    (hS : Monotone S) :
    (Finset.univ.filter fun f : Fin (k + 1) → Fin n ↦
        Function.Injective f ∧ ∀ j : Fin (k + 1), f j ∈ S j).card =
      (Finset.univ.filter fun g : Fin k → Fin n ↦
          Function.Injective g ∧ ∀ j : Fin k, g j ∈ S j.castSucc).card *
        ((S (Fin.last k)).card - k) := by
  let T := Finset.univ.filter fun f : Fin (k + 1) → Fin n ↦
    Function.Injective f ∧ ∀ j, f j ∈ S j
  let T' := Finset.univ.filter fun g : Fin k → Fin n ↦
    Function.Injective g ∧ ∀ j, g j ∈ S j.castSucc
  let proj : (Fin (k + 1) → Fin n) → (Fin k → Fin n) := fun f j ↦ f j.castSucc
  have hmaps : ∀ f ∈ T, proj f ∈ T' := fun f hf ↦ by
    simp only [T, T', Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact ⟨hf.1.comp (Fin.castSucc_injective k), fun j ↦ hf.2 j.castSucc⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ g ∈ T', (T.filter fun f ↦ proj f = g).card = (S (Fin.last k)).card - k := by
    intro g hg
    simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hsub : Finset.univ.image g ⊆ S (Fin.last k) := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hS (Fin.le_last j.castSucc) (hg.2 j)
    have hcard_sdiff : (S (Fin.last k) \ Finset.univ.image g).card =
        (S (Fin.last k)).card - k := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hg.1, Finset.card_fin]
    rw [← hcard_sdiff]
    refine Finset.card_bij (fun f _ ↦ f (Fin.last k)) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, T, Finset.mem_univ, true_and] at hf
      refine Finset.mem_sdiff.mpr ⟨hf.1.2 (Fin.last k), fun hx ↦ ?_⟩
      rcases Finset.mem_image.mp hx with ⟨j, _, hj⟩
      exact Fin.castSucc_ne_last j (hf.1.1 (by simpa only [proj] using (congr_fun hf.2 j).trans hj))
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_filter, T, Finset.mem_univ, true_and] at hf₁ hf₂
      funext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact (congr_fun hf₁.2 j).trans (congr_fun hf₂.2 j).symm
      · exact heq
    · intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hx_img⟩
      refine ⟨Fin.lastCases x g, ?_, Fin.lastCases_last⟩
      simp only [Finset.mem_filter, T, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, funext fun j ↦ Fin.lastCases_castSucc j⟩
      · intro i j hij
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · exact congrArg Fin.castSucc (hg.1 (by simpa using hij))
        · exact False.elim (hx_img (Finset.mem_image.mpr
            ⟨i', Finset.mem_univ _, by simpa using hij⟩))
        · exact False.elim (hx_img (Finset.mem_image.mpr
            ⟨j', Finset.mem_univ _, by simpa using hij.symm⟩))
        · rfl
      · intro j
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · simpa only [Fin.lastCases_castSucc] using hg.2 j'
        · simpa only [Fin.lastCases_last] using hxS
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- Exact cardinality of injective maps `f : Fin k → Fin n` satisfying `f j ∈ S j` for all
`j : Fin k`, given a monotone family `S : Fin k → Finset (Fin n)`. -/
theorem card_filter_injective_forall_mem {n k : ℕ} {S : Fin k → Finset (Fin n)}
    (hS : Monotone S) :
    (Finset.univ.filter fun f : Fin k → Fin n ↦
        Function.Injective f ∧ ∀ j : Fin k, f j ∈ S j).card =
      ∏ j : Fin k, ((S j).card - j.val) := by
  induction k with
  | zero =>
    have h_univ : (Finset.univ.filter fun f : Fin 0 → Fin n ↦
        Function.Injective f ∧ ∀ j : Fin 0, f j ∈ S j) = Finset.univ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun a _ _ ↦ Fin.elim0 a, fun j ↦ Fin.elim0 j⟩
    rw [h_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | succ k ih =>
    rw [card_filter_injective_forall_mem_succ hS,
      ih (fun i j hij ↦ hS (Fin.castSucc_le_castSucc_iff.mpr hij)), Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]

private lemma card_filter_perm_castLE_eq {n k : ℕ} (hkn : k ≤ n) {f : Fin k → Fin n}
    (hf : Function.Injective f) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin k, σ (Fin.castLE hkn j) = f j).card =
      (n - k).factorial := by
  obtain ⟨σ₀, hσ₀⟩ :=
    Equiv.Perm.exists_extending_pair (Fin.castLE hkn) f (Fin.castLE_injective hkn) hf
  let p : Fin n → Prop := fun i ↦ k ≤ i.val
  let e₁ : {σ : Equiv.Perm (Fin n) // ∀ j : Fin k, σ (Fin.castLE hkn j) = f j} ≃
      {τ : Equiv.Perm (Fin n) // ∀ j : Fin k, τ (Fin.castLE hkn j) = Fin.castLE hkn j} :=
    { toFun := fun σ ↦ ⟨σ₀⁻¹ * σ.val, fun j ↦ by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ.property j, ← hσ₀ j,
          Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩
      invFun := fun τ ↦ ⟨σ₀ * τ.val, fun j ↦ by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ.property j, hσ₀ j]⟩
      left_inv := fun σ ↦ Subtype.ext (by simp)
      right_inv := fun τ ↦ Subtype.ext (by simp) }
  have h_inv : ∀ (τ : Equiv.Perm (Fin n)), (∀ j : Fin k, τ (Fin.castLE hkn j) =
      Fin.castLE hkn j) → ∀ i : Fin n, k ≤ i.val → k ≤ (τ i).val := fun τ hτ i hi ↦ by
    by_contra hlt; rw [not_le] at hlt
    have h_eq := τ.injective ((hτ ⟨(τ i).val, hlt⟩).trans (by ext; rfl))
    have h_ilt : (Fin.castLE hkn ⟨(τ i).val, hlt⟩).val < k := hlt
    rw [h_eq] at h_ilt; omega
  let e₂ : {τ : Equiv.Perm (Fin n) // ∀ j : Fin k, τ (Fin.castLE hkn j) = Fin.castLE hkn j} ≃
      Equiv.Perm (Subtype p) :=
    { toFun := fun τ ↦
        { toFun := fun i ↦ ⟨τ.val i.val, h_inv τ.val τ.property i.val i.property⟩
          invFun := fun i ↦ ⟨τ.val.symm i.val, h_inv τ.val.symm
            (fun j ↦ (Equiv.symm_apply_eq τ.val).mpr (τ.property j).symm) i.val i.property⟩
          left_inv := fun i ↦ Subtype.ext (τ.val.symm_apply_apply i.val)
          right_inv := fun i ↦ Subtype.ext (τ.val.apply_symm_apply i.val) }
      invFun := fun π ↦ ⟨π.extendDomain (Equiv.refl (Subtype p)), fun j ↦
        Equiv.Perm.extendDomain_apply_not_subtype π (Equiv.refl (Subtype p))
          (by simp [p, j.isLt])⟩
      left_inv := fun τ ↦ Subtype.ext <| Equiv.ext fun i ↦ by
        by_cases hi : k ≤ i.val
        · exact (Equiv.Perm.extendDomain_apply_subtype _ (Equiv.refl (Subtype p)) hi).trans rfl
        · rw [Equiv.Perm.extendDomain_apply_not_subtype _ (Equiv.refl (Subtype p)) hi]
          have hi' : i.val < k := Nat.lt_of_not_le hi
          exact (τ.property ⟨i.val, hi'⟩).trans (by ext; rfl) |>.symm
      right_inv := fun π ↦ Equiv.ext fun i ↦ Subtype.ext <|
        Equiv.Perm.extendDomain_apply_subtype π (Equiv.refl (Subtype p)) i.property }
  let e₃ : Subtype p ≃ Fin (n - k) :=
    { toFun := fun i ↦ ⟨i.val.val - k, by have := i.property; have := i.val.isLt; omega⟩
      invFun := fun m ↦ ⟨⟨k + m.val, by have := m.isLt; omega⟩, by simp [p]⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by have := i.property; dsimp; omega))
      right_inv := fun m ↦ Fin.ext (by simp) }
  rw [← Fintype.card_coe]
  have h_eq_card : Fintype.card
      ↥(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin k, σ (Fin.castLE hkn j) = f j) =
      Fintype.card {σ : Equiv.Perm (Fin n) // ∀ j : Fin k, σ (Fin.castLE hkn j) = f j} := by
    refine Fintype.card_congr
      { toFun := fun σ ↦ ⟨σ.val, (Finset.mem_filter.mp σ.property).2⟩
        invFun := fun σ ↦ ⟨σ.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.property⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  calc Fintype.card ↥(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ∀ j : Fin k, σ (Fin.castLE hkn j) = f j)
      = Fintype.card {σ : Equiv.Perm (Fin n) // ∀ j : Fin k, σ (Fin.castLE hkn j) = f j} :=
          h_eq_card
    _ = Fintype.card (Equiv.Perm (Subtype p)) := Fintype.card_congr (e₁.trans e₂)
    _ = (Fintype.card (Subtype p)).factorial := Fintype.card_perm
    _ = (n - k).factorial := by rw [Fintype.card_congr e₃, Fintype.card_fin]

/-- Exact cardinality of permutations `σ : Equiv.Perm (Fin n)` satisfying
`σ (Fin.castLE hkn j) ∈ S j` for all `j : Fin k`, given `k ≤ n` and a monotone family
`S : Fin k → Finset (Fin n)`. -/
theorem card_filter_perm_forall_mem {n k : ℕ} (hkn : k ≤ n) {S : Fin k → Finset (Fin n)}
    (hS : Monotone S) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin k, σ (Fin.castLE hkn j) ∈ S j).card =
      (n - k).factorial * ∏ j : Fin k, ((S j).card - j.val) := by
  let T := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ j : Fin k, σ (Fin.castLE hkn j) ∈ S j
  let T' := Finset.univ.filter fun f : Fin k → Fin n ↦ Function.Injective f ∧ ∀ j : Fin k, f j ∈ S j
  let restrict : Equiv.Perm (Fin n) → (Fin k → Fin n) := fun σ j ↦ σ (Fin.castLE hkn j)
  have hmaps : ∀ σ ∈ T, restrict σ ∈ T' := fun σ hσ ↦ by
    simp only [T, T', Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨σ.injective.comp (Fin.castLE_injective hkn), hσ⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ f ∈ T', (T.filter fun σ ↦ restrict σ = f).card = (n - k).factorial := by
    intro f hf
    simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have h_eq : T.filter (fun σ ↦ restrict σ = f) =
        Finset.univ.filter fun σ ↦ ∀ j : Fin k, σ (Fin.castLE hkn j) = f j := by
      ext σ; simp only [Finset.mem_filter, T, Finset.mem_univ, true_and, restrict, funext_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ h j ▸ hf.2 j, h⟩⟩
    rw [h_eq]
    exact card_filter_perm_castLE_eq hkn hf.1
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  exact congrArg ((n - k).factorial * ·) (card_filter_injective_forall_mem hS)

private lemma mul_prod_sub_eq_factorial {n k : ℕ} (hkn : k ≤ n) :
    (n - k).factorial * ∏ j : Fin k, (n - j.val) = n.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h_sub : n - k = (n - (k + 1)) + 1 := by omega
    calc (n - (k + 1)).factorial * ((∏ j : Fin k, (n - j.val)) * (n - k))
        = ((n - (k + 1)).factorial * (n - k)) * ∏ j : Fin k, (n - j.val) := by ring
      _ = (n - k).factorial * ∏ j : Fin k, (n - j.val) := by
          rw [h_sub, Nat.factorial_succ, mul_comm (n - (k + 1)).factorial]
      _ = n.factorial := ih (Nat.le_of_succ_le hkn)

end PermutationSubsetInjectionCount

section EmpiricalCountProp

/-- Empirical proportion of coordinates of `x : Fin n → α` lying in `A : Set α`, defined as
`|{m : Fin n | x m ∈ A}| / n` (equal to `0` when `n = 0`). -/
@[expose]
noncomputable def empiricalCountProp {n : ℕ} {α : Type*} (x : Fin n → α) (A : Set α) : ℝ := by
  classical
  exact ((Finset.univ.filter fun m : Fin n ↦ x m ∈ A).card : ℝ) / n

/-- Definitional expansion of `ProbabilityTheory.empiricalCountProp` as a filtered cardinality
ratio over `Fin n`. -/
lemma empiricalCountProp_def {n : ℕ} {α : Type*} (x : Fin n → α) (A : Set α)
    [DecidablePred fun m : Fin n ↦ x m ∈ A] :
    empiricalCountProp x A = ((Finset.univ.filter fun m : Fin n ↦ x m ∈ A).card : ℝ) / n := by
  classical
  rw [empiricalCountProp]
  congr 2
  exact congrArg Finset.card
    (Finset.filter_congr_decidable Finset.univ (fun m : Fin n ↦ x m ∈ A) _)

/-- Indicator-sum representation of `ProbabilityTheory.empiricalCountProp`, free of `DecidablePred`
binders. -/
lemma empiricalCountProp_eq_sum_indicator {n : ℕ} {α : Type*} (x : Fin n → α) (A : Set α) :
    empiricalCountProp x A = (∑ m : Fin n, A.indicator (1 : α → ℝ) (x m)) / n := by
  classical
  rw [empiricalCountProp_def, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : x m ∈ A <;> simp [hm]

/-- At sample size `n = 0`, `ProbabilityTheory.empiricalCountProp` equals `0`. -/
@[simp, grind =]
lemma empiricalCountProp_zero {α : Type*} (x : Fin 0 → α) (A : Set α) :
    empiricalCountProp x A = 0 := by simp [empiricalCountProp]

/-- The empirical proportion of the empty set is `0`. -/
@[simp, grind =]
lemma empiricalCountProp_empty {n : ℕ} {α : Type*} (x : Fin n → α) :
    empiricalCountProp x ∅ = 0 := by simp [empiricalCountProp]

/-- For `0 < n`, the empirical proportion of `Set.univ` equals `1`. -/
lemma empiricalCountProp_univ_of_pos {n : ℕ} (hn : 0 < n) {α : Type*} (x : Fin n → α) :
    empiricalCountProp x Set.univ = 1 := by
  rw [empiricalCountProp_def]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

/-- Reindexing coordinates by a permutation `σ : Equiv.Perm (Fin n)` preserves
`ProbabilityTheory.empiricalCountProp`. -/
@[simp]
lemma empiricalCountProp_comp_perm {n : ℕ} {α : Type*} (x : Fin n → α)
    (σ : Equiv.Perm (Fin n)) (A : Set α) :
    empiricalCountProp (fun m ↦ x (σ m)) A = empiricalCountProp x A := by
  classical
  rw [empiricalCountProp_def, empiricalCountProp_def]
  congr 2
  refine Finset.card_bij (fun m _ ↦ σ m) (fun m hm ↦ by simpa using hm)
    (fun _ _ _ _ h ↦ σ.injective h) fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact ⟨σ.symm m, by simp [hm], by simp⟩

/-- Composition form of permutation invariance for `ProbabilityTheory.empiricalCountProp`. -/
@[simp, grind =]
lemma empiricalCountProp_comp_perm' {n : ℕ} {α : Type*} (x : Fin n → α)
    (σ : Equiv.Perm (Fin n)) (A : Set α) :
    empiricalCountProp (x ∘ σ) A = empiricalCountProp x A :=
  empiricalCountProp_comp_perm x σ A

/-- Nonnegativity of `ProbabilityTheory.empiricalCountProp`: `0 ≤ empiricalCountProp x A`. -/
lemma empiricalCountProp_nonneg {n : ℕ} {α : Type*} (x : Fin n → α) (A : Set α) :
    0 ≤ empiricalCountProp x A := by
  rw [empiricalCountProp_eq_sum_indicator]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (x m)) (Nat.cast_nonneg n)

/-- Upper bound `empiricalCountProp x A ≤ 1`. -/
lemma empiricalCountProp_le_one {n : ℕ} {α : Type*} (x : Fin n → α) (A : Set α) :
    empiricalCountProp x A ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · classical
    rw [empiricalCountProp_def, div_le_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin n)

/-- Monotonicity of `ProbabilityTheory.empiricalCountProp` with respect to set inclusion. -/
@[gcongr]
lemma empiricalCountProp_mono {n : ℕ} {α : Type*} (x : Fin n → α) {A B : Set α} (hAB : A ⊆ B) :
    empiricalCountProp x A ≤ empiricalCountProp x B := by
  classical
  rw [empiricalCountProp_def, empiricalCountProp_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun m hm ↦ ?_))
    (Nat.cast_nonneg n)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
  exact hAB hm

/-- Measurability of `x ↦ empiricalCountProp x A` on `Fin n → α` for any measurable set
`A : Set α`. -/
@[fun_prop]
lemma measurable_empiricalCountProp {n : ℕ} {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) :
    Measurable (fun x : Fin n → α ↦ empiricalCountProp x A) := by
  simp_rw [empiricalCountProp_eq_sum_indicator]
  exact ((Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun m _ ↦
    ((measurable_const : Measurable fun _ : α ↦ (1 : ℝ)).indicator hA).comp
      (measurable_pi_apply m)).div_const n)

end EmpiricalCountProp

section BobkovEmpiricalApproximation

private lemma measurableSet_forall_castLE_mem {n k : ℕ} {α : Type*} [MeasurableSpace α]
    (hkn : k ≤ n) {A : Fin k → Set α} (hA_meas : ∀ j, MeasurableSet (A j)) :
    MeasurableSet {x : Fin n → α | ∀ j : Fin k, x (Fin.castLE hkn j) ∈ A j} := by
  rw [show {x : Fin n → α | ∀ j : Fin k, x (Fin.castLE hkn j) ∈ A j} =
      ⋂ j : Fin k, (fun x : Fin n → α ↦ x (Fin.castLE hkn j)) ⁻¹' A j by ext; simp]
  exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply (Fin.castLE hkn j)) (hA_meas j)

private lemma measureReal_uniformOn_perm_forall_mem_eq {n k : ℕ} {α : Type*}
    (hkn : k ≤ n) (x : Fin n → α) (A : Fin k → Set α) (hA_mono : Monotone A)
    [∀ j, DecidablePred fun m : Fin n ↦ x m ∈ A j] :
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real
        {σ : Equiv.Perm (Fin n) | ∀ j : Fin k, x (σ (Fin.castLE hkn j)) ∈ A j} =
      ∏ j : Fin k,
        ((((Finset.univ.filter fun m : Fin n ↦ x m ∈ A j).card - j.val : ℕ) : ℝ) /
          ((n - j.val : ℕ) : ℝ)) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  let S : Fin k → Finset (Fin n) := fun j ↦ Finset.univ.filter fun m ↦ x m ∈ A j
  have hS : Monotone S := fun i j hij m hm ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact hA_mono hij hm
  have h_toReal := TauCeti.Probability.uniformOn_toReal
    (Set.univ : Set (Equiv.Perm (Fin n)))
    {σ : Equiv.Perm (Fin n) | ∀ j : Fin k, x (σ (Fin.castLE hkn j)) ∈ A j}
  rw [← measureReal_def] at h_toReal
  change (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real
    {σ : Equiv.Perm (Fin n) | ∀ j : Fin k, x (σ (Fin.castLE hkn j)) ∈ A j} = _
  rw [h_toReal]
  have h_num : Nat.card {σ : Equiv.Perm (Fin n) //
      σ ∈ (Set.univ : Set (Equiv.Perm (Fin n))) ∩
        {σ : Equiv.Perm (Fin n) | ∀ j : Fin k, x (σ (Fin.castLE hkn j)) ∈ A j}} =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin k, σ (Fin.castLE hkn j) ∈ S j).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun σ ↦ ⟨σ.val, by
          have hσ := σ.property.2; simp only [Set.mem_ofPred_eq] at hσ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ j⟩⟩⟩
        invFun := fun σ ↦ ⟨σ.val, ⟨trivial, fun j ↦
          (Finset.mem_filter.mp ((Finset.mem_filter.mp σ.property).2 j)).2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have h_den : Nat.card {σ : Equiv.Perm (Fin n) // σ ∈ (Set.univ : Set (Equiv.Perm (Fin n)))} =
      n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.Set.univ _),
      Fintype.card_perm, Fintype.card_fin]
  rw [h_num, h_den, card_filter_perm_forall_mem hkn hS, ← mul_prod_sub_eq_factorial hkn]
  have h_nk_ne : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  push_cast
  rw [mul_div_mul_left _ _ h_nk_ne, Finset.prod_div_distrib]

/-- **Bobkov's empirical CDF approximation for exchangeable vectors** (monotone measurable set
families): for an exchangeable, `μ`-a.e. measurable vector `ξ : Ω → Fin n → α` on a probability
space `(Ω, μ)` with `0 < n`, `k ≤ n`, and a monotone family of measurable sets `A : Fin k → Set α`,
the joint event probability `μ.real {ω | ∀ j, ξ ω (Fin.castLE hkn j) ∈ A j}` differs from the
expected empirical product `∫ ω, ∏ j, empiricalCountProp (ξ ω) (A j) ∂μ` by at most `2 * k / n`.
-/
theorem IsExchangeable.abs_measureReal_forall_mem_sub_integral_prod_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {n k : ℕ}
    (hn : 0 < n) (hkn : k ≤ n) {ξ : Ω → Fin n → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (A : Fin k → Set α) (hA_mono : Monotone A) (hA_meas : ∀ j, MeasurableSet (A j)) :
    |μ.real {ω | ∀ j : Fin k, ξ ω (Fin.castLE hkn j) ∈ A j} -
        ∫ ω, ∏ j : Fin k, empiricalCountProp (ξ ω) (A j) ∂μ| ≤
      2 * (k : ℝ) / n := by
  classical
  -- Step 1: Rewrite the joint event probability via uniform permutation randomization.
  let E : Set (Fin n → α) := {x | ∀ j : Fin k, x (Fin.castLE hkn j) ∈ A j}
  have hE_meas : MeasurableSet E := measurableSet_forall_castLE_mem hkn hA_meas
  let mPerm : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let hDisc : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  let ν : Measure (Equiv.Perm (Fin n)) := uniformOn Set.univ
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have h_rand := hξ.measureReal_eq_integral_measureReal_perm hξ_meas ν hE_meas
  let g : Ω → ℝ := fun ω ↦ ν.real {σ : Equiv.Perm (Fin n) | (fun m ↦ ξ ω (σ m)) ∈ E}
  let f : Ω → ℝ := fun ω ↦ ∏ j : Fin k, empiricalCountProp (ξ ω) (A j)
  have hg_eq : ∀ ω, g ω = ∏ j : Fin k,
      ((((Finset.univ.filter fun m : Fin n ↦ ξ ω m ∈ A j).card - j.val : ℕ) : ℝ) /
        ((n - j.val : ℕ) : ℝ)) := fun ω ↦ by
    simpa [g, ν, E] using measureReal_uniformOn_perm_forall_mem_eq hkn (ξ ω) A hA_mono
  -- Step 2: Establish integrability of the randomized probability `g` and empirical product `f`.
  have hg_int : Integrable g μ := by
    have h_meas_fn : Measurable fun x : Fin n → α ↦
        ν.real {σ : Equiv.Perm (Fin n) | (fun m ↦ x (σ m)) ∈ E} := by
      have h_eq_fn : (fun x : Fin n → α ↦
          ν.real {σ : Equiv.Perm (Fin n) | (fun m ↦ x (σ m)) ∈ E}) =
          fun x ↦ ∑ σ : Equiv.Perm (Fin n), ν.real ({σ} : Set (Equiv.Perm (Fin n))) *
            ({y : Fin n → α | (fun m ↦ y (σ m)) ∈ E}.indicator (1 : (Fin n → α) → ℝ) x) := by
        ext x; rw [measureReal_setOf_perm_eq_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hx : (fun m ↦ x (σ m)) ∈ E <;> simp [hx]
      rw [h_eq_fn]
      exact Finset.measurable_sum _ fun σ _ ↦
        ((measurable_const.indicator
          (hE_meas.preimage (measurable_comp_perm measurable_id σ))).const_mul _)
    exact Integrable.of_bound (h_meas_fn.comp_aemeasurable hξ_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hf_int : Integrable f μ := by
    have hf_meas : Measurable fun x : Fin n → α ↦ ∏ j : Fin k, empiricalCountProp x (A j) :=
      Finset.measurable_prod _ fun j _ ↦ measurable_empiricalCountProp (hA_meas j)
    refine Integrable.of_bound (hf_meas.comp_aemeasurable hξ_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ empiricalCountProp_nonneg (ξ ω) (A j))]
    exact Finset.prod_le_one₀
      (fun j _ ↦ empiricalCountProp_nonneg (ξ ω) (A j))
      (fun j _ ↦ empiricalCountProp_le_one (ξ ω) (A j))
  -- Step 3: Apply the deterministic product-vs-falling-ratio bound pointwise and integrate.
  have h_ptwise : ∀ ω, |g ω - f ω| ≤ 2 * (k : ℝ) / n := fun ω ↦ by
    let a : Fin k → ℕ := fun j ↦ (Finset.univ.filter fun m : Fin n ↦ ξ ω m ∈ A j).card
    have ha_mono : Monotone a := fun i j hij ↦ Finset.card_le_card fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact hA_mono hij hm
    have hf_eq : f ω = ∏ j : Fin k, ((a j : ℝ) / n) :=
      Finset.prod_congr rfl fun j _ ↦ empiricalCountProp_def (ξ ω) (A j)
    rw [hg_eq ω, hf_eq, abs_sub_comm]
    exact abs_prod_div_sub_prod_sub_div_le hn hkn ha_mono fun j ↦
      (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin n)
  calc |μ.real {ω | ∀ j : Fin k, ξ ω (Fin.castLE hkn j) ∈ A j} - ∫ ω, f ω ∂μ|
      = |∫ ω, (g ω - f ω) ∂μ| := by
        rw [show {ω | ∀ j : Fin k, ξ ω (Fin.castLE hkn j) ∈ A j} = {ω | ξ ω ∈ E} from rfl,
          h_rand, ← integral_sub hg_int hf_int]
    _ ≤ ∫ ω, |g ω - f ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, (2 * (k : ℝ) / n) ∂μ :=
        integral_mono (hg_int.sub hf_int).abs (integrable_const _) h_ptwise
    _ = 2 * (k : ℝ) / n := by simp

/-- **Bobkov's empirical CDF approximation for arbitrary cutoffs**: in a linearly ordered
measurable space `α` whose closed downward rays `Set.Iic a` are measurable, for any exchangeable,
`μ`-a.e. measurable vector `ξ : Ω → Fin n → α` on a probability space `(Ω, μ)` with `0 < n` and
`k ≤ n`, and any (not necessarily monotone) threshold vector `t : Fin k → α`,
`|μ.real {ω | ∀ j, ξ ω (Fin.castLE hkn j) ≤ t j} - ∫ ω, ∏ j, ... ∂μ| ≤ 2 * k / n`. -/
theorem IsExchangeable.abs_measureReal_forall_le_sub_integral_prod_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [LinearOrder α]
    (hIic : ∀ a : α, MeasurableSet (Set.Iic a)) {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    {ξ : Ω → Fin n → α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (t : Fin k → α) :
    |μ.real {ω | ∀ j : Fin k, ξ ω (Fin.castLE hkn j) ≤ t j} -
        ∫ ω, ∏ j : Fin k, empiricalCountProp (ξ ω) (Set.Iic (t j)) ∂μ| ≤
      2 * (k : ℝ) / n := by
  let p : Equiv.Perm (Fin k) := Tuple.sort t
  let A : Fin k → Set α := fun j ↦ Set.Iic (t (p j))
  have hA_mono : Monotone A := fun i j hij ↦
    Set.Iic_subset_Iic.mpr (Tuple.monotone_sort t hij)
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦ hIic (t (p j))
  let emb : Fin k ↪ Fin n := ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩
  let σ : Equiv.Perm (Fin n) := Equiv.Perm.viaEmbedding p emb
  let E : Set (Fin n → α) := {x | ∀ j : Fin k, x (Fin.castLE hkn j) ∈ A j}
  have hE_meas : MeasurableSet E := measurableSet_forall_castLE_mem hkn hA_meas
  have h_event_eq : {ω | ∀ j : Fin k, ξ ω (Fin.castLE hkn j) ≤ t j} =
      {ω | (fun m ↦ ξ ω (σ m)) ∈ E} := by
    ext ω
    simp only [Set.mem_ofPred_eq, E, A, Set.mem_Iic]
    refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
    · have hσ : σ (Fin.castLE hkn j) = emb (p j) := Equiv.Perm.viaEmbedding_apply p emb j
      rw [hσ]; exact h (p j)
    · have hσ : σ (Fin.castLE hkn (p.symm j)) = Fin.castLE hkn j := by
        simpa [emb] using Equiv.Perm.viaEmbedding_apply p emb (p.symm j)
      have hj := h (p.symm j)
      rw [hσ, Equiv.apply_symm_apply] at hj
      exact hj
  have h_meas_eq : μ.real {ω | ∀ j : Fin k, ξ ω (Fin.castLE hkn j) ≤ t j} =
      μ.real {ω | ∀ j : Fin k, ξ ω (Fin.castLE hkn j) ∈ A j} := by
    rw [h_event_eq, hξ.measureReal_preimage_comp_perm hξ_meas σ hE_meas]; rfl
  have h_prod_eq : (fun ω ↦ ∏ j : Fin k, empiricalCountProp (ξ ω) (Set.Iic (t j))) =
      fun ω ↦ ∏ j : Fin k, empiricalCountProp (ξ ω) (A j) := by
    ext ω; exact (Equiv.prod_comp p (fun j ↦ empiricalCountProp (ξ ω) (Set.Iic (t j)))).symm
  rw [h_meas_eq, h_prod_eq]
  exact hξ.abs_measureReal_forall_mem_sub_integral_prod_le hn hkn hξ_meas A hA_mono hA_meas

end BobkovEmpiricalApproximation

section BobkovEmpiricalWitnesses

private lemma empiricalCountProp_eq_inv_of_filter_singleton {n : ℕ} {α : Type*}
    (x : Fin n → α) (A : Set α) (m₀ : Fin n) [DecidablePred fun m : Fin n ↦ x m ∈ A]
    (h_filt : Finset.univ.filter (fun m : Fin n ↦ x m ∈ A) = {m₀}) :
    empiricalCountProp x A = (1 : ℝ) / n := by
  rw [empiricalCountProp_def, h_filt, Finset.card_singleton, Nat.cast_one]

/-- Non-vacuity witness on `[Nontrivial (Fin 2 → ℝ)]`: the uniform unit-cube law
`unitCubeMeasure (Fin 2)` satisfies all hypotheses of
`IsExchangeable.abs_measureReal_forall_le_sub_integral_prod_le` for `t = ![1 / 2, 1 / 4]`. -/
theorem bobkovEmpirical_unitCube_finTwo_witness :
    let t : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let μ : Measure (Fin 2 → ℝ) := unitCubeMeasure (Fin 2)
    Nontrivial (Fin 2 → ℝ) ∧ IsProbabilityMeasure μ ∧ IsExchangeable id μ ∧
      |μ.real {ω | ∀ j : Fin 2, ω (Fin.castLE le_rfl j) ≤ t j} -
          ∫ ω, ∏ j : Fin 2, empiricalCountProp ω (Set.Iic (t j)) ∂μ| ≤
        2 * (2 : ℝ) / 2 :=
  ⟨inferInstance, inferInstance, isExchangeable_id_unitCubeMeasure (Fin 2),
    (isExchangeable_id_unitCubeMeasure (Fin 2)).abs_measureReal_forall_le_sub_integral_prod_le
      (fun _ ↦ measurableSet_Iic) (by norm_num) le_rfl measurable_id.aemeasurable ![1 / 2, 1 / 4]⟩

/-- Concrete `[Nontrivial]` witness on `Fin 2 → ℝ` with a strictly positive approximation gap:
under `2⁻¹ • δ_{![0, 1]} + 2⁻¹ • δ_{![1, 0]}`, the identity vector is exchangeable and
`0 < |μ.real {ω | ∀ j, ω j ≤ 0} - ∫ ω, ∏ j, empiricalCountProp ω (Set.Iic 0) ∂μ| = 1 / 4 ≤ 2`. -/
theorem exists_bobkovEmpirical_finTwo_strict_gap :
    ∃ (μ : Measure (Fin 2 → ℝ)) (t : Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧ IsProbabilityMeasure μ ∧ IsExchangeable id μ ∧
        0 < |μ.real {ω | ∀ j : Fin 2, ω (Fin.castLE le_rfl j) ≤ t j} -
            ∫ ω, ∏ j : Fin 2, empiricalCountProp ω (Set.Iic (t j)) ∂μ| ∧
        |μ.real {ω | ∀ j : Fin 2, ω (Fin.castLE le_rfl j) ≤ t j} -
            ∫ ω, ∏ j : Fin 2, empiricalCountProp ω (Set.Iic (t j)) ∂μ| ≤
          2 * (2 : ℝ) / 2 := by
  let x₀ : Fin 2 → ℝ := ![0, 1]
  let x₁ : Fin 2 → ℝ := ![1, 0]
  let μ : Measure (Fin 2 → ℝ) :=
    (2⁻¹ : ENNReal) • Measure.dirac x₀ + (2⁻¹ : ENNReal) • Measure.dirac x₁
  have h_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have h_exch : IsExchangeable (id : (Fin 2 → ℝ) → Fin 2 → ℝ) μ := by
    intro σ
    dsimp only [id]
    rw [Measure.map_id]
    have hm_σ : Measurable (fun (ω : Fin 2 → ℝ) j ↦ ω (σ j)) :=
      measurable_comp_perm measurable_id σ
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with hσ0 | hσ0
    · have hσ1 : σ 1 = 1 := (Fin.exists_fin_two.mp ⟨σ 1, rfl⟩).resolve_left fun h1 ↦
        absurd (σ.injective (h1.trans hσ0.symm)) (by norm_num)
      rw [show (fun (ω : Fin 2 → ℝ) j ↦ ω (σ j)) = id from
        funext fun ω ↦ funext fun j ↦ by fin_cases j <;> simp [hσ0, hσ1], Measure.map_id]
    · have hσ1 : σ 1 = 0 := (Fin.exists_fin_two.mp ⟨σ 1, rfl⟩).resolve_right fun h1 ↦
        absurd (σ.injective (h1.trans hσ0.symm)) (by norm_num)
      have hx₀ : (fun j ↦ x₀ (σ j)) = x₁ := by ext j; fin_cases j <;> simp [x₀, x₁, hσ0, hσ1]
      have hx₁ : (fun j ↦ x₁ (σ j)) = x₀ := by ext j; fin_cases j <;> simp [x₀, x₁, hσ0, hσ1]
      ext s hs
      classical
      rw [Measure.map_apply hm_σ hs]
      dsimp only [μ]
      simp only [add_apply, smul_apply, Measure.dirac_apply' _ (hs.preimage hm_σ),
        Measure.dirac_apply' _ hs, Set.mem_preimage, Set.indicator_apply, Pi.one_apply, hx₀, hx₁]
      exact add_comm _ _
  let t : Fin 2 → ℝ := ![0, 0]
  refine ⟨μ, t, inferInstance, h_prob, h_exch, ?_,
    h_exch.abs_measureReal_forall_le_sub_integral_prod_le
      (fun _ ↦ measurableSet_Iic) (by norm_num) le_rfl measurable_id.aemeasurable t⟩
  have h_meas_zero : μ.real {ω | ∀ j : Fin 2, ω (Fin.castLE le_rfl j) ≤ t j} = 0 := by
    have h_sub : {ω : Fin 2 → ℝ | ∀ j : Fin 2, ω (Fin.castLE le_rfl j) ≤ t j} ⊆
        ({x₀, x₁} : Set (Fin 2 → ℝ))ᶜ := fun ω hω hmem ↦ by
      simp only [Set.mem_ofPred_eq] at hω
      rcases hmem with rfl | rfl
      · have h1 := hω 1
        dsimp only [x₀, t, Fin.castLE] at h1
        norm_num at h1
      · have h0 := hω 0
        dsimp only [x₁, t, Fin.castLE] at h0
        norm_num at h0
    rw [measureReal_def, measure_mono_null h_sub (by simp [μ]), ENNReal.toReal_zero]
  have h_emp : ∀ y ∈ ({x₀, x₁} : Set (Fin 2 → ℝ)),
      (∏ j : Fin 2, empiricalCountProp y (Set.Iic (t j))) = 1 / 4 := fun y hy ↦ by
    classical
    rcases hy with rfl | rfl
    · have h0 : empiricalCountProp x₀ (Set.Iic (0 : ℝ)) = 1 / 2 := by
        simpa using empiricalCountProp_eq_inv_of_filter_singleton x₀ (Set.Iic (0 : ℝ)) 0 (by
          ext m; fin_cases m <;> simp [x₀])
      rw [Fin.prod_univ_two]
      dsimp only [t]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, h0]
      norm_num
    · have h1 : empiricalCountProp x₁ (Set.Iic (0 : ℝ)) = 1 / 2 := by
        simpa using empiricalCountProp_eq_inv_of_filter_singleton x₁ (Set.Iic (0 : ℝ)) 1 (by
          ext m; fin_cases m <;> simp [x₁])
      rw [Fin.prod_univ_two]
      dsimp only [t]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, h1]
      norm_num
  have h_meas_f : Measurable fun ω : Fin 2 → ℝ ↦
      ∏ j : Fin 2, empiricalCountProp ω (Set.Iic (t j)) :=
    Finset.measurable_prod _ fun j _ ↦ measurable_empiricalCountProp measurableSet_Iic
  have h_ne_top : (2⁻¹ : ENNReal) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have h_int : ∫ ω, ∏ j : Fin 2, empiricalCountProp ω (Set.Iic (t j)) ∂μ = 1 / 4 := by
    rw [show μ = (2⁻¹ : ENNReal) • Measure.dirac x₀ + (2⁻¹ : ENNReal) • Measure.dirac x₁ from rfl,
      integral_add_measure ((integrable_dirac (by exact eNorm_lt_top)).smul_measure h_ne_top)
        ((integrable_dirac (by exact eNorm_lt_top)).smul_measure h_ne_top),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' _ x₀ h_meas_f.stronglyMeasurable,
      integral_dirac' _ x₁ h_meas_f.stronglyMeasurable,
      h_emp x₀ (Or.inl rfl), h_emp x₁ (Or.inr rfl)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; norm_num
  rw [h_meas_zero, h_int]; norm_num

/-- Non-tautology counterexample showing `IsExchangeable` cannot be omitted from Bobkov's
empirical approximation: on `[Nontrivial (Fin 4 → ℝ)]` under `Measure.dirac ![0, 1, 1, 1]`, the
approximation error for `k = 1` and `t = ![0]` is `3 / 4 > 2 * 1 / 4`. -/
theorem exists_not_isExchangeable_bobkovEmpirical_violated :
    ∃ (μ : Measure (Fin 4 → ℝ)) (t : Fin 1 → ℝ),
      Nontrivial (Fin 4 → ℝ) ∧ IsProbabilityMeasure μ ∧ ¬ IsExchangeable id μ ∧
        2 * (1 : ℝ) / 4 <
          |μ.real {ω | ∀ j : Fin 1, ω (Fin.castLE (by norm_num : 1 ≤ 4) j) ≤ t j} -
              ∫ ω, ∏ j : Fin 1, empiricalCountProp ω (Set.Iic (t j)) ∂μ| := by
  let x : Fin 4 → ℝ := ![0, 1, 1, 1]
  let μ : Measure (Fin 4 → ℝ) := Measure.dirac x
  let t : Fin 1 → ℝ := ![0]
  refine ⟨μ, t, inferInstance, inferInstance, ?_, ?_⟩
  · intro h_exch
    have h_swap := h_exch (Equiv.swap (0 : Fin 4) 1)
    dsimp only [id] at h_swap; rw [Measure.map_id] at h_swap
    have h_eval0 := congr_arg (fun m : Measure (Fin 4 → ℝ) ↦ m {y : Fin 4 → ℝ | y 0 = 0}) h_swap
    have h_set : MeasurableSet {y : Fin 4 → ℝ | y 0 = 0} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have h_perm : Measurable (fun (ω : Fin 4 → ℝ) j ↦ ω (Equiv.swap (0 : Fin 4) 1 j)) :=
      measurable_comp_perm measurable_id (Equiv.swap (0 : Fin 4) 1)
    rw [Measure.map_apply h_perm h_set] at h_eval0
    simp only [μ, Measure.dirac_apply' _ (h_set.preimage h_perm),
      Measure.dirac_apply' _ h_set, Set.mem_ofPred_eq, Set.indicator_apply, Pi.one_apply] at h_eval0
    have hx0 : x 0 = 0 := by simp [x]
    have hx1 : x 1 = 1 := by simp [x]
    simp [hx0, hx1] at h_eval0
  · have h_set : MeasurableSet {ω : Fin 4 → ℝ |
        ∀ j : Fin 1, ω (Fin.castLE (by norm_num) j) ≤ t j} :=
      measurableSet_forall_castLE_mem (by norm_num) fun _ ↦ measurableSet_Iic
    have hx0 : x ∈ {ω : Fin 4 → ℝ | ∀ j : Fin 1, ω (Fin.castLE (by norm_num : 1 ≤ 4) j) ≤ t j} :=
      fun j ↦ by fin_cases j; simp [x, t]
    have h_lhs : μ.real {ω | ∀ j : Fin 1, ω (Fin.castLE (by norm_num : 1 ≤ 4) j) ≤ t j} = 1 := by
      rw [measureReal_def, Measure.dirac_apply' _ h_set, Set.indicator_of_mem hx0]
      simp
    have h_emp : empiricalCountProp x (Set.Iic (0 : ℝ)) = 1 / 4 := by
      classical
      simpa using empiricalCountProp_eq_inv_of_filter_singleton x (Set.Iic (0 : ℝ)) 0 (by
        ext m; fin_cases m <;> simp [x])
    have h_meas_f : Measurable fun ω : Fin 4 → ℝ ↦
        ∏ j : Fin 1, empiricalCountProp ω (Set.Iic (t j)) :=
      Finset.measurable_prod _ fun j _ ↦ measurable_empiricalCountProp measurableSet_Iic
    rw [h_lhs, integral_dirac' _ x h_meas_f.stronglyMeasurable, Fin.prod_univ_one]
    dsimp only [t]
    simp only [Fin.isValue, Matrix.cons_val_zero, h_emp]
    norm_num

end BobkovEmpiricalWitnesses

end ProbabilityTheory
