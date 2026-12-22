/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.JordanBanach.ExponentialCalculus

/-!
# Generalized Lie–Trotter Formulas in Jordan–Banach Algebras

Formalizes the Escolano–Peralta–Villena generalized Lie–Trotter formula in arbitrary unital
Jordan–Banach algebras over `𝕜 ∈ {ℝ, ℂ}` without assuming associativity or `‖(1 : A)‖ ≤ 1`,
together with standard Lean axioms `O(1/n^2)` rates under `‖(1 : A)‖ ≤ 1` and a non-associative
witness.

## Main declarations

* Curve Lie–Trotter: `JordanBanach.norm_unitalMulPow_div_sub_exp_le`,
  `JordanBanach.norm_unitalMulPow_div_sub_exp_le_of_quadratic`,
  `JordanBanach.tendstoUniformlyOn_unitalMulPow_div_exp`,
  `JordanBanach.tendsto_unitalMulPow_div_exp`, `JordanBanach.tendsto_unitalMulPow_inv_exp`
* Jordan trees: `CommJordan.JordanTree` (`eval`, `map`, `sum`, `mem`, `eval_map_at_zero`,
  `hasDerivAt_eval_at_zero`), `JordanBanach.tendstoUniformlyOn_unitalMulPow_jordanTree`,
  `JordanBanach.tendsto_unitalMulPow_jordanTree`, `JordanBanach.norm_jordanTree_exp_sub_one_sub_le`,
  `JordanBanach.norm_unitalMulPow_jordanTree_exp_sub_le`,
  `JordanBanach.tendstoUniformlyOn_unitalMulPow_jordanTree_exp`,
  `JordanBanach.tendsto_unitalMulPow_jordanTree_exp`
* Left-nested & `O(1/n^2)`: `JordanBanach.leftJordanProd`, `JordanBanach.norm_leftJordanProd_le`,
  `JordanBanach.hasDerivAt_leftJordanProd_at_zero`,
  `JordanBanach.tendstoUniformlyOn_unitalMulPow_leftJordanProd_exp`,
  `JordanBanach.tendsto_unitalMulPow_leftJordanProd_exp`, `JordanBanach.leftJordanExpSeries`,
  `JordanBanach.norm_leftJordanExpSeries_le_of_pos`, `JordanBanach.norm_leftJordanExpSeries_le`,
  `JordanBanach.hasSum_leftJordanExpSeries`, `JordanBanach.tsum_leftJordanExpSeries`,
  `JordanBanach.norm_leftJordanProd_exp_sub_expPartialSum_le`,
  `JordanBanach.norm_leftJordanProd_exp_sub_exp_le`,
  `JordanBanach.norm_unitalMulPow_leftJordanProd_exp_sub_exp_le`,
  `JordanBanach.norm_unitalMulPow_exp_mul_exp_sub_exp_add_le`,
  `JordanBanach.norm_unitalMulPow_exp_mul_exp_sub_exp_add_le_two`
* Quadratic/triple & witness: `JordanBanach.norm_unitalMulPow_quadOp_exp_sub_exp_le`,
  `JordanBanach.tendstoUniformlyOn_unitalMulPow_quadOp_exp`,
  `JordanBanach.tendsto_unitalMulPow_quadOp_exp`,
  `JordanBanach.norm_jordanTriple_exp_sub_one_sub_le`,
  `JordanBanach.norm_unitalMulPow_jordanTriple_exp_sub_exp_le`,
  `JordanBanach.tendstoUniformlyOn_unitalMulPow_jordanTriple_exp`,
  `JordanBanach.tendsto_unitalMulPow_jordanTriple_exp`, `CStarAlgebra.pauli_lieTrotter_witness`

## References

* Sarah Chehade, Shuzhou Wang, Zhenhua Wang, *Suzuki Type Estimates for Exponentiated Sums and
  Generalized Lie-Trotter Formulas in JB-Algebras*, arXiv:2306.13168 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology PaperLib.CommJordan PaperLib.JordanBanach
open PaperLib (NormSymAlg)
open scoped Nat

/-! ### 1. Escolano–Peralta–Villena Curve Lie–Trotter Formula -/

namespace JordanBanach

section CurveHelpers

private lemma unitalMulPow_one_add {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (z : A) (n : ℕ) :
    unitalMulPow (1 + z) n = ∑ k ∈ Finset.range (n + 1), n.choose k • unitalMulPow z k := by
  let g : CommJordan.SingleGenSubalgebra 𝕜 z := CommJordan.SingleGenSubalgebra.gen 𝕜 z
  have hpow : (1 + g) ^ n = ∑ k ∈ Finset.range (n + 1), n.choose k • g ^ k := by
    rw [add_comm (1 : CommJordan.SingleGenSubalgebra 𝕜 z) g, add_pow g 1 n]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm, nsmul_eq_mul]
  simpa only [g, map_pow, map_add, map_one, map_sum, map_nsmul,
    CommJordan.SingleGenSubalgebra.valHom_apply, CommJordan.SingleGenSubalgebra.val_add,
    CommJordan.SingleGenSubalgebra.val_one, CommJordan.SingleGenSubalgebra.val_pow,
    CommJordan.SingleGenSubalgebra.val_gen] using
      congrArg (CommJordan.SingleGenSubalgebra.valHom 𝕜 z) hpow

private lemma unitalMulPow_one_left_eq {A : Type*} [MulOneClass A] [IsPowerAssociative A]
    (n : ℕ) : unitalMulPow (1 : A) n = 1 := by
  induction n with | zero => simp | succ k ih =>
    rw [_root_.unitalMulPow_add (1 : A) k 1, unitalMulPow_one, ih, one_mul]

private lemma inv_factorial_smul_eq {𝕜 𝔽 A : Type*} [RCLike 𝕜] [RCLike 𝔽]
    [AddCommGroup A] [Module 𝕜 A] [Module 𝔽 A] (k : ℕ) (u : A) :
    (k !⁻¹ : 𝕜) • u = (k !⁻¹ : 𝔽) • u := by
  have hkK : (k ! : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkF : (k ! : 𝔽) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc (k !⁻¹ : 𝕜) • u = (k !⁻¹ : 𝕜) • (k ! • ((k !⁻¹ : 𝔽) • u)) := by
        rw [← Nat.cast_smul_eq_nsmul 𝔽, smul_smul, mul_inv_cancel₀ hkF, one_smul]
    _ = (k !⁻¹ : 𝔽) • u := by
        rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ hkK, one_smul]

end CurveHelpers

section CurveLieTrotter

variable {𝕜 𝔽 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
  [RCLike 𝔽] [NormedSpace 𝔽 A] [IsScalarTower 𝔽 A A] [SMulCommClass 𝔽 A A]

private lemma unitalMulPow_smul_field (r : 𝔽) (x : A) (k : ℕ) :
    unitalMulPow (r • x) k = r ^ k • unitalMulPow x k := by
  induction k with | zero => simp | succ k ih =>
    rw [PaperLib.JordanBanach.unitalMulPow_add (r • x) k 1, unitalMulPow_one,
      PaperLib.JordanBanach.unitalMulPow_add x k 1, unitalMulPow_one,
      ih, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ]

private lemma norm_expTerm_sub_choose_unitalMulPow_le (c : A) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ‖expTerm 𝕜 c k - n.choose k • unitalMulPow ((n : 𝔽)⁻¹ • c) k‖ ≤
      ((k ! : ℝ)⁻¹ - (n.choose k : ℝ) / (n : ℝ) ^ k) * ‖c‖ ^ k := by
  rw [expTerm_def, inv_factorial_smul_eq (𝕜 := 𝕜) (𝔽 := 𝔽), unitalMulPow_smul_field,
    ← Nat.cast_smul_eq_nsmul 𝔽, smul_smul, inv_pow, ← div_eq_mul_inv, ← sub_smul]
  have hscalar : ((k ! : 𝔽)⁻¹ - (n.choose k : 𝔽) / (n : 𝔽) ^ k) =
      algebraMap ℝ 𝔽 ((k ! : ℝ)⁻¹ - (n.choose k : ℝ) / (n : ℝ) ^ k) := by
    simp only [map_sub, map_inv₀, map_div₀, map_pow, map_natCast]
  rw [hscalar, norm_smul, norm_algebraMap',
    Real.norm_of_nonneg (Real.inv_factorial_sub_choose_div_pow_nonneg hn k)]
  cases k with | zero => simp | succ m =>
    exact mul_le_mul_of_nonneg_left (norm_unitalMulPow_le_of_pos c m.succ_pos)
      (Real.inv_factorial_sub_choose_div_pow_nonneg hn (m + 1))

private lemma norm_choose_unitalMulPow_sub_sum_le (z w : A) {n : ℕ} (hn : 0 < n) (ε M : ℝ)
    (hrem : (n : ℝ) * ‖z - w‖ ≤ ε) (hM : (n : ℝ) * max ‖z‖ ‖w‖ ≤ M) :
    ‖∑ k ∈ Finset.range (n + 1), n.choose k • (unitalMulPow z k - unitalMulPow w k)‖ ≤
      ε * Real.exp M := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM0 : 0 ≤ M := le_trans (mul_nonneg hnR.le (le_max_of_le_left (norm_nonneg z))) hM
  have hε0 : 0 ≤ ε := le_trans (mul_nonneg hnR.le (norm_nonneg _)) hrem
  have hmax : max ‖z‖ ‖w‖ ≤ M / (n : ℝ) := (le_div_iff₀ hnR).mpr (by simpa [mul_comm] using hM)
  have hnM : ‖z - w‖ ≤ ε / (n : ℝ) := (le_div_iff₀ hnR).mpr (by simpa [mul_comm] using hrem)
  rw [Finset.sum_range_succ']
  simp only [unitalMulPow_zero, sub_self, smul_zero, add_zero]
  have hsum : ∑ m ∈ Finset.range n,
      ‖n.choose (m + 1) • (unitalMulPow z (m + 1) - unitalMulPow w (m + 1))‖ ≤
      ∑ m ∈ Finset.range n, ε * (M ^ m / (m ! : ℝ)) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul 𝕜, norm_smul, RCLike.norm_natCast]
    have hdiff : ‖unitalMulPow z (m + 1) - unitalMulPow w (m + 1)‖ ≤
        ((m + 1 : ℕ) : ℝ) * (ε / (n : ℝ)) * (M / (n : ℝ)) ^ m :=
      (norm_unitalMulPow_sub_unitalMulPow_le_max z w m.succ_pos).trans (by
        gcongr; simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using pow_le_pow_left₀
          (le_max_of_le_left (norm_nonneg z)) hmax m)
    have hch : (n.choose (m + 1) : ℝ) ≤ (n : ℝ) ^ (m + 1) / (((m + 1)! : ℝ)) := by
      have hinv := Real.inv_factorial_sub_choose_div_pow_nonneg hn (m + 1)
      rw [sub_nonneg, div_le_iff₀ (pow_pos hnR (m + 1))] at hinv
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1)))]
      have hfac0 : (((m + 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq (by field_simp [hfac0])
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    exact (mul_le_mul hch hdiff (norm_nonneg _) (by positivity)).trans_eq (by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, div_pow]
      field_simp [hnR.ne', hm1, hmfac])
  exact (norm_sum_le _ _).trans (hsum.trans ((by rw [← Finset.mul_sum] :
    ∑ m ∈ Finset.range n, ε * (M ^ m / (m ! : ℝ)) =
      ε * ∑ m ∈ Finset.range n, M ^ m / (m ! : ℝ)).trans_le
    (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hM0 n) hε0)))

/-- Curve Lie–Trotter remainder bound without requiring `‖(1 : A)‖ ≤ 1`. -/
theorem norm_unitalMulPow_div_sub_exp_le (f : 𝔽 → A) (c : A) (hf0 : f 0 = 1) {t : 𝔽}
    {n : ℕ} (hn : 0 < n) (ε : ℝ)
    (hrem : (n : ℝ) * ‖f (t / (n : 𝔽)) - 1 - (t / (n : 𝔽)) • c‖ ≤ ε) :
    ‖unitalMulPow (f (t / (n : 𝔽))) n - exp 𝕜 (t • c)‖ ≤
      ε * Real.exp (‖t • c‖ + ε) + ‖t • c‖ ^ 2 / (2 * (n : ℝ)) * Real.exp ‖t • c‖ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε0 : 0 ≤ ε := le_trans (mul_nonneg hnR.le (norm_nonneg _)) hrem
  rcases eq_or_ne t 0 with rfl | _
  · let _instPA := isPowerAssociative 𝕜 (A := A)
    simp only [zero_div, hf0, unitalMulPow_one_left_eq, zero_smul, exp_zero, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero, mul_one, add_zero]
    exact mul_nonneg hε0 (Real.exp_pos _).le
  set z : A := f (t / (n : 𝔽)) - 1; set c_t : A := t • c; set w : A := (n : 𝔽)⁻¹ • c_t
  have hzw : (n : ℝ) * ‖z - w‖ ≤ ε := by
    simpa only [z, w, c_t, div_eq_inv_mul, mul_smul, sub_sub] using hrem
  have hw_norm : (n : ℝ) * ‖w‖ = ‖c_t‖ := by
    rw [show w = (n : 𝔽)⁻¹ • c_t from rfl, norm_smul, norm_inv, RCLike.norm_natCast]
    field_simp [hnR.ne']
  have hM : (n : ℝ) * max ‖z‖ ‖w‖ ≤ ‖c_t‖ + ε := by
    have hz1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by simpa only [add_sub_cancel] using norm_add_le w (z - w)
    have hz_le : (n : ℝ) * ‖z‖ ≤ ‖c_t‖ + ε :=
      (mul_le_mul_of_nonneg_left hz1 hnR.le).trans (by rw [mul_add, hw_norm]; gcongr)
    rw [mul_max_of_nonneg _ _ hnR.le]; exact max_le hz_le (by linarith)
  have hsplit : unitalMulPow (f (t / (n : 𝔽))) n - exp 𝕜 c_t =
      (∑ k ∈ Finset.range (n + 1), n.choose k • (unitalMulPow z k - unitalMulPow w k)) -
        ((∑ k ∈ Finset.range (n + 1), (expTerm 𝕜 c_t k - n.choose k • unitalMulPow w k)) +
          expTail 𝕜 n c_t) := by
    rw [show f (t / (n : 𝔽)) = 1 + z by dsimp only [z]; rw [add_sub_cancel],
      unitalMulPow_one_add (𝕜 := 𝕜) z n,
      show exp 𝕜 c_t = expPartialSum 𝕜 n c_t + expTail 𝕜 n c_t by rw [expTail_def, add_sub_cancel],
      expPartialSum_def]
    simp only [smul_sub, Finset.sum_sub_distrib]; abel
  have hsecond :
      ‖(∑ k ∈ Finset.range (n + 1), (expTerm 𝕜 c_t k - n.choose k • unitalMulPow w k)) +
          expTail 𝕜 n c_t‖ ≤ ‖c_t‖ ^ 2 / (2 * (n : ℝ)) * Real.exp ‖c_t‖ := by
    have hsum_le : ‖∑ k ∈ Finset.range (n + 1), (expTerm 𝕜 c_t k - n.choose k • unitalMulPow w k)‖ ≤
        ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ - (n.choose k : ℝ) / (n : ℝ) ^ k) * ‖c_t‖ ^ k :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
        norm_expTerm_sub_choose_unitalMulPow_le (𝕜 := 𝕜) (𝔽 := 𝔽) c_t hn k)
    refine (norm_add_le _ _).trans ((add_le_add hsum_le (norm_expTail_le 𝕜 n c_t)).trans ?_)
    have h2 : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((n : ℝ) ^ k)⁻¹ * ‖c_t‖ ^ k) =
        (1 + ‖c_t‖ / (n : ℝ)) ^ n := by
      rw [Real.one_add_div_pow_eq_sum hn]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]
    rw [show (∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ - (n.choose k : ℝ) / (n : ℝ) ^ k) *
          ‖c_t‖ ^ k) + (Real.exp ‖c_t‖ - ∑ k ∈ Finset.range (n + 1), ‖c_t‖ ^ k / (k ! : ℝ)) =
        Real.exp ‖c_t‖ - (1 + ‖c_t‖ / (n : ℝ)) ^ n by
      simp_rw [sub_mul, Finset.sum_sub_distrib, div_eq_mul_inv,
        mul_comm ((_ : ℕ)! : ℝ)⁻¹ (‖c_t‖ ^ _)]; rw [h2]; ring]
    exact Real.exp_sub_one_add_div_pow_le (norm_nonneg c_t) hn
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_choose_unitalMulPow_sub_sum_le (𝕜 := 𝕜) z w hn ε (‖c_t‖ + ε) hzw hM) hsecond)

/-- Explicit `O(1/n)` curve Lie–Trotter bound under `‖f h - 1 - h • c‖ ≤ C * ‖h‖ ^ 2`. -/
theorem norm_unitalMulPow_div_sub_exp_le_of_quadratic (f : 𝔽 → A) (c : A) (C δ : ℝ)
    (hquad : ∀ h : 𝔽, ‖h‖ < δ → ‖f h - 1 - h • c‖ ≤ C * ‖h‖ ^ 2)
    {t : 𝔽} {n : ℕ} (hn : 0 < n) (hδ : ‖t‖ / (n : ℝ) < δ) :
    ‖unitalMulPow (f (t / (n : 𝔽))) n - exp 𝕜 (t • c)‖ ≤
      C * ‖t‖ ^ 2 / (n : ℝ) * Real.exp (‖t‖ * (‖c‖ + C * ‖t‖ / (n : ℝ))) +
        ‖t‖ ^ 2 * ‖c‖ ^ 2 / (2 * (n : ℝ)) * Real.exp (‖t‖ * ‖c‖) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf0 : f 0 = 1 := by
    have h0 := hquad 0 (by
      simpa only [norm_zero] using lt_of_le_of_lt (div_nonneg (norm_nonneg t) hnR.le) hδ)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_smul, sub_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hrem : (n : ℝ) * ‖f (t / (n : 𝔽)) - 1 - (t / (n : 𝔽)) • c‖ ≤ C * ‖t‖ ^ 2 / (n : ℝ) := by
    have hq := hquad (t / (n : 𝔽)) (by simpa only [norm_div, RCLike.norm_natCast] using hδ)
    rw [norm_div, RCLike.norm_natCast, div_pow] at hq
    exact (mul_le_mul_of_nonneg_left hq hnR.le).trans_eq (by field_simp [hnR.ne'])
  simpa only [norm_smul, mul_pow, show ‖t‖ * ‖c‖ + C * ‖t‖ ^ 2 / (n : ℝ) =
    ‖t‖ * (‖c‖ + C * ‖t‖ / (n : ℝ)) by ring] using
      norm_unitalMulPow_div_sub_exp_le (𝕜 := 𝕜) f c hf0 hn (C * ‖t‖ ^ 2 / (n : ℝ)) hrem

/-- Uniform curve Lie–Trotter convergence on bounded sets for `f 0 = 1`, `HasDerivAt f c 0`. -/
theorem tendstoUniformlyOn_unitalMulPow_div_exp (f : 𝔽 → A) (c : A) (hf0 : f 0 = 1)
    (hf : HasDerivAt f c 0) {s : Set 𝔽} (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn (fun (n : ℕ) (t : 𝔽) ↦ unitalMulPow (f (t / (n : 𝔽))) n)
      (fun t : 𝔽 ↦ exp 𝕜 (t • c)) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hs
  set R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_mem : ∀ t ∈ s, ‖t‖ ≤ R := fun t ht ↦ (hR₀ t ht).trans (le_max_left _ _)
  set B : ℝ := R * ‖c‖; have hB0 : 0 ≤ B := mul_nonneg hR_pos.le (norm_nonneg c)
  set ε₀ : ℝ := min 1 (η / (4 * Real.exp (B + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (div_pos hη (by positivity))
  have hε₀_exp : ε₀ * Real.exp (B + ε₀) ≤ η / 4 := by
    calc ε₀ * Real.exp (B + ε₀)
        ≤ (η / (4 * Real.exp (B + 1))) * Real.exp (B + 1) := by
          gcongr <;> [exact min_le_right _ _; exact min_le_left _ _]
      _ = η / 4 := by
        have hexp0 : Real.exp (B + 1) ≠ 0 := (Real.exp_pos _).ne'; field_simp [hexp0]
  have hlo : (fun h : 𝔽 ↦ f h - 1 - h • c) =o[𝓝 (0 : 𝔽)] (fun h ↦ h) := by
    simpa only [zero_add, hf0] using hasDerivAt_iff_isLittleO_nhds_zero.mp hf
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hlo (div_pos hε₀_pos hR_pos))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (R / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (B ^ 2 * Real.exp B / η)
  refine Filter.eventually_atTop.mpr ⟨max 1 (max N₁ N₂), fun n hn t ht ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hn)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_gt1 : R / δ < (n : ℝ) := lt_of_lt_of_le hN₁
    (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
  have hn_gt2 : B ^ 2 * Real.exp B / η < (n : ℝ) := lt_of_lt_of_le hN₂
    (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  have hdiv_lt : ‖t / (n : 𝔽)‖ < δ := by
    rw [norm_div, RCLike.norm_natCast]
    exact (div_le_div_of_nonneg_right (hR_mem t ht) hnR.le).trans_lt
      ((div_lt_iff₀ hnR).mpr (by rwa [div_lt_iff₀ hδ_pos, mul_comm] at hn_gt1))
  have hrem_t : (n : ℝ) * ‖f (t / (n : 𝔽)) - 1 - (t / (n : 𝔽)) • c‖ ≤ ε₀ :=
    ((mul_le_mul_of_nonneg_left (hδ_bound (y := t / (n : 𝔽))
      (by simpa only [dist_zero_right] using hdiv_lt)) hnR.le).trans_eq (by
      rw [norm_div, RCLike.norm_natCast]; field_simp [hnR.ne'])).trans
      ((by gcongr; exact hR_mem t ht : (ε₀ / R) * ‖t‖ ≤ (ε₀ / R) * R).trans_eq
        (by field_simp [hR_pos.ne']))
  have htc : ‖t • c‖ ≤ B := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hR_mem t ht) (norm_nonneg c)
  have htail_le : ‖t • c‖ ^ 2 / (2 * (n : ℝ)) * Real.exp ‖t • c‖ < η / 2 := by
    have hpow : ‖t • c‖ ^ 2 * Real.exp ‖t • c‖ ≤ B ^ 2 * Real.exp B := by gcongr
    have hη0 : B ^ 2 * Real.exp B < η * (n : ℝ) := by
      simpa only [mul_comm] using (div_lt_iff₀ hη).mp hn_gt2
    exact (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hpow (by positivity) :
      ‖t • c‖ ^ 2 / (2 * (n : ℝ)) * Real.exp ‖t • c‖ ≤ B ^ 2 * Real.exp B / (2 * (n : ℝ))).trans_lt
      ((div_lt_div_iff₀ (by positivity) two_pos).mpr (by linarith))
  have hle_b : ε₀ * Real.exp (‖t • c‖ + ε₀) ≤ ε₀ * Real.exp (B + ε₀) := by gcongr
  rw [dist_comm, dist_eq_norm]
  linarith [norm_unitalMulPow_div_sub_exp_le (𝕜 := 𝕜) f c hf0 hn_pos ε₀ hrem_t]

/-- Pointwise curve Lie–Trotter formula for `f 0 = 1` and `HasDerivAt f c 0`. -/
theorem tendsto_unitalMulPow_div_exp (f : 𝔽 → A) (c : A) (hf0 : f 0 = 1)
    (hf : HasDerivAt f c 0) (t : 𝔽) :
    Tendsto (fun n : ℕ ↦ unitalMulPow (f (t / (n : 𝔽))) n) atTop (𝓝 (exp 𝕜 (t • c))) :=
  (tendstoUniformlyOn_unitalMulPow_div_exp (𝕜 := 𝕜) f c hf0 hf
    (Bornology.isBounded_singleton (x := t))).tendsto_at (Set.mem_singleton t)

/-- Unit-time (`t = 1`) specialization: `unitalMulPow (f (n : 𝔽)⁻¹) n → exp 𝕜 c`. -/
theorem tendsto_unitalMulPow_inv_exp (f : 𝔽 → A) (c : A) (hf0 : f 0 = 1) (hf : HasDerivAt f c 0) :
    Tendsto (fun n : ℕ ↦ unitalMulPow (f (n : 𝔽)⁻¹) n) atTop (𝓝 (exp 𝕜 c)) := by
  simpa only [one_div, one_smul] using tendsto_unitalMulPow_div_exp (𝕜 := 𝕜) f c hf0 hf 1

end CurveLieTrotter
end JordanBanach

/-! ### 2. Binary Jordan Trees and Multi-Factor Lie–Trotter -/

namespace CommJordan

/-- Binary parenthesization tree representing nonassociative Jordan products of elements of `α`. -/
inductive JordanTree (α : Type*) : Type _ where
  /-- A leaf carrying a single element of `α`. -/
  | leaf (a : α) : JordanTree α
  /-- A binary product node combining two subtrees. -/
  | mul (l r : JordanTree α) : JordanTree α

namespace JordanTree
section BasicAPI

/-- Evaluate a binary Jordan tree in any magma `[Mul A]` by multiplying recursively. -/
def eval {A : Type*} [Mul A] : JordanTree A → A | leaf a => a | mul l r => l.eval * r.eval

/-- Definitional recursion formula for `CommJordan.JordanTree.eval`. -/
theorem eval_def {A : Type*} [Mul A] (T : JordanTree A) :
    T.eval = JordanTree.rec (fun a ↦ a) (fun _ _ l r ↦ l * r) T := by
  induction T with | leaf _ => rfl | mul _ _ ihl ihr => exact congrArg₂ (· * ·) ihl ihr

@[simp, grind =] theorem eval_leaf {A : Type*} [Mul A] (a : A) : (leaf a).eval = a := rfl

@[simp, grind =] theorem eval_mul {A : Type*} [Mul A] (l r : JordanTree A) :
    (mul l r).eval = l.eval * r.eval := rfl

/-- Map a function across every leaf of a `CommJordan.JordanTree`. -/
def map {α β : Type*} (f : α → β) : JordanTree α → JordanTree β
  | leaf a => leaf (f a) | mul l r => mul (l.map f) (r.map f)

/-- Definitional recursion formula for `CommJordan.JordanTree.map`. -/
theorem map_def {α β : Type*} (f : α → β) (T : JordanTree α) :
    T.map f = JordanTree.rec (fun a ↦ leaf (f a)) (fun _ _ l r ↦ mul l r) T := by
  induction T with | leaf _ => rfl | mul _ _ ihl ihr => exact congrArg₂ mul ihl ihr

@[simp, grind =] theorem map_leaf {α β : Type*} (f : α → β) (a : α) :
    (leaf a).map f = leaf (f a) := rfl

@[simp, grind =] theorem map_mul {α β : Type*} (f : α → β) (l r : JordanTree α) :
    (mul l r).map f = mul (l.map f) (r.map f) := rfl

@[simp, grind =] theorem map_id {α : Type*} (T : JordanTree α) : T.map id = T := by
  induction T <;> simp [*]

/-- Functoriality of `CommJordan.JordanTree.map` under function composition. -/
theorem map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (T : JordanTree α) :
    T.map (g ∘ f) = (T.map f).map g := by induction T <;> simp [*]

/-- Sum of all leaves of a `CommJordan.JordanTree M`. -/
def sum {M : Type*} [Add M] : JordanTree M → M | leaf a => a | mul l r => l.sum + r.sum

/-- Definitional recursion formula for `CommJordan.JordanTree.sum`. -/
theorem sum_def {M : Type*} [Add M] (T : JordanTree M) :
    T.sum = JordanTree.rec (fun a ↦ a) (fun _ _ l r ↦ l + r) T := by
  induction T with | leaf _ => rfl | mul _ _ ihl ihr => exact congrArg₂ (· + ·) ihl ihr

@[simp, grind =] theorem sum_leaf {M : Type*} [Add M] (a : M) : (leaf a).sum = a := rfl

@[simp, grind =] theorem sum_mul {M : Type*} [Add M] (l r : JordanTree M) :
    (mul l r).sum = l.sum + r.sum := rfl

/-- Compatibility of `CommJordan.JordanTree.sum` with distributive scalar multiplication. -/
theorem sum_map_smul {R N : Type*} [AddZeroClass N] [DistribSMul R N] (r : R)
    (T : JordanTree N) : (T.map (r • ·)).sum = r • T.sum := by induction T <;> simp [*, smul_add]

/-- Triangle inequality for the leaf sum of a `CommJordan.JordanTree` in a normed group. -/
theorem norm_sum_le {E : Type*} [SeminormedAddCommGroup E] (T : JordanTree E) :
    ‖T.sum‖ ≤ (T.map norm).sum := by
  induction T with
  | leaf _ => simp
  | mul _ _ ihl ihr =>
    simp only [sum_mul, map_mul]; exact (norm_add_le _ _).trans (add_le_add ihl ihr)

/-- Nonnegativity of `(T.map norm).sum` for any `JordanTree` in a seminormed group. -/
theorem sum_map_norm_nonneg {E : Type*} [SeminormedAddCommGroup E] (T : JordanTree E) :
    0 ≤ (T.map norm).sum := by
  induction T with
  | leaf a => exact norm_nonneg a
  | mul _ _ ihl ihr => simp only [map_mul, sum_mul]; exact add_nonneg ihl ihr

/-- Leaf membership predicate for `CommJordan.JordanTree α`. -/
def mem {α : Type*} (x : α) : JordanTree α → Prop | leaf a => x = a | mul l r => mem x l ∨ mem x r

instance instMembership {α : Type*} : Membership α (JordanTree α) := ⟨fun T x ↦ mem x T⟩

/-- Definitional characterization of leaf membership in `CommJordan.JordanTree`. -/
theorem mem_def {α : Type*} (x : α) (T : JordanTree α) : x ∈ T ↔ mem x T := Iff.rfl

@[simp, grind =] theorem mem_leaf {α : Type*} {x a : α} : x ∈ leaf a ↔ x = a := Iff.rfl

@[simp, grind =] theorem mem_mul {α : Type*} {x : α} {l r : JordanTree α} :
    x ∈ mul l r ↔ x ∈ l ∨ x ∈ r := Iff.rfl

end BasicAPI

section Calculus

/-- Evaluating a `JordanTree` of curves that equal `1` at `0` yields `1` at `0`. -/
theorem eval_map_at_zero {ι 𝔽 A : Type*} [Zero 𝔽] [MulOneClass A]
    (T : JordanTree ι) (f : ι → 𝔽 → A) (hf0 : ∀ i ∈ T, f i 0 = 1) :
    (T.map (fun i ↦ f i 0)).eval = 1 := by
  induction T with
  | leaf i => simp [hf0 i (mem_leaf.mpr rfl)]
  | mul l r ihl ihr =>
    simp only [map_mul, eval_mul]
    rw [ihl (fun i hi ↦ hf0 i (mem_mul.mpr (Or.inl hi))),
      ihr (fun i hi ↦ hf0 i (mem_mul.mpr (Or.inr hi))), mul_one]

/-- Derivative at `0` of a parenthesized Jordan product of curves equals their leaf sum. -/
theorem hasDerivAt_eval_at_zero {ι : Type*} (T : JordanTree ι) (𝕜 : Type*) {𝔽 A : Type*}
    [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A] [NontriviallyNormedField 𝔽] [NormedSpace 𝔽 A]
    [IsScalarTower 𝔽 A A] [SMulCommClass 𝔽 A A]
    (f : ι → 𝔽 → A) (a : ι → A) (hf0 : ∀ i ∈ T, f i 0 = 1)
    (hf : ∀ i ∈ T, HasDerivAt (f i) (a i) 0) :
    HasDerivAt (fun t : 𝔽 ↦ (T.map (fun i ↦ f i t)).eval) (T.map a).sum 0 := by
  induction T with
  | leaf i => simpa only [map_leaf, eval_leaf, sum_leaf] using hf i (mem_leaf.mpr rfl)
  | mul l r ihl ihr =>
    have hl0 : ∀ i ∈ l, f i 0 = 1 := fun i hi ↦ hf0 i (mem_mul.mpr (Or.inl hi))
    have hr0 : ∀ i ∈ r, f i 0 = 1 := fun i hi ↦ hf0 i (mem_mul.mpr (Or.inr hi))
    simpa only [map_mul, eval_mul, sum_mul] using
      (ihl hl0 (fun i hi ↦ hf i (mem_mul.mpr (Or.inl hi)))).jordanMul_at_zero 𝕜
        (ihr hr0 (fun i hi ↦ hf i (mem_mul.mpr (Or.inr hi))))
        (l.eval_map_at_zero f hl0) (r.eval_map_at_zero f hr0)

end Calculus
end JordanTree
end CommJordan

namespace JordanBanach

section TreeLieTrotter

private lemma norm_unitalMulPow_div_sub_exp_of_exp_rem {𝕜 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] (f : 𝕜 → A) (c : A) (hf0 : f 0 = 1) (K R : ℝ)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hc : ‖c‖ ≤ R)
    (hrem : ∀ h : 𝕜, ‖f h - 1 - h • c‖ ≤ K * ‖h‖ ^ 2 * Real.exp (‖h‖ * R))
    (t : 𝕜) {n : ℕ} (hn : 0 < n) :
    ‖unitalMulPow (f (t / (n : 𝕜))) n - exp 𝕜 (t • c)‖ ≤
      (K * ‖t‖ ^ 2 / (n : ℝ) * Real.exp (‖t‖ * R)) *
          Real.exp (‖t‖ * R + K * ‖t‖ ^ 2 / (n : ℝ) * Real.exp (‖t‖ * R)) +
        ‖t‖ ^ 2 * R ^ 2 / (2 * (n : ℝ)) * Real.exp (‖t‖ * R) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set r : ℝ := ‖t‖ * R; set ε : ℝ := K * ‖t‖ ^ 2 / (n : ℝ) * Real.exp r
  have hrem_n : (n : ℝ) * ‖f (t / (n : 𝕜)) - 1 - (t / (n : 𝕜)) • c‖ ≤ ε := by
    have hdiv_le : ‖t‖ / (n : ℝ) * R ≤ r :=
      (by dsimp only [r]; ring : ‖t‖ / (n : ℝ) * R = r / (n : ℝ)) ▸ (div_le_div_of_nonneg_left
        (mul_nonneg (norm_nonneg t) hR) zero_lt_one hn1).trans_eq (div_one r)
    have hq : ‖f (t / (n : 𝕜)) - 1 - (t / (n : 𝕜)) • c‖ ≤
        K * (‖t‖ / (n : ℝ)) ^ 2 * Real.exp r := by
      calc ‖f (t / (n : 𝕜)) - 1 - (t / (n : 𝕜)) • c‖
          ≤ K * (‖t‖ / (n : ℝ)) ^ 2 * Real.exp (‖t‖ / (n : ℝ) * R) := by
            simpa only [norm_div, RCLike.norm_natCast] using hrem (t / (n : 𝕜))
        _ ≤ K * (‖t‖ / (n : ℝ)) ^ 2 * Real.exp r := by gcongr
    exact (mul_le_mul_of_nonneg_left hq hnR.le).trans_eq
      (by dsimp only [ε]; rw [div_pow]; field_simp [hnR.ne'])
  have hε0 : 0 ≤ ε := by dsimp only [ε]; positivity
  have htc_le : ‖t • c‖ ≤ r := by rw [norm_smul]; exact mul_le_mul_of_nonneg_left hc (norm_nonneg t)
  have hsq : ‖t • c‖ ^ 2 ≤ ‖t‖ ^ 2 * R ^ 2 := by rw [norm_smul, mul_pow]; gcongr
  exact (norm_unitalMulPow_div_sub_exp_le (𝕜 := 𝕜) f c hf0 hn ε hrem_n).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hε0) (by gcongr))

/-- Multi-factor tree Lie–Trotter formula uniformly on bounded subsets of `𝔽`. -/
theorem tendstoUniformlyOn_unitalMulPow_jordanTree {𝕜 𝔽 A ι : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] [RCLike 𝔽] [NormedSpace 𝔽 A] [IsScalarTower 𝔽 A A]
    [SMulCommClass 𝔽 A A] (T : CommJordan.JordanTree ι) (f : ι → 𝔽 → A) (a : ι → A)
    (hf0 : ∀ i ∈ T, f i 0 = 1) (hf : ∀ i ∈ T, HasDerivAt (f i) (a i) 0)
    {s : Set 𝔽} (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn
      (fun (n : ℕ) (t : 𝔽) ↦ unitalMulPow (T.map (fun i ↦ f i (t / (n : 𝔽)))).eval n)
      (fun t : 𝔽 ↦ exp 𝕜 (t • (T.map a).sum)) atTop s :=
  tendstoUniformlyOn_unitalMulPow_div_exp (𝕜 := 𝕜)
    (fun t : 𝔽 ↦ (T.map (fun i ↦ f i t)).eval) (T.map a).sum
    (T.eval_map_at_zero f hf0) (T.hasDerivAt_eval_at_zero 𝕜 f a hf0 hf) hs

/-- Pointwise multi-factor tree Lie–Trotter formula for arbitrary differentiable curves. -/
theorem tendsto_unitalMulPow_jordanTree {𝕜 𝔽 A ι : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] [RCLike 𝔽] [NormedSpace 𝔽 A] [IsScalarTower 𝔽 A A]
    [SMulCommClass 𝔽 A A] (T : CommJordan.JordanTree ι) (f : ι → 𝔽 → A) (a : ι → A)
    (hf0 : ∀ i ∈ T, f i 0 = 1) (hf : ∀ i ∈ T, HasDerivAt (f i) (a i) 0) (t : 𝔽) :
    Tendsto (fun n : ℕ ↦ unitalMulPow (T.map (fun i ↦ f i (t / (n : 𝔽)))).eval n) atTop
      (𝓝 (exp 𝕜 (t • (T.map a).sum))) :=
  (tendstoUniformlyOn_unitalMulPow_jordanTree T f a hf0 hf
    (Bornology.isBounded_singleton (x := t))).tendsto_at (Set.mem_singleton t)

private lemma norm_jordanTree_exp_sub_one_le_aux {𝕜 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] (T : CommJordan.JordanTree A) (t : 𝕜) :
    ‖(T.map (fun a ↦ exp 𝕜 (t • a))).eval - 1‖ ≤ Real.exp (‖t‖ * (T.map norm).sum) - 1 ∧
      ‖(T.map (fun a ↦ exp 𝕜 (t • a))).eval - 1 - t • T.sum‖ ≤
        Real.exp (‖t‖ * (T.map norm).sum) - 1 - ‖t‖ * (T.map norm).sum := by
  induction T with
  | leaf a =>
    simp only [CommJordan.JordanTree.map_leaf, CommJordan.JordanTree.eval_leaf,
      CommJordan.JordanTree.sum_leaf, ← norm_smul t a]
    exact ⟨norm_exp_sub_one_le 𝕜 (t • a), norm_exp_sub_one_sub_le 𝕜 (t • a)⟩
  | mul l r ihl ihr =>
    set u := (l.map (fun a ↦ exp 𝕜 (t • a))).eval - 1
    set v := (r.map (fun a ↦ exp 𝕜 (t • a))).eval - 1
    set x := ‖t‖ * (l.map norm).sum; set y := ‖t‖ * (r.map norm).sum
    have hu_nn : 0 ≤ Real.exp x - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (norm_nonneg t) l.sum_map_norm_nonneg))
    have hv_nn : 0 ≤ Real.exp y - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (norm_nonneg t) r.sum_map_norm_nonneg))
    have hmul_id : (l.map (fun a ↦ exp 𝕜 (t • a))).eval *
        (r.map (fun a ↦ exp 𝕜 (t • a))).eval - 1 = u + v + u * v := by
      dsimp only [u, v]; simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
    have hmul_id2 : (l.map (fun a ↦ exp 𝕜 (t • a))).eval *
        (r.map (fun a ↦ exp 𝕜 (t • a))).eval - 1 - t • (l.sum + r.sum) =
        (u - t • l.sum) + (v - t • r.sum) + u * v := by rw [hmul_id, smul_add]; abel
    have h1 : ‖u + v + u * v‖ ≤ Real.exp (x + y) - 1 :=
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_mul_le' u v))).trans
        ((by gcongr <;> [exact ihl.1; exact ihr.1; exact ihl.1; exact ihr.1] :
          ‖u‖ + ‖v‖ + ‖u‖ * ‖v‖ ≤ (Real.exp x - 1) + (Real.exp y - 1) +
            (Real.exp x - 1) * (Real.exp y - 1)).trans_eq (by rw [Real.exp_add]; ring))
    have h2 : ‖(u - t • l.sum) + (v - t • r.sum) + u * v‖ ≤ Real.exp (x + y) - 1 - (x + y) :=
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_mul_le' u v))).trans
        ((by gcongr <;> [exact ihl.2; exact ihr.2; exact ihl.1; exact ihr.1] :
          ‖u - t • l.sum‖ + ‖v - t • r.sum‖ + ‖u‖ * ‖v‖ ≤ (Real.exp x - 1 - x) +
            (Real.exp y - 1 - y) + (Real.exp x - 1) * (Real.exp y - 1)).trans_eq
          (by rw [Real.exp_add]; ring))
    simp only [CommJordan.JordanTree.map_mul, CommJordan.JordanTree.eval_mul,
      CommJordan.JordanTree.sum_mul]
    rw [hmul_id2, hmul_id]; dsimp only [x, y] at h1 h2; rw [← mul_add] at h1 h2; exact ⟨h1, h2⟩

/-- Second-order remainder bound for any parenthesized product of Jordan exponentials. -/
theorem norm_jordanTree_exp_sub_one_sub_le {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (T : CommJordan.JordanTree A) (t : 𝕜) :
    ‖(T.map (fun a ↦ exp 𝕜 (t • a))).eval - 1 - t • T.sum‖ ≤
      (‖t‖ ^ 2 * (T.map norm).sum ^ 2 / 2) * Real.exp (‖t‖ * (T.map norm).sum) :=
  (norm_jordanTree_exp_sub_one_le_aux T t).2.trans ((Real.exp_sub_one_sub_le
    (mul_nonneg (norm_nonneg t) T.sum_map_norm_nonneg)).trans_eq (by ring))

/-- Quantitative `O(1/n)` exponential-tree Lie–Trotter bound without requiring `‖(1 : A)‖ ≤ 1`. -/
theorem norm_unitalMulPow_jordanTree_exp_sub_le {𝕜 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] (T : CommJordan.JordanTree A) (t : 𝕜) {n : ℕ} (hn : 0 < n) :
    ‖unitalMulPow (T.map (fun a ↦ exp 𝕜 ((t / (n : 𝕜)) • a))).eval n - exp 𝕜 (t • T.sum)‖ ≤
      ((T.map norm).sum ^ 2 / 2 * ‖t‖ ^ 2 / (n : ℝ) * Real.exp (‖t‖ * (T.map norm).sum)) *
          Real.exp (‖t‖ * (T.map norm).sum +
            (T.map norm).sum ^ 2 / 2 * ‖t‖ ^ 2 / (n : ℝ) * Real.exp (‖t‖ * (T.map norm).sum)) +
        ‖t‖ ^ 2 * (T.map norm).sum ^ 2 / (2 * (n : ℝ)) * Real.exp (‖t‖ * (T.map norm).sum) :=
  norm_unitalMulPow_div_sub_exp_of_exp_rem
    (fun s : 𝕜 ↦ (T.map (fun a ↦ exp 𝕜 (s • a))).eval) T.sum
    (T.eval_map_at_zero (fun a s ↦ exp 𝕜 (s • a)) (fun a _ ↦ by simp))
    ((T.map norm).sum ^ 2 / 2) (T.map norm).sum (by positivity) T.sum_map_norm_nonneg T.norm_sum_le
    (fun h ↦ by simpa only [mul_comm, mul_assoc, div_eq_mul_inv] using
      (norm_jordanTree_exp_sub_one_sub_le T h).trans_eq (by ring)) t hn

/-- Uniform tree Lie–Trotter convergence on bounded subsets of `𝕜` for Jordan exponentials. -/
theorem tendstoUniformlyOn_unitalMulPow_jordanTree_exp {𝕜 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] (T : CommJordan.JordanTree A) {s : Set 𝕜}
    (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn
      (fun (n : ℕ) (t : 𝕜) ↦ unitalMulPow (T.map (fun a ↦ exp 𝕜 ((t / (n : 𝕜)) • a))).eval n)
      (fun t : 𝕜 ↦ exp 𝕜 (t • T.sum)) atTop s := by
  simpa only [CommJordan.JordanTree.map_id] using tendstoUniformlyOn_unitalMulPow_jordanTree
    (𝕜 := 𝕜) (𝔽 := 𝕜) T (fun a (t : 𝕜) ↦ exp 𝕜 (t • a)) id (fun a _ ↦ by simp) (fun a _ ↦ by
      simpa only [zero_smul, exp_zero, mul_one, id_eq] using hasDerivAt_exp_smul (0 : 𝕜) a) hs

/-- Pointwise convergence for any parenthesized product of Jordan exponentials. -/
theorem tendsto_unitalMulPow_jordanTree_exp {𝕜 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] (T : CommJordan.JordanTree A) (t : 𝕜) :
    Tendsto (fun n : ℕ ↦ unitalMulPow (T.map (fun a ↦ exp 𝕜 ((t / (n : 𝕜)) • a))).eval n)
      atTop (𝓝 (exp 𝕜 (t • T.sum))) :=
  (tendstoUniformlyOn_unitalMulPow_jordanTree_exp T
    (Bornology.isBounded_singleton (x := t))).tendsto_at (Set.mem_singleton t)

end TreeLieTrotter

/-! ### 3. Left-Nested Jordan Products and Standard Lean axioms Second-Order Bounds -/

section LeftJordanProd

/-- Left-nested Jordan product `((1 * x 0) * x 1) * ... * x (m - 1)` of a finite family. -/
def leftJordanProd {A : Type*} [Mul A] [One A] {m : ℕ} (x : Fin m → A) : A :=
  Fin.foldl m (fun acc j ↦ acc * x j) 1

/-- Definitional formula for `JordanBanach.leftJordanProd`. -/
theorem leftJordanProd_def {A : Type*} [Mul A] [One A] {m : ℕ} (x : Fin m → A) :
    leftJordanProd x = Fin.foldl m (fun acc j ↦ acc * x j) 1 := rfl

@[simp, grind =] theorem leftJordanProd_zero {A : Type*} [Mul A] [One A] (x : Fin 0 → A) :
    leftJordanProd x = 1 := rfl

/-- Splitting off the last factor of `JordanBanach.leftJordanProd`. -/
theorem leftJordanProd_castSucc {A : Type*} [Mul A] [One A] {m : ℕ} (x : Fin (m + 1) → A) :
    leftJordanProd x = leftJordanProd (fun j : Fin m ↦ x j.castSucc) * x (Fin.last m) :=
  Fin.foldl_succ_last (fun acc j ↦ acc * x j) 1

@[simp, grind =]
theorem leftJordanProd_snoc {A : Type*} [Mul A] [One A] {m : ℕ} (x : Fin m → A) (a : A) :
    leftJordanProd (Fin.snoc x a) = leftJordanProd x * a := by
  rw [leftJordanProd_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc]

@[simp, grind =] theorem leftJordanProd_one {A : Type*} [MulOneClass A] (x : Fin 1 → A) :
    leftJordanProd x = x 0 := by rw [leftJordanProd_castSucc, leftJordanProd_zero, one_mul]; rfl

@[simp, grind =] theorem leftJordanProd_two {A : Type*} [MulOneClass A] (x : Fin 2 → A) :
    leftJordanProd x = x 0 * x 1 := by rw [leftJordanProd_castSucc, leftJordanProd_one]; rfl

/-- `leftJordanProd` of the constant `1` family equals `1`. -/
theorem leftJordanProd_const_one {A : Type*} [MulOneClass A] (m : ℕ) :
    leftJordanProd (fun _ : Fin m ↦ (1 : A)) = 1 := by
  induction m with | zero => simp | succ m ih => rw [leftJordanProd_castSucc, ih, one_mul]

/-- Submultiplicative norm bound `‖leftJordanProd x‖ ≤ ∏ j, ‖x j‖` when `‖(1 : A)‖ ≤ 1`. -/
theorem norm_leftJordanProd_le {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (h1 : ‖(1 : A)‖ ≤ 1) {m : ℕ} (x : Fin m → A) : ‖leftJordanProd x‖ ≤ ∏ j, ‖x j‖ := by
  induction m with | zero => simpa using h1 | succ m ih =>
    rw [leftJordanProd_castSucc, Fin.prod_univ_castSucc]
    exact (PaperLib.JordanBanach.norm_mul_le' _ _).trans (mul_le_mul (ih _) le_rfl (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- Derivative at `0` of a left-nested Jordan product of unit-anchored differentiable curves. -/
theorem hasDerivAt_leftJordanProd_at_zero {𝕜 𝔽 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    [NontriviallyNormedField 𝔽] [NormedSpace 𝔽 A] [IsScalarTower 𝔽 A A] [SMulCommClass 𝔽 A A]
    {m : ℕ} (f : Fin m → 𝔽 → A) (a : Fin m → A)
    (hf0 : ∀ j, f j 0 = 1) (hf : ∀ j, HasDerivAt (f j) (a j) 0) :
    HasDerivAt (fun t : 𝔽 ↦ leftJordanProd (fun j ↦ f j t)) (∑ j, a j) 0 := by
  induction m with
  | zero => simpa only [leftJordanProd_zero, Finset.univ_eq_empty, Finset.sum_empty] using
      hasDerivAt_const (0 : 𝔽) (1 : A)
  | succ m ih =>
    have h0 : leftJordanProd (fun j : Fin m ↦ f j.castSucc 0) = 1 := by
      simp_rw [hf0]; exact leftJordanProd_const_one m
    rw [show (fun t : 𝔽 ↦ leftJordanProd (fun j : Fin (m + 1) ↦ f j t)) =
        (fun t : 𝔽 ↦ leftJordanProd (fun j : Fin m ↦ f j.castSucc t) * f (Fin.last m) t) from
      funext fun t ↦ leftJordanProd_castSucc _, Fin.sum_univ_castSucc]
    exact (ih (fun j ↦ f j.castSucc) (fun j ↦ a j.castSucc) (fun j ↦ hf0 _)
      (fun j ↦ hf _)).jordanMul_at_zero 𝕜 (hf (Fin.last m)) h0 (hf0 (Fin.last m))

/-- Uniform convergence on bounded subsets of `𝕜` for `leftJordanProd` of exponentials. -/
theorem tendstoUniformlyOn_unitalMulPow_leftJordanProd_exp {𝕜 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] {m : ℕ} (a : Fin m → A) {s : Set 𝕜} (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn
      (fun (n : ℕ) (t : 𝕜) ↦ unitalMulPow (leftJordanProd (fun j ↦ exp 𝕜 ((t / (n : 𝕜)) • a j))) n)
      (fun t : 𝕜 ↦ exp 𝕜 (t • ∑ j, a j)) atTop s :=
  tendstoUniformlyOn_unitalMulPow_div_exp (𝕜 := 𝕜)
    (fun t : 𝕜 ↦ leftJordanProd (fun j ↦ exp 𝕜 (t • a j))) (∑ j, a j)
    (by simp_rw [zero_smul, exp_zero]; exact leftJordanProd_const_one m)
    (hasDerivAt_leftJordanProd_at_zero (𝕜 := 𝕜) (fun j t ↦ exp 𝕜 (t • a j)) a
      (fun j ↦ by simp) (fun j ↦ by
        simpa only [zero_smul, exp_zero, mul_one] using hasDerivAt_exp_smul (0 : 𝕜) (a j))) hs

/-- Pointwise convergence for `leftJordanProd` of exponentials. -/
theorem tendsto_unitalMulPow_leftJordanProd_exp {𝕜 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] {m : ℕ} (a : Fin m → A) (t : 𝕜) :
    Tendsto (fun n : ℕ ↦ unitalMulPow (leftJordanProd (fun j ↦ exp 𝕜 ((t / (n : 𝕜)) • a j))) n)
      atTop (𝓝 (exp 𝕜 (t • ∑ j, a j))) :=
  (tendstoUniformlyOn_unitalMulPow_leftJordanProd_exp a
    (Bornology.isBounded_singleton (x := t))).tendsto_at (Set.mem_singleton t)

end LeftJordanProd

section LeftJordanSecondOrder

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- Inductive Cauchy-product series expanding `leftJordanProd (fun j ↦ exp 𝕜 (x j))`. -/
def leftJordanExpSeries : {m : ℕ} → (Fin m → A) → ℕ → A
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | m + 1, x, p =>
    cauchyMul (leftJordanExpSeries (fun j : Fin m ↦ x j.castSucc))
      (expTerm 𝕜 (x (Fin.last m))) p

/-- Zero-dimensional degree-`0` value of `JordanBanach.leftJordanExpSeries`. -/
theorem leftJordanExpSeries_zero_dim_zero (x : Fin 0 → A) : leftJordanExpSeries 𝕜 x 0 = 1 := rfl

/-- Zero-dimensional positive-degree values of `JordanBanach.leftJordanExpSeries`. -/
theorem leftJordanExpSeries_zero_dim_succ (x : Fin 0 → A) (p : ℕ) :
    leftJordanExpSeries 𝕜 x (p + 1) = 0 := rfl

/-- Recursive Cauchy-product step for `JordanBanach.leftJordanExpSeries`. -/
theorem leftJordanExpSeries_succ_dim {m : ℕ} (x : Fin (m + 1) → A) (p : ℕ) :
    leftJordanExpSeries 𝕜 x p =
      cauchyMul (leftJordanExpSeries 𝕜 (fun j : Fin m ↦ x j.castSucc))
        (expTerm 𝕜 (x (Fin.last m))) p := rfl

@[simp] theorem leftJordanExpSeries_zero {m : ℕ} (x : Fin m → A) :
    leftJordanExpSeries 𝕜 x 0 = 1 := by
  induction m with | zero => rfl | succ m ih =>
    rw [leftJordanExpSeries_succ_dim, cauchyMul_zero, ih, expTerm_zero, one_mul]

/-- Degree-`1` term of `leftJordanExpSeries`: `leftJordanExpSeries 𝕜 x 1 = ∑ j, x j`. -/
theorem leftJordanExpSeries_one {m : ℕ} (x : Fin m → A) :
    leftJordanExpSeries 𝕜 x 1 = ∑ j, x j := by
  induction m with | zero => simp [leftJordanExpSeries_zero_dim_succ] | succ m ih =>
    rw [leftJordanExpSeries_succ_dim, cauchyMul_one, leftJordanExpSeries_zero, one_mul,
      expTerm_one, ih, expTerm_zero, mul_one, Fin.sum_univ_castSucc, add_comm]

/-- Degree-`2` term: `leftJordanExpSeries 𝕜 x 2 = (2⁻¹ : 𝕜) • ((∑ j, x j) * (∑ j, x j))`. -/
theorem leftJordanExpSeries_two {m : ℕ} (x : Fin m → A) :
    leftJordanExpSeries 𝕜 x 2 = (2⁻¹ : 𝕜) • ((∑ j, x j) * (∑ j, x j)) := by
  induction m with | zero => simp [leftJordanExpSeries_zero_dim_succ] | succ m ih =>
    rw [leftJordanExpSeries_succ_dim, cauchyMul_two, leftJordanExpSeries_zero, one_mul,
      expTerm_two, leftJordanExpSeries_one, expTerm_one, ih, expTerm_zero, mul_one,
      Fin.sum_univ_castSucc]
    set s : A := ∑ j : Fin m, x j.castSucc; set z : A := x (Fin.last m)
    have h2 : (2⁻¹ : 𝕜) • (s * z + z * s) = s * z := by
      rw [mul_comm z s, ← two_smul 𝕜 (s * z), smul_smul,
        inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]
    rw [add_mul, mul_add, mul_add, smul_add]
    calc (2⁻¹ : 𝕜) • (z * z) + s * z + (2⁻¹ : 𝕜) • (s * s)
        = (2⁻¹ : 𝕜) • (s * s) + (2⁻¹ : 𝕜) • (s * z + z * s) + (2⁻¹ : 𝕜) • (z * z) := by
          rw [h2]; abel
      _ = (2⁻¹ : 𝕜) • (s * s + s * z) + (2⁻¹ : 𝕜) • (z * s + z * z) := by
          simp only [smul_add]; abel

/-- Positive-degree norm bound without requiring `‖(1 : A)‖ ≤ 1`. -/
theorem norm_leftJordanExpSeries_le_of_pos {m : ℕ} (x : Fin m → A) {p : ℕ} (hp : 0 < p) :
    ‖leftJordanExpSeries 𝕜 x p‖ ≤ (∑ j, ‖x j‖) ^ p / (p ! : ℝ) := by
  induction m generalizing p with
  | zero => cases p with | zero => exact absurd hp (lt_irrefl 0) | succ _ =>
      simp [leftJordanExpSeries_zero_dim_succ]
  | succ m ih =>
    rw [leftJordanExpSeries_succ_dim, Fin.sum_univ_castSucc]
    exact (norm_cauchyMul_le_of_zero_eq_one (𝕜 := 𝕜) (leftJordanExpSeries_zero 𝕜 _)
      (expTerm_zero 𝕜 _) (by simp) (by simp) (fun n hn ↦ ih _ hn)
      (fun n hn ↦ norm_expTerm_le_of_pos 𝕜 _ hn) hp).trans_eq
      (Real.cauchyMul_pow_div_factorial _ _ _)

/-- Full-range norm bound when `‖(1 : A)‖ ≤ 1`. -/
theorem norm_leftJordanExpSeries_le (h1 : ‖(1 : A)‖ ≤ 1) {m : ℕ} (x : Fin m → A) (p : ℕ) :
    ‖leftJordanExpSeries 𝕜 x p‖ ≤ (∑ j, ‖x j‖) ^ p / (p ! : ℝ) := by
  cases p with
  | zero => simpa using h1
  | succ k => exact norm_leftJordanExpSeries_le_of_pos 𝕜 x k.succ_pos

/-- Absolute summability of `JordanBanach.leftJordanExpSeries`. -/
theorem summable_norm_leftJordanExpSeries {m : ℕ} (x : Fin m → A) :
    Summable fun p ↦ ‖leftJordanExpSeries 𝕜 x p‖ := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ norm_leftJordanExpSeries_le_of_pos 𝕜 x p.succ_pos)
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (∑ j, ‖x j‖)))

/-- Series formula `(∑' p, leftJordanExpSeries 𝕜 x p) = leftJordanProd (fun j ↦ exp 𝕜 (x j))`. -/
theorem tsum_leftJordanExpSeries {m : ℕ} (x : Fin m → A) :
    (∑' p : ℕ, leftJordanExpSeries 𝕜 x p) = leftJordanProd (fun j ↦ exp 𝕜 (x j)) := by
  induction m with
  | zero =>
    have hsingle : leftJordanExpSeries 𝕜 x = Pi.single 0 (1 : A) := by
      ext p; cases p with | zero => simp | succ k =>
        rw [leftJordanExpSeries_zero_dim_succ, Pi.single_eq_of_ne (Nat.succ_ne_zero k)]
    rw [hsingle, tsum_pi_single, leftJordanProd_zero]
  | succ m ih =>
    have hmul := tsum_mul_tsum_eq_tsum_cauchyMul (𝕜 := 𝕜)
      (summable_norm_leftJordanExpSeries 𝕜 (fun j ↦ x j.castSucc))
      (summable_norm_expTerm 𝕜 (x (Fin.last m)))
    rw [leftJordanProd_castSucc, ← ih (fun j ↦ x j.castSucc), exp_def (𝕜 := 𝕜) (x (Fin.last m)),
      hmul]
    exact tsum_congr fun p ↦ (leftJordanExpSeries_succ_dim 𝕜 x p).symm

/-- `HasSum` witness for `JordanBanach.leftJordanExpSeries`. -/
theorem hasSum_leftJordanExpSeries {m : ℕ} (x : Fin m → A) :
    HasSum (leftJordanExpSeries 𝕜 x) (leftJordanProd (fun j ↦ exp 𝕜 (x j))) := by
  rw [← tsum_leftJordanExpSeries 𝕜 x]; exact (summable_norm_leftJordanExpSeries 𝕜 x).of_norm.hasSum

variable {𝕜}

/-- Second-order Taylor bound for `leftJordanProd` without requiring `‖(1 : A)‖ ≤ 1`. -/
theorem norm_leftJordanProd_exp_sub_expPartialSum_le {m : ℕ} (x : Fin m → A) :
    ‖leftJordanProd (fun j ↦ exp 𝕜 (x j)) - expPartialSum 𝕜 2 (∑ j, x j)‖ ≤
      (∑ j, ‖x j‖) ^ 3 / 6 * Real.exp (∑ j, ‖x j‖) := by
  set R : ℝ := ∑ j, ‖x j‖
  have hfg : ∀ k < 3, leftJordanExpSeries 𝕜 x k = expTerm 𝕜 (∑ j, x j) k := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp
    · rw [leftJordanExpSeries_one, expTerm_one]
    · rw [leftJordanExpSeries_two, expTerm_two]
  have htail := norm_tsum_sub_sum_range_le_of_ge (summable_norm_leftJordanExpSeries 𝕜 x)
    (fun n hn ↦ norm_leftJordanExpSeries_le_of_pos 𝕜 x (lt_of_lt_of_le (Nat.succ_pos 2) hn))
    (Real.summable_pow_div_factorial R) hfg
  rw [tsum_leftJordanExpSeries, ← expPartialSum_def,
    show (∑' n : ℕ, R ^ n / (n ! : ℝ)) = Real.exp R by simpa only [Finset.range_zero,
      Finset.sum_empty, sub_zero, zero_add] using (Real.exp_sub_sum_range_eq_tsum R 0).symm,
    show ∑ k ∈ Finset.range 3, R ^ k / (k ! : ℝ) = 1 + R + R ^ 2 / 2 by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat],
    sub_add_eq_sub_sub, sub_add_eq_sub_sub] at htail
  exact htail.trans (Real.exp_sub_quadratic_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

/-- Multi-factor third-order discrepancy bound between `leftJordanProd` and `exp 𝕜 (∑ j, x j)`. -/
theorem norm_leftJordanProd_exp_sub_exp_le {m : ℕ} (x : Fin m → A) :
    ‖leftJordanProd (fun j ↦ exp 𝕜 (x j)) - exp 𝕜 (∑ j, x j)‖ ≤
      (∑ j, ‖x j‖) ^ 3 / 3 * Real.exp (∑ j, ‖x j‖) := by
  set R : ℝ := ∑ j, ‖x j‖
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum_le : ‖∑ j, x j‖ ≤ R := norm_sum_le _ _
  have h2 : ‖expTail 𝕜 2 (∑ j, x j)‖ ≤ R ^ 3 / 6 * Real.exp R := by
    have ht := norm_expTail_le 𝕜 2 (∑ j, x j)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at ht
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, sub_add_eq_sub_sub] at ht
    exact (ht.trans (Real.exp_sub_quadratic_le (norm_nonneg _))).trans (by gcongr)
  rw [show leftJordanProd (fun j ↦ exp 𝕜 (x j)) - exp 𝕜 (∑ j, x j) =
      (leftJordanProd (fun j ↦ exp 𝕜 (x j)) - expPartialSum 𝕜 2 (∑ j, x j)) -
        expTail 𝕜 2 (∑ j, x j) by rw [expTail_def]; abel]
  exact (norm_sub_le _ _).trans ((add_le_add
    (norm_leftJordanProd_exp_sub_expPartialSum_le (𝕜 := 𝕜) x) h2).trans_eq (by ring))

/-- Standard Lean axioms `O(1/n^2)` multi-factor Lie–Trotter bound for `leftJordanProd` when `‖(1 :
  A)‖ ≤ 1`. -/
theorem norm_unitalMulPow_leftJordanProd_exp_sub_exp_le (h1 : ‖(1 : A)‖ ≤ 1) {m : ℕ}
    (a : Fin m → A) (t : 𝕜) {n : ℕ} (hn : 0 < n) :
    ‖unitalMulPow (leftJordanProd (fun j ↦ exp 𝕜 ((t / (n : 𝕜)) • a j))) n -
        exp 𝕜 (t • ∑ j, a j)‖ ≤
      ‖t‖ ^ 3 * (∑ j, ‖a j‖) ^ 3 / (3 * (n : ℝ) ^ 2) * Real.exp (‖t‖ * ∑ j, ‖a j‖) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set S : ℝ := ∑ j, ‖a j‖; have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set x_n : A := leftJordanProd (fun j ↦ exp 𝕜 ((t / (n : 𝕜)) • a j))
  set y_n : A := exp 𝕜 ((t / (n : 𝕜)) • ∑ j, a j)
  have hsum_norm : ∑ j, ‖(t / (n : 𝕜)) • a j‖ = ‖t‖ * S / (n : ℝ) := by
    simp_rw [norm_smul, norm_div, RCLike.norm_natCast]; rw [← Finset.mul_sum]; dsimp only [S]; ring
  have hy_pow : unitalMulPow y_n n = exp 𝕜 (t • ∑ j, a j) := by
    dsimp only [y_n]; rw [unitalMulPow_exp, smul_smul]; congr 2
    have hnK : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp [hnK]
  have hx_norm : ‖x_n‖ ≤ Real.exp (‖t‖ * S / (n : ℝ)) :=
    (norm_leftJordanProd_le h1 _).trans ((by
      gcongr with j; exact norm_exp_le_of_norm_one_le 𝕜 h1 _ :
        ∏ j, ‖exp 𝕜 ((t / (n : 𝕜)) • a j)‖ ≤ ∏ j, Real.exp ‖(t / (n : 𝕜)) • a j‖).trans_eq
      (by rw [← Real.exp_sum, hsum_norm]))
  have hy_norm : ‖y_n‖ ≤ Real.exp (‖t‖ * S / (n : ℝ)) :=
    (norm_exp_le_of_norm_one_le 𝕜 h1 _).trans (Real.exp_le_exp.mpr (by
      rw [norm_smul, norm_div, RCLike.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq (by ring)))
  have hmax_pow : max ‖x_n‖ ‖y_n‖ ^ (n - 1) ≤ Real.exp (((n : ℝ) - 1) * (‖t‖ * S / (n : ℝ))) :=
    (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) (max_le hx_norm hy_norm)
      (n - 1)).trans_eq (by rw [← Real.exp_natCast_mul, Nat.cast_pred hn])
  have hdiff : ‖x_n - y_n‖ ≤ (‖t‖ * S / (n : ℝ)) ^ 3 / 3 * Real.exp (‖t‖ * S / (n : ℝ)) := by
    simpa only [x_n, y_n, Finset.smul_sum, hsum_norm] using
      norm_leftJordanProd_exp_sub_exp_le (𝕜 := 𝕜) (fun j ↦ (t / (n : 𝕜)) • a j)
  calc ‖unitalMulPow x_n n - exp 𝕜 (t • ∑ j, a j)‖
      ≤ (n : ℝ) * ‖x_n - y_n‖ * max ‖x_n‖ ‖y_n‖ ^ (n - 1) := by
        simpa only [hy_pow] using norm_unitalMulPow_sub_unitalMulPow_le_max (𝕜 := 𝕜) x_n y_n hn
    _ ≤ (n : ℝ) * ((‖t‖ * S / (n : ℝ)) ^ 3 / 3 * Real.exp (‖t‖ * S / (n : ℝ))) *
          Real.exp (((n : ℝ) - 1) * (‖t‖ * S / (n : ℝ))) := by gcongr
    _ = (‖t‖ ^ 3 * S ^ 3 / (3 * (n : ℝ) ^ 2)) *
          (Real.exp (‖t‖ * S / (n : ℝ)) * Real.exp (((n : ℝ) - 1) * (‖t‖ * S / (n : ℝ)))) := by
        rw [div_pow, mul_pow]; field_simp [hnR.ne']
    _ = ‖t‖ ^ 3 * S ^ 3 / (3 * (n : ℝ) ^ 2) * Real.exp (‖t‖ * S) := by
        rw [← Real.exp_add]; congr 2; field_simp [hnR.ne']; ring

/-- Sharp two-factor `O(1/n^2)` bound with exponent `‖t‖ * (‖a‖ + ‖b‖)` when `‖(1 : A)‖ ≤ 1`. -/
theorem norm_unitalMulPow_exp_mul_exp_sub_exp_add_le (h1 : ‖(1 : A)‖ ≤ 1) (a b : A) (t : 𝕜)
    {n : ℕ} (hn : 0 < n) :
    ‖unitalMulPow (exp 𝕜 ((t / (n : 𝕜)) • a) * exp 𝕜 ((t / (n : 𝕜)) • b)) n -
        exp 𝕜 (t • (a + b))‖ ≤
      ‖t‖ ^ 3 * (‖a‖ + ‖b‖) ^ 3 / (3 * (n : ℝ) ^ 2) * Real.exp (‖t‖ * (‖a‖ + ‖b‖)) := by
  simpa only [leftJordanProd_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.sum_univ_two] using
    norm_unitalMulPow_leftJordanProd_exp_sub_exp_le h1 ![a, b] t hn

/-- Two-factor `O(1/n^2)` bound with exponent `2 * ‖t‖ * (‖a‖ + ‖b‖)` when `‖(1 : A)‖ ≤ 1`. -/
theorem norm_unitalMulPow_exp_mul_exp_sub_exp_add_le_two (h1 : ‖(1 : A)‖ ≤ 1) (a b : A) (t : 𝕜)
    {n : ℕ} (hn : 0 < n) :
    ‖unitalMulPow (exp 𝕜 ((t / (n : 𝕜)) • a) * exp 𝕜 ((t / (n : 𝕜)) • b)) n -
        exp 𝕜 (t • (a + b))‖ ≤
      ‖t‖ ^ 3 * (‖a‖ + ‖b‖) ^ 3 / (3 * (n : ℝ) ^ 2) * Real.exp (2 * ‖t‖ * (‖a‖ + ‖b‖)) := by
  refine (norm_unitalMulPow_exp_mul_exp_sub_exp_add_le h1 a b t hn).trans ?_
  have hnn : 0 ≤ ‖t‖ ^ 3 * (‖a‖ + ‖b‖) ^ 3 / (3 * (n : ℝ) ^ 2) :=
    div_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) 3) (pow_nonneg (by positivity) 3))
      (by positivity)
  have hle : ‖t‖ * (‖a‖ + ‖b‖) ≤ 2 * ‖t‖ * (‖a‖ + ‖b‖) := by
    linarith [mul_nonneg (norm_nonneg t) (add_nonneg (norm_nonneg a) (norm_nonneg b))]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hnn

end LeftJordanSecondOrder

/-! ### 4. Quadratic and Triple Lie–Trotter Formulas -/

section QuadAndTriple

variable {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- Quantitative `O(1/n)` bound for McCrimmon's quadratic Lie–Trotter splitting. -/
theorem norm_unitalMulPow_quadOp_exp_sub_exp_le (a b : A) (t : 𝕜) {n : ℕ} (hn : 0 < n) :
    ‖unitalMulPow (CommJordan.quadOp 𝕜 (exp 𝕜 ((t / (2 * (n : 𝕜))) • a))
          (exp 𝕜 ((t / (n : 𝕜)) • b))) n - exp 𝕜 (t • (a + b))‖ ≤
      (3 * (‖a‖ + ‖b‖) ^ 2 / 2 * ‖t‖ ^ 2 / (n : ℝ) * Real.exp (‖t‖ * (‖a‖ + ‖b‖))) *
          Real.exp (‖t‖ * (‖a‖ + ‖b‖) +
            3 * (‖a‖ + ‖b‖) ^ 2 / 2 * ‖t‖ ^ 2 / (n : ℝ) * Real.exp (‖t‖ * (‖a‖ + ‖b‖))) +
        ‖t‖ ^ 2 * (‖a‖ + ‖b‖) ^ 2 / (2 * (n : ℝ)) * Real.exp (‖t‖ * (‖a‖ + ‖b‖)) := by
  let f : 𝕜 → A := fun s ↦ CommJordan.quadOp 𝕜 (exp 𝕜 (s • ((2 : 𝕜)⁻¹ • a))) (exp 𝕜 (s • b))
  have hf0 : f 0 = 1 := by
    simp only [f, zero_smul, exp_zero, CommJordan.quadOp_one, one_apply_eq_self]
  have harg : (t / (n : 𝕜)) • ((2 : 𝕜)⁻¹ • a) = (t / (2 * (n : 𝕜))) • a := by
    rw [smul_smul]; congr 1; ring
  simpa only [f, harg] using norm_unitalMulPow_div_sub_exp_of_exp_rem f (a + b) hf0
    (3 * (‖a‖ + ‖b‖) ^ 2 / 2) (‖a‖ + ‖b‖) (by positivity) (by positivity) (norm_add_le a b)
    (fun h ↦ by simpa only [f, mul_comm, mul_assoc, div_eq_mul_inv] using
      (norm_quadOp_exp_half_sub_one_sub_le a b h).trans_eq (by ring)) t hn

/-- Uniform convergence on bounded subsets of `𝕜` for the quadratic Lie–Trotter formula. -/
theorem tendstoUniformlyOn_unitalMulPow_quadOp_exp (a b : A) {s : Set 𝕜}
    (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn
      (fun (n : ℕ) (t : 𝕜) ↦ unitalMulPow
        (CommJordan.quadOp 𝕜 (exp 𝕜 ((t / (2 * (n : 𝕜))) • a)) (exp 𝕜 ((t / (n : 𝕜)) • b))) n)
      (fun t : 𝕜 ↦ exp 𝕜 (t • (a + b))) atTop s := by
  let f : 𝕜 → A := fun t ↦ CommJordan.quadOp 𝕜 (exp 𝕜 (t • ((2 : 𝕜)⁻¹ • a))) (exp 𝕜 (t • b))
  have hfun : (fun (n : ℕ) (t : 𝕜) ↦ unitalMulPow (f (t / (n : 𝕜))) n) =
      (fun (n : ℕ) (t : 𝕜) ↦ unitalMulPow
        (CommJordan.quadOp 𝕜 (exp 𝕜 ((t / (2 * (n : 𝕜))) • a)) (exp 𝕜 ((t / (n : 𝕜)) • b))) n) := by
    ext n t; dsimp only [f]
    rw [smul_smul, show (t / (n : 𝕜)) * (2 : 𝕜)⁻¹ = t / (2 * (n : 𝕜)) by ring]
  simpa only [hfun] using tendstoUniformlyOn_unitalMulPow_div_exp (𝕜 := 𝕜) f (a + b)
    (by simp only [f, zero_smul, exp_zero, CommJordan.quadOp_one, one_apply_eq_self])
    (hasDerivAt_quadOp_exp_half_zero a b) hs

/-- Pointwise convergence of the quadratic Lie–Trotter formula. -/
theorem tendsto_unitalMulPow_quadOp_exp (a b : A) (t : 𝕜) :
    Tendsto
      (fun n : ℕ ↦ unitalMulPow
        (CommJordan.quadOp 𝕜 (exp 𝕜 ((t / (2 * (n : 𝕜))) • a)) (exp 𝕜 ((t / (n : 𝕜)) • b))) n)
      atTop (𝓝 (exp 𝕜 (t • (a + b)))) :=
  (tendstoUniformlyOn_unitalMulPow_quadOp_exp a b
    (Bornology.isBounded_singleton (x := t))).tendsto_at (Set.mem_singleton t)

/-- Second-order linear remainder bound for the normalized Jordan triple product of exponentials. -/
theorem norm_jordanTriple_exp_sub_one_sub_le (a b c : A) (t : 𝕜) :
    ‖PaperLib.CommJordan.jordanTriple (exp 𝕜 (t • a)) (exp 𝕜 (t • b)) (exp 𝕜 (t • c)) - 1 -
        t • (a + b + c)‖ ≤
      (3 * ‖t‖ ^ 2 * (‖a‖ + ‖b‖ + ‖c‖) ^ 2 / 2) * Real.exp (‖t‖ * (‖a‖ + ‖b‖ + ‖c‖)) := by
  have h3 : ∀ u v w : A,
      ‖exp 𝕜 (t • u) * exp 𝕜 (t • v) * exp 𝕜 (t • w) - 1 - t • (u + v + w)‖ ≤
        (‖t‖ ^ 2 * (‖u‖ + ‖v‖ + ‖w‖) ^ 2 / 2) *
          Real.exp (‖t‖ * (‖u‖ + ‖v‖ + ‖w‖)) := fun u v w ↦ by
    let T : CommJordan.JordanTree A :=
      CommJordan.JordanTree.mul (CommJordan.JordanTree.mul (.leaf u) (.leaf v)) (.leaf w)
    simpa only [T, CommJordan.JordanTree.map_mul, CommJordan.JordanTree.map_leaf,
      CommJordan.JordanTree.eval_mul, CommJordan.JordanTree.eval_leaf,
      CommJordan.JordanTree.sum_mul, CommJordan.JordanTree.sum_leaf] using
      norm_jordanTree_exp_sub_one_sub_le T t
  have h2 := (h3 b c a).trans_eq (by rw [show ‖b‖ + ‖c‖ + ‖a‖ = ‖a‖ + ‖b‖ + ‖c‖ by ring])
  have h4 := (h3 a c b).trans_eq (by rw [show ‖a‖ + ‖c‖ + ‖b‖ = ‖a‖ + ‖b‖ + ‖c‖ by ring])
  rw [show PaperLib.CommJordan.jordanTriple (exp 𝕜 (t • a)) (exp 𝕜 (t • b)) (exp 𝕜 (t • c)) - 1 -
      t • (a + b + c) =
      (exp 𝕜 (t • a) * exp 𝕜 (t • b) * exp 𝕜 (t • c) - 1 - t • (a + b + c)) +
        (exp 𝕜 (t • b) * exp 𝕜 (t • c) * exp 𝕜 (t • a) - 1 - t • (b + c + a)) -
        (exp 𝕜 (t • a) * exp 𝕜 (t • c) * exp 𝕜 (t • b) - 1 - t • (a + c + b)) by
    rw [PaperLib.CommJordan.jordanTriple_apply, smul_add, smul_add, smul_add, smul_add,
      smul_add, smul_add]
    abel]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add (h3 a b c) h2) h4).trans_eq (by ring))

/-- Quantitative `O(1/n)` bound for the normalized Jordan triple Lie–Trotter formula. -/
theorem norm_unitalMulPow_jordanTriple_exp_sub_exp_le (a b c : A) (t : 𝕜) {n : ℕ}
    (hn : 0 < n) :
    ‖unitalMulPow (PaperLib.CommJordan.jordanTriple (exp 𝕜 ((t / (n : 𝕜)) • a))
          (exp 𝕜 ((t / (n : 𝕜)) • b)) (exp 𝕜 ((t / (n : 𝕜)) • c))) n -
        exp 𝕜 (t • (a + b + c))‖ ≤
      (3 * (‖a‖ + ‖b‖ + ‖c‖) ^ 2 / 2 * ‖t‖ ^ 2 / (n : ℝ) *
          Real.exp (‖t‖ * (‖a‖ + ‖b‖ + ‖c‖))) *
          Real.exp (‖t‖ * (‖a‖ + ‖b‖ + ‖c‖) +
            3 * (‖a‖ + ‖b‖ + ‖c‖) ^ 2 / 2 * ‖t‖ ^ 2 / (n : ℝ) *
              Real.exp (‖t‖ * (‖a‖ + ‖b‖ + ‖c‖))) +
        ‖t‖ ^ 2 * (‖a‖ + ‖b‖ + ‖c‖) ^ 2 / (2 * (n : ℝ)) *
          Real.exp (‖t‖ * (‖a‖ + ‖b‖ + ‖c‖)) := by
  let f : 𝕜 → A := fun s ↦
    PaperLib.CommJordan.jordanTriple (exp 𝕜 (s • a)) (exp 𝕜 (s • b)) (exp 𝕜 (s • c))
  exact norm_unitalMulPow_div_sub_exp_of_exp_rem f (a + b + c) (by simp [f])
    (3 * (‖a‖ + ‖b‖ + ‖c‖) ^ 2 / 2) (‖a‖ + ‖b‖ + ‖c‖) (by positivity) (by positivity)
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
    (fun h ↦ by simpa only [f, mul_comm, mul_assoc, div_eq_mul_inv] using
      (norm_jordanTriple_exp_sub_one_sub_le a b c h).trans_eq (by ring)) t hn

/-- Uniform convergence on bounded subsets of `𝕜` for the Jordan triple Lie–Trotter formula. -/
theorem tendstoUniformlyOn_unitalMulPow_jordanTriple_exp (a b c : A) {s : Set 𝕜}
    (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn
      (fun (n : ℕ) (t : 𝕜) ↦ unitalMulPow
        (PaperLib.CommJordan.jordanTriple (exp 𝕜 ((t / (n : 𝕜)) • a))
          (exp 𝕜 ((t / (n : 𝕜)) • b)) (exp 𝕜 ((t / (n : 𝕜)) • c))) n)
      (fun t : 𝕜 ↦ exp 𝕜 (t • (a + b + c))) atTop s := by
  let f : 𝕜 → A := fun t ↦
    PaperLib.CommJordan.jordanTriple (exp 𝕜 (t • a)) (exp 𝕜 (t • b)) (exp 𝕜 (t • c))
  have ha := (by simpa only [zero_smul, exp_zero, mul_one] using hasDerivAt_exp_smul (0 : 𝕜) a)
  have hb := (by simpa only [zero_smul, exp_zero, mul_one] using hasDerivAt_exp_smul (0 : 𝕜) b)
  have hc := (by simpa only [zero_smul, exp_zero, mul_one] using hasDerivAt_exp_smul (0 : 𝕜) c)
  exact tendstoUniformlyOn_unitalMulPow_div_exp (𝕜 := 𝕜) f (a + b + c) (by simp [f])
    (ha.jordanTriple_at_zero 𝕜 hb hc (by simp) (by simp) (by simp)) hs

/-- Pointwise convergence of the normalized Jordan triple Lie–Trotter formula. -/
theorem tendsto_unitalMulPow_jordanTriple_exp (a b c : A) (t : 𝕜) :
    Tendsto
      (fun n : ℕ ↦ unitalMulPow
        (PaperLib.CommJordan.jordanTriple (exp 𝕜 ((t / (n : 𝕜)) • a))
          (exp 𝕜 ((t / (n : 𝕜)) • b)) (exp 𝕜 ((t / (n : 𝕜)) • c))) n)
      atTop (𝓝 (exp 𝕜 (t • (a + b + c)))) :=
  (tendstoUniformlyOn_unitalMulPow_jordanTriple_exp a b c
    (Bornology.isBounded_singleton (x := t))).tendsto_at (Set.mem_singleton t)

end QuadAndTriple
end JordanBanach

/-! ### 5. Non-Associative $C^*$-Self-Adjoint Pauli Witness -/

namespace CStarAlgebra

/-- Non-associative witness for `pauliX`, `pauliZ` in `CStarAlgebra.selfAdjointSubalgebra`. -/
theorem pauli_lieTrotter_witness :
    ∃ x z : selfAdjointSubalgebra (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      NormSymAlg.ofNormSym x.val = pauliX ∧ NormSymAlg.ofNormSym z.val = pauliZ ∧
      x * z * z ≠ x * (z * z) ∧
      (∀ t : ℝ, Tendsto
        (fun n : ℕ ↦ unitalMulPow
          (JordanBanach.leftJordanProd
            (fun j : Fin 2 ↦ JordanBanach.exp ℝ ((t / (n : ℝ)) • ![x, z] j))) n)
        atTop (𝓝 (JordanBanach.exp ℝ (t • ∑ j : Fin 2, ![x, z] j)))) ∧
      (∀ (t : ℝ) {n : ℕ}, 0 < n →
        ‖unitalMulPow
            (JordanBanach.leftJordanProd
              (fun j : Fin 2 ↦ JordanBanach.exp ℝ ((t / (n : ℝ)) • ![x, z] j))) n -
            JordanBanach.exp ℝ (t • ∑ j : Fin 2, ![x, z] j)‖ ≤
          ‖t‖ ^ 3 * (∑ j : Fin 2, ‖![x, z] j‖) ^ 3 / (3 * (n : ℝ) ^ 2) *
            Real.exp (‖t‖ * ∑ j : Fin 2, ‖![x, z] j‖)) := by
  let x : selfAdjointSubalgebra (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ⟨NormSymAlg.toNormSym ℝ pauliX, mem_selfAdjointSubalgebra.mpr
      (by simpa only [NormSymAlg.ofNormSym_toNormSym] using isSelfAdjoint_pauliX)⟩
  let z : selfAdjointSubalgebra (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ⟨NormSymAlg.toNormSym ℝ pauliZ, mem_selfAdjointSubalgebra.mpr
      (by simpa only [NormSymAlg.ofNormSym_toNormSym] using isSelfAdjoint_pauliZ)⟩
  have hxz : x * z = 0 := by
    ext1; apply NormSymAlg.ext
    change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ pauliX * NormSymAlg.toNormSym ℝ pauliZ) = 0
    rw [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym,
      show pauliX * pauliZ + pauliZ * pauliX = 0 by
        ext v i; fin_cases i <;> simp [mul_apply_eq_comp]]
    exact smul_zero (M := ℝ) (A := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) _
  have hzz : z * z = 1 := by
    ext1; apply NormSymAlg.ext
    change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ pauliZ * NormSymAlg.toNormSym ℝ pauliZ) = 1
    rw [NormSymAlg.ofNormSym_mul_self, NormSymAlg.ofNormSym_toNormSym,
      show pauliZ * pauliZ = 1 by ext v i; fin_cases i <;> simp [mul_apply_eq_comp]]
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun t : selfAdjointSubalgebra
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ↦
      (NormSymAlg.ofNormSym t.val) (WithLp.toLp 2 ![0, 1]) 0) h0
    simp [x] at hval
  refine ⟨x, z, rfl, rfl, by rw [hxz, zero_mul, hzz, mul_one]; exact hx_ne.symm,
    fun t ↦ JordanBanach.tendsto_unitalMulPow_leftJordanProd_exp ![x, z] t,
    fun t n hn ↦ JordanBanach.norm_unitalMulPow_leftJordanProd_exp_sub_exp_le
      PaperLib.CommJordan.JBAlgebra.norm_one_le ![x, z] t hn⟩

end CStarAlgebra
end
