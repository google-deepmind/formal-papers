module

public import PaperLib.Analysis.Complex.UnivalentDistortion.LoewnerMilin.LebedevMilin
public import PaperLib.Analysis.Complex.UnivalentDistortion.LoewnerMilin.MilinWeights

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Herglotz-de Branges Velocity Positivity

Defines de Branges' weighted logarithmic energy functional `Complex.deBrangesEnergy` and proves
Herglotz-de Branges velocity positivity by summation by parts against a probability measure on
`Circle`, combining the coupled differential equation `Real.deBrangesWeight_sub_succ` and
`Real.deriv_deBrangesWeight_nonpos`.

## Main declarations

* `Complex.deBrangesEnergy`, `Complex.deBrangesEnergy_def`, `Complex.deBrangesEnergy_zero_left`:
  weighted Milin-de Branges logarithmic energy functional.
* `Complex.herglotz_deBranges_velocity_nonneg`: Herglotz-de Branges velocity positivity.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set
open scoped Topology

namespace Complex

/-- Weighted Milin-de Branges logarithmic energy functional
$\Phi_r(g, t) = \sum_{k=1}^r (k |\gamma_k(g)|^2 - 1/k) \tau_{r, k}(t)$. -/
noncomputable def deBrangesEnergy (r : ℕ) (g : ℂ → ℂ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 r,
    ((k : ℝ) * ‖logCoeff g k‖ ^ 2 - 1 / (k : ℝ)) * Real.deBrangesWeight r k t

/-- Definitional formula for `Complex.deBrangesEnergy`. -/
theorem deBrangesEnergy_def (r : ℕ) (g : ℂ → ℂ) (t : ℝ) :
    deBrangesEnergy r g t =
      ∑ k ∈ Finset.Icc 1 r,
        ((k : ℝ) * ‖logCoeff g k‖ ^ 2 - 1 / (k : ℝ)) * Real.deBrangesWeight r k t := by
  rfl

/-- Vanishing of `Complex.deBrangesEnergy` at order `r = 0`. -/
@[simp]
theorem deBrangesEnergy_zero_left (g : ℂ → ℂ) (t : ℝ) :
    deBrangesEnergy 0 g t = 0 := by
  simp [deBrangesEnergy_def]

section PointwiseHerglotzIdentity

private noncomputable def circlePartialSum (γ : ℕ → ℂ) (ζ : Circle) (k : ℕ) : ℂ :=
  (1 / 2 : ℂ) + ∑ j ∈ Finset.Icc 1 k, (j : ℂ) * γ j * (ζ : ℂ) ^ j

private lemma circlePartialSum_zero (γ : ℕ → ℂ) (ζ : Circle) :
    circlePartialSum γ ζ 0 = (1 / 2 : ℂ) := by
  simp [circlePartialSum]

private lemma circlePartialSum_sub_pred (γ : ℕ → ℂ) (ζ : Circle) {k : ℕ} (hk : 1 ≤ k) :
    circlePartialSum γ ζ k - circlePartialSum γ ζ (k - 1) =
      (k : ℂ) * γ k * (ζ : ℂ) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [circlePartialSum, Nat.add_sub_cancel]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  ring

private lemma conj_pow_mul_circlePartialSum_pred (γ : ℕ → ℂ) (ζ : Circle) {k : ℕ} (hk : 1 ≤ k) :
    (starRingEnd ℂ (ζ : ℂ)) ^ k * (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)) =
      (k : ℂ) * γ k + (starRingEnd ℂ (ζ : ℂ)) ^ k +
        ∑ j ∈ Finset.Icc 1 (k - 1),
          2 * ((j : ℂ) * γ j * (starRingEnd ℂ (ζ : ℂ)) ^ (k - j)) := by
  have hsum :
      circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1) =
        (k : ℂ) * γ k * (ζ : ℂ) ^ k + 1 +
          ∑ j ∈ Finset.Icc 1 (k - 1), 2 * ((j : ℂ) * γ j * (ζ : ℂ) ^ j) := by
    have hdiff := circlePartialSum_sub_pred γ ζ hk
    have h1 : circlePartialSum γ ζ k =
        circlePartialSum γ ζ (k - 1) + (k : ℂ) * γ k * (ζ : ℂ) ^ k := by
      linear_combination hdiff
    rw [h1]
    dsimp only [circlePartialSum]
    calc
      ((1 / 2 : ℂ) + ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) * γ j * (ζ : ℂ) ^ j +
          (k : ℂ) * γ k * (ζ : ℂ) ^ k) +
          ((1 / 2 : ℂ) + ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) * γ j * (ζ : ℂ) ^ j)
          = (k : ℂ) * γ k * (ζ : ℂ) ^ k + 1 +
              2 * ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) * γ j * (ζ : ℂ) ^ j := by ring
      _ = _ := by rw [Finset.mul_sum]
  rw [hsum, mul_add, mul_add, mul_one, Finset.mul_sum]
  have hunit : (starRingEnd ℂ (ζ : ℂ)) * (ζ : ℂ) = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  have htop : (starRingEnd ℂ (ζ : ℂ)) ^ k * ((k : ℂ) * γ k * (ζ : ℂ) ^ k) = (k : ℂ) * γ k := by
    calc
      (starRingEnd ℂ (ζ : ℂ)) ^ k * ((k : ℂ) * γ k * (ζ : ℂ) ^ k)
          = (k : ℂ) * γ k * ((starRingEnd ℂ (ζ : ℂ)) * (ζ : ℂ)) ^ k := by
              rw [mul_pow]
              ring
      _ = (k : ℂ) * γ k := by rw [hunit, one_pow, mul_one]
  rw [htop]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2.trans (Nat.sub_le k 1)
  have hk_split : k = (k - j) + j := by omega
  calc
    (starRingEnd ℂ (ζ : ℂ)) ^ k * (2 * ((j : ℂ) * γ j * (ζ : ℂ) ^ j))
        = 2 * ((j : ℂ) * γ j *
            ((starRingEnd ℂ (ζ : ℂ)) ^ (k - j) *
              ((starRingEnd ℂ (ζ : ℂ)) * (ζ : ℂ)) ^ j)) := by
            nth_rw 1 [hk_split]
            rw [pow_add, mul_pow]
            ring
    _ = 2 * ((j : ℂ) * γ j * (starRingEnd ℂ (ζ : ℂ)) ^ (k - j)) := by
          rw [hunit, one_pow, mul_one]

private lemma re_conj_diff_mul_sum_circle (γ : ℕ → ℂ) (ζ : Circle) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℂ) * starRingEnd ℂ (γ k) *
      ((starRingEnd ℂ (ζ : ℂ)) ^ k *
        (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)))).re =
      ‖circlePartialSum γ ζ k‖ ^ 2 - ‖circlePartialSum γ ζ (k - 1)‖ ^ 2 := by
  set a := circlePartialSum γ ζ k
  set b := circlePartialSum γ ζ (k - 1)
  have hdiff : a - b = (k : ℂ) * γ k * (ζ : ℂ) ^ k := circlePartialSum_sub_pred γ ζ hk
  have hconj_diff : starRingEnd ℂ (a - b) =
      (k : ℂ) * starRingEnd ℂ (γ k) * (starRingEnd ℂ (ζ : ℂ)) ^ k := by
    rw [hdiff, map_mul, map_mul, map_natCast, map_pow]
  have hprod :
      (k : ℂ) * starRingEnd ℂ (γ k) * ((starRingEnd ℂ (ζ : ℂ)) ^ k * (a + b)) =
        starRingEnd ℂ (a - b) * (a + b) := by
    rw [hconj_diff]
    ring
  rw [hprod]
  have hre : (starRingEnd ℂ (a - b) * (a + b)).re = Complex.normSq a - Complex.normSq b := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [hre, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

private lemma complex_parallelogram_norm_sq (a b : ℂ) :
    2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 - ‖a - b‖ ^ 2 = ‖a + b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im]
  ring

private lemma pointwise_deBranges_sum_eq (r : ℕ) (γ : ℕ → ℂ) (ζ : Circle) (t : ℝ) :
    (∑ k ∈ Finset.Icc 1 r,
      (((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t +
        2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
          ((starRingEnd ℂ (ζ : ℂ)) ^ k *
            (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)))).re *
          Real.deBrangesWeight r k t)) =
      ∑ k ∈ Finset.Icc 1 r,
        ‖circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)‖ ^ 2 *
          (-deriv (Real.deBrangesWeight r k) t / (k : ℝ)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hr1 : 1 ≤ r := by omega
    let d : ℕ → ℝ := fun k ↦
      if 1 ≤ k ∧ k ≤ r then -deriv (Real.deBrangesWeight r k) t / (k : ℝ) else 0
    have hd_spec : ∀ k : ℕ, 1 ≤ k → k ≤ r →
        Real.deBrangesWeight r k t - Real.deBrangesWeight r (k + 1) t = d k + d (k + 1) := by
      intro k hk1 hkr
      rw [Real.deBrangesWeight_sub_succ hk1 hkr t]
      rcases eq_or_lt_of_le hkr with rfl | hklt
      · have hzero : Real.deBrangesWeight k (k + 1) = fun _ ↦ 0 := by
          ext s
          exact Real.deBrangesWeight_eq_zero_of_lt (Nat.lt_succ_self k) s
        have hc1 : 1 ≤ k ∧ k ≤ k := ⟨hk1, le_rfl⟩
        have hc2 : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ k) := by omega
        simp only [d, hc1, hc2, and_self, ↓reduceIte, hzero, deriv_const, zero_div, sub_zero,
          add_zero]
      · have hc1 : 1 ≤ k ∧ k ≤ r := ⟨hk1, hkr⟩
        have hc2 : 1 ≤ k + 1 ∧ k + 1 ≤ r := ⟨by omega, hklt⟩
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
          push_cast
          ring
        simp only [d, hc1, hc2, and_self, ↓reduceIte, hcast]
        ring
    let S : ℕ → ℂ := circlePartialSum γ ζ
    have hS0 : ‖S 0‖ ^ 2 = 1 / 4 := by
      dsimp only [S]
      rw [circlePartialSum_zero]
      norm_num
    have htau_top : Real.deBrangesWeight r (r + 1) t = 0 :=
      Real.deBrangesWeight_eq_zero_of_lt (Nat.lt_succ_self r) t
    have hd_top : d (r + 1) = 0 := by
      have hc : ¬ (1 ≤ r + 1 ∧ r + 1 ≤ r) := by omega
      simp only [d, hc, ↓reduceIte]
    have hparts_const :
        Real.deBrangesWeight r 1 t = d 1 + ∑ k ∈ Finset.Icc 2 r, 2 * d k := by
      have htel :
          (∑ k ∈ Finset.Icc 1 r,
            (Real.deBrangesWeight r k t - Real.deBrangesWeight r (k + 1) t)) =
            Real.deBrangesWeight r 1 t - Real.deBrangesWeight r (r + 1) t := by
        have hIcc : Finset.Icc 1 r = Finset.Ico 1 (r + 1) :=
          (Finset.Ico_add_one_right_eq_Icc 1 r).symm
        have hsub := Finset.sum_Ico_sub (fun k ↦ Real.deBrangesWeight r k t)
          (by omega : 1 ≤ r + 1)
        have hneg :
            (∑ k ∈ Finset.Ico 1 (r + 1),
              (Real.deBrangesWeight r k t - Real.deBrangesWeight r (k + 1) t)) =
              -(∑ k ∈ Finset.Ico 1 (r + 1),
                (Real.deBrangesWeight r (k + 1) t - Real.deBrangesWeight r k t)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hIcc, hneg, hsub]
        ring
      have htel_sym : Real.deBrangesWeight r 1 t =
          ∑ k ∈ Finset.Icc 1 r, (d k + d (k + 1)) := by
        rw [htau_top, sub_zero] at htel
        rw [← htel]
        exact Finset.sum_congr rfl fun k hk ↦
          hd_spec k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      rw [htel_sym, Finset.sum_add_distrib]
      have hshift :
          (∑ k ∈ Finset.Icc 1 r, d (k + 1)) = ∑ k ∈ Finset.Icc 2 (r + 1), d k := by
        have h1 : Finset.Icc 1 r = Finset.Ico 1 (r + 1) :=
          (Finset.Ico_add_one_right_eq_Icc 1 r).symm
        have h2 : Finset.Icc 2 (r + 1) = Finset.Ico (1 + 1) ((r + 1) + 1) := by
          rw [show 1 + 1 = 2 by rfl, ← Finset.Ico_add_one_right_eq_Icc]
        rw [h1, h2]
        exact Finset.sum_Ico_add' d 1 (r + 1) 1
      rw [hshift, Finset.sum_Icc_succ_top (by omega : 2 ≤ r + 1), hd_top, add_zero]
      have hsplit1 :
          (∑ k ∈ Finset.Icc 1 r, d k) = d 1 + ∑ k ∈ Finset.Icc 2 r, d k := by
        have h1 : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [h1, Finset.sum_insert (by simp)]
      rw [hsplit1, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hparts_S :
        (∑ k ∈ Finset.Icc 1 r,
          2 * (‖S k‖ ^ 2 - ‖S (k - 1)‖ ^ 2) * Real.deBrangesWeight r k t) =
          -2 * ‖S 0‖ ^ 2 * Real.deBrangesWeight r 1 t +
            ∑ k ∈ Finset.Icc 1 r, 2 * ‖S k‖ ^ 2 * (d k + d (k + 1)) := by
      have hab :
          (∑ k ∈ Finset.Icc 1 r,
            (2 * ‖S k‖ ^ 2 * Real.deBrangesWeight r (k + 1) t -
              2 * ‖S (k - 1)‖ ^ 2 * Real.deBrangesWeight r k t)) =
            2 * ‖S r‖ ^ 2 * Real.deBrangesWeight r (r + 1) t -
              2 * ‖S 0‖ ^ 2 * Real.deBrangesWeight r 1 t := by
        let F : ℕ → ℝ := fun m ↦ 2 * ‖S m‖ ^ 2 * Real.deBrangesWeight r (m + 1) t
        have hIcc : Finset.Icc 1 r = Finset.Ico (0 + 1) (r + 1) := by
          rw [zero_add, ← Finset.Ico_add_one_right_eq_Icc]
        have hcong :
            (∑ k ∈ Finset.Icc 1 r,
              (2 * ‖S k‖ ^ 2 * Real.deBrangesWeight r (k + 1) t -
                2 * ‖S (k - 1)‖ ^ 2 * Real.deBrangesWeight r k t)) =
              ∑ j ∈ Finset.Ico 0 r, (F (j + 1) - F j) := by
          rw [hIcc, ← Finset.sum_Ico_add'
            (fun k : ℕ ↦ 2 * ‖S k‖ ^ 2 * Real.deBrangesWeight r (k + 1) t -
              2 * ‖S (k - 1)‖ ^ 2 * Real.deBrangesWeight r k t) 0 r 1]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [F]
          rw [Nat.add_sub_cancel]
        rw [hcong, Finset.sum_Ico_sub F (Nat.zero_le r)]
      have hab' :
          (∑ k ∈ Finset.Icc 1 r,
            (2 * ‖S k‖ ^ 2 * Real.deBrangesWeight r (k + 1) t -
              2 * ‖S (k - 1)‖ ^ 2 * Real.deBrangesWeight r k t)) =
            -2 * ‖S 0‖ ^ 2 * Real.deBrangesWeight r 1 t := by
        rw [htau_top] at hab
        linarith
      have hrew :
          (∑ k ∈ Finset.Icc 1 r,
            2 * (‖S k‖ ^ 2 - ‖S (k - 1)‖ ^ 2) * Real.deBrangesWeight r k t) =
            (∑ k ∈ Finset.Icc 1 r,
              (2 * ‖S k‖ ^ 2 * Real.deBrangesWeight r (k + 1) t -
                2 * ‖S (k - 1)‖ ^ 2 * Real.deBrangesWeight r k t)) +
              ∑ k ∈ Finset.Icc 1 r,
                2 * ‖S k‖ ^ 2 *
                  (Real.deBrangesWeight r k t - Real.deBrangesWeight r (k + 1) t) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew, hab']
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hd_spec k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]
    have hlhs_rew :
        (∑ k ∈ Finset.Icc 1 r,
          (((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t +
            2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
              ((starRingEnd ℂ (ζ : ℂ)) ^ k * (S k + S (k - 1)))).re *
              Real.deBrangesWeight r k t)) =
          (∑ k ∈ Finset.Icc 1 r, (-‖S k - S (k - 1)‖ ^ 2 + 1) * d k) +
            (∑ k ∈ Finset.Icc 1 r,
              2 * (‖S k‖ ^ 2 - ‖S (k - 1)‖ ^ 2) * Real.deBrangesWeight r k t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc : 1 ≤ k ∧ k ≤ r := ⟨hk1, hkr⟩
      have hd_k : d k = -deriv (Real.deBrangesWeight r k) t / (k : ℝ) := by
        simp only [d, hc, and_self, ↓reduceIte]
      have hnorm_diff : ‖S k - S (k - 1)‖ ^ 2 = (k : ℝ) ^ 2 * ‖γ k‖ ^ 2 := by
        dsimp only [S]
        rw [circlePartialSum_sub_pred γ ζ hk1, norm_mul, norm_mul, Complex.norm_natCast,
          norm_pow, Circle.norm_coe, one_pow, mul_one, mul_pow]
      have hre_k := re_conj_diff_mul_sum_circle γ ζ hk1
      dsimp only [S] at hre_k ⊢
      rw [hre_k, hd_k, hnorm_diff]
      have hfirst :
          ((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t =
            (-((k : ℝ) ^ 2 * ‖γ k‖ ^ 2) + 1) *
              (-deriv (Real.deBrangesWeight r k) t / (k : ℝ)) := by
        field_simp [hk_ne]
        ring
      rw [hfirst]
    have hsplit_S :
        (∑ k ∈ Finset.Icc 1 r, 2 * ‖S k‖ ^ 2 * (d k + d (k + 1))) =
          (∑ k ∈ Finset.Icc 1 r, 2 * ‖S k‖ ^ 2 * d k) +
            ∑ k ∈ Finset.Icc 2 r, 2 * ‖S (k - 1)‖ ^ 2 * d k := by
      have hmul_add : ∀ k : ℕ,
          2 * ‖S k‖ ^ 2 * (d k + d (k + 1)) =
            2 * ‖S k‖ ^ 2 * d k + 2 * ‖S k‖ ^ 2 * d (k + 1) := fun k ↦ by ring
      simp only [hmul_add, Finset.sum_add_distrib]
      congr 1
      have h1 : Finset.Icc 1 r = Finset.Ico 1 (r + 1) :=
        (Finset.Ico_add_one_right_eq_Icc 1 r).symm
      have h2 : Finset.Icc 2 (r + 1) = Finset.Ico (1 + 1) ((r + 1) + 1) := by
        rw [show 1 + 1 = 2 by rfl, ← Finset.Ico_add_one_right_eq_Icc]
      have hshift :
          (∑ k ∈ Finset.Icc 1 r, 2 * ‖S k‖ ^ 2 * d (k + 1)) =
            ∑ m ∈ Finset.Icc 2 (r + 1), 2 * ‖S (m - 1)‖ ^ 2 * d m := by
        rw [h1, h2, ← Finset.sum_Ico_add'
          (fun m : ℕ ↦ 2 * ‖S (m - 1)‖ ^ 2 * d m) 1 (r + 1) 1]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel]
      rw [hshift, Finset.sum_Icc_succ_top (by omega : 2 ≤ r + 1), hd_top, mul_zero, add_zero]
    change (∑ k ∈ Finset.Icc 1 r,
        (((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t +
          2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
            ((starRingEnd ℂ (ζ : ℂ)) ^ k * (S k + S (k - 1)))).re *
            Real.deBrangesWeight r k t)) =
      ∑ k ∈ Finset.Icc 1 r, ‖S k + S (k - 1)‖ ^ 2 *
        (-deriv (Real.deBrangesWeight r k) t / (k : ℝ))
    have hrhs_d :
        (∑ k ∈ Finset.Icc 1 r, ‖S k + S (k - 1)‖ ^ 2 *
            (-deriv (Real.deBrangesWeight r k) t / (k : ℝ))) =
          ∑ k ∈ Finset.Icc 1 r, ‖S k + S (k - 1)‖ ^ 2 * d k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hc : 1 ≤ k ∧ k ≤ r := Finset.mem_Icc.mp hk
      simp only [d, hc, and_self, ↓reduceIte]
    rw [hlhs_rew, hparts_S, hS0, hparts_const, hsplit_S, hrhs_d]
    have hIcc_ins : ∀ f : ℕ → ℝ,
        (∑ k ∈ Finset.Icc 1 r, f k) = f 1 + ∑ k ∈ Finset.Icc 2 r, f k := fun f ↦ by
      have h1 : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [h1, Finset.sum_insert (by simp)]
    rw [hIcc_ins (fun k ↦ (-‖S k - S (k - 1)‖ ^ 2 + 1) * d k),
      hIcc_ins (fun k ↦ 2 * ‖S k‖ ^ 2 * d k),
      hIcc_ins (fun k ↦ ‖S k + S (k - 1)‖ ^ 2 * d k)]
    have hp1 := complex_parallelogram_norm_sq (S 1) (S 0)
    rw [hS0] at hp1
    have hterm1 :
        (-‖S 1 - S 0‖ ^ 2 + 1) * d 1 + (-2 * (1 / 4) * d 1 + 2 * ‖S 1‖ ^ 2 * d 1) =
          ‖S 1 + S 0‖ ^ 2 * d 1 := by
      linear_combination d 1 * hp1
    have hrest :
        (∑ k ∈ Finset.Icc 2 r, (-‖S k - S (k - 1)‖ ^ 2 + 1) * d k) +
          (-2 * (1 / 4) * (∑ k ∈ Finset.Icc 2 r, 2 * d k) +
            (∑ k ∈ Finset.Icc 2 r, 2 * ‖S k‖ ^ 2 * d k) +
            (∑ k ∈ Finset.Icc 2 r, 2 * ‖S (k - 1)‖ ^ 2 * d k)) =
          ∑ k ∈ Finset.Icc 2 r, ‖S k + S (k - 1)‖ ^ 2 * d k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpk := complex_parallelogram_norm_sq (S k) (S (k - 1))
      linear_combination d k * hpk
    linarith

private lemma herglotz_deBranges_velocity_nonneg_of_probMeasure (μ : Measure Circle)
    [IsProbabilityMeasure μ] (r : ℕ) (γ : ℕ → ℂ) {t : ℝ} (ht : 0 ≤ t) {P : ℂ → ℂ}
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1, P z = μ.herglotzTransform z) :
    0 ≤ ∑ k ∈ Finset.Icc 1 r,
      (((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t +
        2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
          ((k : ℂ) * γ k + (iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2 +
            ∑ j ∈ Finset.Icc 1 (k - 1),
              (j : ℂ) * γ j *
                (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ)))).re *
          Real.deBrangesWeight r k t) := by
  have hP_ev : P =ᶠ[𝓝 (0 : ℂ)] μ.herglotzTransform := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz using hrep z hz
  have hP_coeff : ∀ m : ℕ, 1 ≤ m →
      iteratedDeriv m P 0 / (m.factorial : ℂ) = 2 * circleMoment μ m := fun m hm ↦ by
    rw [hP_ev.iteratedDeriv_eq m]
    exact iteratedDeriv_herglotzTransform_zero_div_factorial μ hm
  have hcoe : Continuous (fun ζ : Circle ↦ (ζ : ℂ)) := continuous_subtypeVal
  have hcont_S : ∀ k : ℕ, Continuous (circlePartialSum γ · k) := fun k ↦ by
    dsimp only [circlePartialSum]
    refine continuous_const.add (continuous_finsetSum _ fun j _ ↦ ?_)
    exact continuous_const.mul (hcoe.pow j)
  have hvel_int : ∀ k ∈ Finset.Icc 1 r,
      (k : ℂ) * γ k + (iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2 +
        (∑ j ∈ Finset.Icc 1 (k - 1),
          (j : ℂ) * γ j * (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ))) =
        ∫ ζ : Circle,
          (starRingEnd ℂ (ζ : ℂ)) ^ k *
            (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)) ∂μ := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hint_conj : ∀ m : ℕ,
        Integrable (fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ m) μ := fun m ↦ by
      have hcont_m : Continuous (fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ m) :=
        (continuous_conj.comp hcoe).pow m
      exact hcont_m.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : (iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2 = circleMoment μ k := by
      rw [hP_coeff k hk1]
      ring
    have h2 :
        (∑ j ∈ Finset.Icc 1 (k - 1),
          (j : ℂ) * γ j * (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ))) =
        ∑ j ∈ Finset.Icc 1 (k - 1),
          ∫ ζ : Circle, 2 * ((j : ℂ) * γ j * (starRingEnd ℂ (ζ : ℂ)) ^ (k - j)) ∂μ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
      rw [hP_coeff (k - j) (by omega), circleMoment_def, ← integral_const_mul,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
      dsimp only
      ring
    have hint_12 : Integrable
        (fun ζ : Circle ↦ (k : ℂ) * γ k + (starRingEnd ℂ (ζ : ℂ)) ^ k) μ :=
      (integrable_const ((k : ℂ) * γ k)).add (hint_conj k)
    have hint_3 : Integrable
        (fun ζ : Circle ↦ ∑ j ∈ Finset.Icc 1 (k - 1),
          2 * ((j : ℂ) * γ j * (starRingEnd ℂ (ζ : ℂ)) ^ (k - j))) μ :=
      integrable_finsetSum _ fun j _ ↦ (hint_conj (k - j)).const_mul _ |>.const_mul _
    have hfun :
        (fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ k *
          (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1))) =
        (fun ζ : Circle ↦ ((k : ℂ) * γ k + (starRingEnd ℂ (ζ : ℂ)) ^ k) +
          ∑ j ∈ Finset.Icc 1 (k - 1),
            2 * ((j : ℂ) * γ j * (starRingEnd ℂ (ζ : ℂ)) ^ (k - j))) :=
      funext fun ζ ↦ conj_pow_mul_circlePartialSum_pred γ ζ hk1
    symm
    rw [hfun, integral_add hint_12 hint_3,
      integral_add (integrable_const ((k : ℂ) * γ k)) (hint_conj k),
      integral_finsetSum _ (fun j _ ↦ (hint_conj (k - j)).const_mul _ |>.const_mul _),
      h1, circleMoment_def, h2]
    have hconst_int : ∫ _ : Circle, (k : ℂ) * γ k ∂μ = (k : ℂ) * γ k := by
      simp [Measure.real]
    rw [hconst_int]
  have hterm_int : ∀ k ∈ Finset.Icc 1 r,
      (((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t +
        2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
          ((k : ℂ) * γ k + (iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2 +
            ∑ j ∈ Finset.Icc 1 (k - 1),
              (j : ℂ) * γ j *
                (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ)))).re *
          Real.deBrangesWeight r k t) =
      ∫ ζ : Circle,
        (((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t +
          2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
            ((starRingEnd ℂ (ζ : ℂ)) ^ k *
              (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)))).re *
            Real.deBrangesWeight r k t) ∂μ := by
    intro k hk
    rw [hvel_int k hk]
    have hcont_prod : Continuous
        (fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ k *
          (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1))) :=
      ((continuous_conj.comp hcoe).pow k).mul ((hcont_S k).add (hcont_S (k - 1)))
    have hint_prod : Integrable
        (fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ k *
          (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1))) μ :=
      hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_const_mul ((k : ℂ) * starRingEnd ℂ (γ k))]
    have hre_comm := (Complex.reCLM.integral_comp_comm
      (hint_prod.const_mul ((k : ℂ) * starRingEnd ℂ (γ k)))).symm
    change _ + 2 * (Complex.reCLM (∫ ζ : Circle, _ ∂μ)) * _ = _
    rw [hre_comm]
    have hint_re : Integrable
        (fun ζ : Circle ↦ ((k : ℂ) * starRingEnd ℂ (γ k) *
          ((starRingEnd ℂ (ζ : ℂ)) ^ k *
            (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)))).re) μ :=
      Complex.reCLM.integrable_comp (hint_prod.const_mul _)
    have hint_rhs2 : Integrable
        (fun ζ : Circle ↦ 2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
          ((starRingEnd ℂ (ζ : ℂ)) ^ k *
            (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)))).re *
          Real.deBrangesWeight r k t) μ := by
      have hfun2 :
          (fun ζ : Circle ↦ 2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
            ((starRingEnd ℂ (ζ : ℂ)) ^ k *
              (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)))).re *
            Real.deBrangesWeight r k t) =
          (fun ζ : Circle ↦ 2 * (((k : ℂ) * starRingEnd ℂ (γ k) *
            ((starRingEnd ℂ (ζ : ℂ)) ^ k *
              (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)))).re *
            Real.deBrangesWeight r k t)) := funext fun _ ↦ by ring
      rw [hfun2]
      exact (hint_re.mul_const _).const_mul 2
    symm
    rw [integral_add
      (integrable_const (((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t))
      hint_rhs2]
    have hconst_part :
        ∫ _ : Circle,
          ((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t ∂μ =
          ((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t := by
      simp [Measure.real]
    rw [hconst_part]
    congr 1
    have hfun2 :
        (fun ζ : Circle ↦ 2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
          ((starRingEnd ℂ (ζ : ℂ)) ^ k *
            (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)))).re *
          Real.deBrangesWeight r k t) =
        (fun ζ : Circle ↦ 2 * (((k : ℂ) * starRingEnd ℂ (γ k) *
          ((starRingEnd ℂ (ζ : ℂ)) ^ k *
            (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)))).re *
          Real.deBrangesWeight r k t)) := funext fun _ ↦ by ring
    rw [hfun2, integral_const_mul, integral_mul_const, ← mul_assoc]
    rfl
  have hint_each : ∀ k ∈ Finset.Icc 1 r,
      Integrable (fun ζ : Circle ↦
        (((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t +
          2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
            ((starRingEnd ℂ (ζ : ℂ)) ^ k *
              (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)))).re *
            Real.deBrangesWeight r k t)) μ := fun k _ ↦ by
    have hcont : Continuous (fun ζ : Circle ↦
        (((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t +
          2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
            ((starRingEnd ℂ (ζ : ℂ)) ^ k *
              (circlePartialSum γ ζ k + circlePartialSum γ ζ (k - 1)))).re *
            Real.deBrangesWeight r k t)) :=
      continuous_const.add
        ((continuous_const.mul
          (Complex.continuous_re.comp
            (continuous_const.mul
              (((continuous_conj.comp hcoe).pow k).mul
                ((hcont_S k).add (hcont_S (k - 1))))))).mul continuous_const)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Finset.sum_congr rfl hterm_int, ← integral_finsetSum _ hint_each]
  refine integral_nonneg fun ζ ↦ ?_
  dsimp only
  rw [pointwise_deBranges_sum_eq r γ ζ t]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
  have hderiv_np : deriv (Real.deBrangesWeight r k) t ≤ 0 :=
    Real.deriv_deBrangesWeight_nonpos r k ht
  exact mul_nonneg (sq_nonneg _) (div_nonneg (neg_nonneg.mpr hderiv_np) hk_pos.le)

end PointwiseHerglotzIdentity

/-- **Herglotz-de Branges velocity positivity:** for every `r : ℕ`, every sequence `γ : ℕ → ℂ`,
every `0 ≤ t`, and every `P ∈ IsNormalizedCaratheodory`, the weighted combination of
`deriv (deBrangesWeight r k) t` and the Loewner logarithmic-coefficient velocity is nonnegative. -/
theorem herglotz_deBranges_velocity_nonneg (r : ℕ) (γ : ℕ → ℂ) {t : ℝ} (ht : 0 ≤ t)
    {P : ℂ → ℂ} (hP : IsNormalizedCaratheodory P) :
    0 ≤ ∑ k ∈ Finset.Icc 1 r,
      (((k : ℝ) * ‖γ k‖ ^ 2 - 1 / (k : ℝ)) * deriv (Real.deBrangesWeight r k) t +
        2 * ((k : ℂ) * starRingEnd ℂ (γ k) *
          ((k : ℂ) * γ k + (iteratedDeriv k P 0 / (k.factorial : ℂ)) / 2 +
            ∑ j ∈ Finset.Icc 1 (k - 1),
              (j : ℂ) * γ j *
                (iteratedDeriv (k - j) P 0 / ((k - j).factorial : ℂ)))).re *
          Real.deBrangesWeight r k t) := by
  obtain ⟨μ, hμ, hrep⟩ := exists_isProbabilityMeasure_herglotzTransform_eq hP
  exact @herglotz_deBranges_velocity_nonneg_of_probMeasure μ hμ r γ t ht P hrep

end Complex
