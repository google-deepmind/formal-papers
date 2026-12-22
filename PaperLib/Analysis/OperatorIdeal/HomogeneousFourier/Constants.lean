module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Distributional Fourier Constants and Sublevel Volumes for Homogeneous Kernels

Defines the canonical scalar and gradient distributional Fourier constants `homogFourierConst` and
`gradHomogFourierConst` for homogeneous kernels $\|x\|^\alpha$ and $\nabla (\|x\|^{\alpha+1})$ on
`EuclideanSpace ℝ (Fin d)`, together with the spectral asymptotic constants `scalarHomogConst`
($\mu_{\alpha, d}$) and `gradHomogConst` ($\nu_{\alpha, d}$), their exact sublevel volume
identifications via `EuclideanSpace.volume_ball`, and explicit evaluations at $(d, \alpha) = (3, 1)$
and $(3, 0)$.

## Main declarations

- `MeasureTheory.homogFourierConst`, `MeasureTheory.gradHomogFourierConst`,
  `MeasureTheory.scalarHomogConst`, `MeasureTheory.gradHomogConst`: distributional Fourier constants
  and spectral asymptotic constants.
- `MeasureTheory.homogFourierConst_add_two`,
  `MeasureTheory.gradHomogFourierConst_eq_neg_homogFourierConst_add_one`: recurrence and shift
  identities.
- `MeasureTheory.volume_rpow_neg_gt_one`,
  `MeasureTheory.scalarHomogConst_eq_volume_div_two_pi_pow`,
  `MeasureTheory.gradHomogConst_eq_volume_div_two_pi_pow`: sublevel volume formulas.
- `MeasureTheory.scalarHomogConst_three_one`, `MeasureTheory.gradHomogConst_three_zero`: exact
  evaluations $\mu_{1, 3} = \frac{1}{3}(2/\pi)^{5/4}$ and $\nu_{0, 3} = \frac{4}{3\pi}$.

## References

* Alexander V. Sobolev, *Eigenvalue asymptotics for the one-particle density matrix*,
  arXiv:2103.11896 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace MeasureTheory

/-- The distributional Fourier constant
$c_{d,\alpha} = 2^{d+\alpha} \pi^{d/2} \Gamma((d+\alpha)/2) / \Gamma(-\alpha/2)$ for the
homogeneous kernel $\|x\|^\alpha$ on $\mathbb{R}^d$. Equals $0$ when $\alpha \in 2\mathbb{N}$. -/
def homogFourierConst (d : ℕ) (α : ℝ) : ℝ :=
  2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) *
    Real.Gamma (((d : ℝ) + α) / 2) / Real.Gamma (-α / 2)

theorem homogFourierConst_def (d : ℕ) (α : ℝ) :
    homogFourierConst d α = 2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) *
      Real.Gamma (((d : ℝ) + α) / 2) / Real.Gamma (-α / 2) := by rw [homogFourierConst]

/-- The distributional Fourier constant
$(\alpha + 1) 2^{d+\alpha} \pi^{d/2} \Gamma((d+\alpha+1)/2) / \Gamma((-\alpha+1)/2)$ appearing in
the Fourier transform of $\nabla \|x\|^{\alpha+1}$. -/
def gradHomogFourierConst (d : ℕ) (α : ℝ) : ℝ :=
  (α + 1) * 2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) *
    Real.Gamma (((d : ℝ) + α + 1) / 2) / Real.Gamma ((-α + 1) / 2)

theorem gradHomogFourierConst_def (d : ℕ) (α : ℝ) :
    gradHomogFourierConst d α = (α + 1) * 2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) *
      Real.Gamma (((d : ℝ) + α + 1) / 2) / Real.Gamma ((-α + 1) / 2) := by
  rw [gradHomogFourierConst]

/-- The scalar spectral asymptotic constant
$\mu_{\alpha, d} = \bigl[\Gamma((d+\alpha)/2) /
(\pi^{\alpha/2} |\Gamma(-\alpha/2)|)\bigr]^{d/(d+\alpha)} / \Gamma(d/2 + 1)$. -/
def scalarHomogConst (d : ℕ) (α : ℝ) : ℝ :=
  (Real.Gamma (((d : ℝ) + α) / 2) / (Real.pi ^ (α / 2) * |Real.Gamma (-α / 2)|)) ^
      ((d : ℝ) / ((d : ℝ) + α)) / Real.Gamma ((d : ℝ) / 2 + 1)

theorem scalarHomogConst_def (d : ℕ) (α : ℝ) :
    scalarHomogConst d α =
      (Real.Gamma (((d : ℝ) + α) / 2) / (Real.pi ^ (α / 2) * |Real.Gamma (-α / 2)|)) ^
          ((d : ℝ) / ((d : ℝ) + α)) / Real.Gamma ((d : ℝ) / 2 + 1) := by rw [scalarHomogConst]

/-- The vector-gradient spectral asymptotic constant
$\nu_{\alpha, d} = \bigl[|\alpha + 1| \Gamma((d+\alpha+1)/2) /
(\pi^{\alpha/2} |\Gamma((-\alpha+1)/2)|)\bigr]^{d/(d+\alpha)} / \Gamma(d/2 + 1)$. -/
def gradHomogConst (d : ℕ) (α : ℝ) : ℝ :=
  (|α + 1| * Real.Gamma (((d : ℝ) + α + 1) / 2) /
      (Real.pi ^ (α / 2) * |Real.Gamma ((-α + 1) / 2)|)) ^
      ((d : ℝ) / ((d : ℝ) + α)) / Real.Gamma ((d : ℝ) / 2 + 1)

theorem gradHomogConst_def (d : ℕ) (α : ℝ) :
    gradHomogConst d α = (|α + 1| * Real.Gamma (((d : ℝ) + α + 1) / 2) /
      (Real.pi ^ (α / 2) * |Real.Gamma ((-α + 1) / 2)|)) ^
      ((d : ℝ) / ((d : ℝ) + α)) / Real.Gamma ((d : ℝ) / 2 + 1) := by rw [gradHomogConst]

@[simp, grind =]
theorem homogFourierConst_two_mul_nat (d k : ℕ) :
    homogFourierConst d (2 * (k : ℝ)) = 0 := by
  rw [homogFourierConst_def, show -(2 * (k : ℝ)) / 2 = -(k : ℝ) by ring,
    Real.Gamma_neg_nat_eq_zero, div_zero]

/-- For $\alpha > -d$ not an even natural number, `homogFourierConst d α` is nonzero. -/
theorem homogFourierConst_ne_zero {d : ℕ} {α : ℝ} (hα : -(d : ℝ) < α)
    (heven : ∀ k : ℕ, α ≠ 2 * (k : ℝ)) : homogFourierConst d α ≠ 0 := by
  rw [homogFourierConst_def]
  have h1 : Real.Gamma (-α / 2) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ heven m (by linarith)
  have h2 : 0 < Real.Gamma (((d : ℝ) + α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- The Laplacian shift identity for `homogFourierConst`:
`homogFourierConst d (α + 2) = -((α + 2) * (d + α)) * homogFourierConst d α` for `α > -d`. -/
theorem homogFourierConst_add_two {d : ℕ} {α : ℝ} (hα : -(d : ℝ) < α) :
    homogFourierConst d (α + 2) = -((α + 2) * ((d : ℝ) + α)) * homogFourierConst d α := by
  by_cases hα2 : α + 2 = 0
  · obtain rfl : α = -2 := by linarith
    rw [show (-2 : ℝ) + 2 = 2 * ((0 : ℕ) : ℝ) by norm_num, homogFourierConst_two_mul_nat]; ring
  rw [homogFourierConst_def, homogFourierConst_def]
  have hΓn : Real.Gamma (((d : ℝ) + (α + 2)) / 2) =
      (((d : ℝ) + α) / 2) * Real.Gamma (((d : ℝ) + α) / 2) := by
    rw [show ((d : ℝ) + (α + 2)) / 2 = ((d : ℝ) + α) / 2 + 1 by ring,
      Real.Gamma_add_one (by linarith)]
  have h2p : (2 : ℝ) ^ ((d : ℝ) + (α + 2)) = (2 : ℝ) ^ ((d : ℝ) + α) * 4 := by
    rw [show (d : ℝ) + (α + 2) = ((d : ℝ) + α) + 2 by ring, Real.rpow_add two_pos]; norm_num
  have hΓd : Real.Gamma (-α / 2) = (-(α + 2) / 2) * Real.Gamma (-(α + 2) / 2) := by
    rw [show -α / 2 = -(α + 2) / 2 + 1 by ring, Real.Gamma_add_one (fun h ↦ hα2 (by linarith))]
  by_cases hz : Real.Gamma (-(α + 2) / 2) = 0
  · rw [hΓd, hz]; simp
  · rw [hΓn, h2p, hΓd]; field_simp [hz, hα2]; ring

/-- The gradient Fourier constant equals the negative of the shifted scalar constant for all
$d \in \mathbb{N}$ and $\alpha \in \mathbb{R}$. -/
theorem gradHomogFourierConst_eq_neg_homogFourierConst_add_one (d : ℕ) (α : ℝ) :
    gradHomogFourierConst d α = -homogFourierConst d (α + 1) := by
  rw [gradHomogFourierConst_def, homogFourierConst_def]
  have h2p : (2 : ℝ) ^ ((d : ℝ) + (α + 1)) = (2 : ℝ) ^ ((d : ℝ) + α) * 2 := by
    rw [show (d : ℝ) + (α + 1) = ((d : ℝ) + α) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
  by_cases hα1 : α + 1 = 0
  · obtain rfl : α = -1 := by linarith
    norm_num [Real.Gamma_zero]
  · have hΓ : Real.Gamma ((-α + 1) / 2) = (-(α + 1) / 2) * Real.Gamma (-(α + 1) / 2) := by
      rw [show (-α + 1) / 2 = -(α + 1) / 2 + 1 by ring,
        Real.Gamma_add_one (fun h ↦ hα1 (by linarith))]
    by_cases hz : Real.Gamma (-(α + 1) / 2) = 0
    · rw [hΓ, hz]; simp
    · rw [h2p, hΓ, show (d : ℝ) + α + 1 = (d : ℝ) + (α + 1) by ring]; field_simp [hz, hα1]

@[simp, grind =]
theorem gradHomogFourierConst_two_mul_nat_add_one (d k : ℕ) :
    gradHomogFourierConst d (2 * (k : ℝ) + 1) = 0 := by
  rw [gradHomogFourierConst_eq_neg_homogFourierConst_add_one,
    show 2 * (k : ℝ) + 1 + 1 = 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    homogFourierConst_two_mul_nat, neg_zero]

/-- `scalarHomogConst d α` is nonnegative for all $\alpha > -d$. -/
theorem scalarHomogConst_nonneg (d : ℕ) {α : ℝ} (hα : -(d : ℝ) < α) :
    0 ≤ scalarHomogConst d α := by
  rw [scalarHomogConst_def]
  have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) + α) / 2)
  have := Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1)
  positivity

@[simp, grind =]
theorem scalarHomogConst_two_mul_nat {d : ℕ} (hd : 0 < d) (k : ℕ) :
    scalarHomogConst d (2 * (k : ℝ)) = 0 := by
  rw [scalarHomogConst_def, show -(2 * (k : ℝ)) / 2 = -(k : ℝ) by ring,
    Real.Gamma_neg_nat_eq_zero, abs_zero, mul_zero, div_zero,
    Real.zero_rpow (by positivity), zero_div]

/-- `gradHomogConst d α` is nonnegative for all $\alpha > -d$. -/
theorem gradHomogConst_nonneg (d : ℕ) {α : ℝ} (hα : -(d : ℝ) < α) :
    0 ≤ gradHomogConst d α := by
  rw [gradHomogConst_def]
  have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) + α + 1) / 2)
  have := Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1)
  positivity

private lemma gamma_five_halves : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 / 4 * √Real.pi := by
  rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]; ring

/-- Exact evaluation $\mu_{1, 3} = \frac{1}{3} (2 / \pi)^{5/4}$. -/
theorem scalarHomogConst_three_one :
    scalarHomogConst 3 1 = (1 / 3 : ℝ) * (2 / Real.pi) ^ ((5 : ℝ) / 4) := by
  rw [scalarHomogConst_def, gamma_five_halves]
  have hG2 : Real.Gamma (((3 : ℕ) + (1 : ℝ)) / 2) = 1 := by
    rw [show (((3 : ℕ) : ℝ) + 1) / 2 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hGneg : |Real.Gamma (-(1 : ℝ) / 2)| = 2 * √Real.pi := by
    have h := Real.Gamma_add_one (show (-(1 : ℝ) / 2) ≠ 0 by norm_num)
    rw [show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
    rw [show Real.Gamma (-(1 : ℝ) / 2) = -2 * √Real.pi by linarith, abs_mul, abs_neg,
      abs_of_pos two_pos, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
  have hsq : √Real.pi * (2 * √Real.pi) = 2 * Real.pi := by
    linarith [Real.mul_self_sqrt Real.pi_pos.le]
  rw [hG2, ← Real.sqrt_eq_rpow, hGneg, hsq, show ((3 : ℕ) : ℝ) / ((3 : ℕ) + (1 : ℝ)) = 3 / 4 by
    norm_num, Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by positivity),
    Real.mul_rpow two_pos.le Real.pi_pos.le, Real.div_rpow two_pos.le Real.pi_pos.le]
  have h2 : (2 : ℝ) ^ ((5 : ℝ) / 4) = 4 * ((2 : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_neg two_pos.le, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_add two_pos]; norm_num
  have hpi : Real.pi ^ ((5 : ℝ) / 4) = Real.pi ^ ((3 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]; norm_num
  rw [h2, hpi]; field_simp

/-- Exact evaluation $\nu_{0, 3} = \frac{4}{3\pi}$. -/
theorem gradHomogConst_three_zero :
    gradHomogConst 3 0 = 4 / (3 * Real.pi) := by
  rw [gradHomogConst_def, gamma_five_halves]
  have hG2 : Real.Gamma (((3 : ℕ) + (0 : ℝ) + 1) / 2) = 1 := by
    rw [show (((3 : ℕ) : ℝ) + 0 + 1) / 2 = (1 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]; norm_num
  rw [hG2, show (-(0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    show ((3 : ℕ) : ℝ) / ((3 : ℕ) + (0 : ℝ)) = 1 by norm_num]
  simp only [zero_add, abs_one, mul_one, zero_div, Real.rpow_zero, one_mul, Real.rpow_one,
    abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_ne_zero]
  linarith [Real.mul_self_sqrt Real.pi_pos.le]

/-- Exact Lebesgue volume of the radial superlevel set
$\{\xi \in \mathbb{R}^d : c \|\xi\|^{-\tau} > 1\}$ for $c > 0$ and $\tau > 0$. -/
theorem volume_rpow_neg_gt_one {d : ℕ} [NeZero d] {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    volume {ξ : EuclideanSpace ℝ (Fin d) | c * ‖ξ‖ ^ (-τ) > 1} =
      ENNReal.ofReal
        (c ^ ((d : ℝ) / τ) * (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))) := by
  have hset : {ξ : EuclideanSpace ℝ (Fin d) | c * ‖ξ‖ ^ (-τ) > 1} \ {0} =
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c ^ (1 / τ)) \ {0} := by
    ext ξ; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Metric.mem_ball,
      dist_zero_right]
    refine and_congr_left fun hξ ↦ ?_
    have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [gt_iff_lt, Real.rpow_neg hnorm.le, ← div_eq_mul_inv,
      one_lt_div (Real.rpow_pos_of_pos hnorm τ)]
    exact ⟨fun h ↦ by
        have := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hnorm τ).le h (div_pos one_pos hτ)
        rwa [← Real.rpow_mul hnorm.le, mul_one_div_cancel hτ.ne', Real.rpow_one] at this,
      fun h ↦ by
        have := Real.rpow_lt_rpow hnorm.le h hτ
        rwa [← Real.rpow_mul hc.le, one_div_mul_cancel hτ.ne', Real.rpow_one] at this⟩
  have h0 : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) = 0 := measure_singleton 0
  rw [← measure_sdiff_null h0, hset, measure_sdiff_null h0,
    EuclideanSpace.volume_ball (Fin d) 0 (c ^ (1 / τ)), Fintype.card_fin,
    ← ENNReal.ofReal_pow (Real.rpow_pos_of_pos hc _).le,
    ← ENNReal.ofReal_mul (pow_nonneg (Real.rpow_pos_of_pos hc _).le d)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, one_div_mul_eq_div,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, one_div_mul_eq_div]

private lemma homog_const_eq_volume_div_two_pi_pow_aux {d : ℕ} [NeZero d] {α q r : ℝ}
    (hα : -(d : ℝ) < α) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (q / (Real.pi ^ (α / 2) * r)) ^ ((d : ℝ) / ((d : ℝ) + α)) / Real.Gamma ((d : ℝ) / 2 + 1) =
      (volume {ξ : EuclideanSpace ℝ (Fin d) |
          (2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) * (q / r)) *
            ‖ξ‖ ^ (-(d : ℝ) - α) > 1}).toReal / (2 * Real.pi) ^ d := by
  have hτ : 0 < (d : ℝ) + α := by linarith
  have hp : 0 < (d : ℝ) / ((d : ℝ) + α) := div_pos (Nat.cast_pos.mpr (NeZero.pos d)) hτ
  set c : ℝ := 2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) * (q / r)
  have hvol : (volume {ξ : EuclideanSpace ℝ (Fin d) | c * ‖ξ‖ ^ (-(d : ℝ) - α) > 1}).toReal /
        (2 * Real.pi) ^ d = (c ^ ((d : ℝ) / ((d : ℝ) + α)) / (2 * Real.pi) ^ d) *
        (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    rcases eq_or_lt_of_le (show 0 ≤ c by positivity) with hc0 | hc_pos
    · rw [show {ξ : EuclideanSpace ℝ (Fin d) | c * ‖ξ‖ ^ (-(d : ℝ) - α) > 1} = ∅ by
          ext ξ; simp [← hc0], measure_empty, ENNReal.toReal_zero, zero_div, ← hc0,
        Real.zero_rpow hp.ne', zero_div, zero_mul]
    · rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring, volume_rpow_neg_gt_one hc_pos hτ]
      have := Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1)
      rw [ENNReal.toReal_ofReal (by positivity)]; ring
  rw [hvol]
  by_cases hr0 : r = 0
  · simp [c, hr0, Real.zero_rpow hp.ne']
  · dsimp only [c]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul Real.pi_pos.le, mul_div_cancel₀ _ hτ.ne', Real.rpow_natCast,
      Real.div_rpow hq (by positivity), Real.mul_rpow (by positivity) hr,
      ← Real.rpow_mul Real.pi_pos.le, mul_pow, Real.div_rpow hq hr]
    have hpi : Real.pi ^ ((d : ℝ) / 2 * ((d : ℝ) / ((d : ℝ) + α))) * Real.pi ^ ((d : ℝ) / 2) /
        Real.pi ^ d = (Real.pi ^ (α / 2 * ((d : ℝ) / ((d : ℝ) + α))))⁻¹ := by
      rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast Real.pi d, ← Real.rpow_sub Real.pi_pos,
        ← Real.rpow_neg Real.pi_pos.le]
      congr 1; field_simp [hτ.ne']; ring
    calc _ = (Real.pi ^ (α / 2 * ((d : ℝ) / ((d : ℝ) + α))))⁻¹ *
            (q ^ ((d : ℝ) / ((d : ℝ) + α)) / r ^ ((d : ℝ) / ((d : ℝ) + α))) /
            Real.Gamma ((d : ℝ) / 2 + 1) := by field_simp
      _ = _ := by rw [← hpi]; field_simp [pow_ne_zero d two_ne_zero, pow_ne_zero d Real.pi_ne_zero]

/-- Identification of `scalarHomogConst d α` with the $(2\pi)^{-d}$-normalized superlevel volume
of the scalar Fourier symbol $|c_{d,\alpha}| \|\xi\|^{-d-\alpha}$. -/
theorem scalarHomogConst_eq_volume_div_two_pi_pow {d : ℕ} [NeZero d] {α : ℝ}
    (hα : -(d : ℝ) < α) :
    scalarHomogConst d α =
      (volume {ξ : EuclideanSpace ℝ (Fin d) |
          |homogFourierConst d α| * ‖ξ‖ ^ (-(d : ℝ) - α) > 1}).toReal /
        (2 * Real.pi) ^ d := by
  have hG : 0 < Real.Gamma (((d : ℝ) + α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [scalarHomogConst_def, show |homogFourierConst d α| = 2 ^ ((d : ℝ) + α) *
      Real.pi ^ ((d : ℝ) / 2) * (Real.Gamma (((d : ℝ) + α) / 2) / |Real.Gamma (-α / 2)|) by
    rw [homogFourierConst_def, abs_div, abs_of_pos (by positivity), mul_div_assoc]]
  exact homog_const_eq_volume_div_two_pi_pow_aux hα hG.le (abs_nonneg _)

/-- Identification of `gradHomogConst d α` with the $(2\pi)^{-d}$-normalized superlevel volume
of the gradient Fourier symbol $|c^{\nabla}_{d,\alpha}| \|\xi\|^{-d-\alpha}$. -/
theorem gradHomogConst_eq_volume_div_two_pi_pow {d : ℕ} [NeZero d] {α : ℝ}
    (hα : -(d : ℝ) < α) :
    gradHomogConst d α =
      (volume {ξ : EuclideanSpace ℝ (Fin d) |
          |gradHomogFourierConst d α| * ‖ξ‖ ^ (-(d : ℝ) - α) > 1}).toReal /
        (2 * Real.pi) ^ d := by
  have hG : 0 < Real.Gamma (((d : ℝ) + α + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [gradHomogConst_def, show |gradHomogFourierConst d α| = 2 ^ ((d : ℝ) + α) *
      Real.pi ^ ((d : ℝ) / 2) *
      (|α + 1| * Real.Gamma (((d : ℝ) + α + 1) / 2) / |Real.Gamma ((-α + 1) / 2)|) by
    rw [gradHomogFourierConst_def, abs_div, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos two_pos _),
      abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _), abs_of_pos hG]; ring]
  exact homog_const_eq_volume_div_two_pi_pow_aux hα (mul_nonneg (abs_nonneg _) hG.le) (abs_nonneg _)

end MeasureTheory
