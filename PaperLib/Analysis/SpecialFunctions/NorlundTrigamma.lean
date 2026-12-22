module

public import PaperLib.Analysis.SpecialFunctions.NorlundDigamma

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Termwise Derivatives of Nörlund's Series and Nörlund's Trigamma Series

This module establishes termwise complex differentiation of Nörlund's inverse factorial series in
both parameters (`z` and `h`), deduces Nörlund's inverse factorial series for the trigamma
function $\psi^{(1)}(z)$ on $\mathrm{Re}(z) > 0$, and derives its termwise derivative for
$\psi^{(2)}(z)$.

## Main declarations

* `Complex.hasSum_deriv_norlundDigamma_left`: termwise $z$-derivative of Nörlund's series giving
  $\psi^{(1)}(z + h) - \psi^{(1)}(z)$ for $z \notin -\mathbb{N}$ and $\mathrm{Re}(z + h) > 0$.
* `Complex.hasSum_deriv_norlundDigamma_right`: termwise $h$-derivative of Nörlund's series giving
  $\psi^{(1)}(z + h)$ for $z \notin -\mathbb{N}$, $h \notin \mathbb{N}$, and
  $\mathrm{Re}(z + h) > 0$.
* `Complex.norlundTrigammaTerm`, `Complex.norlundTrigammaTerm_def`,
  `Complex.norlundTrigammaTerm_eq_inv_mul_gammaChoose`: general term of Nörlund's trigamma
  inverse factorial series and its reciprocal Gamma-binomial representation.
* `Complex.summable_norm_norlundTrigammaTerm`, `Complex.hasSum_norlundTrigamma`,
  `Complex.hasSum_deriv_norlundTrigamma`: absolute convergence, $\psi^{(1)}(z)$ expansion, and
  termwise $\psi^{(2)}(z)$ derivative for $\mathrm{Re}(z) > 0$.

## References

* Kunle Adegoke, Robert Frontczak, *Series associated with a forgotten identity of N\"orlund*,
  arXiv:2410.22343 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Nat Real Topology

namespace Complex

open PaperLib.Complex (analyticHarmonic analyticHarmonic_add_nat inv_gammaChoose_add_nat_right)

private theorem prod_range_add_ne_zero {w : ℂ} (hw : ∀ k : ℕ, w + k ≠ 0) (n : ℕ) :
    ∏ j ∈ Finset.range n, (w + j) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ hw j

private lemma hasDerivAt_prod_range_add (a : ℂ) {z : ℂ} (hz : ∀ k : ℕ, z + a + k ≠ 0) (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ ∏ j ∈ Finset.range n, (w + a + j))
      ((∏ j ∈ Finset.range n, (z + a + j)) * ∑ j ∈ Finset.range n, (z + a + j)⁻¹) z := by
  induction n with
  | zero => simp [hasDerivAt_const]
  | succ m ih =>
    have hzm : z + a + (m : ℂ) ≠ 0 := hz m
    have hP_ne : (∏ j ∈ Finset.range m, (z + a + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz j
    have hm_d : HasDerivAt (fun w : ℂ ↦ w + a + (m : ℂ)) 1 z := by
      simpa using ((hasDerivAt_id' z).add_const a).add_const (m : ℂ)
    have hmul := ih.mul hm_d
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · simp [Finset.prod_range_succ]
    · rw [Finset.prod_range_succ, Finset.sum_range_succ]
      field_simp [hP_ne, hzm]

private lemma hasDerivAt_prod_range_sub {h : ℂ} (hh : ∀ k : ℕ, h ≠ (k : ℂ)) (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ ∏ j ∈ Finset.range n, (w - j))
      ((∏ j ∈ Finset.range n, (h - j)) * ∑ j ∈ Finset.range n, (h - j)⁻¹) h := by
  induction n with
  | zero => simp [hasDerivAt_const]
  | succ m ih =>
    have hhm : h - (m : ℂ) ≠ 0 := sub_ne_zero.mpr (hh m)
    have hP_ne : (∏ j ∈ Finset.range m, (h - j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hh j)
    have hm_d : HasDerivAt (fun w : ℂ ↦ w - (m : ℂ)) 1 h := by
      simpa using (hasDerivAt_id' h).sub_const (m : ℂ)
    have hmul := ih.mul hm_d
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · simp [Finset.prod_range_succ]
    · rw [Finset.prod_range_succ, Finset.sum_range_succ]
      field_simp [hP_ne, hhm]

private lemma deriv_norlundDigammaTerm_left {z h : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ norlundDigammaTerm w h n)
      (-norlundDigammaTerm z h n * (analyticHarmonic (z + n) - analyticHarmonic (z - 1))) z := by
  have hz_pred : ∀ k : ℕ, (z - 1) + 1 ≠ -(k : ℂ) := fun k hk ↦
    hz k (by linear_combination hk)
  have hP_ne : ∏ j ∈ Finset.range (n + 1), (z + j) ≠ 0 := prod_range_add_ne_zero hz (n + 1)
  have hd_prod : HasDerivAt (fun w : ℂ ↦ ∏ j ∈ Finset.range (n + 1), (w + j))
      ((∏ j ∈ Finset.range (n + 1), (z + j)) * ∑ j ∈ Finset.range (n + 1), (z + j)⁻¹) z := by
    simpa [add_zero] using hasDerivAt_prod_range_add 0 (by simpa using hz) (n + 1)
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hd_den : HasDerivAt (fun w : ℂ ↦ ((n : ℂ) + 1) * ∏ j ∈ Finset.range (n + 1), (w + j))
      (((n : ℂ) + 1) * ((∏ j ∈ Finset.range (n + 1), (z + j)) *
        ∑ j ∈ Finset.range (n + 1), (z + j)⁻¹)) z :=
    hd_prod.const_mul _
  have hdiv := (hasDerivAt_const z ((-1 : ℂ) ^ n * ∏ j ∈ Finset.range (n + 1), (h - j))).div
    hd_den (mul_ne_zero hn1 hP_ne)
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · simp [norlundDigammaTerm_def]
  · have hharm : analyticHarmonic (z + n) - analyticHarmonic (z - 1) =
        ∑ j ∈ Finset.range (n + 1), (z + j)⁻¹ := by
      have h1 := analyticHarmonic_add_nat hz_pred (n + 1)
      rw [show (z - 1) + ((n + 1 : ℕ) : ℂ) = z + (n : ℂ) by push_cast; ring] at h1
      rw [h1, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show z - 1 + 1 + (j : ℂ) = z + (j : ℂ) by ring]
    rw [hharm, norlundDigammaTerm_def]
    field_simp [hn1, hP_ne]
    ring

/-- **Termwise `z`-derivative of Nörlund's inverse factorial series**: for `z, h : ℂ` with
`∀ k : ℕ, z + k ≠ 0` and `0 < (z + h).re`,
`ψ^{(1)}(z + h) - ψ^{(1)}(z) = ∑_{n=0}^∞ -norlundDigammaTerm z h n * (H_{z + n} - H_{z - 1})`. -/
theorem hasSum_deriv_norlundDigamma_left {z h : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0)
    (hre : 0 < (z + h).re) :
    HasSum
      (fun n : ℕ ↦
        -norlundDigammaTerm z h n * (analyticHarmonic (z + n) - analyticHarmonic (z - 1)))
      (polygamma 1 (z + h) - polygamma 1 z) := by
  obtain ⟨r₁, hr₁, c, hc, hlb⟩ := exists_ball_linear_lower_bound hz
  let r : ℝ := min (r₁ / 2) ((z + h).re / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁) (half_pos hre)
  let K : Set ℂ := Metric.closedBall z r
  let U : Set ℂ := Metric.ball z r
  have hKU : U ⊆ K := Metric.ball_subset_closedBall
  have hK_reg : ∀ w ∈ K, ∀ k : ℕ, w + k ≠ 0 := by
    intro w hw k hwk
    have hw1 : w ∈ Metric.ball z r₁ := by
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.mp hw).trans_lt
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))
    have hbd := hlb w hw1 k
    rw [hwk, norm_zero] at hbd
    have hpos : 0 < c * ((k : ℝ) + 1) := by positivity
    linarith
  have hre_K : ∀ w₁ ∈ K, ∀ w₂ ∈ Metric.closedBall h 0, 0 < (w₁ + w₂).re := by
    intro w₁ hw₁ w₂ hw₂
    have hw₂_eq : w₂ = h := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw₂
    rw [hw₂_eq]
    have hdw : ‖w₁ - z‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw₁
    have hre_w : |w₁.re - z.re| ≤ r := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w₁ - z)).trans hdw
    have hw_lo : z.re - r ≤ w₁.re := by linarith [(abs_le.mp hre_w).1]
    have hr_le : r ≤ (z + h).re / 2 := min_le_right _ _
    simp only [Complex.add_re] at hre hr_le ⊢
    linarith
  obtain ⟨u, hu, hu_le⟩ := exists_summable_bound_norlundDigammaTerm hr_pos.le le_rfl
    hK_reg hre_K
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun w : ℂ ↦ norlundDigammaTerm w h n) U :=
    fun n w hw ↦
      (deriv_norlundDigammaTerm_left (hK_reg w (hKU hw)) n).differentiableAt.differentiableWithinAt
  have hd := hasSum_deriv_of_summable_norm hu hdiff Metric.isOpen_ball
    (fun n w hw ↦ hu_le n w (hKU hw) h (Metric.mem_closedBall_self le_rfl))
    (Metric.mem_ball_self hr_pos)
  have hev : (fun w : ℂ ↦ ∑' n : ℕ, norlundDigammaTerm w h n) =ᶠ[𝓝 z]
      fun w ↦ digamma (w + h) - digamma w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with w hw
    exact (digamma_add_sub_digamma_eq_tsum (hK_reg w (hKU hw))
      (hre_K w (hKU hw) h (Metric.mem_closedBall_self le_rfl))).symm
  have hpoly_d : HasDerivAt (fun w : ℂ ↦ digamma (w + h) - digamma w)
      (polygamma 1 (z + h) - polygamma 1 z) z := by
    have hzh_reg : ∀ k : ℕ, z + h ≠ -(k : ℂ) := fun k hk ↦ by
      have hr := congrArg Complex.re hk
      simp only [add_re, neg_re, natCast_re] at hr
      simp only [add_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hz' : ∀ k : ℕ, z ≠ -(k : ℂ) := fun k hk ↦ hz k (by linear_combination hk)
    have hd1 : HasDerivAt (fun w : ℂ ↦ digamma (w + h)) (polygamma 1 (z + h)) z := by
      have hdg : HasDerivAt digamma (polygamma 1 (z + h)) (z + h) :=
        polygamma_zero ▸ hasDerivAt_polygamma 0 hzh_reg
      have hcomp := hdg.comp z ((hasDerivAt_id' z).add_const h)
      rwa [mul_one] at hcomp
    have hd2 : HasDerivAt digamma (polygamma 1 z) z :=
      polygamma_zero ▸ hasDerivAt_polygamma 0 hz'
    exact hd1.sub hd2
  rw [hev.deriv_eq, hpoly_d.deriv] at hd
  exact hd.congr_fun fun n ↦ (deriv_norlundDigammaTerm_left hz n).deriv.symm

private lemma deriv_norlundDigammaTerm_right {z h : ℂ} (hh : ∀ k : ℕ, h ≠ (k : ℂ)) (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ norlundDigammaTerm z w n)
      (norlundDigammaTerm z h n * (analyticHarmonic (-h - 1) - analyticHarmonic (n - h))) h := by
  have hh_pred : ∀ m : ℕ, (-h - 1) + 1 ≠ -(m : ℂ) := fun m hm ↦
    hh m (by linear_combination -hm)
  let c : ℂ := (-1 : ℂ) ^ n / (((n : ℂ) + 1) * ∏ j ∈ Finset.range (n + 1), (z + j))
  have hd_prod := (hasDerivAt_prod_range_sub hh (n + 1)).mul_const c
  refine (hd_prod.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · simp only [norlundDigammaTerm_def, c]; ring
  · have hharm : analyticHarmonic (-h - 1) - analyticHarmonic (n - h) =
        ∑ j ∈ Finset.range (n + 1), (h - j)⁻¹ := by
      have h1 := analyticHarmonic_add_nat hh_pred (n + 1)
      rw [show (-h - 1) + ((n + 1 : ℕ) : ℂ) = (n : ℂ) - h by push_cast; ring] at h1
      rw [h1]
      have hsum : ∑ k ∈ Finset.range (n + 1), ((-h - 1) + 1 + k)⁻¹ =
          -∑ k ∈ Finset.range (n + 1), (h - k)⁻¹ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have harg : (-h - 1) + 1 + (k : ℂ) = -(h - (k : ℂ)) := by ring
        rw [harg, inv_neg]
      rw [hsum]
      ring
    rw [hharm, norlundDigammaTerm_def]
    dsimp [c]
    ring

private lemma hasSum_deriv_norlundDigamma_right_raw {z h : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0)
    (hre : 0 < (z + h).re) :
    HasSum (fun n : ℕ ↦ deriv (fun w : ℂ ↦ norlundDigammaTerm z w n) h)
      (polygamma 1 (z + h)) := by
  let r : ℝ := (z + h).re / 2
  have hr_pos : 0 < r := half_pos hre
  let K : Set ℂ := Metric.closedBall h r
  let U : Set ℂ := Metric.ball h r
  have hKU : U ⊆ K := Metric.ball_subset_closedBall
  have hre_K : ∀ w₁ ∈ Metric.closedBall z 0, ∀ w₂ ∈ K, 0 < (w₁ + w₂).re := by
    intro w₁ hw₁ w₂ hw₂
    have hw₁_eq : w₁ = z := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw₁
    rw [hw₁_eq]
    have hdw : ‖w₂ - h‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw₂
    have hre_w : |w₂.re - h.re| ≤ r := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w₂ - h)).trans hdw
    have hw_lo : h.re - r ≤ w₂.re := by linarith [(abs_le.mp hre_w).1]
    simp only [Complex.add_re] at hre ⊢
    dsimp [r] at hw_lo
    linarith
  have hz_reg : ∀ w₁ ∈ Metric.closedBall z 0, ∀ k : ℕ, w₁ + k ≠ 0 := by
    intro w₁ hw₁
    have hw₁_eq : w₁ = z := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw₁
    rw [hw₁_eq]
    exact hz
  obtain ⟨u, hu, hu_le⟩ := exists_summable_bound_norlundDigammaTerm le_rfl hr_pos.le
    hz_reg hre_K
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun w : ℂ ↦ norlundDigammaTerm z w n) U := by
    intro n
    simp only [norlundDigammaTerm_def]
    fun_prop
  have hd := hasSum_deriv_of_summable_norm hu hdiff Metric.isOpen_ball
    (fun n w hw ↦ hu_le n z (Metric.mem_closedBall_self le_rfl) w (hKU hw))
    (Metric.mem_ball_self hr_pos)
  have hev : (fun w : ℂ ↦ ∑' n : ℕ, norlundDigammaTerm z w n) =ᶠ[𝓝 h]
      fun w ↦ digamma (z + w) - digamma z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with w hw
    exact (digamma_add_sub_digamma_eq_tsum hz
      (hre_K z (Metric.mem_closedBall_self le_rfl) w (hKU hw))).symm
  have hpoly_d : HasDerivAt (fun w : ℂ ↦ digamma (z + w) - digamma z)
      (polygamma 1 (z + h)) h := by
    have hzh_reg : ∀ k : ℕ, z + h ≠ -(k : ℂ) := fun k hk ↦ by
      have hr := congrArg Complex.re hk
      simp only [add_re, neg_re, natCast_re] at hr
      simp only [add_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd1 : HasDerivAt (fun w : ℂ ↦ digamma (z + w)) (polygamma 1 (z + h)) h := by
      have hdg : HasDerivAt digamma (polygamma 1 (z + h)) (z + h) :=
        polygamma_zero ▸ hasDerivAt_polygamma 0 hzh_reg
      have hcomp := hdg.comp h ((hasDerivAt_id' h).const_add z)
      rwa [mul_one] at hcomp
    exact hd1.sub_const (digamma z)
  rwa [hev.deriv_eq, hpoly_d.deriv] at hd

/-- **Termwise `h`-derivative of Nörlund's inverse factorial series**: for `z, h : ℂ` with
`∀ k : ℕ, z + k ≠ 0`, `0 < (z + h).re`, and `∀ k : ℕ, h ≠ (k : ℂ)`,
`ψ^{(1)}(z + h) = ∑_{n=0}^∞ norlundDigammaTerm z h n * (H_{-h - 1} - H_{n - h})`. -/
theorem hasSum_deriv_norlundDigamma_right {z h : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0)
    (hre : 0 < (z + h).re) (hh : ∀ k : ℕ, h ≠ (k : ℂ)) :
    HasSum
      (fun n : ℕ ↦
        norlundDigammaTerm z h n * (analyticHarmonic (-h - 1) - analyticHarmonic (n - h)))
      (polygamma 1 (z + h)) :=
  (hasSum_deriv_norlundDigamma_right_raw hz hre).congr_fun fun n ↦
    (deriv_norlundDigammaTerm_right hh n).deriv.symm

/-- The `n`-th term of Nörlund's inverse factorial series for trigamma:
`n! / ((n + 1) * ∏_{j=0}^n (z + j))`. -/
def norlundTrigammaTerm (z : ℂ) (n : ℕ) : ℂ :=
  (n ! : ℂ) / (((n : ℂ) + 1) * ∏ j ∈ Finset.range (n + 1), (z + j))

/-- Definitional unfolding of `Complex.norlundTrigammaTerm`. -/
theorem norlundTrigammaTerm_def (z : ℂ) (n : ℕ) :
    norlundTrigammaTerm z n =
      (n ! : ℂ) / (((n : ℂ) + 1) * ∏ j ∈ Finset.range (n + 1), (z + j)) := (rfl)

/-- Reciprocal Gamma-binomial form of `Complex.norlundTrigammaTerm`: when `∀ k : ℕ, z + k ≠ 0`,
`norlundTrigammaTerm z n = 1 / (((n : ℂ) + 1) * z * gammaChoose (z + n) n)`. -/
theorem norlundTrigammaTerm_eq_inv_mul_gammaChoose {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) (n : ℕ) :
    norlundTrigammaTerm z n = 1 / (((n : ℂ) + 1) * z * gammaChoose (z + n) n) := by
  have hz1 : ∀ k : ℕ, z + 1 + k ≠ 0 := fun k hk ↦ by
    rw [add_assoc, show (1 : ℂ) + (k : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; ring] at hk
    exact hz (k + 1) hk
  have hz0 : z ≠ 0 := by simpa using hz 0
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hprod : ∏ j ∈ Finset.range (n + 1), (z + j) = z * ∏ j ∈ Finset.range n, (z + j + 1) := by
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast; ring
  have hp_ne : ∏ j ∈ Finset.range n, (z + j + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [add_right_comm]; exact hz1 j
  rw [norlundTrigammaTerm_def, hprod, one_div, mul_inv, mul_inv,
    inv_gammaChoose_add_nat_right hz1 n]
  field_simp [hn1, hz0, hp_ne]

private lemma forall_add_natCast_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ∀ k : ℕ, z + k ≠ 0 := fun k hk ↦ by
  have hr := congrArg Complex.re hk
  simp only [add_re, natCast_re, zero_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma norm_norlundTrigammaTerm_le_digamma {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ‖norlundTrigammaTerm z n‖ ≤
      (2 / z.re) * ‖norlundDigammaTerm (z.re : ℂ) (-(z.re / 2 : ℝ) : ℂ) n‖ := by
  let x : ℝ := z.re
  let ε : ℝ := x / 2
  have hx : 0 < x := hz
  have hε : 0 < ε := half_pos hx
  have hnum_le : ε * (n ! : ℝ) ≤ ‖∏ j ∈ Finset.range (n + 1), ((-(ε : ℝ) : ℂ) - j)‖ := by
    rw [norm_prod, Finset.prod_range_succ', Nat.cast_zero, sub_zero, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hε.le, mul_comm _ ε]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have hfac_eq : (n ! : ℝ) = ∏ j ∈ Finset.range n, ((j : ℝ) + 1) := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ, mul_comm]
        push_cast; ring
    rw [hfac_eq]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    have heq : (-(ε : ℝ) : ℂ) - ((j + 1 : ℕ) : ℂ) = (-((ε + (j + 1 : ℕ) : ℝ)) : ℂ) := by
      push_cast; ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith
  have hden_le : ∏ j ∈ Finset.range (n + 1), ‖(x : ℂ) + j‖ ≤
      ∏ j ∈ Finset.range (n + 1), ‖z + j‖ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    have hre_j : ‖(x : ℂ) + j‖ = x + (j : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hre_j]
    simpa [Complex.add_re, Complex.natCast_re, x] using Complex.re_le_norm (z + j)
  have hp_pos : 0 < ∏ j ∈ Finset.range (n + 1), ‖(x : ℂ) + j‖ :=
    Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr
      (forall_add_natCast_ne_zero_of_re_pos (by simpa [x] using hx) j)
  have hnorm_n1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)
  rw [norlundTrigammaTerm_def, norlundDigammaTerm_def]
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, norm_prod, hnorm_n1]
  have hinv_le : (((n : ℝ) + 1) * ∏ j ∈ Finset.range (n + 1), ‖z + j‖)⁻¹ ≤
      (((n : ℝ) + 1) * ∏ j ∈ Finset.range (n + 1), ‖(x : ℂ) + j‖)⁻¹ :=
    inv_anti₀ (mul_pos (by positivity) hp_pos) (mul_le_mul_of_nonneg_left hden_le (by positivity))
  have hstep1 : (n ! : ℝ) / (((n : ℝ) + 1) * ∏ j ∈ Finset.range (n + 1), ‖z + j‖) ≤
      (n ! : ℝ) / (((n : ℝ) + 1) * ∏ j ∈ Finset.range (n + 1), ‖(x : ℂ) + j‖) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg _)
  refine hstep1.trans ?_
  have h2x : (2 / x) * ε = 1 := by dsimp [ε]; field_simp [hx.ne']
  calc
    (n ! : ℝ) / (((n : ℝ) + 1) * ∏ j ∈ Finset.range (n + 1), ‖(x : ℂ) + j‖)
      = (2 / x) * (ε * (n ! : ℝ)) /
          (((n : ℝ) + 1) * ∏ j ∈ Finset.range (n + 1), ‖(x : ℂ) + j‖) := by
        rw [← mul_assoc, h2x, one_mul]
    _ ≤ (2 / x) * ‖∏ j ∈ Finset.range (n + 1), ((-(ε : ℝ) : ℂ) - j)‖ /
          (((n : ℝ) + 1) * ∏ j ∈ Finset.range (n + 1), ‖(x : ℂ) + j‖) := by
        gcongr
    _ = (2 / z.re) *
          (‖∏ j ∈ Finset.range (n + 1), ((-(z.re / 2 : ℝ) : ℂ) - j)‖ /
            (((n : ℝ) + 1) * ∏ j ∈ Finset.range (n + 1), ‖(z.re : ℂ) + j‖)) := by
        dsimp [x, ε]; ring
    _ = (2 / z.re) *
          ((∏ b ∈ Finset.range (n + 1), ‖(-(z.re / 2 : ℝ) : ℂ) - b‖) /
            (((n : ℝ) + 1) * ∏ b ∈ Finset.range (n + 1), ‖(z.re : ℂ) + b‖)) := by
        rw [norm_prod]

/-- Absolute summability of Nörlund's inverse factorial series for trigamma on `0 < z.re`. -/
theorem summable_norm_norlundTrigammaTerm {z : ℂ} (hz : 0 < z.re) :
    Summable fun n : ℕ ↦ ‖norlundTrigammaTerm z n‖ := by
  have hx_reg : ∀ k : ℕ, (z.re : ℂ) + k ≠ 0 :=
    forall_add_natCast_ne_zero_of_re_pos (by simpa using hz)
  have hx_hre : 0 < ((z.re : ℂ) + (-(z.re / 2 : ℝ) : ℂ)).re := by
    simp only [add_re, neg_re, ofReal_re]
    linarith
  have hs := (summable_norm_norlundDigammaTerm hx_reg hx_hre).mul_left (2 / z.re)
  refine hs.of_norm_bounded fun n ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_norlundTrigammaTerm_le_digamma hz n

private lemma deriv_norlundDigammaTerm_right_zero (z : ℂ) (n : ℕ) :
    deriv (fun w : ℂ ↦ norlundDigammaTerm z w n) 0 = norlundTrigammaTerm z n := by
  let g : ℂ → ℂ := fun w ↦
    (-1 : ℂ) ^ n * (∏ j ∈ Finset.Ico 1 (n + 1), (w - j)) /
      (((n : ℂ) + 1) * ∏ j ∈ Finset.range (n + 1), (z + j))
  have hg_diff : DifferentiableAt ℂ g 0 := by
    dsimp [g]
    fun_prop
  have hd : HasDerivAt (fun w : ℂ ↦ w * g w) (1 * g 0 + 0 * deriv g 0) 0 :=
    (hasDerivAt_id' (0 : ℂ)).mul hg_diff.hasDerivAt
  have heq : (fun w : ℂ ↦ norlundDigammaTerm z w n) = fun w ↦ w * g w := by
    ext w
    have hprod : ∏ j ∈ Finset.range (n + 1), (w - j) = w * ∏ j ∈ Finset.Ico 1 (n + 1), (w - j) := by
      have hun : insert 0 (Finset.Ico 1 (n + 1)) = Finset.range (n + 1) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
      rw [← hun, Finset.prod_insert (by simp), Nat.cast_zero, sub_zero]
    simp only [norlundDigammaTerm_def, g, hprod]
    ring
  rw [heq, hd.deriv, one_mul, zero_mul, add_zero]
  dsimp [g]
  have hprod0 : ∏ j ∈ Finset.Ico 1 (n + 1), ((0 : ℂ) - j) = (-1 : ℂ) ^ n * (n ! : ℂ) := by
    have heq_f : ∀ j : ℕ, (0 : ℂ) - j = (-1 : ℂ) * j := fun j ↦ by ring
    simp_rw [heq_f, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
      Nat.add_sub_cancel]
    congr 1
    have hfact (m : ℕ) : ∏ j ∈ Finset.Ico 1 (m + 1), (j : ℂ) = (m ! : ℂ) := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ, Nat.cast_mul]
        ring
    exact hfact n
  rw [hprod0, norlundTrigammaTerm_def]
  have hpow : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (n ! : ℂ)) = (n ! : ℂ) := by
    rw [← mul_assoc, ← pow_add, show n + n = 2 * n by omega, pow_mul]
    norm_num
  rw [hpow]

/-- **Nörlund's inverse factorial series for trigamma**: for all `z : ℂ` with `0 < z.re`,
`ψ^{(1)}(z) = ∑_{n=0}^∞ n! / ((n + 1) * z * (z + 1) * ... * (z + n))`. -/
theorem hasSum_norlundTrigamma {z : ℂ} (hz : 0 < z.re) :
    HasSum (norlundTrigammaTerm z) (polygamma 1 z) := by
  have hz_reg := forall_add_natCast_ne_zero_of_re_pos hz
  have hraw := hasSum_deriv_norlundDigamma_right_raw (z := z) (h := 0) hz_reg (by simpa using hz)
  rw [add_zero] at hraw
  exact hraw.congr_fun fun n ↦ (deriv_norlundDigammaTerm_right_zero z n).symm

private lemma deriv_norlundTrigammaTerm {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ norlundTrigammaTerm w n)
      (-norlundTrigammaTerm z n * (analyticHarmonic (z + n) - analyticHarmonic (z - 1))) z := by
  have hz_pred : ∀ k : ℕ, (z - 1) + 1 ≠ -(k : ℂ) := fun k hk ↦
    hz k (by linear_combination hk)
  have hP_ne : ∏ j ∈ Finset.range (n + 1), (z + j) ≠ 0 := prod_range_add_ne_zero hz (n + 1)
  have hd_prod : HasDerivAt (fun w : ℂ ↦ ∏ j ∈ Finset.range (n + 1), (w + j))
      ((∏ j ∈ Finset.range (n + 1), (z + j)) * ∑ j ∈ Finset.range (n + 1), (z + j)⁻¹) z := by
    simpa [add_zero] using hasDerivAt_prod_range_add 0 (by simpa using hz) (n + 1)
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hd_den : HasDerivAt (fun w : ℂ ↦ ((n : ℂ) + 1) * ∏ j ∈ Finset.range (n + 1), (w + j))
      (((n : ℂ) + 1) * ((∏ j ∈ Finset.range (n + 1), (z + j)) *
        ∑ j ∈ Finset.range (n + 1), (z + j)⁻¹)) z :=
    hd_prod.const_mul _
  have hdiv := (hasDerivAt_const z (n ! : ℂ)).div hd_den (mul_ne_zero hn1 hP_ne)
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · simp [norlundTrigammaTerm_def]
  · have hharm : analyticHarmonic (z + n) - analyticHarmonic (z - 1) =
        ∑ j ∈ Finset.range (n + 1), (z + j)⁻¹ := by
      have h1 := analyticHarmonic_add_nat hz_pred (n + 1)
      rw [show (z - 1) + ((n + 1 : ℕ) : ℂ) = z + (n : ℂ) by push_cast; ring] at h1
      rw [h1, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show z - 1 + 1 + (j : ℂ) = z + (j : ℂ) by ring]
    rw [hharm, norlundTrigammaTerm_def]
    field_simp [hn1, hP_ne]
    ring

/-- **Termwise `z`-derivative of Nörlund's trigamma series**: for `0 < z.re`,
`ψ^{(2)}(z) = ∑_{n=0}^∞ -norlundTrigammaTerm z n * (H_{z + n} - H_{z - 1})`. -/
theorem hasSum_deriv_norlundTrigamma {z : ℂ} (hz : 0 < z.re) :
    HasSum
      (fun n : ℕ ↦ -norlundTrigammaTerm z n * (analyticHarmonic (z + n) - analyticHarmonic (z - 1)))
      (polygamma 2 z) := by
  let r : ℝ := z.re / 2
  have hr_pos : 0 < r := half_pos hz
  let K : Set ℂ := Metric.closedBall z r
  let U : Set ℂ := Metric.ball z r
  have hKU : U ⊆ K := Metric.ball_subset_closedBall
  have hre_K : ∀ w ∈ K, z.re / 2 ≤ w.re := by
    intro w hw
    have hdw : ‖w - z‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
    have hre_w : |w.re - z.re| ≤ r := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - z)).trans hdw
    dsimp [r] at hre_w
    linarith [(abs_le.mp hre_w).1]
  have hK_reg : ∀ w ∈ K, ∀ k : ℕ, w + k ≠ 0 := fun w hw ↦
    forall_add_natCast_ne_zero_of_re_pos (lt_of_lt_of_le hr_pos (hre_K w hw))
  let u : ℕ → ℝ := fun n ↦ ‖norlundTrigammaTerm (r : ℂ) n‖
  have hu : Summable u := summable_norm_norlundTrigammaTerm (by simpa using hr_pos)
  have hu_le : ∀ n : ℕ, ∀ w ∈ K, ‖norlundTrigammaTerm w n‖ ≤ u n := by
    intro n w hw
    dsimp [u]
    have hden_le : ∏ j ∈ Finset.range (n + 1), ‖(r : ℂ) + j‖ ≤
        ∏ j ∈ Finset.range (n + 1), ‖w + j‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
      have hre_j : ‖(r : ℂ) + j‖ = r + (j : ℝ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [hre_j]
      refine le_trans ?_ (Complex.re_le_norm (w + j))
      simp only [Complex.add_re, Complex.natCast_re]
      dsimp [r]
      linarith [hre_K w hw]
    have hp_pos : 0 < ∏ j ∈ Finset.range (n + 1), ‖(r : ℂ) + j‖ :=
      Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr
        (forall_add_natCast_ne_zero_of_re_pos (by simpa using hr_pos) j)
    simp only [norlundTrigammaTerm_def, norm_div, norm_mul, Complex.norm_natCast, norm_prod]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by
      rw [show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
        simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)]
      positivity) hp_pos) (mul_le_mul_of_nonneg_left hden_le (norm_nonneg _))
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun w : ℂ ↦ norlundTrigammaTerm w n) U :=
    fun n w hw ↦
      (deriv_norlundTrigammaTerm (hK_reg w (hKU hw)) n).differentiableAt.differentiableWithinAt
  have hd := hasSum_deriv_of_summable_norm hu hdiff Metric.isOpen_ball
    (fun n w hw ↦ hu_le n w (hKU hw)) (Metric.mem_ball_self hr_pos)
  have hev : (fun w : ℂ ↦ ∑' n : ℕ, norlundTrigammaTerm w n) =ᶠ[𝓝 z] polygamma 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with w hw
    have hw_re : 0 < w.re := lt_of_lt_of_le hr_pos (hre_K w (hKU hw))
    exact (hasSum_norlundTrigamma hw_re).tsum_eq
  rw [hev.deriv_eq, deriv_polygamma] at hd
  exact hd.congr_fun fun n ↦
    (deriv_norlundTrigammaTerm (forall_add_natCast_ne_zero_of_re_pos hz) n).deriv.symm

end Complex
