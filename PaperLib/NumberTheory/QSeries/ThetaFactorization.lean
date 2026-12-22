module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.Complex.ThreeCircles
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic


/-!
# Multiplicative Jacobi Theta-Function Factorization on $\mathbb{C}^\times$

Establishes the multiplicative Jacobi $\theta$-function product expansion for $q$-quasi-periodic
holomorphic functions on $\mathbb{C} \setminus \{0\}$ satisfying $f(x) = \omega (-x)^N f(q x)$
with $0 < \lVert q \rVert < 1$, $\omega \ne 0$, and $1 \le N$: every non-identically-zero
solution factors as
\[
  f(x) = \Theta_0 \prod_{k=0}^{N-1} \theta_q(x / z_k),
  \qquad \prod_{k=0}^{N-1} z_k = \omega^{-1},
\]
with $\Theta_0 \ne 0$ and $z_k \ne 0$. Also proves the simple-zero derivative criterion when the
root representatives lie in pairwise distinct $q^{\mathbb{Z}}$-orbits.

## Main declarations

* `QSeries.exists_eq_const_mul_prod_qTheta`: multiplicative Jacobi theta factorization for
  non-identically-zero $q$-quasi-periodic holomorphic functions on $\mathbb{C} \setminus \{0\}$.
* `QSeries.exists_eq_const_mul_prod_qTheta_witness`: concrete non-vacuity witness at
  $q = 1 / 4, \omega = 1, N = 1, f = \theta_{1/4}$.
* `QSeries.hasDerivAt_prod_qTheta_ne_zero`: when the root representatives $\{z_k\}$ lie in
  pairwise distinct $q^{\mathbb{Z}}$-orbits, the theta product has nonzero complex derivative
  (simple zero) at $z_j$.

## References

* Sergey Sergeev, *Bethe Ansatz and Rogers-Ramanujan-type identities*, arXiv:2303.17729 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace QSeries

open Complex Filter Metric Set Topology
open scoped Real

/-! ### Annulus argument principle and theta factorization -/

private lemma exists_zpow_mul_mem_Ioc {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {r : ℝ}
    (hr : 0 < r) {x : ℂ} (hx : x ≠ 0) :
    ∃ m : ℤ, ‖q‖ * r < ‖q ^ m * x‖ ∧ ‖q ^ m * x‖ ≤ r := by
  have hqnorm0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hlogq : Real.log ‖q‖ < 0 := Real.log_neg hqnorm0 hq1
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let t : ℝ := Real.log (r / ‖x‖) / Real.log ‖q‖
  let m : ℤ := Int.ceil t
  have hm_ge : t ≤ (m : ℝ) := Int.le_ceil t
  have hm_lt : (m : ℝ) - 1 < t := by linarith [Int.ceil_lt_add_one t]
  have hm_mul_le : (m : ℝ) * Real.log ‖q‖ ≤ Real.log (r / ‖x‖) := by
    calc (m : ℝ) * Real.log ‖q‖ ≤ t * Real.log ‖q‖ :=
          mul_le_mul_of_nonpos_right hm_ge hlogq.le
      _ = Real.log (r / ‖x‖) := div_mul_cancel₀ _ hlogq.ne
  have hm_mul_gt : Real.log (r / ‖x‖) < ((m : ℝ) - 1) * Real.log ‖q‖ := by
    calc Real.log (r / ‖x‖) = t * Real.log ‖q‖ := (div_mul_cancel₀ _ hlogq.ne).symm
      _ < ((m : ℝ) - 1) * Real.log ‖q‖ := mul_lt_mul_of_neg_right hm_lt hlogq
  have hpow_le : ‖q‖ ^ m ≤ r / ‖x‖ := by
    rw [← Real.rpow_intCast ‖q‖ m, Real.rpow_def_of_pos hqnorm0,
      ← Real.exp_log (div_pos hr hxnorm), Real.exp_le_exp, mul_comm]
    exact hm_mul_le
  have hpow_gt : r / ‖x‖ < ‖q‖ ^ (m - 1) := by
    rw [← Real.rpow_intCast ‖q‖ (m - 1), Real.rpow_def_of_pos hqnorm0,
      ← Real.exp_log (div_pos hr hxnorm), Real.exp_lt_exp]
    push_cast
    rw [mul_comm]
    exact hm_mul_gt
  refine ⟨m, ?_, ?_⟩
  · rw [norm_mul, norm_zpow]
    have hlt : r < ‖q‖ ^ (m - 1) * ‖x‖ := (div_lt_iff₀ hxnorm).mp hpow_gt
    calc ‖q‖ * r < ‖q‖ * (‖q‖ ^ (m - 1) * ‖x‖) := mul_lt_mul_of_pos_left hlt hqnorm0
      _ = ‖q‖ ^ m * ‖x‖ := by
        rw [← mul_assoc, ← zpow_one_add₀ hqnorm0.ne']
        congr 2
        omega
  · rw [norm_mul, norm_zpow]
    exact (le_div_iff₀ hxnorm).mp hpow_le

private lemma zpow_mul_mem_Ioc_unique {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {r : ℝ}
    {x : ℂ} (hx : x ≠ 0) {m₁ m₂ : ℤ}
    (h₁ : ‖q‖ * r < ‖q ^ m₁ * x‖ ∧ ‖q ^ m₁ * x‖ ≤ r)
    (h₂ : ‖q‖ * r < ‖q ^ m₂ * x‖ ∧ ‖q ^ m₂ * x‖ ≤ r) : m₁ = m₂ := by
  have hqnorm0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_mul, norm_zpow] at h₁ h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m₂ - (m₁ + 1) by omega)
    have hle1 : ‖q‖ ^ (m₂ - (m₁ + 1)) ≤ 1 := by
      rw [hd, zpow_natCast]
      exact pow_le_one₀ hqnorm0.le hq1.le
    have hpow : ‖q‖ ^ m₂ ≤ ‖q‖ ^ (m₁ + 1) := by
      calc ‖q‖ ^ m₂ = ‖q‖ ^ (m₁ + 1) * ‖q‖ ^ (m₂ - (m₁ + 1)) := by
            rw [← zpow_add₀ hqnorm0.ne']
            congr 1
            omega
        _ ≤ ‖q‖ ^ (m₁ + 1) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = ‖q‖ ^ (m₁ + 1) := mul_one _
    have h1 : ‖q‖ ^ m₂ * ‖x‖ ≤ ‖q‖ * (‖q‖ ^ m₁ * ‖x‖) := by
      calc ‖q‖ ^ m₂ * ‖x‖ ≤ ‖q‖ ^ (m₁ + 1) * ‖x‖ :=
            mul_le_mul_of_nonneg_right hpow hxnorm.le
        _ = ‖q‖ * (‖q‖ ^ m₁ * ‖x‖) := by rw [zpow_add_one₀ hqnorm0.ne']; ring
    have h2_le : ‖q‖ * (‖q‖ ^ m₁ * ‖x‖) ≤ ‖q‖ * r :=
      mul_le_mul_of_nonneg_left h₁.2 hqnorm0.le
    linarith [h₂.1]
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m₁ - (m₂ + 1) by omega)
    have hle1 : ‖q‖ ^ (m₁ - (m₂ + 1)) ≤ 1 := by
      rw [hd, zpow_natCast]
      exact pow_le_one₀ hqnorm0.le hq1.le
    have hpow : ‖q‖ ^ m₁ ≤ ‖q‖ ^ (m₂ + 1) := by
      calc ‖q‖ ^ m₁ = ‖q‖ ^ (m₂ + 1) * ‖q‖ ^ (m₁ - (m₂ + 1)) := by
            rw [← zpow_add₀ hqnorm0.ne']
            congr 1
            omega
        _ ≤ ‖q‖ ^ (m₂ + 1) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = ‖q‖ ^ (m₂ + 1) := mul_one _
    have h1 : ‖q‖ ^ m₁ * ‖x‖ ≤ ‖q‖ * (‖q‖ ^ m₂ * ‖x‖) := by
      calc ‖q‖ ^ m₁ * ‖x‖ ≤ ‖q‖ ^ (m₂ + 1) * ‖x‖ :=
            mul_le_mul_of_nonneg_right hpow hxnorm.le
        _ = ‖q‖ * (‖q‖ ^ m₂ * ‖x‖) := by rw [zpow_add_one₀ hqnorm0.ne']; ring
    have h2_le : ‖q‖ * (‖q‖ ^ m₂ * ‖x‖) ≤ ‖q‖ * r :=
      mul_le_mul_of_nonneg_left h₂.2 hqnorm0.le
    linarith [h₁.1]

private lemma ne_zero_of_quasiPeriodic {f : ℂ → ℂ} {q ω : ℂ} {N : ℕ} (hq0 : q ≠ 0) (hω : ω ≠ 0)
    (hf_eq : ∀ x : ℂ, x ≠ 0 → f x = ω * (-x) ^ N * f (q * x))
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hfx₀ : f x₀ ≠ 0) (m : ℤ) : f (q ^ m * x₀) ≠ 0 := by
  induction m using Int.induction_on with
  | zero => simpa using hfx₀
  | succ k ih =>
    have hne : q ^ (k : ℤ) * x₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx₀
    have heq := hf_eq _ hne
    rw [show q * (q ^ (k : ℤ) * x₀) = q ^ ((k : ℤ) + 1) * x₀ by
      rw [← mul_assoc, ← zpow_one_add₀ hq0, add_comm]] at heq
    intro hzero
    rw [hzero, mul_zero] at heq
    exact ih heq
  | pred k ih =>
    set m : ℤ := -(k : ℤ) - 1
    have hne : q ^ m * x₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx₀
    have heq := hf_eq _ hne
    rw [show q * (q ^ m * x₀) = q ^ (m + 1) * x₀ by
      rw [← mul_assoc, ← zpow_one_add₀ hq0, add_comm],
      show m + 1 = -(k : ℤ) by omega] at heq
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hω (pow_ne_zero N (neg_ne_zero.mpr hne))) ih

private lemma exists_radius_sphere_ne_zero {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {0}ᶜ)
    {q ω : ℂ} {N : ℕ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0)
    (hf_eq : ∀ x : ℂ, x ≠ 0 → f x = ω * (-x) ^ N * f (q * x))
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hfx₀ : f x₀ ≠ 0) :
    ∃ R ∈ Ioo ‖q‖ 1,
      (∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0) ∧
        (∀ z ∈ sphere (0 : ℂ) (‖q‖ * R), f z ≠ 0) := by
  have hqnorm0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hq2 : ‖q‖ ^ 2 < ‖q‖ := by nlinarith
  have hq3 : ‖q‖ ^ 3 < ‖q‖ ^ 2 := by nlinarith
  let K : Set ℂ := closedAnnulusAt 0 (‖q‖ ^ 2) 1
  let U : Set ℂ := ball (0 : ℂ) 2 \ closedBall 0 (‖q‖ ^ 3)
  have hKU : K ⊆ U := by
    intro z hz
    rw [mem_closedAnnulusAt, sub_zero] at hz
    refine ⟨mem_ball_zero_iff.mpr (hz.2.trans_lt one_lt_two), ?_⟩
    rw [mem_closedBall_zero_iff, not_le]
    exact hq3.trans_le hz.1
  have hU0 : U ⊆ {0}ᶜ := by
    intro z hz
    rw [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    apply hz.2
    rw [mem_closedBall_zero_iff, norm_zero]
    exact pow_nonneg (norm_nonneg q) 3
  have hK_cpt : IsCompact K := isCompact_closedAnnulusAt 0 (‖q‖ ^ 2) 1
  obtain ⟨m, hm1, hm2⟩ := exists_zpow_mul_mem_Ioc hq0 hq1 one_pos hx₀
  rw [mul_one] at hm1
  let x₁ : ℂ := q ^ m * x₀
  have hx₁U : x₁ ∈ U := ⟨mem_ball_zero_iff.mpr (hm2.trans_lt one_lt_two),
    by rw [mem_closedBall_zero_iff, not_le]; exact (hq3.trans hq2).trans hm1⟩
  have hfx₁ : f x₁ ≠ 0 := ne_zero_of_quasiPeriodic hq0 hω hf_eq hx₀ hfx₀ m
  have hfin : {z ∈ K | f z = 0}.Finite :=
    AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact (hf.mono hU0)
      (TauCeti.Complex.isPreconnected_ball_diff_closedBall (pow_nonneg (norm_nonneg q) 3) 2)
      hx₁U hfx₁ hK_cpt hKU
  let Z : Set ℝ := norm '' {z ∈ K | f z = 0}
  let Z_avoid : Set ℝ := Z ∪ ((fun r : ℝ ↦ r / ‖q‖) '' Z)
  have hZ_fin : Z.Finite := hfin.image norm
  have hZa_fin : Z_avoid.Finite := hZ_fin.union (hZ_fin.image _)
  have hIoo_inf : (Ioo ‖q‖ 1).Infinite := Set.Ioo_infinite hq1
  obtain ⟨R, hRIoo, hRnot⟩ := (hIoo_inf.sdiff hZa_fin).nonempty
  refine ⟨R, hRIoo, ?_, ?_⟩
  · intro z hz hfz
    rw [mem_sphere_zero_iff_norm] at hz
    have hzK : z ∈ K := mem_closedAnnulusAt.mpr
      ⟨by rw [sub_zero, hz]; exact (hq2.trans hRIoo.1).le, by rw [sub_zero, hz]; exact hRIoo.2.le⟩
    exact hRnot (Or.inl ⟨z, ⟨hzK, hfz⟩, hz⟩)
  · intro z hz hfz
    rw [mem_sphere_zero_iff_norm] at hz
    have hqR_lo : ‖q‖ ^ 2 < ‖q‖ * R := by nlinarith [hRIoo.1]
    have hqR_hi : ‖q‖ * R < 1 := by nlinarith [hRIoo.2]
    have hzK : z ∈ K := mem_closedAnnulusAt.mpr
      ⟨by rw [sub_zero, hz]; exact hqR_lo.le, by rw [sub_zero, hz]; exact hqR_hi.le⟩
    refine hRnot (Or.inr ⟨‖q‖ * R, ⟨z, ⟨hzK, hfz⟩, hz⟩, ?_⟩)
    exact mul_div_cancel_left₀ R hqnorm0.ne'

private lemma logDeriv_finsetProd_linear {s : Finset ℂ} {k : ℂ → ℕ} {z : ℂ}
    (hz : ∀ w ∈ s, z ≠ w) :
    logDeriv (fun u : ℂ ↦ ∏ w ∈ s, (u - w) ^ k w) z =
      ∑ w ∈ s, (k w : ℂ) * (z - w)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDeriv]
  | insert a s ha ih =>
    have hza : z ≠ a := hz a (Finset.mem_insert_self a s)
    have hzs : ∀ w ∈ s, z ≠ w := fun w hw ↦ hz w (Finset.mem_insert_of_mem hw)
    have hfn : (fun u : ℂ ↦ ∏ w ∈ insert a s, (u - w) ^ k w) =
        (fun u : ℂ ↦ (u - a) ^ k a) * (fun u : ℂ ↦ ∏ w ∈ s, (u - w) ^ k w) := by
      funext u
      exact Finset.prod_insert ha
    have ha_ne : (z - a) ^ k a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hza)
    have hs_ne : (∏ w ∈ s, (z - w) ^ k w) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w hw ↦ pow_ne_zero _ (sub_ne_zero.mpr (hzs w hw))
    have hda : DifferentiableAt ℂ (fun u : ℂ ↦ (u - a) ^ k a) z := by fun_prop
    have hds : DifferentiableAt ℂ (fun u : ℂ ↦ ∏ w ∈ s, (u - w) ^ k w) z := by fun_prop
    rw [hfn, logDeriv_mul z ha_ne hs_ne hda hds, ih hzs, Finset.sum_insert ha]
    have hla : logDeriv (fun u : ℂ ↦ (u - a) ^ k a) z = (k a : ℂ) * (z - a)⁻¹ := by
      change logDeriv ((fun u : ℂ ↦ u ^ k a) ∘ (fun u : ℂ ↦ u - a)) z = _
      rw [logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow, deriv_sub_const, deriv_id'',
        mul_one, div_eq_mul_inv]
    rw [hla]

private lemma circleIntegral_logDeriv_quasiPeriodic {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {0}ᶜ)
    {q ω : ℂ} {N : ℕ} (hq0 : q ≠ 0) (hω : ω ≠ 0)
    (hf_eq : ∀ x : ℂ, x ≠ 0 → f x = ω * (-x) ^ N * f (q * x))
    {R : ℝ} (hR : 0 < R)
    (hfqR : ∀ z ∈ sphere (0 : ℂ) (‖q‖ * R), f z ≠ 0) :
    (∮ z in C(0, R), logDeriv f z) - ∮ z in C(0, ‖q‖ * R), logDeriv f z =
      2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) := by
  have hqnorm0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hlog_eq : ∀ z ∈ sphere (0 : ℂ) R,
      logDeriv f z = (N : ℂ) * z⁻¹ + q * logDeriv f (q * z) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rw [mem_sphere_zero_iff_norm] at hz
      exact norm_pos_iff.mp (hz ▸ hR)
    have hqz0 : q * z ≠ 0 := mul_ne_zero hq0 hz0
    have hqz_mem : q * z ∈ sphere (0 : ℂ) (‖q‖ * R) := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_mul, hz]
    have hfqz_ne : f (q * z) ≠ 0 := hfqR _ hqz_mem
    have hf_local : f =ᶠ[𝓝 z] fun w ↦ (ω * (-1 : ℂ) ^ N * w ^ N) * f (q * w) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
      rw [hf_eq w hw, neg_eq_neg_one_mul w, mul_pow]
      ring
    have hlog_congr : logDeriv f z =
        logDeriv ((fun w ↦ ω * (-1 : ℂ) ^ N * w ^ N) * (fun w ↦ f (q * w))) z := by
      change logDeriv f z = logDeriv (fun w ↦ (ω * (-1 : ℂ) ^ N * w ^ N) * f (q * w)) z
      simp only [logDeriv_apply, hf_local.eq_of_nhds, hf_local.deriv_eq]
    rw [hlog_congr]
    have hPne : ω * (-1 : ℂ) ^ N * z ^ N ≠ 0 :=
      mul_ne_zero (mul_ne_zero hω (pow_ne_zero N (by norm_num))) (pow_ne_zero N hz0)
    have hdP : DifferentiableAt ℂ (fun w ↦ ω * (-1 : ℂ) ^ N * w ^ N) z := by fun_prop
    have hdF : DifferentiableAt ℂ (fun w ↦ f (q * w)) z :=
      ((hf (q * z) hqz0).differentiableAt).comp z (by fun_prop)
    rw [logDeriv_mul z hPne hfqz_ne hdP hdF,
      logDeriv_const_mul z _ (mul_ne_zero hω (pow_ne_zero N (by norm_num))),
      logDeriv_pow, div_eq_mul_inv]
    have hcomp : logDeriv (fun w ↦ f (q * w)) z = q * logDeriv f (q * z) := by
      change logDeriv (f ∘ fun w ↦ q * w) z = _
      rw [logDeriv_comp ((hf (q * z) hqz0).differentiableAt) (by fun_prop),
        deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one, mul_comm]
    rw [hcomp]
  have hc1 : CircleIntegrable (fun z : ℂ ↦ (N : ℂ) * z⁻¹) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by
      rw [mem_sphere_zero_iff_norm] at hz
      exact norm_pos_iff.mp (hz ▸ hR)
    exact ((continuousAt_const.mul (continuousAt_inv₀ hz0)).continuousWithinAt)
  have hc2 : CircleIntegrable (fun z : ℂ ↦ q * logDeriv f (q * z)) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by
      rw [mem_sphere_zero_iff_norm] at hz
      exact norm_pos_iff.mp (hz ▸ hR)
    have hqz0 : q * z ≠ 0 := mul_ne_zero hq0 hz0
    have hqz_mem : q * z ∈ sphere (0 : ℂ) (‖q‖ * R) := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_mul, hz]
    have hld := (AnalyticAt.logDeriv
      (hf (q * z) hqz0) (hfqR _ hqz_mem)).continuousAt
    exact (continuousAt_const.mul
      (hld.comp (continuousAt_const.mul continuousAt_id))).continuousWithinAt
  have hsplit : (∮ z in C(0, R), logDeriv f z) =
      (∮ z in C(0, R), (N : ℂ) * z⁻¹) + ∮ z in C(0, R), q * logDeriv f (q * z) := by
    rw [circleIntegral.integral_congr hR.le hlog_eq, circleIntegral.integral_add hc1 hc2]
  have hI1 : (∮ z in C(0, R), (N : ℂ) * z⁻¹) = 2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) := by
    have hsub : (∮ z in C(0, R), (N : ℂ) * (z - 0)⁻¹) = (N : ℂ) * ∮ z in C(0, R), (z - 0)⁻¹ :=
      circleIntegral.integral_const_mul (N : ℂ) (c := 0) (R := R) (f := fun z ↦ (z - 0)⁻¹)
    rw [circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hR)] at hsub
    simpa only [sub_zero, mul_comm (N : ℂ)] using hsub
  have hI2 : (∮ z in C(0, R), q * logDeriv f (q * z)) = ∮ z in C(0, ‖q‖ * R), logDeriv f z := by
    let Φ : ℝ → ℂ := fun θ ↦
      deriv (circleMap 0 (‖q‖ * R)) θ • logDeriv f (circleMap 0 (‖q‖ * R) θ)
    have hper : Function.Periodic Φ (2 * π) := by
      intro θ
      dsimp only [Φ]
      have hc : circleMap 0 (‖q‖ * R) (θ + 2 * π) = circleMap 0 (‖q‖ * R) θ :=
        periodic_circleMap 0 (‖q‖ * R) θ
      have hd : deriv (circleMap 0 (‖q‖ * R)) (θ + 2 * π) = deriv (circleMap 0 (‖q‖ * R)) θ := by
        rw [deriv_circleMap, deriv_circleMap, hc]
      rw [hc, hd]
    have hcm : ∀ θ : ℝ, q * circleMap 0 R θ = circleMap 0 (‖q‖ * R) (θ + Complex.arg q) := by
      intro θ
      have hqpolar : (‖q‖ : ℂ) * Complex.exp (Complex.arg q * Complex.I) = q :=
        Complex.norm_mul_exp_arg_mul_I q
      simp only [circleMap, zero_add, Complex.ofReal_mul]
      calc q * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          = ((‖q‖ : ℂ) * Complex.exp (Complex.arg q * Complex.I)) *
              ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by rw [hqpolar]
        _ = (‖q‖ : ℂ) * (R : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp (Complex.arg q * Complex.I)) := by ring
        _ = (‖q‖ : ℂ) * (R : ℂ) * Complex.exp (((θ + Complex.arg q : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add, Complex.ofReal_add, add_mul]
    have heq_integrand : ∀ θ : ℝ,
        deriv (circleMap 0 R) θ • (q * logDeriv f (q * circleMap 0 R θ)) =
          Φ (θ + Complex.arg q) := by
      intro θ
      dsimp only [Φ]
      rw [deriv_circleMap, deriv_circleMap, smul_eq_mul, smul_eq_mul]
      have h1 : circleMap 0 R θ * I * (q * logDeriv f (q * circleMap 0 R θ)) =
          (q * circleMap 0 R θ) * I * logDeriv f (q * circleMap 0 R θ) := by ring
      rw [h1, hcm θ]
    simp only [circleIntegral]
    rw [intervalIntegral.integral_congr (fun θ _ ↦ heq_integrand θ),
      intervalIntegral.integral_comp_add_right Φ (Complex.arg q),
      zero_add, add_comm (2 * π) (Complex.arg q)]
    simpa only [zero_add] using hper.intervalIntegral_add_eq (Complex.arg q) 0
  rw [hsplit, hI1, hI2, add_sub_cancel_right]

private lemma analyticAt_finsetProd_linear {s : Finset ℂ} {k : ℂ → ℕ} (z : ℂ) :
    AnalyticAt ℂ (fun u : ℂ ↦ ∏ w ∈ s, (u - w) ^ k w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | insert a s ha ih =>
    have hfn : (fun u : ℂ ↦ ∏ w ∈ insert a s, (u - w) ^ k w) =
        (fun u : ℂ ↦ (u - a) ^ k a) * (fun u : ℂ ↦ ∏ w ∈ s, (u - w) ^ k w) := by
      funext u
      exact Finset.prod_insert ha
    rw [hfn]
    exact ((analyticAt_id.sub analyticAt_const).pow (k a)).mul ih

private lemma prod_sub_zpow_factorization_data {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {0}ᶜ)
    {q ω : ℂ} {N : ℕ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0)
    (hf_eq : ∀ x : ℂ, x ≠ 0 → f x = ω * (-x) ^ N * f (q * x))
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hfx₀ : f x₀ ≠ 0) :
    ∃ (R : ℝ) (S : Finset ℂ) (g : ℂ → ℂ),
      R ∈ Ioo ‖q‖ 1 ∧
        (∀ w ∈ S, w ∈ openAnnulusAt 0 (‖q‖ * R) R ∧ f w = 0 ∧ 1 ≤ analyticOrderNatAt f w) ∧
        (∑ w ∈ S, analyticOrderNatAt f w) = N ∧
        AnalyticOnNhd ℂ g (ball 0 2 \ closedBall 0 (‖q‖ ^ 3)) ∧
        (∀ z ∈ closedAnnulusAt 0 (‖q‖ * R) R, g z ≠ 0) ∧
        (∀ z, f z = (∏ w ∈ S, (z - w) ^ analyticOrderNatAt f w) * g z) := by
  classical
  obtain ⟨R, hRIoo, hfR, hfqR⟩ :=
    exists_radius_sphere_ne_zero hf hq0 hq1 hω hf_eq hx₀ hfx₀
  have hqnorm0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hR_pos : 0 < R := hqnorm0.trans hRIoo.1
  have hqR_pos : 0 < ‖q‖ * R := mul_pos hqnorm0 hR_pos
  have hq2 : ‖q‖ ^ 2 < ‖q‖ := by nlinarith
  have hq3 : ‖q‖ ^ 3 < ‖q‖ ^ 2 := by nlinarith
  let A_cl : Set ℂ := closedAnnulusAt 0 (‖q‖ * R) R
  let U : Set ℂ := ball (0 : ℂ) 2 \ closedBall 0 (‖q‖ ^ 3)
  have hA_cl_U : A_cl ⊆ U := by
    intro z hz
    rw [mem_closedAnnulusAt, sub_zero] at hz
    refine ⟨mem_ball_zero_iff.mpr (hz.2.trans_lt (hRIoo.2.trans one_lt_two)), ?_⟩
    rw [mem_closedBall_zero_iff, not_le]
    have hq3_lt_qR : ‖q‖ ^ 3 < ‖q‖ * R := by nlinarith [hRIoo.1]
    exact hq3_lt_qR.trans_le hz.1
  have hU0 : U ⊆ {0}ᶜ := by
    intro z hz
    rw [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    apply hz.2
    rw [mem_closedBall_zero_iff, norm_zero]
    exact pow_nonneg (norm_nonneg q) 3
  have hU_pre : IsPreconnected U :=
    TauCeti.Complex.isPreconnected_ball_diff_closedBall (pow_nonneg (norm_nonneg q) 3) 2
  obtain ⟨m, hm1, hm2⟩ := exists_zpow_mul_mem_Ioc hq0 hq1 one_pos hx₀
  rw [mul_one] at hm1
  let x₁ : ℂ := q ^ m * x₀
  have hx₁U : x₁ ∈ U := ⟨mem_ball_zero_iff.mpr (hm2.trans_lt one_lt_two),
    by rw [mem_closedBall_zero_iff, not_le]; exact (hq3.trans hq2).trans hm1⟩
  have hfx₁ : f x₁ ≠ 0 := ne_zero_of_quasiPeriodic hq0 hω hf_eq hx₀ hfx₀ m
  have hfin : {z ∈ A_cl | f z = 0}.Finite :=
    AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact (hf.mono hU0) hU_pre hx₁U hfx₁
      (isCompact_closedAnnulusAt 0 (‖q‖ * R) R) hA_cl_U
  let S : Finset ℂ := hfin.toFinset
  have hS_mem : ∀ w, w ∈ S ↔ w ∈ A_cl ∧ f w = 0 := fun w ↦ hfin.mem_toFinset
  have hS_open : ∀ w ∈ S, w ∈ openAnnulusAt 0 (‖q‖ * R) R := by
    intro w hw
    obtain ⟨hw_cl, hfw⟩ := (hS_mem w).mp hw
    rw [mem_closedAnnulusAt, sub_zero] at hw_cl
    rw [mem_openAnnulusAt, sub_zero]
    refine ⟨lt_of_le_of_ne hw_cl.1 ?_, lt_of_le_of_ne hw_cl.2 ?_⟩
    · intro heq
      exact hfqR w (mem_sphere_zero_iff_norm.mpr heq.symm) hfw
    · intro heq
      exact hfR w (mem_sphere_zero_iff_norm.mpr heq) hfw
  let k : ℂ → ℕ := fun w ↦ analyticOrderNatAt f w
  have hk_top : ∀ w ∈ U, analyticOrderAt f w ≠ ⊤ := fun w hw ↦
    (hf.mono hU0).analyticOrderAt_ne_top_of_isPreconnected hU_pre hx₁U hw
      (by simp [analyticOrderAt_eq_zero.mpr (.inr hfx₁)])
  have hk_eq : ∀ w ∈ U, (k w : ℕ∞) = analyticOrderAt f w := fun w hw ↦
    Nat.cast_analyticOrderNatAt (hk_top w hw)
  obtain ⟨g, hgU, hg_eq⟩ := AnalyticOnNhd.exists_eq_prod_pow_smul (hf.mono hU0) S k
    (fun w hw ↦ (hk_eq w (hA_cl_U ((hS_mem w).mp hw).1)).le)
  have hg_ne : ∀ z ∈ A_cl, g z ≠ 0 := by
    intro z hz hgz
    by_cases hzS : z ∈ S
    · have hzU : z ∈ U := hA_cl_U hz
      have hfA : AnalyticAt ℂ f z := hf z (hU0 hzU)
      have hgA : AnalyticAt ℂ g z := hgU z hzU
      have hg_ord_pos : (1 : ℕ∞) ≤ analyticOrderAt g z := by
        have hg_ne0 : analyticOrderAt g z ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hgA, hgz⟩
        exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hg_ne0)
      have hP_ord : analyticOrderAt (fun u : ℂ ↦ ∏ w ∈ S, (u - w) ^ k w) z = k z := by
        have hfn : (fun u : ℂ ↦ ∏ w ∈ S, (u - w) ^ k w) =
            (fun u : ℂ ↦ (u - z) ^ k z) * (fun u : ℂ ↦ ∏ w ∈ S.erase z, (u - w) ^ k w) := by
          funext u
          exact (Finset.mul_prod_erase S (fun w ↦ (u - w) ^ k w) hzS).symm
        have h1 : AnalyticAt ℂ (fun u : ℂ ↦ (u - z) ^ k z) z :=
          (analyticAt_id.sub analyticAt_const).pow (k z)
        have h2 : AnalyticAt ℂ (fun u : ℂ ↦ ∏ w ∈ S.erase z, (u - w) ^ k w) z :=
          analyticAt_finsetProd_linear z
        have h2_ne : (∏ w ∈ S.erase z, (z - w) ^ k w) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun w hw ↦
            pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm)
        have ho2 : analyticOrderAt (fun u : ℂ ↦ ∏ w ∈ S.erase z, (u - w) ^ k w) z = 0 :=
          analyticOrderAt_eq_zero.mpr (.inr h2_ne)
        have ho1 : analyticOrderAt (fun u : ℂ ↦ (u - z) ^ k z) z = k z := by
          have hp_eq : (fun u : ℂ ↦ (u - z) ^ k z) = ((id - fun _ : ℂ ↦ z) ^ k z) := rfl
          have ho_lin : analyticOrderAt (id - fun _ : ℂ ↦ z) z = 1 :=
            analyticOrderAt_id_sub_const_self
          rw [hp_eq, analyticOrderAt_pow (analyticAt_id.sub analyticAt_const), ho_lin]
          simp
        rw [hfn, analyticOrderAt_mul h1 h2, ho1, ho2, add_zero]
      have hfeq : f = (fun u : ℂ ↦ ∏ w ∈ S, (u - w) ^ k w) * g := funext fun u ↦ by
        simpa [smul_eq_mul] using hg_eq u
      have hPA : AnalyticAt ℂ (fun u : ℂ ↦ ∏ w ∈ S, (u - w) ^ k w) z :=
        analyticAt_finsetProd_linear z
      have hord := congrArg (fun φ ↦ analyticOrderAt φ z) hfeq
      rw [analyticOrderAt_mul hPA hgA, hP_ord, ← hk_eq z hzU] at hord
      have hle : (k z : ℕ∞) + 1 ≤ (k z : ℕ∞) := by
        calc (k z : ℕ∞) + 1 ≤ (k z : ℕ∞) + analyticOrderAt g z := add_le_add_right hg_ord_pos _
          _ = (k z : ℕ∞) := hord.symm
      have hne_top : (k z : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top _
      have h10 : (1 : ℕ∞) ≤ 0 := (ENat.add_le_add_iff_left hne_top).mp (by simpa using hle)
      exact absurd h10 (by simp)
    · have hfz_ne : f z ≠ 0 := fun hfz ↦ hzS ((hS_mem z).mpr ⟨hz, hfz⟩)
      have := hg_eq z
      rw [hgz, smul_zero] at this
      exact hfz_ne this
  have hsum_k : (∑ w ∈ S, k w) = N := by
    have hdiff1 := circleIntegral_logDeriv_quasiPeriodic hf hq0 hω hf_eq hR_pos hfqR
    have hP_ne_R : ∀ z ∈ sphere (0 : ℂ) R, (∏ w ∈ S, (z - w) ^ k w) ≠ 0 := fun z hz ↦
      Finset.prod_ne_zero_iff.mpr fun w hw ↦ pow_ne_zero _ (sub_ne_zero.mpr fun hzw ↦ by
        have := hS_open w hw
        rw [← hzw, mem_openAnnulusAt, sub_zero, mem_sphere_zero_iff_norm.mp hz] at this
        exact this.2.false)
    have hP_ne_qR : ∀ z ∈ sphere (0 : ℂ) (‖q‖ * R), (∏ w ∈ S, (z - w) ^ k w) ≠ 0 := fun z hz ↦
      Finset.prod_ne_zero_iff.mpr fun w hw ↦ pow_ne_zero _ (sub_ne_zero.mpr fun hzw ↦ by
        have := hS_open w hw
        rw [← hzw, mem_openAnnulusAt, sub_zero, mem_sphere_zero_iff_norm.mp hz] at this
        exact this.1.false)
    have hlog_sphere : ∀ r ∈ ({R, ‖q‖ * R} : Set ℝ), ∀ z ∈ sphere (0 : ℂ) r,
        logDeriv f z = (∑ w ∈ S, (k w : ℂ) * (z - w)⁻¹) + logDeriv g z := by
      intro r hr z hz
      have hzA : z ∈ A_cl := by
        rcases hr with rfl | rfl
        · exact sphere_subset_closedAnnulusAt ⟨(mul_le_of_le_one_left hR_pos.le hq1.le), le_rfl⟩ hz
        · exact sphere_subset_closedAnnulusAt ⟨le_rfl, (mul_le_of_le_one_left hR_pos.le hq1.le)⟩ hz
      have hzU : z ∈ U := hA_cl_U hzA
      have hfeq : f = (fun u ↦ ∏ w ∈ S, (u - w) ^ k w) * g := funext fun u ↦ by
        simpa [smul_eq_mul] using hg_eq u
      have hPne : (∏ w ∈ S, (z - w) ^ k w) ≠ 0 := by
        rcases hr with rfl | rfl
        · exact hP_ne_R z hz
        · exact hP_ne_qR z hz
      have hz_ne : ∀ w ∈ S, z ≠ w := fun w hw hzw ↦ by
        have := hS_open w hw
        rcases hr with rfl | rfl
        · rw [← hzw, mem_openAnnulusAt, sub_zero, mem_sphere_zero_iff_norm.mp hz] at this
          exact this.2.false
        · rw [← hzw, mem_openAnnulusAt, sub_zero, mem_sphere_zero_iff_norm.mp hz] at this
          exact this.1.false
      rw [hfeq, logDeriv_mul z hPne (hg_ne z hzA) (analyticAt_finsetProd_linear z).differentiableAt
        (hgU z hzU).differentiableAt, logDeriv_finsetProd_linear hz_ne]
    have hc_logg : ContinuousOn (logDeriv g) (closedBall 0 R \ ball 0 (‖q‖ * R)) := by
      rw [← closedAnnulusAt_def]
      exact fun z hz ↦ (AnalyticAt.logDeriv (hgU z (hA_cl_U hz))
        (hg_ne z hz)).continuousAt.continuousWithinAt
    have hd_logg : ∀ z ∈ (ball (0 : ℂ) R \ closedBall 0 (‖q‖ * R)) \ ∅,
        DifferentiableAt ℂ (logDeriv g) z := by
      intro z hz
      have hz_open : z ∈ openAnnulusAt 0 (‖q‖ * R) R := by
        rw [openAnnulusAt_def]
        exact hz.1
      have hzA := openAnnulusAt_subset_closedAnnulusAt _ _ _ hz_open
      exact (AnalyticAt.logDeriv
        (hgU z (hA_cl_U hzA)) (hg_ne z hzA)).differentiableAt
    have hlogg_eq : (∮ z in C(0, R), logDeriv g z) = ∮ z in C(0, ‖q‖ * R), logDeriv g z :=
      Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hqR_pos
        (mul_le_of_le_one_left hR_pos.le hq1.le) countable_empty hc_logg hd_logg
    have h_int_R : (∮ z in C(0, R), logDeriv f z) =
        (∑ w ∈ S, (k w : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) +
          ∮ z in C(0, R), logDeriv g z := by
      have hcP : CircleIntegrable (fun z ↦ ∑ w ∈ S, (k w : ℂ) * (z - w)⁻¹) 0 R := by
        refine ContinuousOn.circleIntegrable hR_pos.le
          (continuousOn_finsetSum S fun w hw z hz ↦ ContinuousAt.continuousWithinAt ?_)
        refine ContinuousAt.mul continuousAt_const (ContinuousAt.inv₀ (by fun_prop) ?_)
        intro hzw
        have := hS_open w hw
        rw [← sub_eq_zero.mp hzw, mem_openAnnulusAt, sub_zero,
          mem_sphere_zero_iff_norm.mp hz] at this
        exact this.2.false
      have hcg : CircleIntegrable (logDeriv g) 0 R := by
        refine ContinuousOn.circleIntegrable hR_pos.le (hc_logg.mono ?_)
        rw [← closedAnnulusAt_def]
        exact sphere_subset_closedAnnulusAt ⟨(mul_le_of_le_one_left hR_pos.le hq1.le), le_rfl⟩
      rw [circleIntegral.integral_congr hR_pos.le (hlog_sphere R (Or.inl rfl)),
        circleIntegral.integral_add hcP hcg]
      congr 1
      have h_int_sum : (∮ z in C(0, R), ∑ w ∈ S, (k w : ℂ) * (z - w)⁻¹) =
          ∑ w ∈ S, ∮ z in C(0, R), (k w : ℂ) * (z - w)⁻¹ := by
        simp only [circleIntegral, Finset.smul_sum]
        refine intervalIntegral.integral_finsetSum fun w hw ↦ ?_
        refine ContinuousOn.intervalIntegrable fun θ _ ↦ ?_
        have hcm_mem : circleMap 0 R θ ∈ sphere (0 : ℂ) R := circleMap_mem_sphere 0 hR_pos.le θ
        have hne_w : circleMap 0 R θ - w ≠ 0 := sub_ne_zero.mpr fun hzw ↦ by
          have := hS_open w hw
          rw [← hzw, mem_openAnnulusAt, sub_zero, mem_sphere_zero_iff_norm.mp hcm_mem] at this
          exact this.2.false
        exact (((Complex.continuous_deriv_circleMap 0 R).continuousAt).smul
          (continuousAt_const.mul (ContinuousAt.inv₀
            (((continuous_circleMap 0 R).continuousAt).sub continuousAt_const)
            hne_w))).continuousWithinAt
      rw [h_int_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball]
      have hw_open := hS_open w hw
      rw [mem_openAnnulusAt, sub_zero] at hw_open
      exact mem_ball_zero_iff.mpr hw_open.2
    have h_int_qR : (∮ z in C(0, ‖q‖ * R), logDeriv f z) =
        ∮ z in C(0, ‖q‖ * R), logDeriv g z := by
      have hcP : CircleIntegrable (fun z ↦ ∑ w ∈ S, (k w : ℂ) * (z - w)⁻¹) 0 (‖q‖ * R) := by
        refine ContinuousOn.circleIntegrable hqR_pos.le
          (continuousOn_finsetSum S fun w hw z hz ↦ ContinuousAt.continuousWithinAt ?_)
        refine ContinuousAt.mul continuousAt_const (ContinuousAt.inv₀ (by fun_prop) ?_)
        intro hzw
        have := hS_open w hw
        rw [← sub_eq_zero.mp hzw, mem_openAnnulusAt, sub_zero,
          mem_sphere_zero_iff_norm.mp hz] at this
        exact this.1.false
      have hcg : CircleIntegrable (logDeriv g) 0 (‖q‖ * R) := by
        refine ContinuousOn.circleIntegrable hqR_pos.le (hc_logg.mono ?_)
        rw [← closedAnnulusAt_def]
        exact sphere_subset_closedAnnulusAt ⟨le_rfl, (mul_le_of_le_one_left hR_pos.le hq1.le)⟩
      rw [circleIntegral.integral_congr hqR_pos.le (hlog_sphere (‖q‖ * R) (Or.inr rfl)),
        circleIntegral.integral_add hcP hcg]
      have h0 : (∮ z in C(0, ‖q‖ * R), ∑ w ∈ S, (k w : ℂ) * (z - w)⁻¹) = 0 := by
        have h_int_sum : (∮ z in C(0, ‖q‖ * R), ∑ w ∈ S, (k w : ℂ) * (z - w)⁻¹) =
            ∑ w ∈ S, ∮ z in C(0, ‖q‖ * R), (k w : ℂ) * (z - w)⁻¹ := by
          simp only [circleIntegral, Finset.smul_sum]
          refine intervalIntegral.integral_finsetSum fun w hw ↦ ?_
          refine ContinuousOn.intervalIntegrable fun θ _ ↦ ?_
          have hcm_mem : circleMap 0 (‖q‖ * R) θ ∈ sphere (0 : ℂ) (‖q‖ * R) :=
            circleMap_mem_sphere 0 hqR_pos.le θ
          have hne_w : circleMap 0 (‖q‖ * R) θ - w ≠ 0 := sub_ne_zero.mpr fun hzw ↦ by
            have := hS_open w hw
            rw [← hzw, mem_openAnnulusAt, sub_zero, mem_sphere_zero_iff_norm.mp hcm_mem] at this
            exact this.1.false
          exact (((Complex.continuous_deriv_circleMap 0 (‖q‖ * R)).continuousAt).smul
            (continuousAt_const.mul (ContinuousAt.inv₀
              (((continuous_circleMap 0 (‖q‖ * R)).continuousAt).sub continuousAt_const)
              hne_w))).continuousWithinAt
        rw [h_int_sum]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hw_open := hS_open w hw
        rw [mem_openAnnulusAt, sub_zero] at hw_open
        rw [circleIntegral.integral_const_mul,
          TauCeti.Contour.circleIntegral_sub_inv_eq_zero_of_lt_dist hqR_pos.le
            (by simpa [dist_zero_right] using hw_open.1),
          mul_zero]
      rw [h0, zero_add]
    have hdiff2 : (∮ z in C(0, R), logDeriv f z) - ∮ z in C(0, ‖q‖ * R), logDeriv f z =
        2 * (Real.pi : ℂ) * Complex.I * ∑ w ∈ S, (k w : ℂ) := by
      rw [h_int_R, h_int_qR, hlogg_eq, add_sub_cancel_right, ← Finset.sum_mul, mul_comm]
    have heqC : ((∑ w ∈ S, k w : ℕ) : ℂ) = (N : ℂ) := by
      have h2 := mul_left_cancel₀ Complex.two_pi_I_ne_zero (hdiff2.symm.trans hdiff1)
      simpa using h2
    exact Nat.cast_injective heqC
  refine ⟨R, S, g, hRIoo, ?_,
    hsum_k, hgU, hg_ne, fun z ↦ by simpa [smul_eq_mul] using hg_eq z⟩
  intro w hw
  refine ⟨hS_open w hw, ((hS_mem w).mp hw).2, ?_⟩
  have hwU : w ∈ U := hA_cl_U ((hS_mem w).mp hw).1
  have hord0 : analyticOrderAt f w ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨hf w (hU0 hwU), ((hS_mem w).mp hw).2⟩
  rw [← hk_eq w hwU] at hord0
  exact Nat.one_le_iff_ne_zero.mpr (by simpa using hord0)

private lemma exists_fin_tuple_of_finset (s : Finset ℂ) (k : ℂ → ℕ)
    {P : ℂ → Prop} (hP : ∀ w ∈ s, P w) :
    ∃ z : Fin (∑ w ∈ s, k w) → ℂ,
      (∀ i, P (z i)) ∧ ∀ x : ℂ, (∏ i, (x - z i)) = ∏ w ∈ s, (x - w) ^ k w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let e0 : Fin (∑ w ∈ (∅ : Finset ℂ), k w) ≃ Fin 0 := finCongr Finset.sum_empty
    exact ⟨Fin.elim0 ∘ e0, fun i ↦ (e0 i).elim0, fun _ ↦ by
      rw [Finset.prod_empty, ← e0.symm.prod_comp]
      exact Fintype.prod_empty _⟩
  | insert a s ha ih =>
    obtain ⟨z', hz'P, hz'prod⟩ := ih (fun w hw ↦ hP w (Finset.mem_insert_of_mem hw))
    have hsum : (∑ w ∈ insert a s, k w) = k a + ∑ w ∈ s, k w := Finset.sum_insert ha
    let e : Fin (k a + ∑ w ∈ s, k w) ≃ Fin (∑ w ∈ insert a s, k w) := finCongr hsum.symm
    let z : Fin (∑ w ∈ insert a s, k w) → ℂ :=
      (Fin.append (fun _ : Fin (k a) ↦ a) z') ∘ e.symm
    refine ⟨z, ?_, ?_⟩
    · intro i
      dsimp only [z, Function.comp_apply]
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) (e.symm i)
      · rw [Fin.append_left]
        exact hP a (Finset.mem_insert_self a s)
      · rw [Fin.append_right]
        exact hz'P j
    · intro x
      rw [← e.prod_comp, Fin.prod_univ_add, Finset.prod_insert ha]
      congr 1
      · have hleft : ∀ j : Fin (k a), x - z (e (Fin.castAdd (∑ w ∈ s, k w) j)) = x - a := by
          intro j
          dsimp only [z, Function.comp_apply]
          rw [Equiv.symm_apply_apply, Fin.append_left]
        simp_rw [hleft, Finset.prod_const, Finset.card_fin]
      · have hright : ∀ j : Fin (∑ w ∈ s, k w),
            x - z (e (Fin.natAdd (k a) j)) = x - z' j := by
          intro j
          dsimp only [z, Function.comp_apply]
          rw [Equiv.symm_apply_apply, Fin.append_right]
        simp_rw [hright]
        exact hz'prod x

private noncomputable def qThetaQuotTail (q w x : ℂ) : ℂ :=
  (-w⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1) * (x / w))) *
    ∏' n : ℕ, (1 - q ^ (n + 1) * (x / w)⁻¹)

private lemma sub_mul_qThetaQuotTail {q w : ℂ} (hq1 : ‖q‖ < 1) (hw : w ≠ 0) (x : ℂ) :
    (x - w) * qThetaQuotTail q w x = TauCeti.qTheta q (x / w) := by
  rw [qThetaQuotTail, TauCeti.qTheta_eq_mul_tprod_mul_tprod hq1 (x / w)]
  have hfac : (x - w) * (-w⁻¹) = 1 - x / w := by
    field_simp [hw]
    ring
  calc (x - w) * (-w⁻¹ * (∏' n : ℕ, (1 - q ^ (n + 1) * (x / w))) *
          ∏' n : ℕ, (1 - q ^ (n + 1) * (x / w)⁻¹))
      = ((x - w) * (-w⁻¹)) *
          ((∏' n : ℕ, (1 - q ^ (n + 1) * (x / w))) *
            ∏' n : ℕ, (1 - q ^ (n + 1) * (x / w)⁻¹)) := by ring
    _ = _ := by rw [hfac]

private lemma differentiableOn_qThetaQuotTail {q w : ℂ} (hq1 : ‖q‖ < 1) (hw : w ≠ 0) :
    DifferentiableOn ℂ (qThetaQuotTail q w) {0}ᶜ := by
  have h1 : DifferentiableOn ℂ (fun x : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1) * (x / w))) {0}ᶜ :=
    TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_compl_singleton
      (differentiableOn_const q) (fun _ _ ↦ hq1) (differentiableOn_id.div_const w)
  have hinv : DifferentiableOn ℂ (fun x : ℂ ↦ (x / w)⁻¹) {0}ᶜ := by
    intro x hx
    have hx0 : x ≠ 0 := hx
    have hdiv : DifferentiableAt ℂ (fun y : ℂ ↦ y / w) x := differentiableAt_id.div_const w
    exact (hdiv.inv (div_ne_zero hx0 hw)).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun x : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1) * (x / w)⁻¹)) {0}ᶜ :=
    TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_compl_singleton
      (differentiableOn_const q) (fun _ _ ↦ hq1) hinv
  exact ((differentiableOn_const (-w⁻¹)).mul h1).mul h2

private lemma qThetaQuotTail_ne_zero_of_qTheta_ne_zero {q w x : ℂ} (hq1 : ‖q‖ < 1) (hw : w ≠ 0)
    (h : TauCeti.qTheta q (x / w) ≠ 0) : qThetaQuotTail q w x ≠ 0 := by
  intro h0
  rw [← sub_mul_qThetaQuotTail hq1 hw x, h0, mul_zero] at h
  exact h rfl

private lemma qThetaQuotTail_self_ne_zero {q w : ℂ} (hq1 : ‖q‖ < 1) (hw : w ≠ 0) :
    qThetaQuotTail q w w ≠ 0 := by
  rw [qThetaQuotTail, div_self hw, inv_one]
  simp only [mul_one]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hw))
    (TauCeti.tprod_one_sub_pow_ne_zero hq1)) (TauCeti.tprod_one_sub_pow_ne_zero hq1)

private lemma prod_qTheta_qShift {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {N : ℕ} {z : Fin N → ℂ} (hz0 : ∀ k, z k ≠ 0) {x : ℂ} (hx0 : x ≠ 0) :
    (∏ k : Fin N, TauCeti.qTheta q ((q * x) / z k)) =
      ((-x)⁻¹ ^ N * (∏ k : Fin N, z k)) * ∏ k : Fin N, TauCeti.qTheta q (x / z k) := by
  have hterm : ∀ k : Fin N,
      TauCeti.qTheta q ((q * x) / z k) = (-x⁻¹ * z k) * TauCeti.qTheta q (x / z k) := by
    intro k
    rw [show (q * x) / z k = q * (x / z k) by ring,
      TauCeti.qTheta_mul_left hq1 hq0 (div_ne_zero hx0 (hz0 k)), inv_div]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hneg : (-x)⁻¹ ^ N = (-x⁻¹) ^ N := by
    congr 1
    exact inv_neg
  rw [hneg]

/-- **Multiplicative Jacobi theta-function factorization on $\mathbb{C}^\times$**:
for $0 < \lVert q \rVert < 1$, $\omega \ne 0$, and $1 \le N$, every holomorphic function
$f : \mathbb{C}^\times \to \mathbb{C}$ not identically zero satisfying
$f(x) = \omega (-x)^N f(q x)$ factors as
\[
  f(x) = \Theta_0 \prod_{k=1}^N (x / z_k; q)_\infty (q z_k / x; q)_\infty,
  \qquad \prod_{k=1}^N z_k = \omega^{-1},
\]
with $\Theta_0 \ne 0$ and $z_k \ne 0$. -/
theorem exists_eq_const_mul_prod_qTheta {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {0}ᶜ)
    {q ω : ℂ} {N : ℕ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (hN : 1 ≤ N)
    (hf_eq : ∀ x : ℂ, x ≠ 0 → f x = ω * (-x) ^ N * f (q * x))
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hfx₀ : f x₀ ≠ 0) :
    ∃ (Θ₀ : ℂ) (z : Fin N → ℂ),
      Θ₀ ≠ 0 ∧ (∀ k, z k ≠ 0) ∧ (∏ k, z k) = ω⁻¹ ∧
        ∀ x : ℂ, x ≠ 0 → f x = Θ₀ * ∏ k, TauCeti.qTheta q (x / z k) := by
  classical
  obtain ⟨R, S, g, hRIoo, hS_prop, hsum_k, hgU, hg_ne, hfg_eq⟩ :=
    prod_sub_zpow_factorization_data hf hq0 hq1 hω hf_eq hx₀ hfx₀
  have hqnorm0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hR_pos : 0 < R := hqnorm0.trans hRIoo.1
  have hqR_pos : 0 < ‖q‖ * R := mul_pos hqnorm0 hR_pos
  obtain ⟨z_raw, hz_raw_open, hz_raw_prod⟩ := exists_fin_tuple_of_finset S
    (fun w ↦ analyticOrderNatAt f w) (fun w hw ↦ (hS_prop w hw).1)
  let eN : Fin (∑ w ∈ S, analyticOrderNatAt f w) ≃ Fin N := finCongr hsum_k
  let z₀ : Fin N → ℂ := z_raw ∘ eN.symm
  have hz₀_open : ∀ i : Fin N, z₀ i ∈ openAnnulusAt 0 (‖q‖ * R) R := fun i ↦
    hz_raw_open (eN.symm i)
  have hz₀_ne : ∀ i : Fin N, z₀ i ≠ 0 := by
    intro i
    have hi := hz₀_open i
    rw [mem_openAnnulusAt, sub_zero] at hi
    exact norm_pos_iff.mp (hqR_pos.trans hi.1)
  have hz₀_prod : ∀ x : ℂ,
      (∏ i : Fin N, (x - z₀ i)) = ∏ w ∈ S, (x - w) ^ analyticOrderNatAt f w := by
    intro x
    rw [← eN.prod_comp]
    exact hz_raw_prod x
  have hFinN : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let M₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ ‖q‖ * ‖z₀ i‖)
  have hM₁_lt : M₁ < ‖q‖ * R := by
    rw [Finset.sup'_lt_iff]
    intro i _
    have hi := hz₀_open i
    rw [mem_openAnnulusAt, sub_zero] at hi
    exact mul_lt_mul_of_pos_left hi.2 hqnorm0
  let r₁ : ℝ := max (max (‖q‖ ^ 3) ((‖q‖ ^ 2 * R + ‖q‖ * R) / 2)) ((M₁ + ‖q‖ * R) / 2)
  have hr₁_pos : 0 < r₁ :=
    (pow_pos hqnorm0 3).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hr₁_lt_qR : r₁ < ‖q‖ * R := by
    refine max_lt (max_lt ?_ (by nlinarith [hRIoo.1])) (by linarith)
    calc ‖q‖ ^ 3 = ‖q‖ * ‖q‖ ^ 2 := by ring
      _ < ‖q‖ * ‖q‖ := mul_lt_mul_of_pos_left (by nlinarith) hqnorm0
      _ < ‖q‖ * R := mul_lt_mul_of_pos_left hRIoo.1 hqnorm0
  have hqR_lt_r₁_div_q : ‖q‖ * R < r₁ / ‖q‖ := by
    rw [lt_div_iff₀ hqnorm0]
    have h1 : ‖q‖ ^ 2 * R < (‖q‖ ^ 2 * R + ‖q‖ * R) / 2 := by nlinarith [hRIoo.1]
    have h2 : (‖q‖ ^ 2 * R + ‖q‖ * R) / 2 ≤ r₁ :=
      (le_max_right _ _).trans (le_max_left _ _)
    nlinarith
  have hr₁_gt_qz : ∀ i : Fin N, ‖q‖ * ‖z₀ i‖ < r₁ := by
    intro i
    have hle : ‖q‖ * ‖z₀ i‖ ≤ M₁ :=
      Finset.le_sup' (fun j : Fin N ↦ ‖q‖ * ‖z₀ j‖) (Finset.mem_univ i)
    have hlt : M₁ < (M₁ + ‖q‖ * R) / 2 := by linarith
    exact (hle.trans_lt hlt).trans_le (le_max_right _ _)
  let m₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ ‖z₀ i‖ / ‖q‖)
  have hm₂_gt : R < m₂ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    have hi := hz₀_open i
    rw [mem_openAnnulusAt, sub_zero] at hi
    exact (lt_div_iff₀ hqnorm0).mpr (by linarith)
  let r₂ : ℝ := min 2 ((R + m₂) / 2)
  have hr₂_gt_R : R < r₂ := lt_min (hRIoo.2.trans one_lt_two) (by linarith)
  have hr₂_le_2 : r₂ ≤ 2 := min_le_left _ _
  have hr₂_lt_zq : ∀ i : Fin N, ‖q‖ * r₂ < ‖z₀ i‖ := by
    intro i
    have hle : m₂ ≤ ‖z₀ i‖ / ‖q‖ :=
      Finset.inf'_le (fun j : Fin N ↦ ‖z₀ j‖ / ‖q‖) (Finset.mem_univ i)
    have hlt : (R + m₂) / 2 < m₂ := by linarith
    have hr₂_lt : r₂ < ‖z₀ i‖ / ‖q‖ := ((min_le_right _ _).trans_lt hlt).trans_le hle
    have hmul := (lt_div_iff₀ hqnorm0).mp hr₂_lt
    linarith
  let A_cl : Set ℂ := closedAnnulusAt 0 (‖q‖ * R) R
  let V : Set ℂ := openAnnulusAt 0 r₁ r₂
  let U : Set ℂ := ball (0 : ℂ) 2 \ closedBall 0 (‖q‖ ^ 3)
  have hAcl_V : A_cl ⊆ V := by
    intro x hx
    rw [mem_closedAnnulusAt, sub_zero] at hx
    rw [mem_openAnnulusAt, sub_zero]
    exact ⟨hr₁_lt_qR.trans_le hx.1, hx.2.trans_lt hr₂_gt_R⟩
  have hV_U : V ⊆ U := by
    intro x hx
    rw [mem_openAnnulusAt, sub_zero] at hx
    refine ⟨mem_ball_zero_iff.mpr (hx.2.trans_le hr₂_le_2), ?_⟩
    rw [mem_closedBall_zero_iff, not_le]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx.1
  have hV0 : V ⊆ {0}ᶜ := fun x hx ↦ by
    rw [mem_openAnnulusAt, sub_zero] at hx
    exact norm_pos_iff.mp (hr₁_pos.trans hx.1)
  have hqTheta_V_iff : ∀ x ∈ V, ∀ i : Fin N, TauCeti.qTheta q (x / z₀ i) = 0 ↔ x = z₀ i := by
    intro x hx i
    have hx0 : x ≠ 0 := hV0 hx
    rw [TauCeti.qTheta_eq_zero_iff hq1 hq0]
    constructor
    · rintro ⟨m, hm⟩
      have hxm : x = q ^ m * z₀ i := by
        calc x = (x / z₀ i) * z₀ i := (div_mul_cancel₀ x (hz₀_ne i)).symm
          _ = q ^ m * z₀ i := by rw [hm]
      rw [mem_openAnnulusAt, sub_zero] at hx
      by_cases hm0 : m = 0
      · subst hm0; simp [hxm]
      · exfalso
        rcases lt_or_gt_of_ne hm0 with hneg | hpos
        · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m - 1 by omega)
          have hle1 : ‖q‖ ^ (-m - 1) ≤ 1 := by
            rw [hd, zpow_natCast]
            exact pow_le_one₀ hqnorm0.le hq1.le
          have hpow : ‖q‖ ^ (-m) ≤ ‖q‖ := by
            calc ‖q‖ ^ (-m) = ‖q‖ * ‖q‖ ^ (-m - 1) := by
                  rw [← zpow_one_add₀ hqnorm0.ne']
                  congr 1
                  omega
              _ ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left hle1 hqnorm0.le
              _ = ‖q‖ := mul_one _
          have hzi : ‖z₀ i‖ = ‖q‖ ^ (-m) * ‖x‖ := by
            rw [hxm, norm_mul, norm_zpow, zpow_neg]
            field_simp [zpow_ne_zero m hqnorm0.ne']
          have h1 : ‖z₀ i‖ ≤ ‖q‖ * r₂ := by
            calc ‖z₀ i‖ = ‖q‖ ^ (-m) * ‖x‖ := hzi
              _ ≤ ‖q‖ * ‖x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg x)
              _ ≤ ‖q‖ * r₂ := mul_le_mul_of_nonneg_left hx.2.le hqnorm0.le
          linarith [hr₂_lt_zq i]
        · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 1 by omega)
          have hle1 : ‖q‖ ^ (m - 1) ≤ 1 := by
            rw [hd, zpow_natCast]
            exact pow_le_one₀ hqnorm0.le hq1.le
          have hpow : ‖q‖ ^ m ≤ ‖q‖ := by
            calc ‖q‖ ^ m = ‖q‖ * ‖q‖ ^ (m - 1) := by
                  rw [← zpow_one_add₀ hqnorm0.ne']
                  congr 1
                  omega
              _ ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left hle1 hqnorm0.le
              _ = ‖q‖ := mul_one _
          have h1 : ‖x‖ ≤ ‖q‖ * ‖z₀ i‖ := by
            rw [hxm, norm_mul, norm_zpow]
            exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          linarith [hr₁_gt_qz i]
    · rintro rfl
      refine ⟨0, ?_⟩
      simp [div_self (hz₀_ne i)]
  let D : ℂ → ℂ := fun x ↦ ∏ i : Fin N, qThetaQuotTail q (z₀ i) x
  have hD_diff : DifferentiableOn ℂ D {0}ᶜ := by
    have hD_eq : D = ∏ i ∈ Finset.univ, qThetaQuotTail q (z₀ i) := by
      ext x
      simp [D]
    rw [hD_eq]
    exact DifferentiableOn.finsetProd fun i _ ↦ differentiableOn_qThetaQuotTail hq1 (hz₀_ne i)
  have hD_ne_V : ∀ x ∈ V, D x ≠ 0 := by
    intro x hx
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases hxi : x = z₀ i
    · subst hxi
      exact qThetaQuotTail_self_ne_zero hq1 (hz₀_ne i)
    · exact qThetaQuotTail_ne_zero_of_qTheta_ne_zero hq1 (hz₀_ne i)
        (mt (hqTheta_V_iff x hx i).mp hxi)
  have hRθ_eq_D : ∀ x : ℂ,
      (∏ i : Fin N, TauCeti.qTheta q (x / z₀ i)) = (∏ i : Fin N, (x - z₀ i)) * D x := by
    intro x
    dsimp only [D]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (sub_mul_qThetaQuotTail hq1 (hz₀_ne i) x).symm
  let h₀ : ℂ → ℂ := fun x ↦ g x / D x
  have hh₀_ana : AnalyticOnNhd ℂ h₀ V := by
    intro x hx
    have hgA : AnalyticAt ℂ g x := hgU x (hV_U hx)
    have hDA : AnalyticAt ℂ D x :=
      DifferentiableOn.analyticAt hD_diff (isOpen_compl_singleton.mem_nhds (hV0 hx))
    exact hgA.div hDA (hD_ne_V x hx)
  have hh₀_ne_Acl : ∀ x ∈ A_cl, h₀ x ≠ 0 := fun x hx ↦
    div_ne_zero (hg_ne x hx) (hD_ne_V x (hAcl_V hx))
  have hf_eq_h₀ : ∀ x ∈ V, f x = h₀ x * ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i) := by
    intro x hx
    rw [hfg_eq x, ← hz₀_prod x, hRθ_eq_D x]
    dsimp only [h₀]
    field_simp [hD_ne_V x hx]
  let c : ℂ := ω * ∏ i : Fin N, z₀ i
  have hc_ne : c ≠ 0 := mul_ne_zero hω (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz₀_ne i)
  let W : Set ℂ := openAnnulusAt 0 (r₁ / ‖q‖) r₂
  have hr₁q_lt_R : r₁ / ‖q‖ < R := by
    rw [div_lt_iff₀ hqnorm0]
    linarith
  have hW_sub_V : W ⊆ V := by
    intro w hw
    rw [mem_openAnnulusAt, sub_zero] at hw ⊢
    have hr₁_lt : r₁ < r₁ / ‖q‖ := (lt_div_iff₀ hqnorm0).mpr (by nlinarith)
    exact ⟨hr₁_lt.trans hw.1, hw.2⟩
  have hqW_sub_V : ∀ w ∈ W, q * w ∈ V := by
    intro w hw
    rw [mem_openAnnulusAt, sub_zero] at hw ⊢
    rw [norm_mul]
    refine ⟨?_, ?_⟩
    · have := (div_lt_iff₀ hqnorm0).mp hw.1
      linarith
    · exact (mul_lt_mul_of_pos_left hw.2 hqnorm0).trans (by nlinarith [hr₂_gt_R, hRIoo.2])
  have hh₀_shift : ∀ w ∈ W, h₀ w = c * h₀ (q * w) := by
    have hW_pre : IsPreconnected W := by
      dsimp only [W]
      rw [openAnnulusAt_def]
      exact TauCeti.Complex.isPreconnected_ball_diff_closedBall
        (div_nonneg hr₁_pos.le hqnorm0.le) r₂
    let w₀ : ℂ := R
    have hw₀W : w₀ ∈ W := by
      rw [mem_openAnnulusAt, sub_zero]
      have hnormR : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hR_pos]
      rw [hnormR]
      exact ⟨hr₁q_lt_R, hr₂_gt_R⟩
    have h_eqOn : Set.EqOn h₀ (fun w ↦ c * h₀ (q * w)) W := by
      refine hh₀_ana.mono hW_sub_V |>.eqOn_of_preconnected_of_frequently_eq
        (fun w hw ↦ (analyticAt_const.mul ((hh₀_ana (q * w) (hqW_sub_V w hw)).comp
          (analyticAt_const.mul analyticAt_id)))) hW_pre hw₀W ?_
      rw [frequently_nhdsWithin_iff]
      have hW_open : IsOpen W := by
        dsimp only [W]
        rw [openAnnulusAt_def]
        exact isOpen_ball.sdiff isClosed_closedBall
      have hfin_zeros : IsClosed ((⋃ i : Fin N, ({z₀ i} : Set ℂ))) :=
        isClosed_iUnion_of_finite fun _ ↦ isClosed_singleton
      have hw₀_not_zero : w₀ ∉ ⋃ i : Fin N, ({z₀ i} : Set ℂ) := by
        simp only [mem_iUnion, mem_singleton_iff, not_exists]
        intro i heq
        have hi := hz₀_open i
        rw [← heq, mem_openAnnulusAt, sub_zero] at hi
        have hnormR : ‖w₀‖ = R := by
          dsimp only [w₀]
          simp [abs_of_pos hR_pos]
        linarith [hi.2]
      have h_ev : ∀ᶠ w in 𝓝[≠] w₀, h₀ w = c * h₀ (q * w) := by
        filter_upwards [nhdsWithin_le_nhds ((hW_open.sdiff hfin_zeros).mem_nhds
          ⟨hw₀W, hw₀_not_zero⟩)] with w ⟨hwW, hw_nz⟩
        have hw0 : w ≠ 0 := hV0 (hW_sub_V hwW)
        have hRθ_ne : (∏ i : Fin N, TauCeti.qTheta q (w / z₀ i)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
          have hwi := (hqTheta_V_iff w (hW_sub_V hwW) i).mp h0
          exact hw_nz (mem_iUnion.mpr ⟨i, hwi⟩)
        have h1 := hf_eq w hw0
        rw [hf_eq_h₀ w (hW_sub_V hwW), hf_eq_h₀ (q * w) (hqW_sub_V w hwW),
          prod_qTheta_qShift hq0 hq1 hz₀_ne hw0] at h1
        have h_alg : h₀ w * (∏ i : Fin N, TauCeti.qTheta q (w / z₀ i)) =
            (c * h₀ (q * w)) * ∏ i : Fin N, TauCeti.qTheta q (w / z₀ i) := by
          have hnegN : (-w) ^ N * (-w)⁻¹ ^ N = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (neg_ne_zero.mpr hw0), one_pow]
          calc h₀ w * (∏ i : Fin N, TauCeti.qTheta q (w / z₀ i))
              = ω * (-w) ^ N * (h₀ (q * w) *
                  ((-w)⁻¹ ^ N * (∏ i : Fin N, z₀ i) *
                    ∏ i : Fin N, TauCeti.qTheta q (w / z₀ i))) := h1
            _ = (ω * ∏ i : Fin N, z₀ i) * ((-w) ^ N * (-w)⁻¹ ^ N) * h₀ (q * w) *
                  ∏ i : Fin N, TauCeti.qTheta q (w / z₀ i) := by ring
            _ = (c * h₀ (q * w)) * ∏ i : Fin N, TauCeti.qTheta q (w / z₀ i) := by
                  rw [hnegN]; dsimp only [c]; ring
        exact mul_right_cancel₀ hRθ_ne h_alg
      exact frequently_nhdsWithin_iff.mp h_ev.frequently
    exact fun w hw ↦ h_eqOn hw
  let m_of : ∀ x : ℂ, x ≠ 0 → ℤ := fun x hx ↦
    Classical.choose (exists_zpow_mul_mem_Ioc hq0 hq1 hR_pos hx)
  have hm_of_spec : ∀ {x : ℂ} (hx : x ≠ 0),
      ‖q‖ * R < ‖q ^ m_of x hx * x‖ ∧ ‖q ^ m_of x hx * x‖ ≤ R := fun hx ↦
    Classical.choose_spec (exists_zpow_mul_mem_Ioc hq0 hq1 hR_pos hx)
  let H : ℂ → ℂ := fun x ↦ if hx : x = 0 then 0 else c ^ m_of x hx * h₀ (q ^ m_of x hx * x)
  have hH_eq_of_Ioc : ∀ {x : ℂ} (hx : x ≠ 0) {k : ℤ},
      ‖q‖ * R < ‖q ^ k * x‖ → ‖q ^ k * x‖ ≤ R → H x = c ^ k * h₀ (q ^ k * x) := by
    intro x hx k hk1 hk2
    have heq := zpow_mul_mem_Ioc_unique hq0 hq1 hx (hm_of_spec hx) ⟨hk1, hk2⟩
    dsimp only [H]
    rw [dite_eq_right fun h ↦ absurd h hx, heq]
  have hH_diff : DifferentiableOn ℂ H {0}ᶜ := by
    intro y hy
    have hy0 : y ≠ 0 := hy
    let k : ℤ := m_of y hy0
    have hk_spec := hm_of_spec hy0
    rcases hk_spec.2.lt_or_eq with hk_lt | hk_eq
    · have hopen_A : IsOpen (openAnnulusAt 0 (‖q‖ * R) R) := by
        rw [openAnnulusAt_def]
        exact isOpen_ball.sdiff isClosed_closedBall
      have hcont : Continuous fun x : ℂ ↦ q ^ k * x := continuous_const.mul continuous_id
      have hmem : y ∈ (fun x ↦ q ^ k * x) ⁻¹' openAnnulusAt 0 (‖q‖ * R) R := by
        rw [mem_preimage, mem_openAnnulusAt, sub_zero]
        exact ⟨hk_spec.1, hk_lt⟩
      have hnhds : (fun x ↦ q ^ k * x) ⁻¹' openAnnulusAt 0 (‖q‖ * R) R ∈ 𝓝 y :=
        (hopen_A.preimage hcont).mem_nhds hmem
      have hev : H =ᶠ[𝓝 y] fun x ↦ c ^ k * h₀ (q ^ k * x) := by
        filter_upwards [hnhds, isOpen_compl_singleton.mem_nhds hy0] with x hx hx0
        rw [mem_preimage, mem_openAnnulusAt, sub_zero] at hx
        exact hH_eq_of_Ioc hx0 hx.1 hx.2.le
      have hana : AnalyticAt ℂ (fun x ↦ c ^ k * h₀ (q ^ k * x)) y :=
        analyticAt_const.mul ((hh₀_ana (q ^ k * y)
          (hAcl_V (mem_closedAnnulusAt.mpr ⟨by rw [sub_zero]; exact hk_spec.1.le,
            by rw [sub_zero]; exact hk_lt.le⟩))).comp (analyticAt_const.mul analyticAt_id))
      exact (hana.congr hev.symm).differentiableAt.differentiableWithinAt
    · have hk_eq' : ‖q ^ k * y‖ = R := hk_eq
      have hopen_W : IsOpen W := by
        dsimp only [W]
        rw [openAnnulusAt_def]
        exact isOpen_ball.sdiff isClosed_closedBall
      have hopen_V0 : IsOpen (openAnnulusAt 0 r₁ R) := by
        rw [openAnnulusAt_def]
        exact isOpen_ball.sdiff isClosed_closedBall
      have hmem1 : y ∈ (fun x ↦ q ^ k * x) ⁻¹' W := by
        rw [mem_preimage, mem_openAnnulusAt, sub_zero, hk_eq']
        exact ⟨hr₁q_lt_R, hr₂_gt_R⟩
      have hmem2 : y ∈ (fun x ↦ q ^ (k + 1) * x) ⁻¹' openAnnulusAt 0 r₁ R := by
        rw [mem_preimage, mem_openAnnulusAt, sub_zero]
        have hnorm_eq : ‖q ^ (k + 1) * y‖ = ‖q‖ * ‖q ^ k * y‖ := by
          rw [zpow_add_one₀ hq0]
          calc ‖q ^ k * q * y‖ = ‖q * (q ^ k * y)‖ := by ring_nf
            _ = ‖q‖ * ‖q ^ k * y‖ := norm_mul _ _
        rw [hnorm_eq, hk_eq']
        exact ⟨hr₁_lt_qR, by nlinarith [hRIoo.2]⟩
      have hev : H =ᶠ[𝓝 y] fun x ↦ c ^ k * h₀ (q ^ k * x) := by
        filter_upwards [(hopen_W.preimage (continuous_const.mul continuous_id)).mem_nhds hmem1,
          (hopen_V0.preimage (continuous_const.mul continuous_id)).mem_nhds hmem2,
          isOpen_compl_singleton.mem_nhds hy0] with x hxW hxV0 hx0
        rw [mem_preimage, mem_openAnnulusAt, sub_zero] at hxW hxV0
        by_cases hgt : ‖q‖ * R < ‖q ^ (k + 1) * x‖
        · rw [hH_eq_of_Ioc hx0 hgt hxV0.2.le, hh₀_shift (q ^ k * x) (by
            rw [mem_openAnnulusAt, sub_zero]; exact hxW),
            show q * (q ^ k * x) = q ^ (k + 1) * x by
              rw [← mul_assoc, ← zpow_one_add₀ hq0, add_comm],
            zpow_add_one₀ hc_ne]
          ring
        · push Not at hgt
          have hlo : ‖q‖ * R < ‖q ^ k * x‖ := hqR_lt_r₁_div_q.trans hxW.1
          have hhi : ‖q ^ k * x‖ ≤ R := by
            have h1 : ‖q‖ * ‖q ^ k * x‖ ≤ ‖q‖ * R := by
              calc ‖q‖ * ‖q ^ k * x‖ = ‖q * (q ^ k * x)‖ := (norm_mul _ _).symm
                _ = ‖q ^ (k + 1) * x‖ := by
                      rw [← mul_assoc, ← zpow_one_add₀ hq0, add_comm]
                _ ≤ ‖q‖ * R := hgt
            exact (mul_le_mul_iff_of_pos_left hqnorm0).mp h1
          exact hH_eq_of_Ioc hx0 hlo hhi
      have hana : AnalyticAt ℂ (fun x ↦ c ^ k * h₀ (q ^ k * x)) y :=
        analyticAt_const.mul ((hh₀_ana (q ^ k * y)
          (hW_sub_V (by
            rw [mem_openAnnulusAt, sub_zero, hk_eq']
            exact ⟨hr₁q_lt_R, hr₂_gt_R⟩))).comp
          (analyticAt_const.mul analyticAt_id))
      exact (hana.congr hev.symm).differentiableAt.differentiableWithinAt
  have hH_ne : ∀ x : ℂ, x ≠ 0 → H x ≠ 0 := by
    intro x hx
    dsimp only [H]
    rw [dite_eq_right fun h ↦ absurd h hx]
    have hspec := hm_of_spec hx
    exact mul_ne_zero (zpow_ne_zero _ hc_ne)
      (hh₀_ne_Acl _ (mem_closedAnnulusAt.mpr ⟨by rw [sub_zero]; exact hspec.1.le,
        by rw [sub_zero]; exact hspec.2⟩))
  have hH_shift : ∀ x : ℂ, x ≠ 0 → H x = c * H (q * x) := by
    intro x hx
    have hqx : q * x ≠ 0 := mul_ne_zero hq0 hx
    let k : ℤ := m_of (q * x) hqx
    have hk_spec := hm_of_spec hqx
    have hshift_eq : q ^ (k + 1) * x = q ^ k * (q * x) := by
      rw [zpow_add_one₀ hq0]
      ring
    have hH1 : H x = c ^ (k + 1) * h₀ (q ^ (k + 1) * x) :=
      hH_eq_of_Ioc hx (hshift_eq ▸ hk_spec.1) (hshift_eq ▸ hk_spec.2)
    have hH2 : H (q * x) = c ^ k * h₀ (q ^ k * (q * x)) :=
      dite_eq_right fun h ↦ absurd h hqx
    rw [hH1, hH2, hshift_eq, zpow_add_one₀ hc_ne]
    ring
  have hf_eq_H : ∀ x : ℂ, x ≠ 0 → f x = H x * ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i) := by
    intro x hx
    have hstep : ∀ m : ℤ,
        (f x * ∏ i : Fin N, TauCeti.qTheta q ((q ^ m * x) / z₀ i) =
          c ^ m * f (q ^ m * x) * ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i)) ↔
        (f x * ∏ i : Fin N, TauCeti.qTheta q ((q ^ (m + 1) * x) / z₀ i) =
          c ^ (m + 1) * f (q ^ (m + 1) * x) * ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i)) := by
      intro m
      have hmx : q ^ m * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx
      have hqmx_eq : q * (q ^ m * x) = q ^ (m + 1) * x := by
        rw [← mul_assoc, ← zpow_one_add₀ hq0, add_comm]
      have h1 := hf_eq _ hmx
      rw [hqmx_eq] at h1
      have hp := prod_qTheta_qShift hq0 hq1 hz₀_ne hmx
      rw [hqmx_eq] at hp
      have hnegN : (-(q ^ m * x)) ^ N * (-(q ^ m * x))⁻¹ ^ N = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (neg_ne_zero.mpr hmx), one_pow]
      have hfac_ne : (-(q ^ m * x))⁻¹ ^ N * ∏ i : Fin N, z₀ i ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (inv_ne_zero (neg_ne_zero.mpr hmx)))
          (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz₀_ne i)
      constructor
      · intro hm
        rw [hp]
        have hstep1 : ((-(q ^ m * x))⁻¹ ^ N * ∏ i : Fin N, z₀ i) *
              (f x * ∏ i : Fin N, TauCeti.qTheta q ((q ^ m * x) / z₀ i)) =
            ((-(q ^ m * x))⁻¹ ^ N * ∏ i : Fin N, z₀ i) *
              (c ^ m * (ω * (-(q ^ m * x)) ^ N * f (q ^ (m + 1) * x)) *
                ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i)) := by
          rw [hm, h1]
        have hstep2 : ((-(q ^ m * x))⁻¹ ^ N * ∏ i : Fin N, z₀ i) *
              (c ^ m * (ω * (-(q ^ m * x)) ^ N * f (q ^ (m + 1) * x)) *
                ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i)) =
            c ^ (m + 1) * f (q ^ (m + 1) * x) * ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i) := by
          rw [zpow_add_one₀ hc_ne]
          dsimp only [c]
          linear_combination
            (c ^ m * (ω * ∏ i : Fin N, z₀ i) * f (q ^ (m + 1) * x) *
              ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i)) * hnegN
        calc f x *
                ((-(q ^ m * x))⁻¹ ^ N * (∏ i : Fin N, z₀ i) *
                  ∏ i : Fin N, TauCeti.qTheta q ((q ^ m * x) / z₀ i))
            = ((-(q ^ m * x))⁻¹ ^ N * ∏ i : Fin N, z₀ i) *
                (f x * ∏ i : Fin N, TauCeti.qTheta q ((q ^ m * x) / z₀ i)) := by ring
          _ = c ^ (m + 1) * f (q ^ (m + 1) * x) *
                ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i) := hstep1.trans hstep2
      · intro hm1
        rw [hp] at hm1
        have hstep2 : ((-(q ^ m * x))⁻¹ ^ N * ∏ i : Fin N, z₀ i) *
              (c ^ m * (ω * (-(q ^ m * x)) ^ N * f (q ^ (m + 1) * x)) *
                ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i)) =
            c ^ (m + 1) * f (q ^ (m + 1) * x) * ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i) := by
          rw [zpow_add_one₀ hc_ne]
          dsimp only [c]
          linear_combination
            (c ^ m * (ω * ∏ i : Fin N, z₀ i) * f (q ^ (m + 1) * x) *
              ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i)) * hnegN
        have hmul : ((-(q ^ m * x))⁻¹ ^ N * ∏ i : Fin N, z₀ i) *
              (f x * ∏ i : Fin N, TauCeti.qTheta q ((q ^ m * x) / z₀ i)) =
            ((-(q ^ m * x))⁻¹ ^ N * ∏ i : Fin N, z₀ i) *
              (c ^ m * f (q ^ m * x) * ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i)) := by
          rw [h1]
          calc ((-(q ^ m * x))⁻¹ ^ N * ∏ i : Fin N, z₀ i) *
                  (f x * ∏ i : Fin N, TauCeti.qTheta q ((q ^ m * x) / z₀ i))
              = f x *
                  ((-(q ^ m * x))⁻¹ ^ N * (∏ i : Fin N, z₀ i) *
                    ∏ i : Fin N, TauCeti.qTheta q ((q ^ m * x) / z₀ i)) := by ring
            _ = c ^ (m + 1) * f (q ^ (m + 1) * x) *
                  ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i) := hm1
            _ = ((-(q ^ m * x))⁻¹ ^ N * ∏ i : Fin N, z₀ i) *
                  (c ^ m * (ω * (-(q ^ m * x)) ^ N * f (q ^ (m + 1) * x)) *
                    ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i)) := hstep2.symm
        exact mul_left_cancel₀ hfac_ne hmul
    have hall : ∀ m : ℤ,
        f x * ∏ i : Fin N, TauCeti.qTheta q ((q ^ m * x) / z₀ i) =
          c ^ m * f (q ^ m * x) * ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i) := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih => exact (hstep n).mp ih
      | pred n ih => exact (hstep (-(n : ℤ) - 1)).mpr (by simpa [sub_add_cancel] using ih)
    by_cases horbit : ∃ i : Fin N, ∃ m : ℤ, x = q ^ m * z₀ i
    · obtain ⟨i, m, hx_eq⟩ := horbit
      have hfz : f (z₀ i) = 0 := by
        have hmem : z₀ i ∈ S := by
          have hz_eq := congrArg (fun p : Polynomial ℂ ↦ p.eval (z₀ i))
            (show (∏ j : Fin N, (Polynomial.X - Polynomial.C (z₀ j))) =
              ∏ w ∈ S, (Polynomial.X - Polynomial.C w) ^ analyticOrderNatAt f w by
              apply Polynomial.funext; intro y
              simpa [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] using hz₀_prod y)
          simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_pow] at hz_eq
          have hl0 : (∏ j : Fin N, (z₀ i - z₀ j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
          rw [hl0, eq_comm, Finset.prod_eq_zero_iff] at hz_eq
          obtain ⟨w, hwS, hpow0⟩ := hz_eq
          have hw_eq : z₀ i = w := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
          rwa [hw_eq]
        exact (hS_prop (z₀ i) hmem).2.1
      have hfm_all : ∀ k : ℤ, f (q ^ k * z₀ i) = 0 := by
        intro k
        induction k using Int.induction_on with
        | zero => simpa using hfz
        | succ n ih =>
          have hnx : q ^ (n : ℤ) * z₀ i ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (hz₀_ne i)
          have h1 := hf_eq _ hnx
          rw [ih, show q * (q ^ (n : ℤ) * z₀ i) = q ^ ((n : ℤ) + 1) * z₀ i by
            rw [← mul_assoc, ← zpow_one_add₀ hq0, add_comm]] at h1
          rcases mul_eq_zero.mp h1.symm with h0 | h0
          · exact absurd h0 (mul_ne_zero hω (pow_ne_zero _ (neg_ne_zero.mpr hnx)))
          · exact h0
        | pred n ih =>
          have hnx : q ^ (-(n : ℤ) - 1) * z₀ i ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (hz₀_ne i)
          have h1 := hf_eq _ hnx
          rw [show q * (q ^ (-(n : ℤ) - 1) * z₀ i) = q ^ (-(n : ℤ)) * z₀ i by
            rw [← mul_assoc, ← zpow_one_add₀ hq0]; congr 2; ring, ih, mul_zero] at h1
          exact h1
      have hqθ0 : TauCeti.qTheta q ((q ^ m * z₀ i) / z₀ i) = 0 := by
        rw [mul_div_cancel_right₀ _ (hz₀_ne i)]
        exact (TauCeti.qTheta_eq_zero_iff hq1 hq0).mpr ⟨m, rfl⟩
      rw [hx_eq, hfm_all m, Finset.prod_eq_zero (Finset.mem_univ i) hqθ0, mul_zero]
    · push Not at horbit
      let k : ℤ := m_of x hx
      have hk_spec := hm_of_spec hx
      have hk_Acl : q ^ k * x ∈ A_cl :=
        mem_closedAnnulusAt.mpr ⟨by rw [sub_zero]; exact hk_spec.1.le,
          by rw [sub_zero]; exact hk_spec.2⟩
      have hk_V : q ^ k * x ∈ V := hAcl_V hk_Acl
      have hP_ne : (∏ i : Fin N, TauCeti.qTheta q ((q ^ k * x) / z₀ i)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
        have heq := (hqTheta_V_iff (q ^ k * x) hk_V i).mp h0
        exact horbit i (-k) (by
          rw [← heq, ← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul])
      have h1 := hall k
      rw [hf_eq_h₀ (q ^ k * x) hk_V] at h1
      have h2 : f x * ∏ i : Fin N, TauCeti.qTheta q ((q ^ k * x) / z₀ i) =
          (H x * ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i)) *
            ∏ i : Fin N, TauCeti.qTheta q ((q ^ k * x) / z₀ i) := by
        rw [h1]; dsimp only [H]; rw [dite_eq_right fun h ↦ absurd h hx]; ring
      exact mul_right_cancel₀ hP_ne h2
  -- Laurent expansion of `H` on `ℂ \ {0}` forces `H(x) = a₀ * x ^ n₀` with `c * q ^ n₀ = 1`.
  have hH_diff_ann : DifferentiableOn ℂ H (eball 0 ⊤ \ closedBall 0 0) := fun y hy ↦ by
    have hy0 : y ≠ 0 := by simpa [closedBall_zero] using hy.2
    exact ((hH_diff y hy0).differentiableAt
      (isOpen_compl_singleton.mem_nhds hy0)).differentiableWithinAt
  have hlaur := hH_diff_ann.hasLaurentSeriesOnAnnulus (c := 0) (r := 0) (ρ := 1) (R := ⊤)
    le_rfl zero_lt_one (ENNReal.ofReal_lt_top)
  set a : ℤ → ℂ := TauCeti.circleLaurentCoeff H 0 1
  have hlaur_shift : TauCeti.HasLaurentSeriesOnAnnulus H (fun n : ℤ ↦ c * q ^ n * a n) 0 0 ⊤ := {
    r_nonneg := le_rfl
    r_lt := ENNReal.ofReal_lt_top
    hasSum := by
      intro w hw
      have hw0 : w ≠ 0 := by simpa [closedBall_zero] using hw.2
      have hqw_mem : q * w ∈ eball (0 : ℂ) ⊤ \ closedBall 0 0 := by
        simp [closedBall_zero, mul_ne_zero hq0 hw0]
      have hs := (hlaur.hasSum hqw_mem).const_smul c
      rw [smul_eq_mul, ← hH_shift w hw0] at hs
      exact hs.congr_fun fun n ↦ by simp only [sub_zero, smul_eq_mul, mul_zpow]; ring
  }
  have ha_eq : ∀ n : ℤ, a n = c * q ^ n * a n := fun n ↦
    congrFun (hlaur.coeff_unique hlaur_shift) n
  have ha_nz_at : ∀ n : ℤ, a n ≠ 0 → c * q ^ n = 1 := fun n han ↦ by
    have h1 : (1 - c * q ^ n) * a n = 0 := by linear_combination ha_eq n
    rcases mul_eq_zero.mp h1 with h0 | h0
    · linear_combination -h0
    · exact absurd h0 han
  have ha_zero_of_ne : ∀ {n m : ℤ}, a n ≠ 0 → m ≠ n → a m = 0 := fun {n m} han hmn ↦ by
    by_contra ham
    have hqpow : q ^ m = q ^ n :=
      mul_left_cancel₀ hc_ne ((ha_nz_at m ham).trans (ha_nz_at n han).symm)
    have hqnorm_pow : ‖q‖ ^ m = ‖q‖ ^ n := by rw [← norm_zpow, ← norm_zpow, hqpow]
    have hsub : ‖q‖ ^ (m - n) = 1 := by
      rw [zpow_sub₀ hqnorm0.ne', hqnorm_pow, div_self (zpow_ne_zero _ hqnorm0.ne')]
    rcases lt_trichotomy (m - n) 0 with hlt | heq | hgt
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_pos.mpr hlt).le
      have hlt1 : ‖q‖ ^ k < 1 := pow_lt_one₀ hqnorm0.le hq1 (by omega)
      have h1 : ‖q‖ ^ (m - n) = (‖q‖ ^ k)⁻¹ := by
        rw [show m - n = -(k : ℤ) by omega, zpow_neg, zpow_natCast]
      rw [h1, inv_eq_one] at hsub
      exact hlt1.ne hsub
    · exact sub_ne_zero.mpr hmn heq
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hgt.le
      have hlt1 : ‖q‖ ^ k < 1 := pow_lt_one₀ hqnorm0.le hq1 (by omega)
      rw [hk, zpow_natCast] at hsub
      exact hlt1.ne hsub
  have hex_n₀ : ∃ n₀ : ℤ, a n₀ ≠ 0 := by
    by_contra hall0; push Not at hall0
    have hs1 := hlaur.hasSum (show (1 : ℂ) ∈ eball (0 : ℂ) ⊤ \ closedBall 0 0 by
      simp [closedBall_zero])
    exact hH_ne 1 one_ne_zero (hs1.unique (by simp [hall0]))
  obtain ⟨n₀, han₀⟩ := hex_n₀
  have hcq_n₀ : c * q ^ n₀ = 1 := ha_nz_at n₀ han₀
  have hH_mon : ∀ x : ℂ, x ≠ 0 → H x = a n₀ * x ^ n₀ := fun x hx ↦ by
    have hsx := hlaur.hasSum (show x ∈ eball (0 : ℂ) ⊤ \ closedBall 0 0 by
      simp [closedBall_zero, hx])
    refine hsx.unique ((hasSum_ite_eq n₀ (a n₀ * x ^ n₀)).congr_fun fun n ↦ ?_)
    split_ifs with h
    · subst h; simp [mul_comm]
    · simp [ha_zero_of_ne han₀ h]
  -- Shift `z₀ ⟨0, hN⟩` by `q ^ n₀` to absorb `x ^ n₀` and restore `∏ z = ω⁻¹`.
  let i₀ : Fin N := ⟨0, hN⟩
  let z : Fin N → ℂ := Function.update z₀ i₀ (q ^ n₀ * z₀ i₀)
  have hz_ne : ∀ i : Fin N, z i ≠ 0 := fun i ↦ by
    dsimp only [z]
    by_cases hi : i = i₀
    · subst hi; simp [mul_ne_zero (zpow_ne_zero _ hq0) (hz₀_ne i₀)]
    · rw [Function.update_of_ne hi]; exact hz₀_ne i
  have hprod_z : ∏ i : Fin N, z i = q ^ n₀ * ∏ i : Fin N, z₀ i := by
    rw [← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ z₀ (Finset.mem_univ i₀)]
    have herase : ∏ i ∈ Finset.univ.erase i₀, z i = ∏ i ∈ Finset.univ.erase i₀, z₀ i :=
      Finset.prod_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    simp only [z, Function.update_self, herase]; ring
  have hω_prod : ∏ i : Fin N, z i = ω⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [hprod_z, show ω * (q ^ n₀ * ∏ i : Fin N, z₀ i) = c * q ^ n₀ by dsimp only [c]; ring]
    exact hcq_n₀)
  let C : ℂ := a n₀ * (-1 : ℂ) ^ n₀ * (z i₀) ^ n₀ * q ^ (-n₀ * (n₀ - 1) / 2)
  have hC_ne : C ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero han₀ (zpow_ne_zero _ (by norm_num))) (zpow_ne_zero _ (hz_ne i₀)))
    (zpow_ne_zero _ hq0)
  have htheta_shift : ∀ x : ℂ, x ≠ 0 →
      ∏ i : Fin N, TauCeti.qTheta q (x / z₀ i) =
        (-x) ^ (-n₀) * ((z i₀) ^ n₀ * q ^ (-n₀ * (n₀ - 1) / 2)) *
          ∏ i : Fin N, TauCeti.qTheta q (x / z i) := fun x hx ↦ by
    rw [← Finset.mul_prod_erase Finset.univ
        (fun i ↦ TauCeti.qTheta q (x / z₀ i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ TauCeti.qTheta q (x / z i)) (Finset.mem_univ i₀)]
    have herase : ∏ i ∈ Finset.univ.erase i₀, TauCeti.qTheta q (x / z₀ i) =
        ∏ i ∈ Finset.univ.erase i₀, TauCeti.qTheta q (x / z i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp [z, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have h0_eq : x / z₀ i₀ = q ^ n₀ * (x / z i₀) := by
      simp only [z, Function.update_self]; field_simp [hq0, hz₀_ne i₀]
    rw [herase, h0_eq, TauCeti.qTheta_zpow_mul hq1 hq0 (div_ne_zero hx (hz_ne i₀)) n₀]
    have hneg_simp : (-1 : ℂ) ^ n₀ * (x / z i₀) ^ (-n₀) = (-x) ^ (-n₀) * (z i₀) ^ n₀ := by
      have hnegx : (-x) ^ (-n₀) = (-1 : ℂ) ^ (-n₀) * x ^ (-n₀) := by
        rw [neg_eq_neg_one_mul, mul_zpow]
      have hneg1 : (-1 : ℂ) ^ (-n₀) = (-1 : ℂ) ^ n₀ := by
        rw [zpow_neg, inv_eq_of_mul_eq_one_right]
        rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
        norm_num
      rw [div_zpow, div_eq_mul_inv, ← zpow_neg, neg_neg, hnegx, hneg1]; ring
    have hq_exp : q ^ (-(n₀ * (n₀ - 1) / 2)) = q ^ (-n₀ * (n₀ - 1) / 2) := by
      congr 1
      obtain ⟨d, hd⟩ : 2 ∣ n₀ * (n₀ - 1) := by
        rcases Int.even_or_odd n₀ with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (n₀ - 1), by rw [hk]; ring⟩
        · exact ⟨n₀ * k, by rw [hk]; ring⟩
      have hd' : -n₀ * (n₀ - 1) = 2 * (-d) := by linear_combination -hd
      rw [hd, hd', Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hq_exp]
    calc (-1 : ℂ) ^ n₀ * q ^ (-n₀ * (n₀ - 1) / 2) * (x / z i₀) ^ (-n₀) *
            TauCeti.qTheta q (x / z i₀) *
            ∏ i ∈ Finset.univ.erase i₀, TauCeti.qTheta q (x / z i)
        = ((-1 : ℂ) ^ n₀ * (x / z i₀) ^ (-n₀)) * q ^ (-n₀ * (n₀ - 1) / 2) *
            (TauCeti.qTheta q (x / z i₀) *
              ∏ i ∈ Finset.univ.erase i₀, TauCeti.qTheta q (x / z i)) := by ring
      _ = (-x) ^ (-n₀) * ((z i₀) ^ n₀ * q ^ (-n₀ * (n₀ - 1) / 2)) *
            (TauCeti.qTheta q (x / z i₀) *
              ∏ i ∈ Finset.univ.erase i₀, TauCeti.qTheta q (x / z i)) := by rw [hneg_simp]; ring
  refine ⟨C, z, hC_ne, hz_ne, hω_prod, fun x hx ↦ ?_⟩
  rw [hf_eq_H x hx, hH_mon x hx, htheta_shift x hx]
  have hx_neg : x ^ n₀ * (-x) ^ (-n₀) = (-1 : ℂ) ^ n₀ := by
    calc x ^ n₀ * (-x) ^ (-n₀) = ((-1 : ℂ) * (-x)) ^ n₀ * (-x) ^ (-n₀) := by ring_nf
      _ = (-1 : ℂ) ^ n₀ * ((-x) ^ n₀ * (-x) ^ (-n₀)) := by rw [mul_zpow]; ring
      _ = (-1 : ℂ) ^ n₀ := by
          rw [← zpow_add₀ (neg_ne_zero.mpr hx), add_neg_cancel, zpow_zero, mul_one]
  calc a n₀ * x ^ n₀ *
          ((-x) ^ (-n₀) * ((z i₀) ^ n₀ * q ^ (-n₀ * (n₀ - 1) / 2)) *
            ∏ i : Fin N, TauCeti.qTheta q (x / z i))
      = a n₀ * (x ^ n₀ * (-x) ^ (-n₀)) * ((z i₀) ^ n₀ * q ^ (-n₀ * (n₀ - 1) / 2)) *
          ∏ i : Fin N, TauCeti.qTheta q (x / z i) := by ring
    _ = C * ∏ i : Fin N, TauCeti.qTheta q (x / z i) := by rw [hx_neg]; dsimp only [C]; ring

/-- At a root `w = z j` whose `q`-orbit is disjoint from the `q`-orbits of all `z i` (`i ≠ j`),
the product `x ↦ ∏ i : Fin N, θ_q(x / z i)` has a simple zero at `w`, i.e. nonzero complex
derivative at `w`. -/
theorem hasDerivAt_prod_qTheta_ne_zero {q w : ℂ} (hq1 : ‖q‖ < 1)
    {N : ℕ} {z : Fin N → ℂ} (hz_ne : ∀ i : Fin N, z i ≠ 0)
    (j : Fin N) (hw_eq : w = z j)
    (hsep : ∀ i : Fin N, i ≠ j → ∀ k : ℤ, w ≠ q ^ k * z i) :
    ∃ d : ℂ, d ≠ 0 ∧
      HasDerivAt (fun x : ℂ ↦ ∏ i : Fin N, TauCeti.qTheta q (x / z i)) d w := by
  have hw0 : w ≠ 0 := hw_eq ▸ hz_ne j
  let P_rest : ℂ → ℂ := fun x ↦ ∏ i ∈ Finset.univ.erase j, TauCeti.qTheta q (x / z i)
  have hfn_eq : (fun x : ℂ ↦ ∏ i : Fin N, TauCeti.qTheta q (x / z i)) =
      fun x ↦ TauCeti.qTheta q (x / z j) * P_rest x := funext fun x ↦
    (Finset.mul_prod_erase Finset.univ (fun i ↦ TauCeti.qTheta q (x / z i))
      (Finset.mem_univ j)).symm
  have hd_qTheta1 : HasDerivAt (fun x : ℂ ↦ TauCeti.qTheta q (x / z j))
      ((-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) * (z j)⁻¹) w := by
    have hdiv : HasDerivAt (fun x : ℂ ↦ x / z j) ((z j)⁻¹) w := by
      simpa using (hasDerivAt_id w).div_const (z j)
    exact (TauCeti.hasDerivAt_qTheta_one hq1).comp_of_eq w hdiv (by rw [hw_eq, div_self (hz_ne j)])
  have hd1_ne : (-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) * (z j)⁻¹ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq1)))
      (inv_ne_zero (hz_ne j))
  have hPrest_diff : DifferentiableAt ℂ P_rest w := by
    have hprod_diff : ∀ s : Finset (Fin N),
        DifferentiableAt ℂ (fun x ↦ ∏ i ∈ s, TauCeti.qTheta q (x / z i)) w := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have ha_diff : DifferentiableAt ℂ (fun x ↦ TauCeti.qTheta q (x / z a)) w :=
          ((TauCeti.differentiableOn_qTheta hq1).differentiableAt
            (isOpen_compl_singleton.mem_nhds (div_ne_zero hw0 (hz_ne a)))).comp w
            (differentiableAt_id.div_const (z a))
        convert ha_diff.mul ih using 1
        ext x
        exact Finset.prod_insert ha
    exact hprod_diff (Finset.univ.erase j)
  have hPrest_ne : P_rest w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi h0 ↦ by
    by_cases hq0 : q = 0
    · subst hq0
      rw [TauCeti.qTheta_zero_left, sub_eq_zero, eq_comm, div_eq_one_iff_eq (hz_ne i)] at h0
      exact hsep i (Finset.ne_of_mem_erase hi) 0 (by simpa using h0)
    · obtain ⟨k, hk⟩ := (TauCeti.qTheta_eq_zero_iff hq1 hq0).mp h0
      exact hsep i (Finset.ne_of_mem_erase hi) k ((div_eq_iff (hz_ne i)).mp hk)
  have h0_val : TauCeti.qTheta q (w / z j) = 0 := by
    rw [hw_eq, div_self (hz_ne j), TauCeti.qTheta_one]
  refine ⟨((-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) * (z j)⁻¹) * P_rest w,
    mul_ne_zero hd1_ne hPrest_ne, ?_⟩
  rw [hfn_eq]
  convert hd_qTheta1.mul hPrest_diff.hasDerivAt using 1
  rw [h0_val]; ring

/-- Concrete non-vacuity witness for `QSeries.exists_eq_const_mul_prod_qTheta` at $q = 1 / 4$,
$\omega = 1$, $N = 1$, and $f(x) = \theta_{1/4}(x)$ evaluated at $x_0 = -1$. -/
theorem exists_eq_const_mul_prod_qTheta_witness :
    let q : ℂ := 1 / 4
    ∃ (Θ₀ : ℂ) (z : Fin 1 → ℂ),
      Θ₀ ≠ 0 ∧ (∀ k, z k ≠ 0) ∧ (∏ k, z k) = (1 : ℂ)⁻¹ ∧
        ∀ x : ℂ, x ≠ 0 →
          TauCeti.qTheta q x = Θ₀ * ∏ k, TauCeti.qTheta q (x / z k) := by
  dsimp only
  have hq0 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hq1 : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hf_an : AnalyticOnNhd ℂ (TauCeti.qTheta (1 / 4 : ℂ)) {0}ᶜ :=
    (TauCeti.differentiableOn_qTheta hq1).analyticOnNhd isOpen_compl_singleton
  have hf_eq : ∀ x : ℂ, x ≠ 0 →
      TauCeti.qTheta (1 / 4 : ℂ) x = (1 : ℂ) * (-x) ^ 1 *
        TauCeti.qTheta (1 / 4 : ℂ) ((1 / 4 : ℂ) * x) := fun x hx ↦ by
    rw [TauCeti.qTheta_mul_left hq1 hq0 hx]; field_simp [hx]
  have hfx₀ : TauCeti.qTheta (1 / 4 : ℂ) (-1 : ℂ) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ by
      have hcast : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      have hneg : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, hneg, ← Complex.ofReal_zpow] at hk
      have hreal : (-1 : ℝ) = (1 / 4 : ℝ) ^ k := Complex.ofReal_injective hk
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 1 / 4) k]
  exact exists_eq_const_mul_prod_qTheta hf_an hq0 hq1 one_ne_zero le_rfl hf_eq
    (by norm_num : (-1 : ℂ) ≠ 0) hfx₀

end QSeries
