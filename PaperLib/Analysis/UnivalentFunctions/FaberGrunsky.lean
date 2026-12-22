module

public import PaperLib.Analysis.UnivalentFunctions.Grunsky
public import PaperLib.NumberTheory.ModularForms.FaberPolynomial

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Inverse Schlicht Laurent Coefficients and the Faber–Grunsky Identity

This module establishes the Faber–Grunsky generating relation for normalized univalent functions
$f \in \mathcal{S}$ (`Complex.IsSchlicht`) on `Metric.ball (0 : ℂ) 1`:

1. The inverse schlicht Laurent coefficients `Complex.invSchlichtLaurentCoeff` ($c_k$ in
   $1 / f(z) = z^{-1} + \sum_{k=0}^\infty c_k z^k$), with $c_0 = -a_2$, $c_1 = a_2^2 - a_3$, and
   $c_k = -\omega_{1, k}$ (`Complex.grunskyCoeff`).
2. The Faber–Grunsky generating identity
   $\Phi_{c, m}(1 / f(z)) = z^{-m} - m \sum_{q=1}^\infty \omega_{m, q} z^q$
   (`Complex.faberPoly_inv_schlicht_hasSum`).
3. The formal identification
   `Polynomial.grunskyCoeff (invSchlichtLaurentCoeff f) m q = -m * grunskyCoeff f m q`
   (`Complex.grunskyCoeff_faberPoly_inv_schlicht`).

## Main declarations

* `Complex.invSchlichtLaurentCoeff`, `Complex.invSchlichtLaurentCoeff_def`,
  `Complex.invSchlichtLaurentCoeff_zero`, `Complex.invSchlichtLaurentCoeff_one`,
  `Complex.hasSum_inv_schlicht`, `Complex.invSchlichtLaurentCoeff_eq_neg_grunskyCoeff`,
  `Complex.faberPoly_inv_schlicht_hasSum`, `Complex.grunskyCoeff_faberPoly_inv_schlicht`.

## References

* Milutin Obradović, Nikola Tuneski, *Improvements of certain results of the class $\mathcal{S}$
  of univalent functions*, arXiv:2411.13102 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal LaurentSeries NNReal Polynomial PowerSeries Real

namespace Complex

/-! ### Inverse schlicht Laurent coefficients and the Faber–Grunsky identity -/

/-- The $k$-th Laurent coefficient $c_k$ in $1 / f(z) = z^{-1} + \sum_{k=0}^\infty c_k z^k$ for
$f \in \mathcal{S}$, defined as $\frac{1}{(k+1)!} q_f^{(k+1)}(0)$ where
$q_f(z) = (\mathrm{dslope}\, f\, 0\, z)^{-1}$. -/
noncomputable def invSchlichtLaurentCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  ((k + 1).factorial : ℂ)⁻¹ * iteratedDeriv (k + 1) (fun z ↦ (dslope f 0 z)⁻¹) 0

/-- Definitional formula for `Complex.invSchlichtLaurentCoeff`. -/
theorem invSchlichtLaurentCoeff_def (f : ℂ → ℂ) (k : ℕ) :
    invSchlichtLaurentCoeff f k =
      ((k + 1).factorial : ℂ)⁻¹ * iteratedDeriv (k + 1) (fun z ↦ (dslope f 0 z)⁻¹) 0 := by
  rfl

private lemma dslope_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f z t ≠ 0 :=
  exp_grunskyLog_eq_dslope hf ht hz ▸ Complex.exp_ne_zero _

private lemma analyticOnNhd_dslope_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    AnalyticOnNhd ℂ (dslope f 0) (Metric.ball 0 1) := by
  intro z hz
  have han : AnalyticAt ℂ (fun w ↦ Complex.exp (grunskyLog f w 0)) z :=
    ((analyticOnNhd_grunskyLog hf (z, 0) ⟨hz, mem_ball_self one_pos⟩).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl).cexp
  refine han.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact exp_grunskyLog_eq_dslope hf hw (mem_ball_self one_pos)

private lemma analyticOnNhd_inv_dslope_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    AnalyticOnNhd ℂ (fun z ↦ (dslope f 0 z)⁻¹) (Metric.ball 0 1) := fun z hz ↦
  (analyticOnNhd_dslope_zero hf z hz).inv
    (dslope_ne_zero_of_isSchlicht hf hz (mem_ball_self one_pos))

private lemma isSchlicht_map_ne_zero {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : f z ≠ 0 :=
  fun h ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (h.trans hf.map_zero.symm))

private lemma eq_ofScalars_coeff_of_ball {g : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 r))
    (hs : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ z ^ n * a n) (g z)) :
    ∀ n : ℕ, a n = ((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0 := by
  let rnn : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : 0 < (rnn : ℝ≥0∞) := ENNReal.coe_pos.mpr hr
  have hrad : (rnn : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρr : (ρ : ℝ) < r := ENNReal.coe_lt_coe.mp hρ
    have hz : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (NNReal.coe_nonneg ρ)]; exact hρr
    have hlim : Tendsto (fun n : ℕ ↦ ‖((ρ : ℝ) : ℂ) ^ n * a n‖) atTop (𝓝 0) := by
      simpa using (hs _ hz).summable.tendsto_atTop_zero.norm
    have hlim' : Tendsto (fun n : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ a n‖ * (ρ : ℝ) ^ n)
        atTop (𝓝 0) := by
      refine hlim.congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Complex.norm_of_nonneg (NNReal.coe_nonneg ρ), mul_comm]
    exact FormalMultilinearSeries.le_radius_of_tendsto _ hlim'
  have hfp : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ a) 0 (rnn : ℝ≥0∞) :=
    { r_le := hrad
      r_pos := hr'
      hasSum := fun {y} hy ↦ by
        rw [Metric.eball_coe] at hy
        change y ∈ Metric.ball (0 : ℂ) r at hy
        simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm, zero_add] using
          hs y hy }
  have h_an : AnalyticAt ℂ g 0 := hg 0 (mem_ball_self hr)
  have heq := hfp.hasFPowerSeriesAt.eq_formalMultilinearSeries h_an.hasFPowerSeriesAt
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at heq
  intro n
  have hn := congrFun heq n
  simpa [div_eq_inv_mul] using hn

private lemma iteratedDeriv_dslope_zero_coeff {f : ℂ → ℂ} (hf : IsSchlicht f) (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (dslope f 0) 0 =
      (((n + 1).factorial : ℂ)⁻¹) * iteratedDeriv (n + 1) f 0 := by
  let a : ℕ → ℂ := fun m ↦ (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) f 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ z ^ m * a m) (dslope f 0 z) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [dslope_same, hf.deriv_zero]
      refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun m ↦ ?_
      rcases m with _ | m
      · simp [a, hf.deriv_zero]
      · simp [zero_pow (Nat.succ_ne_zero m)]
    · have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hz
      have hs' : HasSum (fun m : ℕ ↦ z ^ (m + 1) * a m) (f z) := by
        have hshift := (hasSum_nat_add_iff' 1).mpr hs
        simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
          iteratedDeriv_zero, hf.map_zero, smul_eq_mul, mul_zero, sub_zero] at hshift
        exact hshift.congr_fun fun m ↦ by
          simp only [a]
          ring
      have hds : dslope f 0 z = z⁻¹ * f z := by
        rw [dslope_of_ne _ hz0, slope_def_field, hf.map_zero, sub_zero, sub_zero, div_eq_inv_mul]
      rw [hds]
      refine (hs'.mul_left z⁻¹).congr_fun fun m ↦ ?_
      rw [pow_succ']
      field_simp [hz0]
  exact (eq_ofScalars_coeff_of_ball one_pos (analyticOnNhd_dslope_zero hf) hsum n).symm

/-- Leading inverse schlicht Laurent coefficient: $c_0 = -a_2$. -/
theorem invSchlichtLaurentCoeff_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    invSchlichtLaurentCoeff f 0 = -(iteratedDeriv 2 f 0 / 2) := by
  let g := dslope f 0
  let q := fun z ↦ (g z)⁻¹
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_an : AnalyticAt ℂ g 0 := analyticOnNhd_dslope_zero hf 0 h0
  have hq_an : AnalyticAt ℂ q 0 := analyticOnNhd_inv_dslope_zero hf 0 h0
  have hmul_ev : (fun z ↦ q z * g z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact inv_mul_cancel₀ (dslope_ne_zero_of_isSchlicht hf hz h0)
  have hderiv0 : deriv (fun z ↦ q z * g z) 0 = 0 := by
    rw [hmul_ev.deriv_eq, deriv_const]
  have hprod : HasDerivAt (fun z ↦ q z * g z) (deriv q 0 * g 0 + q 0 * deriv g 0) 0 :=
    hq_an.differentiableAt.hasDerivAt.mul hg_an.differentiableAt.hasDerivAt
  rw [hprod.deriv] at hderiv0
  have hg0 : g 0 = 1 := by simp [g, dslope_same, hf.deriv_zero]
  have hq0 : q 0 = 1 := by simp [q, hg0]
  have hdg0 : deriv g 0 = iteratedDeriv 2 f 0 / 2 := by
    have h1 := iteratedDeriv_dslope_zero_coeff hf 1
    rw [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one,
      Nat.factorial_two] at h1
    change deriv g 0 = _
    rw [show g = dslope f 0 from rfl, h1]
    push_cast
    ring
  rw [hg0, hq0, hdg0, mul_one, one_mul] at hderiv0
  rw [invSchlichtLaurentCoeff_def]
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one]
  exact eq_neg_of_add_eq_zero_left hderiv0

/-- Second inverse schlicht Laurent coefficient: $c_1 = a_2^2 - a_3$. -/
theorem invSchlichtLaurentCoeff_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    invSchlichtLaurentCoeff f 1 =
      (iteratedDeriv 2 f 0 / 2) ^ 2 - iteratedDeriv 3 f 0 / 6 := by
  let g := dslope f 0
  let q := fun z ↦ (g z)⁻¹
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_an : AnalyticAt ℂ g 0 := analyticOnNhd_dslope_zero hf 0 h0
  have hq_an : AnalyticAt ℂ q 0 := analyticOnNhd_inv_dslope_zero hf 0 h0
  have hmul_ev : (fun z ↦ q z * g z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact inv_mul_cancel₀ (dslope_ne_zero_of_isSchlicht hf hz h0)
  have hd2 : iteratedDeriv 2 (fun z ↦ q z * g z) 0 = 0 := by
    rw [hmul_ev.iteratedDeriv_eq 2]
    simp [iteratedDeriv_succ]
  rw [iteratedDeriv_fun_mul hq_an.contDiffAt hg_an.contDiffAt] at hd2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_ofNat,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_zero, Nat.sub_self,
    show (2 : ℕ) - 1 = 1 by rfl] at hd2
  have hg0 : g 0 = 1 := by simp [g, dslope_same, hf.deriv_zero]
  have hq0 : q 0 = 1 := by simp [q, hg0]
  have hdg0 : deriv g 0 = iteratedDeriv 2 f 0 / 2 := by
    have h1 := iteratedDeriv_dslope_zero_coeff hf 1
    rw [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one,
      Nat.factorial_two] at h1
    change deriv g 0 = _
    rw [show g = dslope f 0 from rfl, h1]
    push_cast
    ring
  have hdq0 : deriv q 0 = -(iteratedDeriv 2 f 0 / 2) := by
    have h0' := invSchlichtLaurentCoeff_zero hf
    simpa [invSchlichtLaurentCoeff_def, q, g, iteratedDeriv_one] using h0'
  have hd2g0 : iteratedDeriv 2 g 0 = 2 * (iteratedDeriv 3 f 0 / 6) := by
    have h2 := iteratedDeriv_dslope_zero_coeff hf 2
    have hf3 : (2 + 1).factorial = 6 := by decide
    rw [Nat.factorial_two, hf3] at h2
    change (2⁻¹ : ℂ) * iteratedDeriv 2 g 0 = 6⁻¹ * iteratedDeriv 3 f 0 at h2
    linear_combination 2 * h2
  rw [hg0, hq0, hdg0, hdq0, hd2g0] at hd2
  have hq2 : iteratedDeriv 2 q 0 =
      2 * ((iteratedDeriv 2 f 0 / 2) ^ 2 - iteratedDeriv 3 f 0 / 6) := by
    linear_combination hd2
  rw [invSchlichtLaurentCoeff_def]
  change ((1 + 1).factorial : ℂ)⁻¹ * iteratedDeriv 2 q 0 = _
  rw [hq2, Nat.factorial_two]
  push_cast
  ring

/-- Convergent Laurent expansion of $1 / f(z)$ on $0 < |z| < 1$:
$\frac{1}{f(z)} = \frac{1}{z} + \sum_{k=0}^\infty c_k z^k$. -/
theorem hasSum_inv_schlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    HasSum (fun k : ℕ ↦ invSchlichtLaurentCoeff f k * z ^ k) ((f z)⁻¹ - z⁻¹) := by
  let q : ℂ → ℂ := fun w ↦ (dslope f 0 w)⁻¹
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    fun w hw ↦ (analyticOnNhd_inv_dslope_zero hf w hw).differentiableAt.differentiableWithinAt
  have hs := Complex.hasSum_taylorSeries_on_ball hq_diff hz
  have hshift := (hasSum_nat_add_iff' 1).mpr hs
  have hq0 : q 0 = 1 := by simp [q, dslope_same, hf.deriv_zero]
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    iteratedDeriv_zero, hq0, sub_zero, smul_eq_mul, one_mul] at hshift
  have hmul := hshift.mul_left z⁻¹
  have heq : z⁻¹ * (q z - 1) = (f z)⁻¹ - z⁻¹ := by
    have hds : q z = z / f z := by
      dsimp [q]
      rw [dslope_of_ne _ hz0, slope_def_field, hf.map_zero, sub_zero, sub_zero, inv_div]
    have hfz : f z ≠ 0 := isSchlicht_map_ne_zero hf hz hz0
    rw [hds]
    field_simp [hz0, hfz]
  rw [heq] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [invSchlichtLaurentCoeff_def]
  change ((k + 1).factorial : ℂ)⁻¹ * iteratedDeriv (k + 1) q 0 * z ^ k =
    z⁻¹ * (((k + 1).factorial : ℂ)⁻¹ * (z ^ (k + 1) * iteratedDeriv (k + 1) q 0))
  rw [pow_succ']
  field_simp [hz0]

/-- Identification of the inverse schlicht Laurent coefficients with the first-row Grunsky
coefficients: $c_k = -\omega_{1, k}$ for all $k \in \mathbb{N}$. -/
theorem invSchlichtLaurentCoeff_eq_neg_grunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) (k : ℕ) :
    invSchlichtLaurentCoeff f k = -grunskyCoeff f 1 k := by
  let q : ℂ → ℂ := fun w ↦ (dslope f 0 w)⁻¹
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else -grunskyCoeff f 1 (n - 1)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n * a n) (q z) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · have hq0 : q 0 = 1 := by simp [q, dslope_same, hf.deriv_zero]
      rw [hq0]
      refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
      rcases n with _ | n <;> simp [a, zero_pow (Nat.succ_ne_zero _)]
    · have hrow := hasSum_grunskyCoeff_row hf hz 1
      simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one] at hrow
      have hd_gr : deriv (fun u ↦ grunskyLog f u z) 0 = z⁻¹ - (f z)⁻¹ := by
        rw [(hasDerivAt_grunskyLog hf h0 hz).deriv]
        have hev : (fun u ↦ dslope f z u) =ᶠ[𝓝 (0 : ℂ)] fun u ↦ (f u - f z) / (u - z) := by
          have hmem : Metric.ball (0 : ℂ) ‖z‖ ∈ 𝓝 (0 : ℂ) :=
            isOpen_ball.mem_nhds (mem_ball_self (norm_pos_iff.mpr hz0))
          filter_upwards [hmem] with u hu
          have huz : u ≠ z := fun h ↦ by subst h; exact lt_irrefl _ (mem_ball_zero_iff.mp hu)
          rw [dslope_of_ne _ huz, slope_def_field]
        have hf0 : HasDerivAt f 1 0 :=
          hf.deriv_zero ▸ (hf.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds h0)).hasDerivAt
        have hquo : HasDerivAt (fun u ↦ (f u - f z) / (u - z))
            ((1 * (0 - z) - (f 0 - f z) * 1) / (0 - z) ^ 2) 0 :=
          (hf0.sub_const (f z)).div ((hasDerivAt_id 0).sub_const z) (sub_ne_zero.mpr hz0.symm)
        have hds0 : dslope f z 0 = f z / z := by
          rw [dslope_of_ne _ hz0.symm, slope_def_field, hf.map_zero, zero_sub, zero_sub,
            neg_div_neg_eq]
        rw [hev.deriv_eq, hquo.deriv, hds0, hf.map_zero]
        have hfz : f z ≠ 0 := isSchlicht_map_ne_zero hf hz hz0
        field_simp [hz0, hfz]
        ring
      rw [hd_gr] at hrow
      have hrow_mul := (hrow.neg).mul_left z
      have hqz : z * -(z⁻¹ - (f z)⁻¹) = q z - 1 := by
        have hds : q z = z / f z := by
          dsimp [q]
          rw [dslope_of_ne _ hz0, slope_def_field, hf.map_zero, sub_zero, sub_zero, inv_div]
        have hfz : f z ≠ 0 := isSchlicht_map_ne_zero hf hz hz0
        rw [hds]
        field_simp [hz0, hfz]
        ring
      rw [hqz] at hrow_mul
      refine (hasSum_nat_add_iff' 1).mp ?_
      simp only [Finset.sum_range_one, pow_zero, one_mul, a, ite_true]
      exact hrow_mul.congr_fun fun m ↦ by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
        ring
  have ha := eq_ofScalars_coeff_of_ball one_pos (analyticOnNhd_inv_dslope_zero hf) hsum (k + 1)
  have hif : a (k + 1) = -grunskyCoeff f 1 k := by simp [a]
  rw [← hif, ha, invSchlichtLaurentCoeff_def]

private noncomputable def taylorPS (g : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0

private lemma coeff_taylorPS (g : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorPS g) = (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0 := by
  simp [taylorPS]

private lemma taylorPS_congr_nhds {g₁ g₂ : ℂ → ℂ} (h : g₁ =ᶠ[𝓝 (0 : ℂ)] g₂) :
    taylorPS g₁ = taylorPS g₂ := by
  ext n
  simp only [coeff_taylorPS, h.iteratedDeriv_eq n]

private lemma taylorPS_add {g₁ g₂ : ℂ → ℂ} (h₁ : AnalyticAt ℂ g₁ 0) (h₂ : AnalyticAt ℂ g₂ 0) :
    taylorPS (fun z ↦ g₁ z + g₂ z) = taylorPS g₁ + taylorPS g₂ := by
  ext n
  simp only [map_add, coeff_taylorPS]
  rw [iteratedDeriv_fun_add h₁.contDiffAt h₂.contDiffAt, mul_add]

private lemma taylorPS_sub {g₁ g₂ : ℂ → ℂ} (h₁ : AnalyticAt ℂ g₁ 0) (h₂ : AnalyticAt ℂ g₂ 0) :
    taylorPS (fun z ↦ g₁ z - g₂ z) = taylorPS g₁ - taylorPS g₂ := by
  ext n
  simp only [map_sub, coeff_taylorPS]
  rw [iteratedDeriv_fun_sub h₁.contDiffAt h₂.contDiffAt, mul_sub]

private lemma taylorPS_mul {g₁ g₂ : ℂ → ℂ} (h₁ : AnalyticAt ℂ g₁ 0) (h₂ : AnalyticAt ℂ g₂ 0) :
    taylorPS (fun z ↦ g₁ z * g₂ z) = taylorPS g₁ * taylorPS g₂ := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_taylorPS]
  rw [iteratedDeriv_fun_mul h₁.contDiffAt h₂.contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac : ((n.factorial : ℕ) : ℂ) =
      (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  have hnk_pos : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [hfac]
  field_simp [hnk_pos, hfk, hfnk]

private lemma coeff_taylorPS_id_mul {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    PowerSeries.coeff 0 (taylorPS (fun z ↦ z * g z)) = 0 ∧
      ∀ m : ℕ, PowerSeries.coeff (m + 1) (taylorPS (fun z ↦ z * g z)) =
        PowerSeries.coeff m (taylorPS g) := by
  constructor
  · simp [coeff_taylorPS]
  · intro m
    simp only [coeff_taylorPS]
    rw [iteratedDeriv_fun_mul (by fun_prop) hg.contDiffAt]
    have hsum : (∑ i ∈ Finset.range (m + 1 + 1),
        ((m + 1).choose i : ℂ) * iteratedDeriv i (fun x : ℂ ↦ x) 0 *
          iteratedDeriv (m + 1 - i) g 0) =
        ((m + 1 : ℕ) : ℂ) * iteratedDeriv m g 0 := by
      rw [Finset.sum_eq_single 1]
      · simp [iteratedDeriv_fun_id_zero]
      · intro i _ hi1
        rw [iteratedDeriv_fun_id_zero, ite_eq_right hi1, mul_zero, zero_mul]
      · intro h1
        exact False.elim (h1 (Finset.mem_range.mpr (by omega)))
    rw [hsum, show (m + 1).factorial = (m + 1) * m.factorial from Nat.factorial_succ m]
    push_cast
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hmf]

/-- Faber–Grunsky generating identity: for $f \in \mathcal{S}$ with inverse Laurent coefficients
$c_k = \mathrm{invSchlichtLaurentCoeff}\, f\, k$, $m \ge 1$, and $0 < |z| < 1$,
\[
  \Phi_{c, m}\!\left(\frac{1}{f(z)}\right) = z^{-m} - m \sum_{q = 1}^\infty \omega_{m, q} z^q.
\]
-/
theorem faberPoly_inv_schlicht_hasSum {f : ℂ → ℂ} (hf : IsSchlicht f)
    {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    HasSum (fun q : ℕ ↦ (m : ℂ) * grunskyCoeff f m (q + 1) * z ^ (q + 1))
      (z⁻¹ ^ m - (Polynomial.faberPoly (invSchlichtLaurentCoeff f) m).eval (f z)⁻¹) := by
  let c := invSchlichtLaurentCoeff f
  let q : ℂ → ℂ := fun w ↦ (dslope f 0 w)⁻¹
  let G : ℂ → ℂ := fun u ↦ grunskyLog f u z - grunskyLog f u 0
  let H : ℂ → ℂ := fun t ↦ 1 + t * (z - t)⁻¹ - t * deriv G t
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hzr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsub_ball : Metric.ball (0 : ℂ) ‖z‖ ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball hz_lt.le
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 1) := by
    intro u hu
    have hu_z : AnalyticAt ℂ (fun w ↦ grunskyLog f w z) u :=
      (analyticOnNhd_grunskyLog hf (u, z) ⟨hu, hz⟩).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl
    have hu_0 : AnalyticAt ℂ (fun w ↦ grunskyLog f w 0) u :=
      (analyticOnNhd_grunskyLog hf (u, 0) ⟨hu, h0⟩).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl
    exact hu_z.sub hu_0
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball 0 ‖z‖) := by
    intro t ht
    have htz : z - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      subst h; exact lt_irrefl _ (mem_ball_zero_iff.mp ht)
    exact ((analyticAt_const.add (analyticAt_id.mul
      ((analyticAt_const.sub analyticAt_id).inv htz))).sub
        (analyticAt_id.mul (hG_an t (hsub_ball ht)).deriv))
  have hfz : f z ≠ 0 := isSchlicht_map_ne_zero hf hz hz0
  have hid : ∀ t ∈ Metric.ball (0 : ℂ) ‖z‖,
      H t * (q t - t * (f z)⁻¹) = q t - t * deriv q t := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [H, q, dslope_same, hf.deriv_zero]
    · have ht1 : t ∈ Metric.ball (0 : ℂ) 1 := hsub_ball ht
      have htz : t ≠ z := fun h ↦ by subst h; exact lt_irrefl _ (mem_ball_zero_iff.mp ht)
      have hft : f t ≠ 0 := isSchlicht_map_ne_zero hf ht1 ht0
      have hftz : f t - f z ≠ 0 := sub_ne_zero.mpr fun h ↦ htz (hf.injOn ht1 hz h)
      have hqt_eq : q t = t / f t := by
        dsimp [q]
        rw [dslope_of_ne _ ht0, slope_def_field, hf.map_zero, sub_zero, sub_zero, inv_div]
      have hdqt : deriv q t = (f t - t * deriv f t) / f t ^ 2 := by
        have hev : q =ᶠ[𝓝 t] fun u ↦ u / f u := by
          have hmem : Metric.ball (0 : ℂ) 1 \ {0} ∈ 𝓝 t :=
            (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨ht1, ht0⟩
          filter_upwards [hmem] with u hu
          dsimp [q]
          rw [dslope_of_ne _ hu.2, slope_def_field, hf.map_zero, sub_zero, sub_zero, inv_div]
        have hft_an : HasDerivAt f (deriv f t) t :=
          (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds ht1)).hasDerivAt
        have hdiv : HasDerivAt (fun u ↦ u / f u)
            ((1 * f t - t * deriv f t) / f t ^ 2) t :=
          (hasDerivAt_id t).div hft_an hft
        rw [hev.deriv_eq, hdiv.deriv, one_mul]
      have hdGz : deriv (fun u ↦ grunskyLog f u z) t = deriv f t / (f t - f z) - (t - z)⁻¹ := by
        rw [(hasDerivAt_grunskyLog hf ht1 hz).deriv]
        have hev : (fun u ↦ dslope f z u) =ᶠ[𝓝 t] fun u ↦ (f u - f z) / (u - z) := by
          have hmem : {z}ᶜ ∈ 𝓝 t := isClosed_singleton.isOpen_compl.mem_nhds htz
          filter_upwards [hmem] with u hu
          rw [dslope_of_ne _ hu, slope_def_field]
        have hft_an : HasDerivAt f (deriv f t) t :=
          (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds ht1)).hasDerivAt
        have hquo : HasDerivAt (fun u ↦ (f u - f z) / (u - z))
            ((deriv f t * (t - z) - (f t - f z) * 1) / (t - z) ^ 2) t :=
          (hft_an.sub_const (f z)).div ((hasDerivAt_id t).sub_const z) (sub_ne_zero.mpr htz)
        have hds : dslope f z t = (f t - f z) / (t - z) := by
          rw [dslope_of_ne _ htz, slope_def_field]
        rw [hev.deriv_eq, hquo.deriv, hds]
        field_simp [htz, hftz]
      have hdG0 : deriv (fun u ↦ grunskyLog f u 0) t = deriv f t / f t - t⁻¹ := by
        rw [(hasDerivAt_grunskyLog hf ht1 h0).deriv]
        have hev : (fun u ↦ dslope f 0 u) =ᶠ[𝓝 t] fun u ↦ f u / u := by
          have hmem : ({0}ᶜ : Set ℂ) ∈ 𝓝 t := isClosed_singleton.isOpen_compl.mem_nhds ht0
          filter_upwards [hmem] with u hu
          rw [dslope_of_ne _ hu, slope_def_field, hf.map_zero, sub_zero, sub_zero]
        have hft_an : HasDerivAt f (deriv f t) t :=
          (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds ht1)).hasDerivAt
        have hquo : HasDerivAt (fun u ↦ f u / u)
            ((deriv f t * t - f t * 1) / t ^ 2) t :=
          hft_an.div (hasDerivAt_id t) ht0
        have hds : dslope f 0 t = f t / t := by
          rw [dslope_of_ne _ ht0, slope_def_field, hf.map_zero, sub_zero, sub_zero]
        rw [hev.deriv_eq, hquo.deriv, hds]
        field_simp [ht0, hft]
      have hdG : deriv G t = deriv f t / (f t - f z) - (t - z)⁻¹ - (deriv f t / f t - t⁻¹) := by
        have h1 : DifferentiableAt ℂ (fun u ↦ grunskyLog f u z) t :=
          ((analyticOnNhd_grunskyLog hf (t, z) ⟨ht1, hz⟩).comp_of_eq
            (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
        have h2 : DifferentiableAt ℂ (fun u ↦ grunskyLog f u 0) t :=
          ((analyticOnNhd_grunskyLog hf (t, 0) ⟨ht1, h0⟩).comp_of_eq
            (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
        change deriv (fun u ↦ grunskyLog f u z - grunskyLog f u 0) t = _
        rw [deriv_fun_sub h1 h2, hdGz, hdG0]
      dsimp only [H]
      rw [hdG, hqt_eq, hdqt]
      have hzt : z - t ≠ 0 := sub_ne_zero.mpr htz.symm
      have htz' : t - z ≠ 0 := sub_ne_zero.mpr htz
      field_simp [ht0, hzt, htz', hft, hfz, hftz]
      ring
  have hq_an : AnalyticAt ℂ q 0 := analyticOnNhd_inv_dslope_zero hf 0 h0
  have hq0 : q 0 = 1 := by simp [q, dslope_same, hf.deriv_zero]
  have h_coeff_q : ∀ k : ℕ, PowerSeries.coeff (k + 1) (taylorPS q) = c k := by
    intro k; simp [coeff_taylorPS, c, invSchlichtLaurentCoeff_def, q]
  let B : PowerSeries ℂ :=
    1 + PowerSeries.C (c 0 - (f z)⁻¹) * PowerSeries.X +
      PowerSeries.mk fun n ↦ match n with | 0 | 1 => 0 | k + 2 => c (k + 1)
  let R : PowerSeries ℂ :=
    1 - PowerSeries.mk fun n ↦ match n with | 0 | 1 => 0 | k + 2 => ((k + 1 : ℕ) : ℂ) * c (k + 1)
  have hB_eq : taylorPS (fun t ↦ q t - t * (f z)⁻¹) = B := by
    ext n
    have h_tfz : AnalyticAt ℂ (fun t : ℂ ↦ t * (f z)⁻¹) 0 :=
      analyticAt_id.mul analyticAt_const
    rw [taylorPS_sub hq_an h_tfz]
    have hmul : taylorPS (fun t ↦ t * (f z)⁻¹) = PowerSeries.C (f z)⁻¹ * PowerSeries.X := by
      ext k
      have hk := coeff_taylorPS_id_mul (g := fun _ ↦ (f z)⁻¹) analyticAt_const
      rcases k with _ | _ | k
      · simp [hk.1]
      · simp [hk.2 0, coeff_taylorPS]
      · simp [hk.2 (k + 1), coeff_taylorPS, iteratedDeriv_const]
    rw [hmul]
    rcases n with _ | _ | k
    · rw [map_sub, coeff_taylorPS]; simp [B, hq0]
    · simp [B, h_coeff_q 0, mul_comm]
    · rw [show (k + 1 + 1 : ℕ) = k + 2 from rfl]
      simp [B, h_coeff_q (k + 1)]
  have hR_eq : taylorPS (fun t ↦ q t - t * deriv q t) = R := by
    ext n
    have h_tdq : AnalyticAt ℂ (fun t : ℂ ↦ t * deriv q t) 0 :=
      analyticAt_id.mul hq_an.deriv
    rw [taylorPS_sub hq_an h_tdq]
    have hid_d := coeff_taylorPS_id_mul hq_an.deriv
    rcases n with _ | _ | k
    · rw [map_sub, coeff_taylorPS]; simp [R, hid_d.1, hq0]
    · have h1 := hid_d.2 0
      rw [coeff_taylorPS (deriv q) 0, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
        iteratedDeriv_zero] at h1
      have hc0 : c 0 = deriv q 0 := by
        have h := (h_coeff_q 0).symm
        rwa [coeff_taylorPS, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
          iteratedDeriv_one] at h
      simp only [R, map_sub, PowerSeries.coeff_one, show (1 : ℕ) ≠ 0 by omega, ite_false,
        PowerSeries.coeff_mk, sub_zero, h1, ← hc0]
      rw [h_coeff_q 0, sub_self]
    · have h2 := hid_d.2 (k + 1)
      rw [coeff_taylorPS (deriv q) (k + 1), ← iteratedDeriv_succ'] at h2
      have hsucc : (k + 1 + 1 : ℕ) = k + 2 := rfl
      have hc_eq : c (k + 1) = ((k + 2).factorial : ℂ)⁻¹ * iteratedDeriv (k + 2) q 0 := by
        have h := (h_coeff_q (k + 1)).symm
        rwa [coeff_taylorPS] at h
      have hmul_fac : ((k + 1).factorial : ℂ)⁻¹ * iteratedDeriv (k + 2) q 0 =
          ((k + 2 : ℕ) : ℂ) * c (k + 1) := by
        rw [hc_eq, show (k + 2).factorial = (k + 2) * (k + 1).factorial from
          Nat.factorial_succ (k + 1)]
        push_cast
        have hne1 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
        have hne2 : ((k + 1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
        field_simp [hne1, hne2]
      rw [hsucc]
      simp only [R, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega : k + 2 ≠ 0),
        PowerSeries.coeff_mk, zero_sub]
      rw [← hsucc, h2, hmul_fac]
      have hq_k : PowerSeries.coeff (k + 1 + 1) (taylorPS q) = c (k + 1) := h_coeff_q (k + 1)
      rw [hq_k]
      push_cast
      ring
  have hmul_ps : taylorPS H * B = R := by
    have h_ev : (fun t ↦ H t * (q t - t * (f z)⁻¹)) =ᶠ[𝓝 (0 : ℂ)] fun t ↦ q t - t * deriv q t := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hzr_pos)] with t ht
      exact hid t ht
    have hq_sub_an : AnalyticAt ℂ (fun t : ℂ ↦ q t - t * (f z)⁻¹) 0 :=
      hq_an.sub (analyticAt_id.mul analyticAt_const)
    rw [← hB_eq, ← hR_eq, ← taylorPS_mul (hH_an 0 (mem_ball_self hzr_pos)) hq_sub_an]
    exact taylorPS_congr_nhds h_ev
  have hgen' : (PowerSeries.mk fun n ↦ (Polynomial.faberPoly c n).eval (f z)⁻¹) * B = R := by
    have hgen := congrArg (PowerSeries.map (Polynomial.evalRingHom (f z)⁻¹))
      (Polynomial.faberPoly_generating_series c)
    rw [RingHom.map_mul] at hgen
    have h_l1 : PowerSeries.map (Polynomial.evalRingHom (f z)⁻¹)
        (PowerSeries.mk (Polynomial.faberPoly c)) =
        PowerSeries.mk fun n ↦ (Polynomial.faberPoly c n).eval (f z)⁻¹ := by
      ext n; simp [PowerSeries.coeff_map]
    have h_l2 : PowerSeries.map (Polynomial.evalRingHom (f z)⁻¹)
        (1 + PowerSeries.C (Polynomial.C (c 0) - Polynomial.X) * PowerSeries.X +
          PowerSeries.mk fun n ↦ match n with | 0 | 1 => 0 | k + 2 => Polynomial.C (c (k + 1))) =
        B := by
      ext n
      rw [PowerSeries.coeff_map]
      rcases n with _ | _ | k
      · simp [B]
      · simp [B]
      · rw [show (k + 1 + 1 : ℕ) = k + 2 from rfl]
        simp [B]
    have h_rhs : PowerSeries.map (Polynomial.evalRingHom (f z)⁻¹)
        (1 - PowerSeries.mk fun n ↦ match n with
          | 0 | 1 => 0 | k + 2 => Polynomial.C (((k + 1 : ℕ) : ℂ) * c (k + 1))) = R := by
      ext n
      rw [PowerSeries.coeff_map]
      rcases n with _ | _ | k
      · simp [R]
      · simp [R]
      · rw [show (k + 1 + 1 : ℕ) = k + 2 from rfl]
        simp [R]
    rw [h_l1] at hgen
    exact (congrArg
      (fun S ↦ (PowerSeries.mk fun n ↦ (Polynomial.faberPoly c n).eval (f z)⁻¹) * S)
      h_l2).symm.trans (hgen.trans h_rhs)
  have hB_unit : IsUnit B := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [B])
  have hPS_eq : taylorPS H = PowerSeries.mk fun n ↦ (Polynomial.faberPoly c n).eval (f z)⁻¹ :=
    hB_unit.mul_right_cancel (hmul_ps.trans hgen'.symm)
  have hm_coeff : (Polynomial.faberPoly c m).eval (f z)⁻¹ = PowerSeries.coeff m (taylorPS H) := by
    have h := congrArg (PowerSeries.coeff m) hPS_eq
    simpa using h.symm
  have hinv_an : AnalyticAt ℂ (fun t : ℂ ↦ (z - t)⁻¹) 0 :=
    (analyticAt_const.sub analyticAt_id).inv (by simpa using hz0)
  have hinv_coeff : ∀ k : ℕ, PowerSeries.coeff k (taylorPS (fun t : ℂ ↦ (z - t)⁻¹)) =
      z⁻¹ ^ (k + 1) := by
    intro k
    have hs_inv : ∀ t ∈ Metric.ball (0 : ℂ) ‖z‖,
        HasSum (fun n : ℕ ↦ t ^ n * z⁻¹ ^ (n + 1)) (z - t)⁻¹ := by
      intro t ht
      have ht_lt : ‖t / z‖ < 1 := by
        rw [norm_div]
        exact (div_lt_one hzr_pos).mpr (mem_ball_zero_iff.mp ht)
      have hgeom := (hasSum_geometric_of_norm_lt_one ht_lt).mul_left z⁻¹
      have hval : z⁻¹ * (1 - t / z)⁻¹ = (z - t)⁻¹ := by
        have htz : z - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
          subst h; exact lt_irrefl _ (mem_ball_zero_iff.mp ht)
        have h1 : 1 - t / z ≠ 0 := by
          intro h0
          have h' := sub_eq_zero.mp h0
          exact htz ((div_eq_iff hz0).mp h'.symm ▸ by ring)
        rw [← mul_inv]
        congr 1
        field_simp [hz0]
      rw [hval] at hgeom
      refine hgeom.congr_fun fun n ↦ ?_
      rw [div_pow, inv_pow, pow_succ']
      field_simp [hz0]
    have h_an_ball : AnalyticOnNhd ℂ (fun t : ℂ ↦ (z - t)⁻¹) (Metric.ball 0 ‖z‖) := by
      intro t ht
      have htz : z - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        subst h; exact lt_irrefl _ (mem_ball_zero_iff.mp ht)
      exact (analyticAt_const.sub analyticAt_id).inv htz
    simpa [coeff_taylorPS] using
      (eq_ofScalars_coeff_of_ball hzr_pos h_an_ball hs_inv k).symm
  have hm_decomp : PowerSeries.coeff m (taylorPS H) =
      z⁻¹ ^ m - (m : ℂ) * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m G 0) := by
    have hH_split : H = fun t ↦ (1 + t * (z - t)⁻¹) - t * deriv G t := by
      ext t; ring
    have h_tinv_an : AnalyticAt ℂ (fun t ↦ t * (z - t)⁻¹) 0 :=
      analyticAt_id.mul hinv_an
    have h1_an : AnalyticAt ℂ (fun t ↦ 1 + t * (z - t)⁻¹) 0 :=
      analyticAt_const.add h_tinv_an
    have h2_an : AnalyticAt ℂ (fun t ↦ t * deriv G t) 0 :=
      analyticAt_id.mul (hG_an 0 h0).deriv
    rw [hH_split, taylorPS_sub h1_an h2_an, map_sub,
      taylorPS_add analyticAt_const h_tinv_an, map_add]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    have hc1 : PowerSeries.coeff (k + 1) (taylorPS (fun _ : ℂ ↦ (1 : ℂ))) = 0 := by
      simp [coeff_taylorPS, iteratedDeriv_const]
    have hc2 : PowerSeries.coeff (k + 1) (taylorPS (fun t : ℂ ↦ t * (z - t)⁻¹)) =
        z⁻¹ ^ (k + 1) := by
      rw [(coeff_taylorPS_id_mul hinv_an).2 k, hinv_coeff k]
    have hc3 : PowerSeries.coeff (k + 1) (taylorPS (fun t : ℂ ↦ t * deriv G t)) =
        ((k + 1 : ℕ) : ℂ) * (((k + 1).factorial : ℂ)⁻¹ * iteratedDeriv (k + 1) G 0) := by
      rw [(coeff_taylorPS_id_mul (hG_an 0 h0).deriv).2 k, coeff_taylorPS, ← iteratedDeriv_succ']
      rw [show (k + 1).factorial = (k + 1) * k.factorial from Nat.factorial_succ k]
      push_cast
      have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hkf]
    rw [hc1, hc2, hc3, zero_add]
  have hG_sum : HasSum (fun q' : ℕ ↦ grunskyCoeff f m (q' + 1) * z ^ (q' + 1))
      ((m.factorial : ℂ)⁻¹ * iteratedDeriv m G 0) := by
    have hrow_z := hasSum_grunskyCoeff_row hf hz m
    have hrow_0 := hasSum_grunskyCoeff_row hf h0 m
    have h0_eq : (m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun u ↦ grunskyLog f u 0) 0 =
        grunskyCoeff f m 0 := by
      have hsingle : HasSum (fun q' : ℕ ↦ grunskyCoeff f m q' * (0 : ℂ) ^ q')
          (grunskyCoeff f m 0) := by
        refine (hasSum_ite_eq 0 (grunskyCoeff f m 0)).congr_fun fun q' ↦ ?_
        rcases q' with _ | q' <;> simp [zero_pow (Nat.succ_ne_zero _)]
      exact hrow_0.unique hsingle
    have hG_id : iteratedDeriv m G 0 =
        iteratedDeriv m (fun u ↦ grunskyLog f u z) 0 -
          iteratedDeriv m (fun u ↦ grunskyLog f u 0) 0 := by
      have han_z : AnalyticAt ℂ (fun u ↦ grunskyLog f u z) 0 :=
        (analyticOnNhd_grunskyLog hf (0, z) ⟨h0, hz⟩).comp_of_eq
          (analyticAt_id.prod analyticAt_const) rfl
      have han_0 : AnalyticAt ℂ (fun u ↦ grunskyLog f u 0) 0 :=
        (analyticOnNhd_grunskyLog hf (0, 0) ⟨h0, h0⟩).comp_of_eq
          (analyticAt_id.prod analyticAt_const) rfl
      exact iteratedDeriv_fun_sub han_z.contDiffAt han_0.contDiffAt
    rw [hG_id, mul_sub, h0_eq]
    have hshift := (hasSum_nat_add_iff' 1).mpr hrow_z
    simpa [Finset.sum_range_one] using hshift
  have heval_eq : z⁻¹ ^ m - (Polynomial.faberPoly c m).eval (f z)⁻¹ =
      (m : ℂ) * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m G 0) := by
    rw [hm_coeff, hm_decomp]; ring
  rw [heval_eq]
  exact (hG_sum.mul_left (m : ℂ)).congr_fun fun q' ↦ by ring

private lemma taylorPS_pow {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    taylorPS (fun z ↦ g z ^ j) = taylorPS g ^ j := by
  induction j with
  | zero =>
    ext n
    rcases n with _ | n <;> simp [coeff_taylorPS, iteratedDeriv_const]
  | succ j ih =>
    have hgj : AnalyticAt ℂ (fun z ↦ g z ^ j) 0 := hg.pow j
    have hmul := taylorPS_mul hgj hg
    simp_rw [pow_succ]
    rw [hmul, ih]

/-- Identification of the formal Faber–Grunsky coefficients of $\Phi_{c, m}(\mathfrak{f}_c)$
with the Grunsky coefficients of $f \in \mathcal{S}$:
$b_{c, m, q} = -m\,\omega_{m, q}$ for all $m, q \ge 1$. -/
theorem grunskyCoeff_faberPoly_inv_schlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    Polynomial.grunskyCoeff (invSchlichtLaurentCoeff f) m q =
      -((m : ℂ) * grunskyCoeff f m q) := by
  let c := invSchlichtLaurentCoeff f
  let P : ℂ[X] := Polynomial.faberPoly c m
  let qs : ℂ → ℂ := fun z ↦ (dslope f 0 z)⁻¹
  let F : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range (m + 1), P.coeff j * (z ^ (m - j) * qs z ^ j)
  have hdeg : P.natDegree ≤ m := Polynomial.natDegree_faberPoly_le c m
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 1) := by
    intro z hz
    refine Finset.analyticAt_fun_sum (Finset.range (m + 1)) fun j _ ↦ ?_
    exact analyticAt_const.mul ((analyticAt_id.pow _).mul
      ((analyticOnNhd_inv_dslope_zero hf z hz).pow j))
  have hF_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → F z = z ^ m * P.eval (f z)⁻¹ := by
    intro z hz hz0
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfz : f z ≠ 0 := isSchlicht_map_ne_zero hf hz hz0
    have hqs : qs z = z / f z := by
      dsimp [qs]
      rw [dslope_of_ne _ hz0, slope_def_field, hf.map_zero, sub_zero, sub_zero, inv_div]
    rw [hqs, div_pow]
    have hpow : z ^ m = z ^ (m - j) * z ^ j := by rw [← pow_add, Nat.sub_add_cancel hjm]
    conv_rhs => rw [mul_left_comm, hpow]
    rw [div_eq_mul_inv, inv_pow]
    ring
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hqs_an0 : AnalyticAt ℂ qs 0 := analyticOnNhd_inv_dslope_zero hf 0 h0
  have hF_ps : taylorPS F = ∑ j ∈ Finset.range (m + 1),
      PowerSeries.C (P.coeff j) * PowerSeries.X ^ (m - j) * taylorPS qs ^ j := by
    ext n
    have h_sum_ps : taylorPS F = ∑ j ∈ Finset.range (m + 1),
        taylorPS (fun z ↦ P.coeff j * (z ^ (m - j) * qs z ^ j)) := by
      dsimp only [F]
      clear hF_an hF_eq
      induction (Finset.range (m + 1)) using Finset.induction_on with
      | empty => ext k; simp [coeff_taylorPS]
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        have h1 : AnalyticAt ℂ (fun z ↦ P.coeff a * (z ^ (m - a) * qs z ^ a)) 0 :=
          analyticAt_const.mul ((analyticAt_id.pow _).mul (hqs_an0.pow _))
        have h2 : AnalyticAt ℂ (fun z ↦ ∑ j ∈ s, P.coeff j * (z ^ (m - j) * qs z ^ j)) 0 :=
          Finset.analyticAt_fun_sum s fun j _ ↦
            analyticAt_const.mul ((analyticAt_id.pow _).mul (hqs_an0.pow _))
        rw [taylorPS_add h1 h2, ih]
    rw [h_sum_ps]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst (a : ℂ) (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) :
        taylorPS (fun z ↦ a * g z) = PowerSeries.C a * taylorPS g := by
      have ha_an : AnalyticAt ℂ (fun _ : ℂ ↦ a) 0 := analyticAt_const
      have h1 := taylorPS_mul ha_an hg
      have hc : taylorPS (fun _ : ℂ ↦ a) = PowerSeries.C a := by
        ext k; rcases k with _ | k <;> simp [coeff_taylorPS, iteratedDeriv_const]
      rwa [hc] at h1
    have hpow_z : ∀ k : ℕ, taylorPS (fun z : ℂ ↦ z ^ k) = PowerSeries.X ^ k := by
      intro k
      induction k with
      | zero => ext r; rcases r with _ | r <;> simp [coeff_taylorPS, iteratedDeriv_const]
      | succ k ihk =>
        have h1 := taylorPS_mul (g₁ := fun z : ℂ ↦ z) (g₂ := fun z : ℂ ↦ z ^ k)
          analyticAt_id (analyticAt_id.pow k)
        have hid : taylorPS (fun z : ℂ ↦ z) = PowerSeries.X := by
          ext r; rcases r with _ | _ | r <;>
            simp [coeff_taylorPS, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
        rw [show (fun z : ℂ ↦ z ^ (k + 1)) = fun z ↦ z * z ^ k from by ext z; rw [pow_succ'],
          h1, hid, ihk, pow_succ']
    have h_z_qs : AnalyticAt ℂ (fun z ↦ z ^ (m - j) * qs z ^ j) 0 :=
      (analyticAt_id.pow _).mul (hqs_an0.pow j)
    have h_zm : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (m - j)) 0 :=
      (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow (m - j)
    have h_qsj : AnalyticAt ℂ (fun z : ℂ ↦ qs z ^ j) 0 := hqs_an0.pow j
    rw [hconst (P.coeff j) _ h_z_qs, taylorPS_mul h_zm h_qsj, hpow_z (m - j),
      taylorPS_pow hqs_an0 j, mul_assoc]
  have hS_laurent : HahnSeries.single (-1 : ℤ) (1 : ℂ) * (taylorPS qs : ℂ⸨X⸩) =
      LaurentSeries.simplePoleLaurent c := by
    have hqs_ps : taylorPS qs = 1 + PowerSeries.X * PowerSeries.mk c := by
      ext n
      rcases n with _ | k
      · simp [coeff_taylorPS, qs, dslope_same, hf.deriv_zero]
      · simp [coeff_taylorPS, c, invSchlichtLaurentCoeff_def, qs]
    rw [hqs_ps, PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_one,
      PowerSeries.coe_X, mul_add, mul_one, ← mul_assoc, HahnSeries.single_mul_single,
      neg_add_cancel, one_mul, HahnSeries.single_zero_one, one_mul,
      LaurentSeries.simplePoleLaurent_def]
  have hL_eval : HahnSeries.single (m : ℤ) (1 : ℂ) *
      P.eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c) =
      ((taylorPS F : ℂ⟦X⟧) : ℂ⸨X⸩) := by
    rw [hF_ps, Polynomial.eval₂_eq_sum_range' (f := HahnSeries.C)
      (x := LaurentSeries.simplePoleLaurent c) (Nat.lt_succ_of_le hdeg),
      Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow,
      PowerSeries.coe_X, PowerSeries.coe_pow, ← hS_laurent, mul_pow]
    conv_lhs => rw [HahnSeries.single_pow, nsmul_eq_mul, mul_neg_one, one_pow]
    have hsing : HahnSeries.single (m : ℤ) (1 : ℂ) * HahnSeries.single (-(j : ℤ)) (1 : ℂ) =
        HahnSeries.single ((m - j : ℕ) : ℤ) (1 : ℂ) := by
      rw [HahnSeries.single_mul_single, one_mul]
      congr 2
      rw [← sub_eq_add_neg, ← Nat.cast_sub hjm]
    calc HahnSeries.single (m : ℤ) (1 : ℂ) *
          (HahnSeries.C (P.coeff j) * (HahnSeries.single (-(j : ℤ)) 1 * (taylorPS qs : ℂ⸨X⸩) ^ j))
        = HahnSeries.C (P.coeff j) *
            ((HahnSeries.single (m : ℤ) 1 * HahnSeries.single (-(j : ℤ)) 1) *
              (taylorPS qs : ℂ⸨X⸩) ^ j) := by
            simp only [HahnSeries.C_apply]; ring
      _ = HahnSeries.C (P.coeff j) *
            (HahnSeries.single ((m - j : ℕ) : ℤ) (1 : ℂ) * (taylorPS qs : ℂ⸨X⸩) ^ j) := by
            rw [hsing]
      _ = HahnSeries.C (P.coeff j) * (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ (m - j) *
            (taylorPS qs : ℂ⸨X⸩) ^ j) := by
            rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
      _ = _ := by ring
  have hb_eq : Polynomial.grunskyCoeff c m q = PowerSeries.coeff (m + q) (taylorPS F) := by
    rw [Polynomial.grunskyCoeff_def]
    have hc := congrArg (fun L : ℂ⸨X⸩ ↦ L.coeff ((m + q : ℕ) : ℤ)) hL_eval
    rw [HahnSeries.coeff_single_mul, show ((m + q : ℕ) : ℤ) - (m : ℤ) = (q : ℤ) by omega,
      one_mul, LaurentSeries.coeff_coe_powerSeries] at hc
    exact hc
  let b : ℕ → ℂ := fun n ↦
    if n = 0 then 1 else if m < n then -((m : ℂ) * grunskyCoeff f m (n - m)) else 0
  have hF_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n * b n) (F z) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · have hF0 : F 0 = 1 := by
        have hPm : P.coeff m = 1 := Polynomial.coeff_faberPoly_self c m
        have hqs0 : qs 0 = 1 := by simp [qs, dslope_same, hf.deriv_zero]
        dsimp only [F]
        rw [Finset.sum_eq_single m]
        · simp [hPm, hqs0]
        · intro j hj hjm
          have hj_lt : j < m := by
            have := Finset.mem_range.mp hj
            omega
          simp [zero_pow (Nat.sub_ne_zero_of_lt hj_lt)]
        · intro hm'; exact False.elim (hm' (Finset.mem_range.mpr (Nat.lt_succ_self m)))
      rw [hF0]
      refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
      rcases n with _ | n <;> simp [b, zero_pow (Nat.succ_ne_zero _)]
    · rw [hF_eq z hz hz0]
      have hs := faberPoly_inv_schlicht_hasSum hf hm hz hz0
      have hs_neg := (hs.neg).mul_left (z ^ m)
      have hval : z ^ m * -(z⁻¹ ^ m - P.eval (f z)⁻¹) = z ^ m * P.eval (f z)⁻¹ - 1 := by
        have hinv : z ^ m * z⁻¹ ^ m = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
        calc z ^ m * -(z⁻¹ ^ m - P.eval (f z)⁻¹) = z ^ m * P.eval (f z)⁻¹ - z ^ m * z⁻¹ ^ m := by
              ring
          _ = z ^ m * P.eval (f z)⁻¹ - 1 := by rw [hinv]
      rw [hval] at hs_neg
      have hs_shift : HasSum (fun q' : ℕ ↦ z ^ (q' + (m + 1)) * b (q' + (m + 1)))
          ((z ^ m * P.eval (f z)⁻¹) - (∑ i ∈ Finset.range (m + 1), z ^ i * b i)) := by
        have hfin : (∑ i ∈ Finset.range (m + 1), z ^ i * b i) = 1 := by
          rw [Finset.sum_eq_single 0]
          · simp [b]
          · intro i hi hi0
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp [b, hi0, not_lt.mpr him]
          · intro h0'; exact False.elim (h0' (Finset.mem_range.mpr (Nat.succ_pos m)))
        rw [hfin]
        refine hs_neg.congr_fun fun q' ↦ ?_
        have hidx : q' + (m + 1) = m + q' + 1 := by omega
        rw [hidx]
        simp only [b, show m + q' + 1 ≠ 0 by omega, ite_false,
          show m < m + q' + 1 by omega, ite_true, show m + q' + 1 - m = q' + 1 by omega]
        rw [pow_add, pow_add, pow_one]
        ring
      exact (hasSum_nat_add_iff' (m + 1)).mp hs_shift
  have hcb := eq_ofScalars_coeff_of_ball one_pos hF_an hF_sum (m + q)
  rw [hb_eq, coeff_taylorPS, ← hcb]
  simp only [b, show m + q ≠ 0 by omega, ite_false, show m < m + q by omega, ite_true,
    Nat.add_sub_cancel_left]

end Complex
