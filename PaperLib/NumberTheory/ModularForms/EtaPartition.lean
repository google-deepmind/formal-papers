module

public import PaperLib.AlgebraicGeometry.K3Surface.Tautological
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

import PaperLib.AlgebraicGeometry.ModuliCurveK3.ModularYukawaCalculus.WeightTenWeil
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

/-!
# Dedekind Eta Partition Generating Series, Yau–Zaslow Counts, and $E_4 E_6 / \Delta$

This module connects the rational Yau–Zaslow divisor-sum sequence `AlgebraicGeometry.yauZaslowRat`
and K3 rational-curve counts `AlgebraicGeometry.yauZaslowCount` to the formal power series
$\prod_{n=1}^\infty (1 - q^n)^{-24}$, to the level-one modular discriminant
$\Delta(\tau) = \eta(\tau)^{24} = q \prod_{n=1}^\infty (1 - q^n)^{24}$, to the analytic
$q$-expansion of
$\Delta(\tau)^{-1} = \eta(\tau)^{-24} = \sum_{h=0}^\infty N_{\mathrm{YZ}}(h)\,q^{h-1}$
across the entire upper half-plane $\mathbb{H}$, and to the weight-$-2$ weakly holomorphic modular
form $E_4(\tau) E_6(\tau) / \Delta(\tau)$.

## Main declarations

- `ModularForm.yauZaslowRatSeries`, `ModularForm.yauZaslowSeries`,
  `ModularForm.yauZaslowSeriesComplex`, `ModularForm.yauZaslowRatSeries_add`,
  `ModularForm.X_mul_derivative_yauZaslowRatSeries`,
  `ModularForm.X_mul_derivative_yauZaslowSeriesComplex`: formal power series for the
  Göttsche–Yau–Zaslow generating function and its logarithmic-derivative ODE.
- `ModularForm.shiftedDiscriminantPowerSeries`,
  `ModularForm.qExpansion_discriminant_eq_X_mul_shifted`,
  `ModularForm.qExpansion_E2`, `ModularForm.qExpansion_E2_coeff`,
  `ModularForm.qExpansion_normalizedDerivOfComplex`,
  `ModularForm.X_mul_derivative_shiftedDiscriminantPowerSeries`,
  `ModularForm.derivative_shiftedDiscriminantPowerSeries_mul_yauZaslowSeriesComplex`,
  `ModularForm.shiftedDiscriminantPowerSeries_mul_yauZaslowSeriesComplex`:
  shifted discriminant series $\Delta(q)/q$, $q$-expansion of $E_2$, and formal inverse identity
  $(\Delta(q)/q) \cdot \sum_{g=0}^\infty N_{\mathrm{YZ}}(g) q^g = 1$.
- `ModularForm.exists_yauZaslowCount_eq_natCast`, `ModularForm.yauZaslowNat`: integrality and
  positive natural-number extraction of the K3 Yau–Zaslow counts.
- `ModularForm.meromorphicAt_cuspFunction_inv_discriminant`,
  `ModularForm.laurentQExpansion_inv_discriminant`,
  `ModularForm.laurentQExpansion_inv_discriminant_coeff`,
  `ModularForm.qExpansion_qParam_mul_inv_discriminant`,
  `ModularForm.hasSum_inv_discriminant_yauZaslow`,
  `ModularForm.hasSum_tprod_inv_eta_yauZaslow`,
  `ModularForm.tsum_yauZaslow_eq_tprod_inv_eta`:
  Laurent $q$-expansion and pointwise analytic convergence on $\mathbb{H}$ for
  $\Delta(\tau)^{-1} = \eta(\tau)^{-24}$ and $\prod_{n=1}^\infty (1 - q^n)^{-24}$.
- `ModularForm.e4MulE6DivDiscriminant`, `ModularForm.mdifferentiable_e4MulE6DivDiscriminant`,
  `ModularForm.e4MulE6DivDiscriminant_slash`,
  `ModularForm.meromorphicAt_cuspFunction_e4MulE6DivDiscriminant`,
  `ModularForm.meromorphicOrderAt_cuspFunction_e4MulE6DivDiscriminant`,
  `ModularForm.neg_one_le_meromorphicOrderAt_cuspFunction_e4MulE6DivDiscriminant`,
  `ModularForm.e4MulE6IntCoeff`, `ModularForm.e4MulE6DivDeltaCoeff`,
  `ModularForm.cast_e4MulE6DivDeltaCoeff_natCast_sub_one_rat`,
  `ModularForm.cast_e4MulE6DivDeltaCoeff_rat`,
  `ModularForm.laurentQExpansion_e4MulE6DivDiscriminant_coeff`,
  `ModularForm.hasSum_e4MulE6DivDiscriminant`,
  `ModularForm.e4MulE6DivDiscriminant_I`,
  `ModularForm.exists_e4MulE6DivDiscriminant_ne_zero`:
  weight-$-2$ weakly holomorphic modular form $E_4 E_6 / \Delta$, its integer Laurent
  coefficients, exact rational convolution with `AlgebraicGeometry.yauZaslowCount`, analytic
  $q$-series convergence on $\mathbb{H}$, low-order evaluations $1, -240, -141444$, and
  vanishing/nonvanishing witnesses on $\mathbb{H}$.
-/

public section

open Filter Topology UpperHalfPlane
open scoped ArithmeticFunction.sigma LaurentSeries Manifold MatrixGroups ModularForm PowerSeries

namespace ModularForm

local notation "𝕢" => Function.Periodic.qParam
local notation "lqExp" => TauCeti.UpperHalfPlane.laurentQExpansion 1

/-! ### 1. Yau–Zaslow Formal Power Series and Logarithmic Derivative ODE -/

/-- The formal power series $\sum_{n=0}^\infty N_c(n) q^n \in \mathbb{Q}\llbracket q \rrbracket$
associated with the Göttsche–Yau–Zaslow sequence `AlgebraicGeometry.yauZaslowRat c`. -/
noncomputable def yauZaslowRatSeries (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (AlgebraicGeometry.yauZaslowRat c)

/-- Explicit defining formula for `ModularForm.yauZaslowRatSeries`. -/
theorem yauZaslowRatSeries_def (c : ℚ) :
    yauZaslowRatSeries c = PowerSeries.mk (AlgebraicGeometry.yauZaslowRat c) := by
  rw [yauZaslowRatSeries]

/-- The $n$-th coefficient of `yauZaslowRatSeries c` is `AlgebraicGeometry.yauZaslowRat c n`. -/
@[simp, grind =]
theorem coeff_yauZaslowRatSeries (c : ℚ) (n : ℕ) :
    (yauZaslowRatSeries c).coeff n = AlgebraicGeometry.yauZaslowRat c n := by
  rw [yauZaslowRatSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `yauZaslowRatSeries c` equals $1$. -/
@[simp, grind =]
theorem constantCoeff_yauZaslowRatSeries (c : ℚ) :
    PowerSeries.constantCoeff (yauZaslowRatSeries c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_yauZaslowRatSeries,
    AlgebraicGeometry.yauZaslowRat_zero]

/-- The K3 Yau–Zaslow generating power series $\sum_{g=0}^\infty N_{\mathrm{YZ}}(g) q^g$ in
$\mathbb{Q}\llbracket q \rrbracket$. -/
noncomputable def yauZaslowSeries : PowerSeries ℚ :=
  yauZaslowRatSeries 24

/-- Explicit defining formula for `ModularForm.yauZaslowSeries`. -/
theorem yauZaslowSeries_def : yauZaslowSeries = yauZaslowRatSeries 24 := by
  rw [yauZaslowSeries]

/-- The $g$-th coefficient of `yauZaslowSeries` is `AlgebraicGeometry.yauZaslowCount g`. -/
@[simp, grind =]
theorem coeff_yauZaslowSeries (g : ℕ) :
    yauZaslowSeries.coeff g = AlgebraicGeometry.yauZaslowCount g := by
  rw [yauZaslowSeries_def, coeff_yauZaslowRatSeries, AlgebraicGeometry.yauZaslowCount_def]

/-- The constant coefficient of `yauZaslowSeries` equals $1$. -/
@[simp, grind =]
theorem constantCoeff_yauZaslowSeries : PowerSeries.constantCoeff yauZaslowSeries = 1 := by
  rw [yauZaslowSeries_def, constantCoeff_yauZaslowRatSeries]

/-- The complex K3 Yau–Zaslow generating power series
$\sum_{g=0}^\infty N_{\mathrm{YZ}}(g) q^g \in \mathbb{C}\llbracket q \rrbracket$. -/
noncomputable def yauZaslowSeriesComplex : PowerSeries ℂ :=
  PowerSeries.mk fun g ↦ (AlgebraicGeometry.yauZaslowCount g : ℂ)

/-- Explicit defining formula for `ModularForm.yauZaslowSeriesComplex`. -/
theorem yauZaslowSeriesComplex_def :
    yauZaslowSeriesComplex = PowerSeries.mk fun g ↦ (AlgebraicGeometry.yauZaslowCount g : ℂ) := by
  rw [yauZaslowSeriesComplex]

/-- The $g$-th coefficient of `yauZaslowSeriesComplex` is
`(AlgebraicGeometry.yauZaslowCount g : ℂ)`. -/
@[simp, grind =]
theorem coeff_yauZaslowSeriesComplex (g : ℕ) :
    yauZaslowSeriesComplex.coeff g = (AlgebraicGeometry.yauZaslowCount g : ℂ) := by
  rw [yauZaslowSeriesComplex_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `yauZaslowSeriesComplex` equals $1$. -/
@[simp, grind =]
theorem constantCoeff_yauZaslowSeriesComplex :
    PowerSeries.constantCoeff yauZaslowSeriesComplex = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_yauZaslowSeriesComplex,
    AlgebraicGeometry.yauZaslowCount_zero, Rat.cast_one]

/-- Mapping `yauZaslowSeries` along `ℚ →+* ℂ` yields `yauZaslowSeriesComplex`. -/
theorem map_yauZaslowSeries_eq_complex :
    yauZaslowSeries.map (algebraMap ℚ ℂ) = yauZaslowSeriesComplex := by
  ext g
  simp

/-- Multiplicative addition law:
`yauZaslowRatSeries (a + b) = yauZaslowRatSeries a * yauZaslowRatSeries b`. -/
theorem yauZaslowRatSeries_add (a b : ℚ) :
    yauZaslowRatSeries (a + b) = yauZaslowRatSeries a * yauZaslowRatSeries b := by
  ext m
  rw [coeff_yauZaslowRatSeries, AlgebraicGeometry.yauZaslowRat_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Identification of `AlgebraicGeometry.divisorSumOne` with Mathlib's
`ArithmeticFunction.sigma 1`. -/
theorem divisorSumOne_eq_sigma_one (n : ℕ) :
    AlgebraicGeometry.divisorSumOne n = ArithmeticFunction.sigma 1 n := by
  rw [AlgebraicGeometry.divisorSumOne_def, ArithmeticFunction.sigma_apply]
  simp

/-- Formal logarithmic-derivative differential equation for `yauZaslowRatSeries c`:
$q \frac{d}{dq} F_c(q) = \bigl(c \sum_{n=1}^\infty \sigma_1(n) q^n\bigr) F_c(q)$. -/
theorem X_mul_derivative_yauZaslowRatSeries (c : ℚ) :
    PowerSeries.X * PowerSeries.derivative (yauZaslowRatSeries c) =
      (PowerSeries.C c *
        PowerSeries.mk (fun n ↦ if n = 0 then 0 else (AlgebraicGeometry.divisorSumOne n : ℚ))) *
        yauZaslowRatSeries c := by
  ext n
  rcases n with _ | m
  · simp [PowerSeries.coeff_mul]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_yauZaslowRatSeries,
      mul_comm, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [PowerSeries.coeff_mk, ite_true, zero_mul, add_zero]
    rw [AlgebraicGeometry.mul_yauZaslowRat_succ c m]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, ite_eq_right (by omega), coeff_yauZaslowRatSeries]

private lemma derivative_map_powerSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : PowerSeries R) :
    PowerSeries.derivative (g.map f) = (PowerSeries.derivative g).map f := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

/-- Complex logarithmic-derivative differential equation for `yauZaslowSeriesComplex`:
$q \frac{d}{dq} F_{24}(q) = 24 \bigl(\sum_{n=1}^\infty \sigma_1(n) q^n\bigr) F_{24}(q)$. -/
theorem X_mul_derivative_yauZaslowSeriesComplex :
    PowerSeries.X * PowerSeries.derivative yauZaslowSeriesComplex =
      (24 * TauCeti.divisorSumSeries (R := ℂ) 1) * yauZaslowSeriesComplex := by
  have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ))
    (X_mul_derivative_yauZaslowRatSeries 24)
  rw [map_mul, map_mul, map_mul, PowerSeries.map_X, PowerSeries.map_C,
    ← derivative_map_powerSeries] at hmap
  have hY : (yauZaslowRatSeries 24).map (algebraMap ℚ ℂ) = yauZaslowSeriesComplex := by
    rw [← yauZaslowSeries_def, map_yauZaslowSeries_eq_complex]
  have hS : (PowerSeries.mk (fun n ↦
      if n = 0 then (0 : ℚ) else (AlgebraicGeometry.divisorSumOne n : ℚ))).map
      (algebraMap ℚ ℂ) = TauCeti.divisorSumSeries (R := ℂ) 1 := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, TauCeti.coeff_divisorSumSeries,
      ← divisorSumOne_eq_sigma_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  rw [hY, hS] at hmap
  simpa [PowerSeries.C_eq_algebraMap, map_ofNat] using hmap

/-! ### 2. Shifted Discriminant Series, $E_2$ $q$-Expansion, and Formal Inverse Identity -/

/-- The shifted modular discriminant power series
$\widetilde{\Delta}(q) = \Delta(q)/q = \sum_{n=0}^\infty \tau(n + 1) q^n
\in \mathbb{C}\llbracket q \rrbracket$. -/
noncomputable def shiftedDiscriminantPowerSeries : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (ramanujanTau (n + 1) : ℂ)

/-- Explicit defining formula for `ModularForm.shiftedDiscriminantPowerSeries`. -/
theorem shiftedDiscriminantPowerSeries_def :
    shiftedDiscriminantPowerSeries = PowerSeries.mk fun n ↦ (ramanujanTau (n + 1) : ℂ) := by
  rw [shiftedDiscriminantPowerSeries]

/-- The $n$-th coefficient of `shiftedDiscriminantPowerSeries` is `(ramanujanTau (n + 1) : ℂ)`. -/
@[simp, grind =]
theorem coeff_shiftedDiscriminantPowerSeries (n : ℕ) :
    shiftedDiscriminantPowerSeries.coeff n = (ramanujanTau (n + 1) : ℂ) := by
  rw [shiftedDiscriminantPowerSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `shiftedDiscriminantPowerSeries` equals $\tau(1) = 1$. -/
@[simp, grind =]
theorem constantCoeff_shiftedDiscriminantPowerSeries :
    PowerSeries.constantCoeff shiftedDiscriminantPowerSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftedDiscriminantPowerSeries,
    zero_add, ramanujanTau_one, Int.cast_one]

/-- Factorization `qExpansion 1 discriminant = X * shiftedDiscriminantPowerSeries`. -/
theorem qExpansion_discriminant_eq_X_mul_shifted :
    qExpansion 1 discriminant = PowerSeries.X * shiftedDiscriminantPowerSeries := by
  ext n
  rcases n with _ | m
  · simp [← coe_ramanujanTau]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_shiftedDiscriminantPowerSeries, coe_ramanujanTau]

private lemma periodic_E2_comp_ofComplex :
    Function.Periodic (EisensteinSeries.E2 ∘ ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) + (τ : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  simp only [EisensteinSeries.E2_eq_tsum_cexp, coe_vadd, Complex.ofReal_one, hexp]

private lemma analyticAt_cuspFunction_E2 :
    AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
  analyticAt_cuspFunction_zero one_pos periodic_E2_comp_ofComplex E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2

/-- The $q$-expansion of the normalized weight-$2$ Eisenstein series $E_2$ is
$1 - 24 \sum_{n=1}^\infty \sigma_1(n) q^n$. -/
theorem qExpansion_E2 :
    qExpansion 1 EisensteinSeries.E2 = 1 - 24 * TauCeti.divisorSumSeries (R := ℂ) 1 := by
  ext m
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else -24 * σ 1 n) • 𝕢 1 τ ^ n)
        (EisensteinSeries.E2 τ) := fun τ ↦ by
    simpa [Function.Periodic.qParam, Complex.ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  rw [← UpperHalfPlane.qExpansion_coeff_unique one_pos analyticAt_cuspFunction_E2 hsum m]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]

/-- Coefficient formula for the $q$-expansion of $E_2$: $1$ at $m = 0$ and $-24\,\sigma_1(m)$ for
$m \ge 1$. -/
theorem qExpansion_E2_coeff (m : ℕ) :
    (qExpansion 1 EisensteinSeries.E2).coeff m =
      if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℂ) := by
  rw [qExpansion_E2]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]

/-- The $q$-expansion of the normalized derivative $D f = \frac{1}{2\pi i} f'$ satisfies
`qExpansion 1 (D f) = X * d⁄dX (qExpansion 1 f)`. -/
theorem qExpansion_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) :
    qExpansion 1 (Derivative.normalizedDerivOfComplex f) =
      PowerSeries.X * PowerSeries.derivative (qExpansion 1 f) := by
  have hanF := analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
  have hdiff := differentiableOn_cuspFunction_ball one_pos hfper hfhol hfbdd
  have hcusp : cuspFunction 1 (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝[≠] 0]
      fun q ↦ q * deriv (cuspFunction 1 f) q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqb
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (mem_ball_zero_iff.mp hqb) hq
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hqτ : 𝕢 1 (τ : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero hq
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
    have hev : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] (cuspFunction 1 f) ∘ (𝕢 1) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw,
        ← eq_cuspFunction ⟨w, hw⟩ one_ne_zero hfper]
    have hd1 : DifferentiableAt ℂ (cuspFunction 1 f) (𝕢 1 (τ : ℂ)) :=
      hqτ ▸ hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqb)
    have hd2 : HasDerivAt (𝕢 1) (2 * Real.pi * Complex.I * 𝕢 1 (τ : ℂ)) (τ : ℂ) := by
      simpa [mul_comm, Complex.ofReal_one, div_one] using
        TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)
    rw [Derivative.normalizedDerivOfComplex, hev.deriv_eq,
      (hd1.hasDerivAt.comp (τ : ℂ) hd2).deriv, hqτ]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcusp0 := TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hcusp
    (continuousAt_id.mul hanF.deriv.continuousAt)
  ext m
  rcases m with _ | m
  · simp [UpperHalfPlane.qExpansion_coeff, hcusp0.eq_of_nhds]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      UpperHalfPlane.qExpansion_coeff, UpperHalfPlane.qExpansion_coeff, hcusp0.iteratedDeriv_eq,
      iteratedDeriv_fun_mul (f := fun q ↦ q) contDiffAt_id hanF.deriv.contDiffAt,
      Finset.sum_eq_single 1]
    · simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, iteratedDeriv_fun_id_zero,
        ite_true, mul_one, Nat.add_sub_cancel, ← iteratedDeriv_succ', Nat.factorial_succ,
        Nat.cast_mul]
      have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1 : (m : ℂ) + 1 ≠ 0 := mod_cast m.succ_ne_zero
      field_simp [hfac, hm1]
    · intro i _ hi
      rw [iteratedDeriv_fun_id_zero, ite_eq_right hi, mul_zero, zero_mul]
    · exact absurd (Finset.mem_range.mpr (by omega))

private lemma cancel_X_mul {R : Type*} [CommRing R] {f g : PowerSeries R}
    (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using hn

/-- Formal logarithmic-derivative differential equation for `shiftedDiscriminantPowerSeries`:
$q \frac{d}{dq} \widetilde{\Delta}(q) = -24 \bigl(\sum_{n=1}^\infty \sigma_1(n) q^n\bigr)
\widetilde{\Delta}(q)$. -/
theorem X_mul_derivative_shiftedDiscriminantPowerSeries :
    PowerSeries.X * PowerSeries.derivative shiftedDiscriminantPowerSeries =
      (-24 * TauCeti.divisorSumSeries (R := ℂ) 1) * shiftedDiscriminantPowerSeries := by
  have hΔper : Function.Periodic (discriminant ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL
  have hΔan : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  have hDΔ := qExpansion_normalizedDerivOfComplex hΔper CuspForm.discriminant.holo'
    (ModularFormClass.bdd_at_infty CuspForm.discriminant)
  rw [normalizedDerivOfComplex_discriminant,
    UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_E2 hΔan,
    qExpansion_E2, qExpansion_discriminant_eq_X_mul_shifted] at hDΔ
  have hleib : PowerSeries.derivative (PowerSeries.X * shiftedDiscriminantPowerSeries) =
      shiftedDiscriminantPowerSeries +
        PowerSeries.X * PowerSeries.derivative shiftedDiscriminantPowerSeries := by
    have h := (PowerSeries.derivative : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧).leibniz PowerSeries.X
      shiftedDiscriminantPowerSeries
    simp only [smul_eq_mul, PowerSeries.derivative_X, mul_one] at h
    rw [h, add_comm]
  rw [hleib] at hDΔ
  refine cancel_X_mul ?_
  linear_combination -hDΔ

/-- The product `shiftedDiscriminantPowerSeries * yauZaslowSeriesComplex` has zero formal
derivative. -/
theorem derivative_shiftedDiscriminantPowerSeries_mul_yauZaslowSeriesComplex :
    PowerSeries.derivative (shiftedDiscriminantPowerSeries * yauZaslowSeriesComplex) = 0 := by
  refine cancel_X_mul ?_
  rw [mul_zero]
  have hleib := (PowerSeries.derivative : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧).leibniz
    shiftedDiscriminantPowerSeries yauZaslowSeriesComplex
  simp only [smul_eq_mul] at hleib
  rw [hleib, mul_add]
  calc PowerSeries.X * (shiftedDiscriminantPowerSeries *
          PowerSeries.derivative yauZaslowSeriesComplex) +
        PowerSeries.X * (yauZaslowSeriesComplex *
          PowerSeries.derivative shiftedDiscriminantPowerSeries)
      = shiftedDiscriminantPowerSeries *
          (PowerSeries.X * PowerSeries.derivative yauZaslowSeriesComplex) +
        yauZaslowSeriesComplex *
          (PowerSeries.X * PowerSeries.derivative shiftedDiscriminantPowerSeries) := by ring
    _ = 0 := by
        rw [X_mul_derivative_yauZaslowSeriesComplex,
          X_mul_derivative_shiftedDiscriminantPowerSeries]
        ring

/-- Formal inverse identity $(\Delta(q)/q) \cdot \sum_{g=0}^\infty N_{\mathrm{YZ}}(g) q^g = 1$
in $\mathbb{C}\llbracket q \rrbracket$. -/
theorem shiftedDiscriminantPowerSeries_mul_yauZaslowSeriesComplex :
    shiftedDiscriminantPowerSeries * yauZaslowSeriesComplex = 1 := by
  ext n
  rcases n with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · have hd := congrArg (PowerSeries.coeff m)
      derivative_shiftedDiscriminantPowerSeries_mul_yauZaslowSeriesComplex
    rw [PowerSeries.coeff_derivative, map_zero] at hd
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hc : (shiftedDiscriminantPowerSeries * yauZaslowSeriesComplex).coeff (m + 1) = 0 :=
      (mul_eq_zero.mp (by rwa [mul_comm])).resolve_left hm
    rw [hc, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]

/-- Commuted formal inverse identity
$\bigl(\sum_{g=0}^\infty N_{\mathrm{YZ}}(g) q^g\bigr) \cdot (\Delta(q)/q) = 1$
in $\mathbb{C}\llbracket q \rrbracket$. -/
theorem yauZaslowSeriesComplex_mul_shiftedDiscriminantPowerSeries :
    yauZaslowSeriesComplex * shiftedDiscriminantPowerSeries = 1 := by
  rw [mul_comm, shiftedDiscriminantPowerSeries_mul_yauZaslowSeriesComplex]

/-! ### 3. Integrality of Yau–Zaslow Counts -/

/-- Every K3 Yau–Zaslow rational curve count $N_{\mathrm{YZ}}(g) \in \mathbb{Q}$ is a natural
number. -/
theorem exists_yauZaslowCount_eq_natCast (g : ℕ) :
    ∃ k : ℕ, AlgebraicGeometry.yauZaslowCount g = (k : ℚ) := by
  let Sℤ : PowerSeries ℤ := PowerSeries.mk fun n ↦ ramanujanTau (n + 1)
  have hS0 : PowerSeries.constantCoeff Sℤ = (1 : ℤˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [Sℤ]
  let Tℤ : PowerSeries ℤ := PowerSeries.invOfUnit Sℤ 1
  have hST : Sℤ * Tℤ = 1 := PowerSeries.mul_invOfUnit Sℤ 1 hS0
  have hSmap : Sℤ.map (Int.castRingHom ℂ) = shiftedDiscriminantPowerSeries := by
    ext n
    simp [Sℤ]
  have hmap : shiftedDiscriminantPowerSeries * Tℤ.map (Int.castRingHom ℂ) = 1 := by
    rw [← hSmap, ← map_mul, hST, map_one]
  have hTeq : yauZaslowSeriesComplex = Tℤ.map (Int.castRingHom ℂ) := by
    calc yauZaslowSeriesComplex
        = yauZaslowSeriesComplex * (shiftedDiscriminantPowerSeries *
            Tℤ.map (Int.castRingHom ℂ)) := by rw [hmap, mul_one]
      _ = (yauZaslowSeriesComplex * shiftedDiscriminantPowerSeries) *
            Tℤ.map (Int.castRingHom ℂ) := by ring
      _ = Tℤ.map (Int.castRingHom ℂ) := by
          rw [yauZaslowSeriesComplex_mul_shiftedDiscriminantPowerSeries, one_mul]
  have hcoeff : (AlgebraicGeometry.yauZaslowCount g : ℂ) = ((Tℤ.coeff g : ℤ) : ℂ) := by
    have hg := congrArg (PowerSeries.coeff g) hTeq
    simpa [PowerSeries.coeff_map] using hg
  have hrat : AlgebraicGeometry.yauZaslowCount g = (Tℤ.coeff g : ℚ) :=
    Rat.cast_injective (α := ℂ) (by simpa using hcoeff)
  have hpos : (0 : ℤ) < Tℤ.coeff g := by
    have hq : (0 : ℚ) < (Tℤ.coeff g : ℚ) := hrat ▸ AlgebraicGeometry.yauZaslowCount_pos g
    exact_mod_cast hq
  refine ⟨(Tℤ.coeff g).toNat, ?_⟩
  rw [hrat]
  exact_mod_cast (Int.toNat_of_nonneg hpos.le).symm

/-- The natural-number K3 Yau–Zaslow count $N_{\mathrm{YZ}}(g) \in \mathbb{N}$. -/
def yauZaslowNat (g : ℕ) : ℕ :=
  (AlgebraicGeometry.yauZaslowCount g).num.toNat

/-- Explicit defining formula for `ModularForm.yauZaslowNat`. -/
theorem yauZaslowNat_def (g : ℕ) :
    yauZaslowNat g = (AlgebraicGeometry.yauZaslowCount g).num.toNat := by
  rw [yauZaslowNat]

/-- Casting `ModularForm.yauZaslowNat g` to `ℚ` recovers `AlgebraicGeometry.yauZaslowCount g`. -/
@[simp, grind =]
theorem coe_yauZaslowNat_rat (g : ℕ) :
    (yauZaslowNat g : ℚ) = AlgebraicGeometry.yauZaslowCount g := by
  obtain ⟨k, hk⟩ := exists_yauZaslowCount_eq_natCast g
  rw [yauZaslowNat_def, hk]
  simp

/-- Casting `ModularForm.yauZaslowNat g` to `ℂ` recovers
`(AlgebraicGeometry.yauZaslowCount g : ℂ)`. -/
@[simp, grind =]
theorem coe_yauZaslowNat_complex (g : ℕ) :
    (yauZaslowNat g : ℂ) = (AlgebraicGeometry.yauZaslowCount g : ℂ) := by
  rw [← coe_yauZaslowNat_rat, Rat.cast_natCast]

/-- Every natural-number Yau–Zaslow count `yauZaslowNat g` is strictly positive. -/
theorem yauZaslowNat_pos (g : ℕ) : 0 < yauZaslowNat g := by
  exact_mod_cast (coe_yauZaslowNat_rat g).symm ▸ AlgebraicGeometry.yauZaslowCount_pos g

/-- Genus-$0$ natural-number Yau–Zaslow count $N_{\mathrm{YZ}}(0) = 1$. -/
@[simp, grind =]
theorem yauZaslowNat_zero : yauZaslowNat 0 = 1 :=
  Nat.cast_injective (R := ℚ) (by simp)

/-- Genus-$1$ natural-number Yau–Zaslow count $N_{\mathrm{YZ}}(1) = 24$. -/
@[simp, grind =]
theorem yauZaslowNat_one : yauZaslowNat 1 = 24 :=
  Nat.cast_injective (R := ℚ) (by simp)

/-- Genus-$2$ natural-number Yau–Zaslow count $N_{\mathrm{YZ}}(2) = 324$. -/
@[simp, grind =]
theorem yauZaslowNat_two : yauZaslowNat 2 = 324 :=
  Nat.cast_injective (R := ℚ) (by simp)

/-- Genus-$3$ natural-number Yau–Zaslow count $N_{\mathrm{YZ}}(3) = 3200$. -/
@[simp, grind =]
theorem yauZaslowNat_three : yauZaslowNat 3 = 3200 :=
  Nat.cast_injective (R := ℚ) (by simp)

/-- Genus-$4$ natural-number Yau–Zaslow count $N_{\mathrm{YZ}}(4) = 25650$. -/
@[simp, grind =]
theorem yauZaslowNat_four : yauZaslowNat 4 = 25650 :=
  Nat.cast_injective (R := ℚ) (by simp)

/-! ### 4. Laurent $q$-Expansion and Analytic Convergence of $\Delta^{-1} = \eta^{-24}$ -/

/-- The cusp function of $\Delta^{-1}$ is meromorphic at $q = 0$. -/
theorem meromorphicAt_cuspFunction_inv_discriminant :
    MeromorphicAt (cuspFunction 1 fun τ ↦ (discriminant τ)⁻¹) 0 :=
  TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv
    (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL).meromorphicAt

/-- The Laurent $q$-expansion of $\Delta^{-1}$ equals
$q^{-1} \sum_{h=0}^\infty N_{\mathrm{YZ}}(h) q^h$. -/
theorem laurentQExpansion_inv_discriminant :
    lqExp (fun τ ↦ (discriminant τ)⁻¹) =
      HahnSeries.single (-1) 1 * (yauZaslowSeriesComplex : LaurentSeries ℂ) := by
  have hΔan : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  rw [show (fun τ : ℍ ↦ (discriminant τ)⁻¹) = discriminant⁻¹ from rfl,
    TauCeti.UpperHalfPlane.laurentQExpansion_inv hΔan.meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hΔan,
    qExpansion_discriminant_eq_X_mul_shifted, PowerSeries.coe_mul,
    HahnSeries.ofPowerSeries_X]
  refine inv_eq_of_mul_eq_one_right ?_
  calc (HahnSeries.single (1 : ℤ) (1 : ℂ) * (shiftedDiscriminantPowerSeries : LaurentSeries ℂ)) *
        (HahnSeries.single (-1 : ℤ) (1 : ℂ) * (yauZaslowSeriesComplex : LaurentSeries ℂ))
      = (HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1 : ℤ) (1 : ℂ)) *
          ((shiftedDiscriminantPowerSeries * yauZaslowSeriesComplex : PowerSeries ℂ) :
            LaurentSeries ℂ) := by rw [PowerSeries.coe_mul]; ring
    _ = 1 := by
        rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul, HahnSeries.single_zero_one,
          shiftedDiscriminantPowerSeries_mul_yauZaslowSeriesComplex, map_one, one_mul]

/-- The $n$-th Laurent $q$-coefficient of $\Delta^{-1}$ vanishes for $n < -1$ and equals
$N_{\mathrm{YZ}}(n + 1)$ for $n \ge -1$. -/
theorem laurentQExpansion_inv_discriminant_coeff (n : ℤ) :
    (lqExp (fun τ ↦ (discriminant τ)⁻¹)).coeff n =
      if n < -1 then 0 else (AlgebraicGeometry.yauZaslowCount (n + 1).toNat : ℂ) := by
  rw [laurentQExpansion_inv_discriminant, HahnSeries.coeff_single_mul, one_mul,
    sub_neg_eq_add, PowerSeries.coeff_coe]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rw [coeff_yauZaslowSeriesComplex]
    congr 2
    omega

private lemma periodic_qParam_mul_inv_discriminant :
    Function.Periodic ((fun τ : ℍ ↦ 𝕢 1 τ * (discriminant τ)⁻¹) ∘ ofComplex) 1 := by
  have hΔper : Function.Periodic (discriminant ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL
  have hqper := TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := 1)
  intro z
  have hq := hqper z
  have hΔ := hΔper z
  simp only [Function.comp_apply, Complex.ofReal_one] at hq hΔ ⊢
  rw [hq, hΔ]

private lemma mdifferentiable_qParam_mul_inv_discriminant :
    MDiff (fun τ : ℍ ↦ 𝕢 1 τ * (discriminant τ)⁻¹) :=
  (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).mul
    (CuspForm.discriminant.holo'.inv discriminant_ne_zero)

private lemma isBoundedAtImInfty_qParam_mul_inv_discriminant :
    IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ * (discriminant τ)⁻¹) := by
  have htend : Tendsto (fun τ : ℍ ↦ 𝕢 1 τ * (discriminant τ)⁻¹) atImInfty (𝓝 1) := by
    have hinv := TauCeti.ModularForm.tendsto_discriminant_div_qParam_atImInfty.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun τ ↦ by rw [inv_div, div_eq_mul_inv]
  exact htend.isBigO_one ℝ

/-- The width-$1$ $q$-expansion of $q / \Delta(\tau)$ is `yauZaslowSeriesComplex`. -/
theorem qExpansion_qParam_mul_inv_discriminant :
    qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * (discriminant τ)⁻¹) = yauZaslowSeriesComplex := by
  have hgAn : AnalyticAt ℂ (cuspFunction 1 fun τ : ℍ ↦ 𝕢 1 τ * (discriminant τ)⁻¹) 0 :=
    analyticAt_cuspFunction_zero one_pos periodic_qParam_mul_inv_discriminant
      mdifferentiable_qParam_mul_inv_discriminant isBoundedAtImInfty_qParam_mul_inv_discriminant
  have hΔAn : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  have hfun : (fun τ : ℍ ↦ 𝕢 1 τ * (discriminant τ)⁻¹) * discriminant =
      fun τ : ℍ ↦ 𝕢 1 τ := by
    funext τ
    simp [mul_assoc, inv_mul_cancel₀ (discriminant_ne_zero τ)]
  have hmul : qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * (discriminant τ)⁻¹) *
      qExpansion 1 discriminant = PowerSeries.X := by
    rw [← UpperHalfPlane.qExpansion_mul hgAn hΔAn, hfun,
      TauCeti.UpperHalfPlane.qExpansion_qParam one_pos]
  rw [qExpansion_discriminant_eq_X_mul_shifted] at hmul
  have hS : qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * (discriminant τ)⁻¹) *
      shiftedDiscriminantPowerSeries = 1 :=
    cancel_X_mul (by linear_combination hmul)
  calc qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * (discriminant τ)⁻¹)
      = (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * (discriminant τ)⁻¹) *
          shiftedDiscriminantPowerSeries) * yauZaslowSeriesComplex := by
        rw [mul_assoc, shiftedDiscriminantPowerSeries_mul_yauZaslowSeriesComplex, mul_one]
    _ = yauZaslowSeriesComplex := by rw [hS, one_mul]

/-- Analytic $q$-expansion of $\Delta(\tau)^{-1} = \eta(\tau)^{-24}$ on the entire upper
half-plane: $\sum_{h=0}^\infty N_{\mathrm{YZ}}(h)\,q^{h - 1} = \Delta(\tau)^{-1}$. -/
theorem hasSum_inv_discriminant_yauZaslow (τ : ℍ) :
    HasSum (fun h : ℕ ↦ (AlgebraicGeometry.yauZaslowCount h : ℂ) *
      𝕢 1 (τ : ℂ) ^ ((h : ℤ) - 1)) ((discriminant τ)⁻¹) := by
  have hsum := UpperHalfPlane.hasSum_qExpansion one_pos periodic_qParam_mul_inv_discriminant
    mdifferentiable_qParam_mul_inv_discriminant isBoundedAtImInfty_qParam_mul_inv_discriminant τ
  rw [qExpansion_qParam_mul_inv_discriminant] at hsum
  have hq : 𝕢 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hmul := hsum.mul_left (𝕢 1 (τ : ℂ))⁻¹
  convert hmul using 1
  · funext h
    rw [coeff_yauZaslowSeriesComplex, smul_eq_mul, zpow_sub₀ hq, zpow_natCast, zpow_one,
      div_eq_mul_inv]
    ring
  · rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- Analytic $q$-expansion of the inverse Dedekind eta product across the upper half-plane:
$\sum_{h=0}^\infty N_{\mathrm{YZ}}(h)\,q^h = \prod_{n=1}^\infty (1 - q^n)^{-24}$. -/
theorem hasSum_tprod_inv_eta_yauZaslow (τ : ℍ) :
    HasSum (fun h : ℕ ↦ (AlgebraicGeometry.yauZaslowCount h : ℂ) * 𝕢 1 (τ : ℂ) ^ h)
      (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (n + 1))⁻¹ ^ 24) := by
  have hsum := UpperHalfPlane.hasSum_qExpansion one_pos periodic_qParam_mul_inv_discriminant
    mdifferentiable_qParam_mul_inv_discriminant isBoundedAtImInfty_qParam_mul_inv_discriminant τ
  rw [qExpansion_qParam_mul_inv_discriminant] at hsum
  have hq : 𝕢 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hmult : Multipliable fun n : ℕ ↦ (1 - eta_q n (τ : ℂ)) ^ 24 :=
    (multipliableLocallyUniformlyOn_eta.multipliable τ.coe_im_pos).pow 24
  have hne : ∏' n : ℕ, (1 - eta_q n (τ : ℂ)) ^ 24 ≠ 0 := by
    intro h0
    have hΔ0 := discriminant_eq_q_prod τ
    rw [h0, mul_zero] at hΔ0
    exact discriminant_ne_zero τ hΔ0
  have hprod : 𝕢 1 (τ : ℂ) * (discriminant τ)⁻¹ =
      ∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (n + 1))⁻¹ ^ 24 := by
    rw [discriminant_eq_q_prod τ, mul_inv_rev, ← mul_assoc, mul_comm (𝕢 1 (τ : ℂ)), mul_assoc,
      mul_inv_cancel₀ hq, mul_one, ← hmult.tprod_inv₀ hne]
    refine tprod_congr fun n ↦ ?_
    rw [inv_pow]
  rw [hprod] at hsum
  simpa [coeff_yauZaslowSeriesComplex, smul_eq_mul] using hsum

/-- Pointwise `tsum` equality $\sum_{h=0}^\infty N_{\mathrm{YZ}}(h)\,q^h =
\prod_{n=1}^\infty (1 - q^n)^{-24}$ on the upper half-plane. -/
theorem tsum_yauZaslow_eq_tprod_inv_eta (τ : ℍ) :
    ∑' h : ℕ, (AlgebraicGeometry.yauZaslowCount h : ℂ) * 𝕢 1 (τ : ℂ) ^ h =
      ∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (n + 1))⁻¹ ^ 24 :=
  (hasSum_tprod_inv_eta_yauZaslow τ).tsum_eq

/-! ### 5. Weight-$-2$ Weakly Holomorphic Modular Form $E_4 E_6 / \Delta$ -/

/-- The weight-$-2$ weakly holomorphic modular form $E_4(\tau) E_6(\tau) / \Delta(\tau)$ on the
upper half-plane. -/
noncomputable def e4MulE6DivDiscriminant (τ : ℍ) : ℂ :=
  E₄ τ * E₆ τ / discriminant τ

/-- Explicit defining formula for `ModularForm.e4MulE6DivDiscriminant`. -/
theorem e4MulE6DivDiscriminant_def (τ : ℍ) :
    e4MulE6DivDiscriminant τ = E₄ τ * E₆ τ / discriminant τ := by
  rw [e4MulE6DivDiscriminant]

/-- Pointwise evaluation of `e4MulE6DivDiscriminant`. -/
@[simp, grind =]
theorem e4MulE6DivDiscriminant_apply (τ : ℍ) :
    e4MulE6DivDiscriminant τ = E₄ τ * E₆ τ / discriminant τ := by
  rw [e4MulE6DivDiscriminant]

/-- `e4MulE6DivDiscriminant` is holomorphic on the upper half-plane. -/
theorem mdifferentiable_e4MulE6DivDiscriminant : MDiff e4MulE6DivDiscriminant :=
  ((ModularForm.holo' E₄).mul (ModularForm.holo' E₆)).div CuspForm.discriminant.holo'
    discriminant_ne_zero

/-- Weight-$-2$ $\mathrm{SL}_2(\mathbb{Z})$-slash invariance of $E_4 E_6 / \Delta$. -/
theorem e4MulE6DivDiscriminant_slash (γ : SL(2, ℤ)) :
    e4MulE6DivDiscriminant ∣[(-2 : ℤ)] γ = e4MulE6DivDiscriminant := by
  have hγ : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨γ, rfl⟩
  have hE : (⇑AlgebraicGeometry.e4MulE6ModularForm ∣[(10 : ℤ)]
      Matrix.SpecialLinearGroup.mapGL ℝ γ) = ⇑AlgebraicGeometry.e4MulE6ModularForm := by
    simpa using SlashInvariantForm.slash_action_eqn AlgebraicGeometry.e4MulE6ModularForm _ hγ
  have hΔ : (⇑CuspForm.discriminant ∣[(12 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) =
      ⇑CuspForm.discriminant := by
    simpa using SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ hγ
  have hfun : e4MulE6DivDiscriminant =
      ⇑AlgebraicGeometry.e4MulE6ModularForm / ⇑CuspForm.discriminant := rfl
  rw [hfun, show (-2 : ℤ) = (10 : ℤ) - 12 by decide, div_slash_SL2]
  change (⇑AlgebraicGeometry.e4MulE6ModularForm ∣[(10 : ℤ)]
      Matrix.SpecialLinearGroup.mapGL ℝ γ) /
    (⇑CuspForm.discriminant ∣[(12 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) = _
  rw [hE, hΔ]

/-- The cusp function of $E_4 E_6 / \Delta$ is meromorphic at $q = 0$. -/
theorem meromorphicAt_cuspFunction_e4MulE6DivDiscriminant :
    MeromorphicAt (cuspFunction 1 e4MulE6DivDiscriminant) 0 := by
  have hE : AnalyticAt ℂ (cuspFunction 1 ⇑AlgebraicGeometry.e4MulE6ModularForm) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero AlgebraicGeometry.e4MulE6ModularForm one_pos
      one_mem_strictPeriods_SL
  have hΔ : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div hE.meromorphicAt hΔ.meromorphicAt

/-- Integer $q$-expansion coefficients of $E_4 E_6 = E_{10}$: $1$ at $n = 0$ and
$-264\,\sigma_9(n)$ for $n \ge 1$. -/
def e4MulE6IntCoeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else -264 * (ArithmeticFunction.sigma 9 n : ℤ)

/-- Explicit defining formula for `ModularForm.e4MulE6IntCoeff`. -/
theorem e4MulE6IntCoeff_def (n : ℕ) :
    e4MulE6IntCoeff n = if n = 0 then 1 else -264 * (ArithmeticFunction.sigma 9 n : ℤ) := by
  rw [e4MulE6IntCoeff]

/-- Constant coefficient `e4MulE6IntCoeff 0 = 1`. -/
@[simp, grind =]
theorem e4MulE6IntCoeff_zero : e4MulE6IntCoeff 0 = 1 := by
  rw [e4MulE6IntCoeff_def]
  simp

/-- Linear coefficient `e4MulE6IntCoeff 1 = -264`. -/
@[simp, grind =]
theorem e4MulE6IntCoeff_one : e4MulE6IntCoeff 1 = -264 := by
  rw [e4MulE6IntCoeff_def]
  simp

/-- Quadratic coefficient `e4MulE6IntCoeff 2 = -135432`. -/
theorem e4MulE6IntCoeff_two : e4MulE6IntCoeff 2 = -135432 := by
  rw [e4MulE6IntCoeff_def]
  norm_num [ArithmeticFunction.sigma_apply, Nat.prime_two.divisors]

/-- Casting `e4MulE6IntCoeff n` to `ℂ` yields the $n$-th $q$-expansion coefficient of $E_4 E_6$. -/
theorem coe_e4MulE6IntCoeff (n : ℕ) :
    (e4MulE6IntCoeff n : ℂ) = (qExpansion 1 (fun τ ↦ E₄ τ * E₆ τ)).coeff n := by
  change (e4MulE6IntCoeff n : ℂ) = (qExpansion 1 AlgebraicGeometry.e4MulE6ModularForm).coeff n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [AlgebraicGeometry.e4MulE6ModularForm_qExpansion_coeff_zero]
  · rw [e4MulE6IntCoeff_def, ite_eq_right hn,
      AlgebraicGeometry.e4MulE6ModularForm_qExpansion_coeff_pos (Nat.pos_of_ne_zero hn)]
    push_cast
    rfl

/-- Integer Laurent $q$-expansion coefficients of $E_4 E_6 / \Delta$: zero for $n < -1$, and the
convolution $\sum_{h=0}^{n+1} c_{E_4 E_6}(n + 1 - h)\,N_{\mathrm{YZ}}(h)$ for $n \ge -1$. -/
def e4MulE6DivDeltaCoeff (n : ℤ) : ℤ :=
  if n < -1 then 0
  else ∑ h ∈ Finset.range ((n + 1).toNat + 1),
    e4MulE6IntCoeff ((n + 1).toNat - h) * (yauZaslowNat h : ℤ)

/-- Explicit defining formula for `ModularForm.e4MulE6DivDeltaCoeff`. -/
theorem e4MulE6DivDeltaCoeff_def (n : ℤ) :
    e4MulE6DivDeltaCoeff n =
      if n < -1 then 0
      else ∑ h ∈ Finset.range ((n + 1).toNat + 1),
        e4MulE6IntCoeff ((n + 1).toNat - h) * (yauZaslowNat h : ℤ) := by
  rw [e4MulE6DivDeltaCoeff]

/-- All Laurent coefficients of $E_4 E_6 / \Delta$ below $q^{-1}$ vanish. -/
@[simp, grind =]
theorem e4MulE6DivDeltaCoeff_of_lt_neg_one {n : ℤ} (hn : n < -1) :
    e4MulE6DivDeltaCoeff n = 0 := by
  rw [e4MulE6DivDeltaCoeff_def, ite_eq_left hn]

/-- Convolution formula for `e4MulE6DivDeltaCoeff` at shifted natural index `(n : ℤ) - 1`. -/
theorem e4MulE6DivDeltaCoeff_natCast_sub_one (n : ℕ) :
    e4MulE6DivDeltaCoeff ((n : ℤ) - 1) =
      ∑ h ∈ Finset.range (n + 1), e4MulE6IntCoeff (n - h) * (yauZaslowNat h : ℤ) := by
  rw [e4MulE6DivDeltaCoeff_def, ite_eq_right (by omega), show ((n : ℤ) - 1 + 1).toNat = n by omega]

/-- Rational convolution formula for `e4MulE6DivDeltaCoeff ((n : ℤ) - 1)` against
`AlgebraicGeometry.yauZaslowCount`. -/
theorem cast_e4MulE6DivDeltaCoeff_natCast_sub_one_rat (n : ℕ) :
    (e4MulE6DivDeltaCoeff ((n : ℤ) - 1) : ℚ) =
      ∑ h ∈ Finset.range (n + 1),
        (e4MulE6IntCoeff (n - h) : ℚ) * AlgebraicGeometry.yauZaslowCount h := by
  rw [e4MulE6DivDeltaCoeff_natCast_sub_one]
  push_cast
  exact Finset.sum_congr rfl fun h _ ↦ by rw [coe_yauZaslowNat_rat]

/-- Rational convolution formula for `e4MulE6DivDeltaCoeff m` at every integer `m ≥ -1`. -/
theorem cast_e4MulE6DivDeltaCoeff_rat {m : ℤ} (hm : -1 ≤ m) :
    (e4MulE6DivDeltaCoeff m : ℚ) =
      ∑ h ∈ Finset.range (m + 2).toNat,
        (e4MulE6IntCoeff ((m + 2).toNat - 1 - h) : ℚ) * AlgebraicGeometry.yauZaslowCount h := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) - 1 := ⟨(m + 1).toNat, by omega⟩
  rw [cast_e4MulE6DivDeltaCoeff_natCast_sub_one_rat,
    show ((n : ℤ) - 1 + 2).toNat = n + 1 by omega]
  simp

/-- The $q^{-2}$-coefficient of $E_4 E_6 / \Delta$ vanishes. -/
@[grind =]
theorem e4MulE6DivDeltaCoeff_neg_two : e4MulE6DivDeltaCoeff (-2) = 0 :=
  e4MulE6DivDeltaCoeff_of_lt_neg_one (by decide)

/-- The $q^{-1}$-coefficient of $E_4 E_6 / \Delta$ equals $1$. -/
@[simp, grind =]
theorem e4MulE6DivDeltaCoeff_neg_one : e4MulE6DivDeltaCoeff (-1) = 1 := by
  simpa using e4MulE6DivDeltaCoeff_natCast_sub_one 0

/-- The constant ($q^0$) coefficient of $E_4 E_6 / \Delta$ equals $-240$. -/
@[simp, grind =]
theorem e4MulE6DivDeltaCoeff_zero : e4MulE6DivDeltaCoeff 0 = -240 := by
  have h := e4MulE6DivDeltaCoeff_natCast_sub_one 1
  simp only [Nat.cast_one, sub_self, Finset.sum_range_succ, Nat.sub_zero,
    Nat.sub_self, e4MulE6IntCoeff_one, e4MulE6IntCoeff_zero, yauZaslowNat_zero,
    yauZaslowNat_one] at h
  norm_num at h
  exact h

/-- The $q^1$-coefficient of $E_4 E_6 / \Delta$ equals $-141444$. -/
@[simp, grind =]
theorem e4MulE6DivDeltaCoeff_one : e4MulE6DivDeltaCoeff 1 = -141444 := by
  have h := e4MulE6DivDeltaCoeff_natCast_sub_one 2
  rw [show ((2 : ℕ) : ℤ) - 1 = 1 by decide] at h
  simp only [Finset.sum_range_succ, Nat.sub_zero, Nat.sub_self,
    show 2 - 1 = 1 by decide, e4MulE6IntCoeff_two, e4MulE6IntCoeff_one, e4MulE6IntCoeff_zero,
    yauZaslowNat_zero, yauZaslowNat_one, yauZaslowNat_two] at h
  norm_num at h
  exact h

/-- The $n$-th Laurent $q$-expansion coefficient of $E_4 E_6 / \Delta$ equals
`(e4MulE6DivDeltaCoeff n : ℂ)` for every $n \in \mathbb{Z}$. -/
theorem laurentQExpansion_e4MulE6DivDiscriminant_coeff (n : ℤ) :
    (lqExp e4MulE6DivDiscriminant).coeff n = (e4MulE6DivDeltaCoeff n : ℂ) := by
  have hE : AnalyticAt ℂ (cuspFunction 1 ⇑AlgebraicGeometry.e4MulE6ModularForm) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero AlgebraicGeometry.e4MulE6ModularForm one_pos
      one_mem_strictPeriods_SL
  have hfun : e4MulE6DivDiscriminant =
      ⇑AlgebraicGeometry.e4MulE6ModularForm * fun τ ↦ (discriminant τ)⁻¹ := by
    funext τ
    simp [e4MulE6DivDiscriminant_apply, div_eq_mul_inv]
  have hlq : lqExp e4MulE6DivDiscriminant =
      HahnSeries.single (-1) 1 *
        ((qExpansion 1 AlgebraicGeometry.e4MulE6ModularForm * yauZaslowSeriesComplex :
          PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [hfun, TauCeti.UpperHalfPlane.laurentQExpansion_mul hE.meromorphicAt
        meromorphicAt_cuspFunction_inv_discriminant,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hE,
      laurentQExpansion_inv_discriminant, PowerSeries.coe_mul]
    ring
  rw [hlq, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, PowerSeries.coeff_coe]
  rcases lt_or_ge n (-1) with hlt | hge
  · rw [ite_eq_left (by omega), e4MulE6DivDeltaCoeff_of_lt_neg_one hlt, Int.cast_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) - 1 := ⟨(n + 1).toNat, by omega⟩
    rw [ite_eq_right (by omega), show ((m : ℤ) - 1 + 1).natAbs = m by omega,
      e4MulE6DivDeltaCoeff_natCast_sub_one, mul_comm, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hcoeff : (qExpansion 1 AlgebraicGeometry.e4MulE6ModularForm).coeff (m - h) =
        (e4MulE6IntCoeff (m - h) : ℂ) := (coe_e4MulE6IntCoeff (m - h)).symm
    rw [coeff_yauZaslowSeriesComplex, ← coe_yauZaslowNat_complex, hcoeff]
    ring

/-- The cusp function of $E_4 E_6 / \Delta$ has a simple pole at $q = 0$ (order $-1$). -/
@[simp]
theorem meromorphicOrderAt_cuspFunction_e4MulE6DivDiscriminant :
    meromorphicOrderAt (cuspFunction 1 e4MulE6DivDiscriminant) 0 = -1 := by
  rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion
    meromorphicAt_cuspFunction_e4MulE6DivDiscriminant]
  apply le_antisymm
  · exact HahnSeries.orderTop_le_of_coeff_ne_zero (by
      rw [laurentQExpansion_e4MulE6DivDiscriminant_coeff, e4MulE6DivDeltaCoeff_neg_one]
      norm_num)
  · rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    rw [laurentQExpansion_e4MulE6DivDiscriminant_coeff,
      e4MulE6DivDeltaCoeff_of_lt_neg_one (WithTop.coe_lt_coe.mp hn), Int.cast_zero]

/-- The cusp function of $E_4 E_6 / \Delta$ has meromorphic order at least $-1$ at $q = 0$. -/
theorem neg_one_le_meromorphicOrderAt_cuspFunction_e4MulE6DivDiscriminant :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 e4MulE6DivDiscriminant) 0 := by
  simp

/-- Analytic Laurent $q$-series convergence of $E_4(\tau) E_6(\tau) / \Delta(\tau)$ across the
entire upper half-plane:
$\sum_{m=0}^\infty c_{E_4 E_6 / \Delta}(m - 1)\,q^{m - 1} = E_4(\tau) E_6(\tau) / \Delta(\tau)$. -/
theorem hasSum_e4MulE6DivDiscriminant (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (e4MulE6DivDeltaCoeff ((m : ℤ) - 1) : ℂ) *
      𝕢 1 (τ : ℂ) ^ ((m : ℤ) - 1)) (e4MulE6DivDiscriminant τ) := by
  have hEper : Function.Periodic (⇑AlgebraicGeometry.e4MulE6ModularForm ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex AlgebraicGeometry.e4MulE6ModularForm
      one_mem_strictPeriods_SL
  have hgper : Function.Periodic
      ((fun z : ℍ ↦ 𝕢 1 z * e4MulE6DivDiscriminant z) ∘ ofComplex) 1 := by
    intro z
    have hE := hEper z
    have hqΔ := periodic_qParam_mul_inv_discriminant z
    simp only [Function.comp_apply, e4MulE6DivDiscriminant_apply,
      AlgebraicGeometry.e4MulE6ModularForm_apply] at hE hqΔ ⊢
    calc 𝕢 1 (ofComplex (z + 1) : ℂ) *
            (E₄ (ofComplex (z + 1)) * E₆ (ofComplex (z + 1)) / discriminant (ofComplex (z + 1)))
        = (E₄ (ofComplex (z + 1)) * E₆ (ofComplex (z + 1))) *
            (𝕢 1 (ofComplex (z + 1) : ℂ) * (discriminant (ofComplex (z + 1)))⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ = (E₄ (ofComplex z) * E₆ (ofComplex z)) *
            (𝕢 1 (ofComplex z : ℂ) * (discriminant (ofComplex z))⁻¹) := by
          rw [hE, hqΔ]
      _ = 𝕢 1 (ofComplex z : ℂ) *
            (E₄ (ofComplex z) * E₆ (ofComplex z) / discriminant (ofComplex z)) := by
          rw [div_eq_mul_inv]; ring
  have hghol : MDiff (fun z : ℍ ↦ 𝕢 1 z * e4MulE6DivDiscriminant z) :=
    (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).mul
      mdifferentiable_e4MulE6DivDiscriminant
  have hgbdd : IsBoundedAtImInfty (fun z : ℍ ↦ 𝕢 1 z * e4MulE6DivDiscriminant z) := by
    have hEq : (fun z : ℍ ↦ 𝕢 1 z * e4MulE6DivDiscriminant z) =
        ⇑AlgebraicGeometry.e4MulE6ModularForm * fun z : ℍ ↦ 𝕢 1 z * (discriminant z)⁻¹ := by
      funext z
      simp only [Pi.mul_apply, e4MulE6DivDiscriminant_apply,
        AlgebraicGeometry.e4MulE6ModularForm_apply, div_eq_mul_inv]
      ring
    rw [hEq]
    exact (ModularFormClass.bdd_at_infty AlgebraicGeometry.e4MulE6ModularForm).mul
      isBoundedAtImInfty_qParam_mul_inv_discriminant
  have hsum := UpperHalfPlane.hasSum_qExpansion one_pos hgper hghol hgbdd τ
  have hcoeff (m : ℕ) : (qExpansion 1 fun z : ℍ ↦ 𝕢 1 z * e4MulE6DivDiscriminant z).coeff m =
      (e4MulE6DivDeltaCoeff ((m : ℤ) - 1) : ℂ) := by
    have hlq := TauCeti.UpperHalfPlane.laurentQExpansion_coeff_natCast_sub one_pos
      meromorphicAt_cuspFunction_e4MulE6DivDiscriminant (k := 1)
      neg_one_le_meromorphicOrderAt_cuspFunction_e4MulE6DivDiscriminant m
    simp only [Nat.cast_one, pow_one] at hlq
    rw [← hlq, laurentQExpansion_e4MulE6DivDiscriminant_coeff]
  have hq : 𝕢 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hmul := hsum.mul_left (𝕢 1 (τ : ℂ))⁻¹
  convert hmul using 1
  · funext m
    rw [hcoeff m, smul_eq_mul, zpow_sub₀ hq, zpow_natCast, zpow_one, div_eq_mul_inv]
    ring
  · rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- Zero witness on $\mathbb{H}$: $E_4(i) E_6(i) / \Delta(i) = 0$. -/
@[grind =]
theorem e4MulE6DivDiscriminant_I : e4MulE6DivDiscriminant UpperHalfPlane.I = 0 := by
  rw [e4MulE6DivDiscriminant_apply, TauCeti.ModularForm.E₆_I, mul_zero, zero_div]

/-- Nonvanishing witness on $\mathbb{H}$: `e4MulE6DivDiscriminant` does not vanish identically on
$\mathbb{H}$. -/
theorem exists_e4MulE6DivDiscriminant_ne_zero : ∃ τ : ℍ, e4MulE6DivDiscriminant τ ≠ 0 := by
  by_contra! hzero
  have h0 : e4MulE6DivDiscriminant = 0 := funext hzero
  have hc := laurentQExpansion_e4MulE6DivDiscriminant_coeff (-1)
  rw [h0, TauCeti.UpperHalfPlane.laurentQExpansion_zero, HahnSeries.coeff_zero,
    e4MulE6DivDeltaCoeff_neg_one, Int.cast_one] at hc
  exact zero_ne_one hc

end ModularForm
