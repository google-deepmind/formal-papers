module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import PaperLib.Analysis.NonlinearKineticDecoupling.VlasovGevrey

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Penrose Linear Stability, Periodic Poisson Parseval Identity, and Maxwellian Moments

Analytical infrastructure for periodic Vlasov–Poisson stability and nonlinear Landau damping on
$\mathbb{T}^d \times \mathbb{R}^d$:
1. The Penrose dispersion symbol `penroseSymbol` and predicate `PenroseLinearlyStable`, proving
   unconditionally that `standardMaxwellian d` is Penrose linearly stable (margin $1 / 2$) in every
   dimension $d$ while `penroseTwoStreamEquilibrium` on $\mathbb{R}^2$ violates it along $k=(1,0)$.
2. Standard Maxwellian equilibria (`isVlasovPoissonSolution_standardMaxwellian`,
   `isFreeTransportSolution_standardMaxwellian`), smoothness, velocity moments, and Gevrey–Fourier
   integrability.
3. Periodic scalar/vector Bessel-potential Sobolev norms on $\mathbb{T}^d$ (with positive and
   negative witnesses), Vlasov–Poisson energies, periodic Fourier multiplier identities, and the
   unconditional Parseval identity for `electricEnergy`.

## Main declarations

- `MeasureTheory.penroseLaplaceIntegrand`, `MeasureTheory.penroseSymbol`,
  `MeasureTheory.PenroseLinearlyStable`, `MeasureTheory.penrose_one_le_norm_intModeToEuclid`,
  `MeasureTheory.penrose_fourier_standardMaxwellian`,
  `MeasureTheory.penroseLinearlyStable_standardMaxwellian`,
  `MeasureTheory.penroseTwoStreamEquilibrium`, `MeasureTheory.penrose_not_linearlyStable_twoStream`
- `MeasureTheory.integral_standardMaxwellian`, `MeasureTheory.contDiff_standardMaxwellian`,
  `MeasureTheory.isVlasovPoissonSolution_standardMaxwellian`,
  `MeasureTheory.isFreeTransportSolution_standardMaxwellian`,
  `MeasureTheory.integral_smul_standardMaxwellian`,
  `MeasureTheory.integral_norm_sq_standardMaxwellian`,
  `MeasureTheory.integrable_rpow_norm_rexp_neg_mul_sq`,
  `MeasureTheory.integrable_rpow_norm_standardMaxwellian`,
  `MeasureTheory.integrable_fourier_gevrey_standardMaxwellian`
- `MeasureTheory.landauDampingTorusSobolevENorm`, `MeasureTheory.landauDampingTorusSobolevNorm`,
  `MeasureTheory.LandauDampingMemTorusSobolev`, `MeasureTheory.landauDampingVecSobolevENorm`,
  `MeasureTheory.landauDampingVecSobolevNorm`, `MeasureTheory.LandauDampingMemVecSobolev`,
  `MeasureTheory.electricEnergy`, `MeasureTheory.landauDampingKineticEnergy`,
  `MeasureTheory.landauDampingTotalEnergy`, `MeasureTheory.landauDampingInitialEnergy`,
  `MeasureTheory.integral_mFourier_eq`, `MeasureTheory.hasSum_prod_mFourierCoeff_continuous`,
  `MeasureTheory.electricEnergy_mFourierCoeff_vlasovElectricField`,
  `MeasureTheory.electricEnergy_eq_tsum_of_isVlasovPoissonSolution`,
  `MeasureTheory.electricEnergy_le_half_sq_vecSobolevNorm`

## References

* Jaemin Oh, Seung Yeon Cho, Seok-Bae Yun, Eunbyung Park, Youngjoon Hong, *Separable
  Physics-informed Neural Networks for Solving the BGK Model of the Boltzmann Equation*,
  arXiv:2403.06342 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real FourierTransform
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MeasureTheory

private lemma norm_sq_intModeToEuclid {d : ℕ} (k : Fin d → ℤ) :
    ‖intModeToEuclid k‖ ^ 2 = ∑ i : Fin d, (k i : ℝ) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [intModeToEuclid_apply, Real.norm_eq_abs, sq_abs]

private lemma standardMaxwellian_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    standardMaxwellian d v = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) := by
  rw [standardMaxwellian_apply, globalMaxwellian_apply]; simp

private lemma integrable_rexp_neg_mul_sq {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ rexp (-a * ‖v‖ ^ 2)) volume :=
  (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) (b := (a : ℂ)) (by simpa using ha) 0 0).norm.congr
    (.of_forall fun v ↦ by
      dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; congr 1; simp [sq])

/-! ### Section 1: Penrose Linear Stability and Two-Stream Instability -/

section PenroseStability

/-- Pointwise Laplace–Fourier integrand $e^{-z \tau} \tau \widehat{f^0}(\tau k)$ appearing in the
linearized Vlasov–Poisson Volterra dispersion symbol for background velocity profile
$f^0 : \mathbb{R}^d \to \mathbb{R}$, spatial wavevector $k \in \mathbb{Z}^d$, complex frequency
$z \in \mathbb{C}$, and elapsed time $\tau \in \mathbb{R}$. -/
noncomputable def penroseLaplaceIntegrand {d : ℕ} (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin d → ℤ) (z : ℂ) (τ : ℝ) : ℂ :=
  Complex.exp (-z * (τ : ℂ)) * (τ : ℂ) * 𝓕 (fun v ↦ (f₀ v : ℂ)) (τ • intModeToEuclid k)

/-- Evaluation formula for `penroseLaplaceIntegrand`. -/
@[simp, grind =]
lemma penroseLaplaceIntegrand_apply {d : ℕ} (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin d → ℤ) (z : ℂ) (τ : ℝ) :
    penroseLaplaceIntegrand f₀ k z τ =
      Complex.exp (-z * (τ : ℂ)) * (τ : ℂ) * 𝓕 (fun v ↦ (f₀ v : ℂ)) (τ • intModeToEuclid k) := rfl

/-- Linearized Vlasov–Poisson Penrose dispersion symbol
$1 + \int_0^\infty e^{-z \tau} \tau \widehat{f^0}(\tau k) \, d\tau$ at spatial mode
$k \in \mathbb{Z}^d$ and complex Laplace parameter $z \in \mathbb{C}$. -/
noncomputable def penroseSymbol {d : ℕ} (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin d → ℤ) (z : ℂ) : ℂ :=
  1 + ∫ τ in Set.Ioi (0 : ℝ), penroseLaplaceIntegrand f₀ k z τ

/-- Evaluation formula for `penroseSymbol`. -/
@[simp, grind =]
lemma penroseSymbol_apply {d : ℕ} (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin d → ℤ) (z : ℂ) :
    penroseSymbol f₀ k z = 1 + ∫ τ in Set.Ioi (0 : ℝ), penroseLaplaceIntegrand f₀ k z τ := rfl

/-- Penrose linear stability condition for a homogeneous velocity equilibrium
$f^0 : \mathbb{R}^d \to \mathbb{R}$: for every nonzero spatial wavevector
$k \in \mathbb{Z}^d \setminus \{0\}$ and right half-plane frequency $z \in \mathbb{C}$ with
$\mathrm{Re}\, z \ge 0$, the Volterra kernel integrand is Lebesgue integrable on $(0, \infty)$ and
$\lvert 1 + \int_0^\infty e^{-z \tau} \tau \widehat{f^0}(\tau k) \, d\tau \rvert \ge \kappa$ for a
uniform positive stability margin $\kappa > 0$. -/
def PenroseLinearlyStable {d : ℕ} (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ k : Fin d → ℤ, k ≠ 0 → ∀ z : ℂ, 0 ≤ z.re →
      IntegrableOn (penroseLaplaceIntegrand f₀ k z) (Set.Ioi (0 : ℝ)) volume) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ k : Fin d → ℤ, k ≠ 0 → ∀ z : ℂ, 0 ≤ z.re →
      κ ≤ ‖penroseSymbol f₀ k z‖

/-- Definitional characterization of `PenroseLinearlyStable`. -/
@[grind =]
lemma penroseLinearlyStable_iff {d : ℕ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} :
    PenroseLinearlyStable f₀ ↔
      (∀ k : Fin d → ℤ, k ≠ 0 → ∀ z : ℂ, 0 ≤ z.re →
          IntegrableOn (penroseLaplaceIntegrand f₀ k z) (Set.Ioi (0 : ℝ)) volume) ∧
        ∃ κ : ℝ, 0 < κ ∧ ∀ k : Fin d → ℤ, k ≠ 0 → ∀ z : ℂ, 0 ≤ z.re →
          κ ≤ ‖penroseSymbol f₀ k z‖ := Iff.rfl

/-- Integrability of the Laplace–Fourier Volterra integrand on $(0, \infty)$ for a Penrose-stable
equilibrium. -/
lemma PenroseLinearlyStable.integrableOn {d : ℕ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : PenroseLinearlyStable f₀) {k : Fin d → ℤ} (hk : k ≠ 0) {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (penroseLaplaceIntegrand f₀ k z) (Set.Ioi (0 : ℝ)) volume := hf.1 k hk z hz

/-- Existence of a uniform positive lower bound $\kappa > 0$ on `penroseSymbol` across all nonzero
modes $k \in \mathbb{Z}^d \setminus \{0\}$ and $\mathrm{Re}\, z \ge 0$. -/
lemma PenroseLinearlyStable.exists_margin {d : ℕ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} :
    PenroseLinearlyStable f₀ →
      ∃ κ : ℝ, 0 < κ ∧ ∀ k : Fin d → ℤ, k ≠ 0 → ∀ z : ℂ, 0 ≤ z.re →
        κ ≤ ‖penroseSymbol f₀ k z‖
  | ⟨_, h⟩ => h

/-- Every nonzero integer mode $k \ne 0$ satisfies $1 \le \lVert k \rVert^2$. -/
lemma penrose_one_le_norm_intModeToEuclid {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    1 ≤ ‖intModeToEuclid k‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have h1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
    have hreal : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hreal 2
  rw [norm_sq_intModeToEuclid]
  exact h1.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i))

/-- Gaussian Fourier transform of `standardMaxwellian` on $\mathbb{R}^d$. -/
lemma penrose_fourier_standardMaxwellian (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun v ↦ (standardMaxwellian d v : ℂ)) ξ =
      Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) := by
  have hpull : 𝓕 (fun v : EuclideanSpace ℝ (Fin d) ↦ (standardMaxwellian d v : ℂ)) ξ =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        𝓕 (fun v : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(1 / 2 : ℂ) * (‖v‖ : ℂ) ^ 2)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [standardMaxwellian_eq, Circle.smul_def, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_exp]
    rw [show (((-‖v‖ ^ 2 / 2 : ℝ) : ℂ)) = -(1 / 2 : ℂ) * (‖v‖ : ℂ) ^ 2 by push_cast; ring]; ring
  rw [hpull, fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin d)) (b := (1 / 2 : ℂ))
      (by norm_num) ξ]
  simp only [finrank_euclideanSpace, Fintype.card_fin, ← mul_assoc]
  have hbase : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ ((d : ℂ) / 2) =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (by positivity)]
  rw [hbase, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity), neg_div, neg_add_cancel,
    Real.rpow_zero, Complex.ofReal_one, one_mul]
  congr 1; ring

private lemma penrose_tau_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun τ : ℝ ↦ τ * Real.exp (-a * τ ^ 2)) (Set.Ioi (0 : ℝ)) volume ∧
      (∫ τ in Set.Ioi (0 : ℝ), τ * Real.exp (-a * τ ^ 2)) = (2 * a)⁻¹ := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ -(2 * a)⁻¹ * Real.exp (-a * s ^ 2))
      (τ * Real.exp (-a * τ ^ 2)) τ := fun τ ↦
    (((hasDerivAt_pow 2 τ).const_mul (-a)).exp.const_mul (-(2 * a)⁻¹)).congr_deriv
      (by simp; field_simp [ha.ne'])
  have ht : Filter.Tendsto (fun s : ℝ ↦ -(2 * a)⁻¹ * Real.exp (-a * s ^ 2))
      Filter.atTop (nhds 0) := by
    have htop : Filter.Tendsto (fun τ : ℝ ↦ a * τ ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop ha (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [neg_mul] using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp htop)).const_mul (-(2 * a)⁻¹)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg (hd 0).continuousAt.continuousWithinAt
      (fun τ _ ↦ hd τ) (fun τ (hτ : 0 < τ) ↦ by positivity) ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (hd 0).continuousAt.continuousWithinAt
    (fun τ _ ↦ hd τ) (fun τ (hτ : 0 < τ) ↦ by positivity) ht]; simp

/-- Bound on `penroseLaplaceIntegrand` of `standardMaxwellian` for $\mathrm{Re}\, z \ge 0$. -/
lemma penrose_norm_laplaceIntegrand_standardMaxwellian_le {d : ℕ} (k : Fin d → ℤ)
    {z : ℂ} (hz : 0 ≤ z.re) {τ : ℝ} (hτ : 0 < τ) :
    ‖penroseLaplaceIntegrand (standardMaxwellian d) k z τ‖ ≤
      τ * Real.exp (-(2 * Real.pi ^ 2 * ‖intModeToEuclid k‖ ^ 2) * τ ^ 2) := by
  rw [penroseLaplaceIntegrand_apply, penrose_fourier_standardMaxwellian, norm_mul, norm_mul,
    Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hτ.le, Complex.norm_exp]
  have hexp1 : Real.exp ((-z * (τ : ℂ)).re) ≤ 1 := Real.exp_le_one_iff.mpr (by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]; nlinarith)
  rw [show -2 * (Real.pi : ℂ) ^ 2 * (‖τ • intModeToEuclid k‖ : ℂ) ^ 2 =
      ((-(2 * Real.pi ^ 2 * ‖intModeToEuclid k‖ ^ 2) * τ ^ 2 : ℝ) : ℂ) by
    rw [norm_smul, Real.norm_of_nonneg hτ.le]; push_cast; ring, Complex.ofReal_re]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hexp1 hτ.le) (Real.exp_nonneg _)

/-- The normalized standard global Maxwellian
$\mathcal{M}(v) = (2\pi)^{-d/2} e^{-\lVert v \rVert^2 / 2}$ satisfies the Penrose linear stability
condition in every dimension $d$ with uniform stability margin $\kappa = 1 / 2$. -/
theorem penroseLinearlyStable_standardMaxwellian (d : ℕ) :
    PenroseLinearlyStable (standardMaxwellian d) := by
  have hint : ∀ k : Fin d → ℤ, k ≠ 0 → ∀ z : ℂ, 0 ≤ z.re →
      IntegrableOn (penroseLaplaceIntegrand (standardMaxwellian d) k z) (Set.Ioi 0) volume := by
    intro k hk z hz
    have ha : 0 < 2 * Real.pi ^ 2 * ‖intModeToEuclid k‖ ^ 2 :=
      mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (penrose_one_le_norm_intModeToEuclid hk))
    have hcont : Continuous (penroseLaplaceIntegrand (standardMaxwellian d) k z) := by
      have heq : penroseLaplaceIntegrand (standardMaxwellian d) k z = fun τ : ℝ ↦
          Complex.exp (-z * (τ : ℂ)) * (τ : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (‖τ • intModeToEuclid k‖ : ℂ) ^ 2) := by
        ext τ; rw [penroseLaplaceIntegrand_apply, penrose_fourier_standardMaxwellian]
      rw [heq]; fun_prop
    refine (penrose_tau_exp_neg_sq ha).1.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      using penrose_norm_laplaceIntegrand_standardMaxwellian_le k hz hτ
  refine ⟨hint, 1 / 2, by norm_num, fun k hk z hz ↦ ?_⟩
  have hk1 : 1 ≤ ‖intModeToEuclid k‖ ^ 2 := penrose_one_le_norm_intModeToEuclid hk
  have ha : 0 < 2 * Real.pi ^ 2 * ‖intModeToEuclid k‖ ^ 2 :=
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one hk1)
  have hle_int : ‖∫ τ in Set.Ioi (0 : ℝ), penroseLaplaceIntegrand (standardMaxwellian d) k z τ‖ ≤
      (2 * (2 * Real.pi ^ 2 * ‖intModeToEuclid k‖ ^ 2))⁻¹ := by
    rw [← (penrose_tau_exp_neg_sq ha).2]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hint k hk z hz).norm
      (penrose_tau_exp_neg_sq ha).1 measurableSet_Ioi fun τ hτ ↦
        penrose_norm_laplaceIntegrand_standardMaxwellian_le k hz hτ)
  have hhalf : (2 * (2 * Real.pi ^ 2 * ‖intModeToEuclid k‖ ^ 2))⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith [Real.two_le_pi]
  have hrev := norm_sub_norm_le (1 : ℂ)
    (-∫ τ in Set.Ioi (0 : ℝ), penroseLaplaceIntegrand (standardMaxwellian d) k z τ)
  rw [sub_neg_eq_add, norm_one, norm_neg] at hrev
  rw [penroseSymbol_apply]; linarith

private lemma one_sub_exp_neg_100_pos : 0 < 1 - Real.exp (-100 : ℝ) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

private lemma norm_smul_single_zero_sq (r : ℝ) :
    ‖r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = r ^ 2 := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]

/-- Normalized smooth non-negative oscillatory two-stream equilibrium on $\mathbb{R}^2$,
$f_{\mathrm{ts}}(v) = \pi (1 - e^{-100})^{-1} (1 - \cos(20\pi v_0)) e^{-\pi^2 \lVert v \rVert^2}$,
exhibiting a Penrose-unstable velocity trough at $v_0 = 0$. -/
noncomputable def penroseTwoStreamEquilibrium (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.pi * (1 - Real.exp (-100))⁻¹ *
    (1 - Real.cos (2 * Real.pi * inner ℝ ((10 : ℝ) • EuclideanSpace.single 0 1) v)) *
    Real.exp (-Real.pi ^ 2 * ‖v‖ ^ 2)

/-- Pointwise evaluation formula for `penroseTwoStreamEquilibrium`. -/
@[simp, grind =]
lemma penroseTwoStreamEquilibrium_apply (v : EuclideanSpace ℝ (Fin 2)) :
    penroseTwoStreamEquilibrium v =
      Real.pi * (1 - Real.exp (-100))⁻¹ *
        (1 - Real.cos (2 * Real.pi * inner ℝ ((10 : ℝ) • EuclideanSpace.single 0 1) v)) *
        Real.exp (-Real.pi ^ 2 * ‖v‖ ^ 2) := rfl

/-- Pointwise non-negativity of `penroseTwoStreamEquilibrium` on $\mathbb{R}^2$. -/
lemma penrose_nonneg_twoStreamEquilibrium (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ penroseTwoStreamEquilibrium v := by
  rw [penroseTwoStreamEquilibrium_apply]
  have hexp := one_sub_exp_neg_100_pos
  have hcos : 0 ≤ 1 - Real.cos (2 * Real.pi * inner ℝ ((10 : ℝ) • EuclideanSpace.single 0 1) v) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  positivity

/-- The bimodal two-stream velocity profile `penroseTwoStreamEquilibrium` is Lebesgue integrable on
$\mathbb{R}^2$. -/
theorem penrose_integrable_twoStreamEquilibrium :
    Integrable penroseTwoStreamEquilibrium volume := by
  have hcont : Continuous fun v ↦ penroseTwoStreamEquilibrium v := by
    simp only [penroseTwoStreamEquilibrium_apply]; fun_prop
  refine ((integrable_rexp_neg_mul_sq (d := 2) (by positivity : 0 < Real.pi ^ 2)).const_mul
    (2 * Real.pi * (1 - Real.exp (-100))⁻¹)).mono' hcont.aestronglyMeasurable
    (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (penrose_nonneg_twoStreamEquilibrium v),
    penroseTwoStreamEquilibrium_apply]
  have hcos :
      1 - Real.cos (2 * Real.pi * inner ℝ ((10 : ℝ) • EuclideanSpace.single 0 1) v) ≤ 2 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * inner ℝ ((10 : ℝ) • EuclideanSpace.single 0 1) v)]
  have hc : 0 ≤ Real.pi * (1 - Real.exp (-100))⁻¹ :=
    mul_nonneg Real.pi_pos.le (inv_nonneg.mpr one_sub_exp_neg_100_pos.le)
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos hc)
    (Real.exp_nonneg (-Real.pi ^ 2 * ‖v‖ ^ 2))
  linarith

private lemma penrose_modulatedGaussian (y w : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun v ↦ Real.fourierChar (-inner ℝ v w) •
      Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * ((inner ℝ y v : ℝ) : ℂ))) volume ∧
    (∫ v, Real.fourierChar (-inner ℝ v w) •
      Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * ((inner ℝ y v : ℝ) : ℂ))) =
      ((Real.pi : ℂ)⁻¹) * Complex.exp (-(‖y - w‖ : ℂ) ^ 2) := by
  constructor
  · have hg : Integrable (fun v ↦ Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * ((inner ℝ y v : ℝ) : ℂ))) volume := by
      refine (integrable_rexp_neg_mul_sq (d := 2) (by positivity : 0 < Real.pi ^ 2)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun v ↦ ?_)
      rw [Complex.exp_add, norm_mul,
        show 2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ y v : ℝ) : ℂ) =
          ((2 * Real.pi * inner ℝ y v : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
      exact le_of_eq (by congr 1; norm_cast)
    exact hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun _ ↦ by simp)
  · have hb : (0 : ℝ) < ((Real.pi ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
    have hf := fourier_gaussian_innerProductSpace' (V := EuclideanSpace ℝ (Fin 2))
      (b := ((Real.pi ^ 2 : ℝ) : ℂ)) hb y w
    rw [Real.fourier_eq] at hf; rw [hf]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
    have hpow : ((Real.pi : ℂ) / ((Real.pi ^ 2 : ℝ) : ℂ)) ^ ((2 : ℂ) / 2) = (Real.pi : ℂ)⁻¹ := by
      rw [show (2 : ℂ) / 2 = 1 by ring, Complex.cpow_one]; push_cast; field_simp [Real.pi_ne_zero]
    rw [hpow]; congr 2; push_cast; field_simp [Real.pi_ne_zero]

/-- Explicit three-Gaussian formula for the Fourier transform of `penroseTwoStreamEquilibrium` on
$\mathbb{R}^2$. -/
lemma penrose_fourier_twoStreamEquilibrium (w : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun v ↦ (penroseTwoStreamEquilibrium v : ℂ)) w =
      (((1 - Real.exp (-100))⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(‖w‖ : ℂ) ^ 2) -
          (1 / 2 : ℂ) * Complex.exp (-(‖(10 : ℝ) • EuclideanSpace.single 0 1 - w‖ : ℂ) ^ 2) -
          (1 / 2 : ℂ) * Complex.exp (-(‖-(10 : ℝ) • EuclideanSpace.single 0 1 - w‖ : ℂ) ^ 2)) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := (10 : ℝ) • EuclideanSpace.single 0 1
  let term : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ := fun y v ↦
    Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
      2 * Real.pi * Complex.I * ((inner ℝ y v : ℝ) : ℂ))
  let c : ℂ := ((Real.pi * (1 - Real.exp (-100))⁻¹ : ℝ) : ℂ)
  have hx₀ : (10 : ℝ) • EuclideanSpace.single 0 1 = x₀ := rfl
  have hval : ∀ v, (penroseTwoStreamEquilibrium v : ℂ) =
      c * term 0 v - (c / 2) * term x₀ v - (c / 2) * term (-x₀) v := fun v ↦ by
    dsimp only [term, c]
    rw [penroseTwoStreamEquilibrium_apply, hx₀, inner_zero_left, inner_neg_left]
    push_cast [Complex.cos, Complex.exp_add]
    rw [mul_zero, Complex.exp_zero,
      show Complex.exp (2 * (Real.pi : ℂ) * ((inner ℝ x₀ v : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ x₀ v : ℝ) : ℂ)) by congr 1; ring,
      show Complex.exp (-(2 * (Real.pi : ℂ) * ((inner ℝ x₀ v : ℝ) : ℂ)) * Complex.I) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * -((inner ℝ x₀ v : ℝ) : ℂ)) by congr 1; ring]
    ring
  rw [Real.fourier_eq]
  simp_rw [fun v ↦ show Real.fourierChar (-inner ℝ v w) • (penroseTwoStreamEquilibrium v : ℂ) =
      c * (Real.fourierChar (-inner ℝ v w) • term 0 v) -
        (c / 2) * (Real.fourierChar (-inner ℝ v w) • term x₀ v) -
        (c / 2) * (Real.fourierChar (-inner ℝ v w) • term (-x₀) v) by
    rw [hval v, smul_sub, smul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm]]
  have hi0 : Integrable (fun v ↦ c * (Real.fourierChar (-inner ℝ v w) • term 0 v)) volume :=
    (penrose_modulatedGaussian 0 w).1.const_mul c
  have hi1 : Integrable (fun v ↦ (c / 2) * (Real.fourierChar (-inner ℝ v w) • term x₀ v)) volume :=
    (penrose_modulatedGaussian x₀ w).1.const_mul (c / 2)
  have hi2 : Integrable
      (fun v ↦ (c / 2) * (Real.fourierChar (-inner ℝ v w) • term (-x₀) v)) volume :=
    (penrose_modulatedGaussian (-x₀) w).1.const_mul (c / 2)
  have hi01 : Integrable (fun v ↦ c * (Real.fourierChar (-inner ℝ v w) • term 0 v) -
      (c / 2) * (Real.fourierChar (-inner ℝ v w) • term x₀ v)) volume := hi0.sub hi1
  rw [integral_sub hi01 hi2, integral_sub hi0 hi1, integral_const_mul, integral_const_mul,
    integral_const_mul, (penrose_modulatedGaussian 0 w).2, (penrose_modulatedGaussian x₀ w).2,
    (penrose_modulatedGaussian (-x₀) w).2, zero_sub, norm_neg]
  dsimp only [c, x₀]; rw [neg_smul]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Unit-mass normalization $\int_{\mathbb{R}^2} f_{\mathrm{ts}}(v) \, dv = 1$ of
`penroseTwoStreamEquilibrium`. -/
lemma penrose_integral_twoStreamEquilibrium : (∫ v, penroseTwoStreamEquilibrium v) = 1 := by
  have hf := penrose_fourier_twoStreamEquilibrium 0
  rw [Real.fourier_eq] at hf
  have h0 : (∫ v, Real.fourierChar (-inner ℝ v (0 : EuclideanSpace ℝ (Fin 2))) •
      (penroseTwoStreamEquilibrium v : ℂ)) = ((∫ v, penroseTwoStreamEquilibrium v : ℝ) : ℂ) := by
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
    exact integral_ofReal (𝕜 := ℂ)
  rw [h0, norm_zero, sub_zero, sub_zero, neg_smul, norm_neg, norm_smul, Real.norm_ofNat,
    PiLp.norm_single, norm_one, mul_one] at hf
  have h1 : (((1 - Real.exp (-100))⁻¹ : ℝ) : ℂ) *
      (Complex.exp (-(0 : ℂ) ^ 2) - (1 / 2 : ℂ) * Complex.exp (-((10 : ℝ) : ℂ) ^ 2) -
        (1 / 2 : ℂ) * Complex.exp (-((10 : ℝ) : ℂ) ^ 2)) = (1 : ℂ) := by
    rw [zero_pow two_ne_zero, neg_zero, Complex.exp_zero,
      show -((10 : ℝ) : ℂ) ^ 2 = ((-100 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
    have hr : (1 - Real.exp (-100 : ℝ))⁻¹ *
        (1 - 1 / 2 * Real.exp (-100 : ℝ) - 1 / 2 * Real.exp (-100 : ℝ)) = 1 := by
      field_simp [one_sub_exp_neg_100_pos.ne']; ring
    simpa using congr_arg ((↑) : ℝ → ℂ) hr
  exact Complex.ofReal_injective (hf.trans h1)

/-- Explicit real-valued Fourier profile of `penroseTwoStreamEquilibrium` along the first
coordinate axis $\tau e_0 \in \mathbb{R}^2$. -/
noncomputable def penroseTwoStreamAxisFourier (τ : ℝ) : ℝ :=
  (1 - Real.exp (-100))⁻¹ *
    (Real.exp (-τ ^ 2) - (1 / 2) * Real.exp (-(10 - τ) ^ 2) - (1 / 2) * Real.exp (-(10 + τ) ^ 2))

/-- Evaluation formula for `penroseTwoStreamAxisFourier`. -/
@[simp, grind =]
lemma penroseTwoStreamAxisFourier_apply (τ : ℝ) :
    penroseTwoStreamAxisFourier τ = (1 - Real.exp (-100))⁻¹ *
      (Real.exp (-τ ^ 2) - (1 / 2) * Real.exp (-(10 - τ) ^ 2) -
        (1 / 2) * Real.exp (-(10 + τ) ^ 2)) := rfl

private lemma penrose_fourier_twoStream_mode_zero (τ : ℝ) :
    𝓕 (fun v ↦ (penroseTwoStreamEquilibrium v : ℂ))
        (τ • intModeToEuclid (Pi.single (0 : Fin 2) (1 : ℤ))) =
      (penroseTwoStreamAxisFourier τ : ℂ) := by
  have hk : intModeToEuclid (Pi.single (0 : Fin 2) (1 : ℤ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp
  rw [hk, penrose_fourier_twoStreamEquilibrium, penroseTwoStreamAxisFourier_apply]
  have hn1 : ‖(10 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      τ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = (10 - τ) ^ 2 := by
    rw [← sub_smul, norm_smul_single_zero_sq]
  have hn2 : ‖-(10 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      τ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = (10 + τ) ^ 2 := by
    rw [← sub_smul, norm_smul_single_zero_sq]; ring
  push_cast
  simp only [← Complex.ofReal_pow, norm_smul_single_zero_sq, hn1, hn2, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp]; push_cast; ring

private lemma penrose_abs_twoStreamAxisFourier_le (τ : ℝ) :
    |penroseTwoStreamAxisFourier τ| ≤
      2 * (1 - Real.exp (-100))⁻¹ * Real.exp 100 * Real.exp (-(1 / 2) * τ ^ 2) := by
  have hc : 0 ≤ (1 - Real.exp (-100))⁻¹ := inv_nonneg.mpr one_sub_exp_neg_100_pos.le
  have h1 : Real.exp (-τ ^ 2) ≤ Real.exp 100 * Real.exp (-(1 / 2) * τ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-(10 - τ) ^ 2) ≤ Real.exp 100 * Real.exp (-(1 / 2) * τ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (τ - 20)])
  have h3 : Real.exp (-(10 + τ) ^ 2) ≤ Real.exp 100 * Real.exp (-(1 / 2) * τ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (τ + 20)])
  rw [penroseTwoStreamAxisFourier_apply, abs_mul, abs_of_nonneg hc]
  have habs : |Real.exp (-τ ^ 2) - 1 / 2 * Real.exp (-(10 - τ) ^ 2) -
      1 / 2 * Real.exp (-(10 + τ) ^ 2)| ≤
      2 * (Real.exp 100 * Real.exp (-(1 / 2) * τ ^ 2)) := by
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (-τ ^ 2), Real.exp_pos (-(10 - τ) ^ 2),
      Real.exp_pos (-(10 + τ) ^ 2)]
  nlinarith

private lemma penrose_integrableOn_shifted_tau_exp (s : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ τ * Real.exp (-(s + τ) ^ 2)) (Set.Ioi 0) volume := by
  refine ((penrose_tau_exp_neg_sq (a := 1 / 2) (by norm_num)).1.const_mul
    (Real.exp (s ^ 2))).mono' (Continuous.aestronglyMeasurable (by fun_prop)).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  rw [Real.norm_of_nonneg (by positivity)]
  have he : Real.exp (-(s + τ) ^ 2) ≤ Real.exp (s ^ 2) * Real.exp (-(1 / 2) * τ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (τ + 2 * s)])
  linarith [mul_le_mul_of_nonneg_left he hτ.le]

private lemma penrose_integral_twoStreamAxis_zero_lt :
    1 + (∫ τ in Set.Ioi (0 : ℝ), τ * penroseTwoStreamAxisFourier τ) < 0 := by
  have hc1 : 1 ≤ (1 - Real.exp (-100))⁻¹ :=
    (one_le_inv₀ one_sub_exp_neg_100_pos).mpr (by linarith [Real.exp_pos (-100 : ℝ)])
  have hi0 : IntegrableOn (fun τ : ℝ ↦ τ * Real.exp (-τ ^ 2)) (Set.Ioi 0) volume := by
    simpa using (penrose_tau_exp_neg_sq (a := 1) one_pos).1
  have hi_neg : IntegrableOn (fun τ : ℝ ↦ τ * Real.exp (-(10 - τ) ^ 2)) (Set.Ioi 0) volume :=
    (penrose_integrableOn_shifted_tau_exp (-10)).congr_fun (fun τ _ ↦ by ring_nf) measurableSet_Ioi
  have hi1 := hi_neg.const_mul (1 / 2 : ℝ)
  have hi2 := (penrose_integrableOn_shifted_tau_exp 10).const_mul (1 / 2 : ℝ)
  have hi01 : IntegrableOn (fun τ : ℝ ↦ τ * Real.exp (-τ ^ 2) -
      (1 / 2) * (τ * Real.exp (-(10 - τ) ^ 2))) (Set.Ioi 0) volume := hi0.sub hi1
  have hsub_int : (∫ τ in Set.Ioi (0 : ℝ), τ * penroseTwoStreamAxisFourier τ) =
      (1 - Real.exp (-100))⁻¹ * ((∫ τ in Set.Ioi (0 : ℝ), τ * Real.exp (-τ ^ 2)) -
        (1 / 2) * (∫ τ in Set.Ioi (0 : ℝ), τ * Real.exp (-(10 - τ) ^ 2)) -
        (1 / 2) * (∫ τ in Set.Ioi (0 : ℝ), τ * Real.exp (-(10 + τ) ^ 2))) := by
    have heq : (fun τ : ℝ ↦ τ * penroseTwoStreamAxisFourier τ) = fun τ ↦
        (1 - Real.exp (-100))⁻¹ * (τ * Real.exp (-τ ^ 2) -
          (1 / 2) * (τ * Real.exp (-(10 - τ) ^ 2)) - (1 / 2) * (τ * Real.exp (-(10 + τ) ^ 2))) :=
      funext fun τ ↦ by rw [penroseTwoStreamAxisFourier_apply]; ring
    rw [heq, integral_const_mul, integral_sub hi01 hi2, integral_sub hi0 hi1,
      integral_const_mul, integral_const_mul]
  have hval0 : (∫ τ in Set.Ioi (0 : ℝ), τ * Real.exp (-τ ^ 2)) = 1 / 2 := by
    simpa using (penrose_tau_exp_neg_sq (a := 1) one_pos).2
  have hlow1 : (57 / 8 : ℝ) ≤ ∫ τ in Set.Ioi (0 : ℝ), τ * Real.exp (-(10 - τ) ^ 2) := by
    let J : Set ℝ := Set.Ioc (19 / 2) (21 / 2)
    have hsub : J ⊆ Set.Ioi (0 : ℝ) := fun τ hτ ↦ Set.mem_Ioi.mpr (by linarith [hτ.1])
    have hmono := setIntegral_mono_set hi_neg
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by positivity)
      (.of_forall hsub)
    have hm : (∫ _ in J, (57 / 8 : ℝ)) ≤ ∫ τ in J, τ * Real.exp (-(10 - τ) ^ 2) :=
      setIntegral_mono_on (integrableOn_const (hs := by simp [J])) (hi_neg.mono_set hsub)
        measurableSet_Ioc fun τ hτ ↦ by
          have he1 : (3 / 4 : ℝ) ≤ Real.exp (-(10 - τ) ^ 2) := by
            linarith [Real.add_one_le_exp (-(1 / 4 : ℝ)),
              Real.exp_le_exp.mpr (show -(1 / 4 : ℝ) ≤ -(10 - τ) ^ 2 by nlinarith [hτ.1, hτ.2])]
          nlinarith [hτ.1, Real.exp_pos (-(10 - τ) ^ 2)]
    have hJ : (∫ _ in J, (57 / 8 : ℝ)) = 57 / 8 := by simp [J]; norm_num
    exact (hJ ▸ hm).trans hmono
  have hnonneg2 : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ), τ * Real.exp (-(10 + τ) ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by positivity
  rw [hsub_int, hval0]; nlinarith

private lemma penrose_tau_exp_neg_two :
    IntegrableOn (fun τ : ℝ ↦ τ * Real.exp (-2 * τ)) (Set.Ioi 0) volume ∧
      (∫ τ in Set.Ioi (0 : ℝ), τ * Real.exp (-2 * τ)) = 1 / 4 := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ -(2 * s + 1) / 4 * Real.exp (-2 * s))
      (τ * Real.exp (-2 * τ)) τ := fun τ ↦
    (((((hasDerivAt_id τ).const_mul (2 : ℝ)).add_const 1).neg.div_const 4).mul
      (((hasDerivAt_id τ).const_mul (-2 : ℝ)).exp)).congr_deriv (by simp; ring)
  have ht : Filter.Tendsto (fun s : ℝ ↦ -(2 * s + 1) / 4 * Real.exp (-2 * s))
      Filter.atTop (nhds 0) := by
    have htop : Filter.Tendsto (fun τ : ℝ ↦ 2 * Real.exp (-τ)) Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul (2 : ℝ)
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨0, fun τ hτ ↦ ?_⟩) htop
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    have habs : |-(2 * τ + 1) / 4| ≤ 2 * Real.exp τ := by
      have h1 : |-(2 * τ + 1) / 4| ≤ 2 * τ + 1 := by rw [abs_le]; constructor <;> linarith
      linarith [Real.add_one_le_exp τ]
    have hexp : Real.exp τ * Real.exp (-2 * τ) = Real.exp (-τ) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-2 * τ)]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg (hd 0).continuousAt.continuousWithinAt
      (fun τ _ ↦ hd τ) (fun τ (hτ : 0 < τ) ↦ by positivity) ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (hd 0).continuousAt.continuousWithinAt
    (fun τ _ ↦ hd τ) (fun τ (hτ : 0 < τ) ↦ by positivity) ht]; norm_num

private lemma penrose_abs_twoStreamAxisFourier_le_one (τ : ℝ) :
    |penroseTwoStreamAxisFourier τ| ≤ 1 := by
  have hf := congr_arg norm (penrose_fourier_twoStream_mode_zero τ)
  rw [Complex.norm_real, Real.norm_eq_abs] at hf; rw [← hf]
  calc ‖𝓕 (fun v ↦ (penroseTwoStreamEquilibrium v : ℂ))
        (τ • intModeToEuclid (Pi.single (0 : Fin 2) (1 : ℤ)))‖
    _ ≤ ∫ v, ‖(penroseTwoStreamEquilibrium v : ℂ)‖ :=
        VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    _ = ∫ v, penroseTwoStreamEquilibrium v := integral_congr_ae (.of_forall fun v ↦ by
        dsimp only
        rw [Complex.norm_real, Real.norm_of_nonneg (penrose_nonneg_twoStreamEquilibrium v)])
    _ = 1 := penrose_integral_twoStreamEquilibrium

private lemma penrose_integral_twoStreamAxis_two_pos :
    0 < 1 + ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-2 * τ) * (τ * penroseTwoStreamAxisFourier τ) := by
  let F2 : ℝ → ℝ := fun τ ↦ Real.exp (-2 * τ) * (τ * penroseTwoStreamAxisFourier τ)
  have hpoint : ∀ τ : ℝ, 0 < τ → ‖F2 τ‖ ≤ τ * Real.exp (-2 * τ) := fun τ hτ ↦ by
    dsimp only [F2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hτ]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (penrose_abs_twoStreamAxisFourier_le_one τ) hτ.le)
      (Real.exp_nonneg _)
  have hi2 : IntegrableOn F2 (Set.Ioi 0) volume := penrose_tau_exp_neg_two.1.mono'
    (Continuous.aestronglyMeasurable
      (by simp only [F2, penroseTwoStreamAxisFourier_apply]; fun_prop)).restrict
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using hpoint τ hτ)
  have hle : ‖∫ τ in Set.Ioi (0 : ℝ), F2 τ‖ ≤ 1 / 4 := by
    rw [← penrose_tau_exp_neg_two.2]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hi2.norm
      penrose_tau_exp_neg_two.1 measurableSet_Ioi fun τ hτ ↦ hpoint τ hτ)
  rw [Real.norm_eq_abs] at hle; linarith [neg_abs_le (∫ τ in Set.Ioi (0 : ℝ), F2 τ)]

/-- The bimodal smooth two-stream equilibrium `penroseTwoStreamEquilibrium` violates the Penrose
linear stability condition on $\mathbb{R}^2$: there exists a non-negative real growth rate
$\gamma \in [0, 2]$ at which `penroseSymbol` vanishes for mode $k = (1, 0)$. -/
theorem penrose_not_linearlyStable_twoStream :
    ¬ PenroseLinearlyStable penroseTwoStreamEquilibrium := by
  intro hstab
  obtain ⟨κ, hκ, hbound⟩ := hstab.exists_margin
  let k₀ : Fin 2 → ℤ := Pi.single 0 1
  have hk₀ : k₀ ≠ 0 := fun h ↦ by simpa [k₀] using congr_fun h 0
  let F : ℝ → ℝ → ℝ := fun γ τ ↦ Real.exp (-γ * τ) * (τ * penroseTwoStreamAxisFourier τ)
  let Φ : ℝ → ℝ := fun γ ↦ 1 + ∫ τ in Set.Ioi (0 : ℝ), F γ τ
  have hdom : ∀ γ ∈ Set.Icc (0 : ℝ) 2, ∀ᵐ τ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ‖F γ τ‖ ≤ 2 * (1 - Real.exp (-100))⁻¹ * Real.exp 100 *
        (τ * Real.exp (-(1 / 2) * τ ^ 2)) := by
    intro γ hγ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hτ]
    have he1 : Real.exp (-γ * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hγ.1])
    have hmul := mul_le_mul he1
      (mul_le_mul_of_nonneg_left (penrose_abs_twoStreamAxisFourier_le τ) hτ.le)
      (by positivity) zero_le_one
    linarith
  have hcont : ContinuousOn Φ (Set.Icc (0 : ℝ) 2) := by
    refine continuousOn_const.add (MeasureTheory.continuousOn_of_dominated
      (fun γ _ ↦ Continuous.aestronglyMeasurable
        (by simp only [F, penroseTwoStreamAxisFourier_apply]; fun_prop) |>.restrict) hdom
      ((penrose_tau_exp_neg_sq (a := 1 / 2) (by norm_num)).1.const_mul _) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    exact Continuous.continuousOn (by unfold F; fun_prop)
  have hΦ0 : Φ 0 < 0 := by simpa [Φ, F] using penrose_integral_twoStreamAxis_zero_lt
  obtain ⟨γ₀, hγ₀, hzero⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hcont
    ⟨hΦ0.le, penrose_integral_twoStreamAxis_two_pos.le⟩
  have hsym : penroseSymbol penroseTwoStreamEquilibrium k₀ (γ₀ : ℂ) = (Φ γ₀ : ℂ) := by
    have hc : (∫ τ in Set.Ioi (0 : ℝ),
        penroseLaplaceIntegrand penroseTwoStreamEquilibrium k₀ (γ₀ : ℂ) τ) =
        ∫ τ in Set.Ioi (0 : ℝ), (F γ₀ τ : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
        rw [penroseLaplaceIntegrand_apply, penrose_fourier_twoStream_mode_zero]
        have hexp : Complex.exp (-(γ₀ : ℂ) * (τ : ℂ)) = ((Real.exp (-γ₀ * τ) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        dsimp only [F]; rw [hexp]; push_cast; ring
    rw [penroseSymbol_apply, hc,
      show (∫ τ in Set.Ioi (0 : ℝ), (F γ₀ τ : ℂ)) = ((∫ τ in Set.Ioi (0 : ℝ), F γ₀ τ : ℝ) : ℂ) from
        integral_ofReal (𝕜 := ℂ)]
    dsimp only [Φ]; push_cast; ring
  have hle := hbound k₀ hk₀ (γ₀ : ℂ) (by simpa using hγ₀.1)
  rw [hsym, hzero, Complex.ofReal_zero, norm_zero] at hle; linarith

end PenroseStability

/-! ### Section 2: Standard Maxwellian Equilibria and Moments -/

section StandardMaxwellianEquilibria

/-- The normalized standard global Maxwellian
$\mathcal{M}(v) = (2\pi)^{-d/2} e^{-\lVert v \rVert^2 / 2}$ has unit integral over
$\mathbb{R}^d$. -/
theorem integral_standardMaxwellian (d : ℕ) :
    ∫ v : EuclideanSpace ℝ (Fin d), standardMaxwellian d v = 1 := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ standardMaxwellian d v) =
      fun v ↦ (2 * π) ^ (-(d : ℝ) / 2) * rexp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    ext v; rw [standardMaxwellian_eq]; ring_nf
  rw [heq, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 2)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  have hpi : π / (1 / 2 : ℝ) = 2 * π := by ring
  rw [hpi, ← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]

/-- Smoothness $C^\infty(\mathbb{R}^d)$ of `standardMaxwellian`. -/
lemma contDiff_standardMaxwellian (d : ℕ) : ContDiff ℝ ∞ (standardMaxwellian d) := by
  rw [funext standardMaxwellian_eq]
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const 2))

/-- Spatially homogeneous global Maxwellians solve the periodic repulsive Vlasov–Poisson system
with zero self-consistent electric field. -/
theorem isVlasovPoissonSolution_standardMaxwellian (d : ℕ) :
    IsVlasovPoissonSolution
      (fun (_ : ℝ) (_ : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) ↦
        standardMaxwellian d v) := by
  set f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun _ _ v ↦ standardMaxwellian d v
  have hdens : ∀ t x, vlasovSpatialDensity f t x = 1 := fun t x ↦ by
    rw [vlasovSpatialDensity_def]; exact integral_standardMaxwellian d
  have hfluc : ∀ t, vlasovChargeFluctuation f t = 0 := fun t ↦ by
    ext x; rw [vlasovChargeFluctuation_def, hdens, sub_self, Pi.zero_apply]
  have hmode0 : ∀ k : Fin d → ℤ, torusSpatialMode (0 : UnitAddTorus (Fin d) → ℝ) k = 0 := fun k ↦ by
    rw [torusSpatialMode_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp
  have hsumm0 : ∀ t x k, periodicPoissonSummand (vlasovChargeFluctuation f t) x k = 0 :=
    fun t x k ↦ by rw [periodicPoissonSummand_apply, hfluc, hmode0]; simp
  have hpot : ∀ t, vlasovElectricPotential f t = 0 := fun t ↦ by
    ext x; rw [vlasovElectricPotential_def, periodicPoissonPotential_def]; simp_rw [hsumm0]; simp
  have hdiff_max : Differentiable ℝ (standardMaxwellian d) :=
    (contDiff_standardMaxwellian d).differentiable (by simp)
  have hint_prod : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      standardMaxwellian d p.2) (volume.prod volume) := by
    simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod (integrable_standardMaxwellian d)
  rw [isVlasovPoissonSolution_iff]
  refine ⟨fun _ _ v ↦ by
      dsimp only [f]; rw [standardMaxwellian_apply]
      exact (globalMaxwellian_pos one_pos one_pos 0 v).le,
    fun _ ↦ hint_prod, fun _ _ ↦ integrable_standardMaxwellian d,
    fun _ ↦ by simp [hdens], fun _ ↦ hdiff_max.comp differentiable_snd.snd,
    fun t x ↦ summable_zero.congr fun k ↦ (hsumm0 t x k).symm,
    fun t _ ↦ by simpa [hpot] using (contDiff_const : ContDiff ℝ 2 fun _ ↦ (0 : ℝ)),
    fun t x ↦ by rw [hpot, hfluc, unitTorusLaplacian_def]; simp [torusFDeriv_def],
    fun t ↦ by simp [hpot], fun t x v ↦ ?_⟩
  have hE0 : vlasovElectricField f t x = 0 := by
    ext i; rw [vlasovElectricField_def, PiLp.neg_apply, unitTorusGrad_apply, hpot, torusFDeriv_def]
    simp
  rw [vlasovPoissonOp_def, freeTransportOp_def, hE0, map_zero, add_zero, torusFDeriv_def]
  simp [f]

/-- Spatially homogeneous global Maxwellians solve the linear periodic free-transport equation. -/
theorem isFreeTransportSolution_standardMaxwellian (d : ℕ) :
    IsFreeTransportSolution
      (fun (_ : ℝ) (_ : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) ↦
        standardMaxwellian d v) := by
  rw [isFreeTransportSolution_iff]
  exact ⟨fun _ _ ↦ differentiable_const _, fun _ _ _ ↦ by
    rw [freeTransportOp_def, torusFDeriv_def]; simp⟩

/-- Integrability of $v \mapsto (1 + \lVert v \rVert^2)^p e^{-a \lVert v \rVert^2}$ for $a > 0$. -/
lemma integrable_rpow_norm_rexp_neg_mul_sq {d : ℕ} {a : ℝ} (ha : 0 < a) (p : ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖ ^ 2) ^ p * rexp (-a * ‖v‖ ^ 2))
      volume := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max p 0)
  have hc : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v‖ ^ 2) ^ p * rexp (-a * ‖v‖ ^ 2)) :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun _ ↦ Or.inl (by dsimp; positivity)).mul (Real.continuous_exp.comp (by fun_prop))
  refine ((integrable_rexp_neg_mul_sq (d := d) (half_pos ha)).const_mul
      ((2 / a) ^ m * (m.factorial : ℝ) * rexp (a / 2))).mono' hc.aestronglyMeasurable
      (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (1 + ‖v‖ ^ 2) ^ p ≤ (1 + ‖v‖ ^ 2) ^ m := by
    rw [← Real.rpow_natCast (1 + ‖v‖ ^ 2) m]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖v‖])
      ((le_max_left p 0).trans hm.le)
  have h2 := Real.pow_div_factorial_le_exp (a / 2 * (1 + ‖v‖ ^ 2)) (by positivity) m
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos),
    show rexp (a / 2 * (1 + ‖v‖ ^ 2)) = rexp (a / 2) * rexp (a / 2 * ‖v‖ ^ 2) by
      rw [← Real.exp_add]; congr 1; ring] at h2
  have hinv : (2 / a) ^ m * (a / 2) ^ m = 1 := by
    rw [← mul_pow]; field_simp [ha.ne']; exact one_pow m
  have h3 : (1 + ‖v‖ ^ 2) ^ m ≤
      ((2 / a) ^ m * (m.factorial : ℝ) * rexp (a / 2)) * rexp (a / 2 * ‖v‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 / a) ^ m)
    rw [← mul_assoc, hinv, one_mul] at hmul; linarith
  have hexp : rexp (a / 2 * ‖v‖ ^ 2) * rexp (-a * ‖v‖ ^ 2) = rexp (-(a / 2) * ‖v‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 := mul_le_mul_of_nonneg_right (h1.trans h3) (Real.exp_pos (-a * ‖v‖ ^ 2)).le
  rwa [mul_assoc, hexp] at h4

/-- Zero first velocity moment $\int v \mathcal{M}(v) \, dv = 0$ of `standardMaxwellian`. -/
lemma integral_smul_standardMaxwellian (d : ℕ) :
    (∫ v : EuclideanSpace ℝ (Fin d), standardMaxwellian d v • v) = 0 := by
  have hneg := integral_neg_eq_self (fun v : EuclideanSpace ℝ (Fin d) ↦ standardMaxwellian d v • v)
    volume
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ standardMaxwellian d (-v) • (-v)) =
      fun v ↦ -(standardMaxwellian d v • v) :=
    funext fun v ↦ by rw [standardMaxwellian_eq, standardMaxwellian_eq, norm_neg, smul_neg]
  rw [heq, integral_neg] at hneg
  ext i
  have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) hneg
  simp only [PiLp.zero_apply, PiLp.neg_apply] at hi ⊢; linarith

/-- Second moment $\int \lVert v \rVert^2 \mathcal{M}(v) \, dv = d$ of `standardMaxwellian`. -/
lemma integral_norm_sq_standardMaxwellian (d : ℕ) :
    (∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 2 * standardMaxwellian d v) = d := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun b v ↦ rexp (-b * ‖v‖ ^ 2)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun b v ↦ -‖v‖ ^ 2 * rexp (-b * ‖v‖ ^ 2)
  have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ‖v‖ ^ 2 * rexp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) volume :=
    (integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 4) 1).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (by positivity), Real.rpow_one]
        nlinarith [Real.exp_pos (-(1 / 4 : ℝ) * ‖v‖ ^ 2)])
  have hs : Set.Ioo (1 / 4 : ℝ) 1 ∈ nhds (1 / 2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hd_int : HasDerivAt (fun b ↦ ∫ v, F b v) (∫ v, F' (1 / 2) v) (1 / 2) :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by unfold F; fun_prop))
      (integrable_rexp_neg_mul_sq (by norm_num))
      (Continuous.aestronglyMeasurable (by unfold F'; fun_prop))
      (.of_forall fun v b hb ↦ by
        dsimp only [F']; rw [norm_mul, norm_neg, norm_pow, norm_norm, Real.norm_of_nonneg
          (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hb.1, sq_nonneg ‖v‖]))
          (sq_nonneg _))
      hdom (.of_forall fun v b _ ↦ by
        simpa [F, F', mul_comm] using (((hasDerivAt_id b).neg.mul_const (‖v‖ ^ 2)).exp))).2
  have hd_eq : HasDerivAt (fun b ↦ ∫ v, F b v)
      (((d : ℝ) / 2) * (2 * π) ^ ((d : ℝ) / 2 - 1) * (-4 * π)) (1 / 2) :=
    ((((hasDerivAt_inv (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_mul π).rpow_const
      (p := (d : ℝ) / 2) (Or.inl (by positivity))).congr_deriv
      (by norm_num; ring_nf)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun b hb ↦ by
        simpa [F, div_eq_mul_inv, finrank_euclideanSpace] using
          GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d))
            (by linarith [hb.1]))
  have hrew : (∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 2 * standardMaxwellian d v) =
      (-(2 * π) ^ (-(d : ℝ) / 2)) * ∫ v, F' (1 / 2) v := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only [F']; rw [standardMaxwellian_eq]; ring_nf
  have hrpow : (2 * π) ^ (-(d : ℝ) / 2) * ((2 * π) ^ ((d : ℝ) / 2 - 1) * (2 * π)) = 1 := by
    rw [← Real.rpow_add_one (by positivity), sub_add_cancel, ← Real.rpow_add (by positivity),
      show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [hrew, hd_int.unique hd_eq]; linear_combination (d : ℝ) * hrpow

/-- For every dimension $d \in \mathbb{N}$ and real exponent $p \in \mathbb{R}$, the polynomially
weighted Gaussian $v \mapsto (1 + \lVert v \rVert^2)^p \mathcal{M}(v)$ is integrable on
$\mathbb{R}^d$. -/
lemma integrable_rpow_norm_standardMaxwellian (d : ℕ) (p : ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖ ^ 2) ^ p * standardMaxwellian d v)
      volume :=
  ((integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 2) p).const_mul
    ((2 * π) ^ (-(d : ℝ) / 2))).congr (.of_forall fun v ↦ by
      dsimp only
      rw [standardMaxwellian_eq, show -‖v‖ ^ 2 / 2 = -(1 / 2) * ‖v‖ ^ 2 by ring]; ring)

/-- The Fourier transform of `standardMaxwellian` has finite weighted Gevrey–Sobolev norm on
$\mathbb{R}^d$ for Gevrey exponent $\nu = 1$ and arbitrary parameters $\lambda_0, \mu_0 \in
\mathbb{R}$. -/
lemma integrable_fourier_gevrey_standardMaxwellian (d : ℕ) (lam₀ mu₀ : ℝ) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      ‖𝓕 (fun v ↦ (standardMaxwellian d v : ℂ)) η‖ ^ 2 * rexp (2 * lam₀ * ‖η‖ ^ (1 : ℝ)) *
        (1 + ‖η‖ ^ 2) ^ mu₀) volume := by
  have hF : ∀ η : EuclideanSpace ℝ (Fin d),
      ‖FourierTransform.fourier (fun v ↦ (standardMaxwellian d v : ℂ)) η‖ ^ 2 =
        rexp (-4 * π ^ 2 * ‖η‖ ^ 2) := fun η ↦ by
    rw [penrose_fourier_standardMaxwellian,
      show (-2 * (π : ℂ) ^ 2 * (‖η‖ : ℂ) ^ 2 : ℂ) = ((-2 * π ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]; congr 1; ring
  have hc : Continuous (fun η : EuclideanSpace ℝ (Fin d) ↦
      rexp (-4 * π ^ 2 * ‖η‖ ^ 2) * rexp (2 * lam₀ * ‖η‖ ^ (1 : ℝ)) * (1 + ‖η‖ ^ 2) ^ mu₀) :=
    ((Real.continuous_exp.comp (by fun_prop)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.rpow_const fun _ ↦
        Or.inr zero_le_one)))).mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
          fun _ ↦ Or.inl (by dsimp; positivity))
  simp_rw [hF]
  refine ((integrable_rpow_norm_rexp_neg_mul_sq (d := d) (a := 2 * π ^ 2) (by positivity)
      mu₀).const_mul (rexp (lam₀ ^ 2))).mono' hc.aestronglyMeasurable (.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_one]
  have hexp_le : rexp (-4 * π ^ 2 * ‖η‖ ^ 2) * rexp (2 * lam₀ * ‖η‖) ≤
      rexp (lam₀ ^ 2) * rexp (-(2 * π ^ 2) * ‖η‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hpi2 : (1 : ℝ) ≤ 2 * π ^ 2 := by nlinarith [Real.two_le_pi]
    nlinarith [sq_nonneg (‖η‖ - lam₀), sq_nonneg ‖η‖]
  nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖η‖ ^ 2) mu₀]

end StandardMaxwellianEquilibria

/-! ### Section 3: Periodic Sobolev Norms, Energies, and Poisson Parseval Identity -/

section PeriodicPoissonParseval

variable {d : ℕ}

/-- Extended scalar Bessel-potential Sobolev norm on $\mathbb{T}^d$ of order $r \in \mathbb{R}$:
$\bigl(\sum_{k \in \mathbb{Z}^d} (1 + \lVert k \rVert^2)^r
\lvert \widehat{u}(k) \rvert^2\bigr)^{1/2}$. -/
noncomputable def landauDampingTorusSobolevENorm (r : ℝ)
    (u : UnitAddTorus (Fin d) → ℝ) : ℝ≥0∞ :=
  (∑' k : Fin d → ℤ,
    ENNReal.ofReal ((1 + ‖intModeToEuclid k‖ ^ 2) ^ r * ‖torusSpatialMode u k‖ ^ 2)) ^ (1 / 2 : ℝ)

/-- Evaluation formula for `landauDampingTorusSobolevENorm`. -/
@[simp, grind =]
lemma landauDampingTorusSobolevENorm_apply (r : ℝ) (u : UnitAddTorus (Fin d) → ℝ) :
    landauDampingTorusSobolevENorm r u =
      (∑' k : Fin d → ℤ,
        ENNReal.ofReal ((1 + ‖intModeToEuclid k‖ ^ 2) ^ r * ‖torusSpatialMode u k‖ ^ 2)) ^
        (1 / 2 : ℝ) := rfl

/-- Real-valued scalar Sobolev norm $\lVert u \rVert_{H^r(\mathbb{T}^d)}$ on the unit flat torus. -/
noncomputable def landauDampingTorusSobolevNorm (r : ℝ) (u : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  (landauDampingTorusSobolevENorm r u).toReal

/-- Evaluation formula for `landauDampingTorusSobolevNorm`. -/
@[simp, grind =]
lemma landauDampingTorusSobolevNorm_apply (r : ℝ) (u : UnitAddTorus (Fin d) → ℝ) :
    landauDampingTorusSobolevNorm r u = (landauDampingTorusSobolevENorm r u).toReal := rfl

/-- Membership predicate for $L^1(\mathbb{T}^d) \cap H^r(\mathbb{T}^d)$, requiring spatial
integrability and finiteness of `landauDampingTorusSobolevENorm`. -/
def LandauDampingMemTorusSobolev (r : ℝ) (u : UnitAddTorus (Fin d) → ℝ) : Prop :=
  Integrable u volume ∧ landauDampingTorusSobolevENorm r u < ⊤

/-- Definitional characterization of `LandauDampingMemTorusSobolev`. -/
@[simp, grind =]
lemma landauDampingMemTorusSobolev_iff {r : ℝ} {u : UnitAddTorus (Fin d) → ℝ} :
    LandauDampingMemTorusSobolev r u ↔
      Integrable u volume ∧ landauDampingTorusSobolevENorm r u < ⊤ := Iff.rfl

/-- Integrability projection for `LandauDampingMemTorusSobolev`. -/
lemma LandauDampingMemTorusSobolev.integrable {r : ℝ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu : LandauDampingMemTorusSobolev r u) : Integrable u volume := hu.1

/-- Finite-norm projection for `LandauDampingMemTorusSobolev`. -/
lemma LandauDampingMemTorusSobolev.enorm_lt_top {r : ℝ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu : LandauDampingMemTorusSobolev r u) : landauDampingTorusSobolevENorm r u < ⊤ := hu.2

/-- Extended vector-valued Bessel-potential Sobolev norm on $\mathbb{T}^d$ of order
$r \in \mathbb{R}$ for Euclidean vector fields $E : \mathbb{T}^d \to \mathbb{R}^d$. -/
noncomputable def landauDampingVecSobolevENorm (r : ℝ)
    (E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (∑' k : Fin d → ℤ,
    ENNReal.ofReal ((1 + ‖intModeToEuclid k‖ ^ 2) ^ r *
      ∑ i : Fin d, ‖torusSpatialMode (fun x ↦ E x i) k‖ ^ 2)) ^ (1 / 2 : ℝ)

/-- Evaluation formula for `landauDampingVecSobolevENorm`. -/
@[simp, grind =]
lemma landauDampingVecSobolevENorm_apply (r : ℝ)
    (E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) :
    landauDampingVecSobolevENorm r E =
      (∑' k : Fin d → ℤ,
        ENNReal.ofReal ((1 + ‖intModeToEuclid k‖ ^ 2) ^ r *
          ∑ i : Fin d, ‖torusSpatialMode (fun x ↦ E x i) k‖ ^ 2)) ^ (1 / 2 : ℝ) := rfl

/-- Real-valued vector Sobolev norm $\lVert E \rVert_{H^r(\mathbb{T}^d; \mathbb{R}^d)}$. -/
noncomputable def landauDampingVecSobolevNorm (r : ℝ)
    (E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (landauDampingVecSobolevENorm r E).toReal

/-- Evaluation formula for `landauDampingVecSobolevNorm`. -/
@[simp, grind =]
lemma landauDampingVecSobolevNorm_apply (r : ℝ)
    (E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) :
    landauDampingVecSobolevNorm r E = (landauDampingVecSobolevENorm r E).toReal := rfl

/-- Membership predicate for $L^1(\mathbb{T}^d; \mathbb{R}^d) \cap
H^r(\mathbb{T}^d; \mathbb{R}^d)$. -/
def LandauDampingMemVecSobolev (r : ℝ)
    (E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Integrable E volume ∧ landauDampingVecSobolevENorm r E < ⊤

/-- Definitional characterization of `LandauDampingMemVecSobolev`. -/
@[simp, grind =]
lemma landauDampingMemVecSobolev_iff {r : ℝ}
    {E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)} :
    LandauDampingMemVecSobolev r E ↔
      Integrable E volume ∧ landauDampingVecSobolevENorm r E < ⊤ := Iff.rfl

/-- Integrability projection for `LandauDampingMemVecSobolev`. -/
lemma LandauDampingMemVecSobolev.integrable {r : ℝ}
    {E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hE : LandauDampingMemVecSobolev r E) : Integrable E volume := hE.1

/-- Finite-norm projection for `LandauDampingMemVecSobolev`. -/
lemma LandauDampingMemVecSobolev.enorm_lt_top {r : ℝ}
    {E : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hE : LandauDampingMemVecSobolev r E) : landauDampingVecSobolevENorm r E < ⊤ := hE.2

/-- Electrostatic field energy
$\mathcal{E}_{\mathrm{elec}}(t) = \frac{1}{2} \int_{\mathbb{T}^d} \lVert E[f](t, x) \rVert^2 \, dx$
of a phase-space distribution $f$ on $\mathbb{T}^d \times \mathbb{R}^d$. -/
noncomputable def electricEnergy
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x : UnitAddTorus (Fin d), ‖vlasovElectricField f t x‖ ^ 2

/-- Evaluation formula for `electricEnergy`. -/
@[simp, grind =]
lemma electricEnergy_apply
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    electricEnergy f t = (1 / 2) * ∫ x : UnitAddTorus (Fin d), ‖vlasovElectricField f t x‖ ^ 2 :=
  rfl

/-- Macroscopic kinetic energy
$\frac{1}{2} \iint_{\mathbb{T}^d \times \mathbb{R}^d} \lVert v \rVert^2 f(t, x, v) \, dx \, dv$
of a phase-space distribution $f$ at time $t$. -/
noncomputable def landauDampingKineticEnergy
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * f t p.1 p.2

/-- Evaluation formula for `landauDampingKineticEnergy`. -/
@[simp, grind =]
lemma landauDampingKineticEnergy_apply
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    landauDampingKineticEnergy f t =
      (1 / 2) * ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * f t p.1 p.2 :=
  rfl

/-- Total Vlasov–Poisson Hamiltonian energy
$\mathcal{H}[f](t) = \frac{1}{2} \iint \lVert v \rVert^2 f(t, x, v) \, dx \, dv +
\frac{1}{2} \int \lVert E[f](t, x) \rVert^2 \, dx$. -/
noncomputable def landauDampingTotalEnergy
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : ℝ :=
  landauDampingKineticEnergy f t + electricEnergy f t

/-- Evaluation formula for `landauDampingTotalEnergy`. -/
@[simp, grind =]
lemma landauDampingTotalEnergy_apply
    (f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    landauDampingTotalEnergy f t = landauDampingKineticEnergy f t + electricEnergy f t := rfl

/-- Initial Vlasov–Poisson Hamiltonian energy $\mathcal{H}[f_{\mathrm{in}}]$ of an initial
phase-space datum $f_{\mathrm{in}} : \mathbb{T}^d \times \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def landauDampingInitialEnergy
    (fIn : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2) * (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * fIn p.1 p.2) +
    (1 / 2) * ∫ x : UnitAddTorus (Fin d),
      ‖-unitTorusGrad (periodicPoissonPotential (fun y ↦ (∫ v, fIn y v) - 1)) x‖ ^ 2

/-- Evaluation formula for `landauDampingInitialEnergy`. -/
@[simp, grind =]
lemma landauDampingInitialEnergy_apply
    (fIn : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    landauDampingInitialEnergy fIn =
      (1 / 2) * (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * fIn p.1 p.2) +
        (1 / 2) * ∫ x : UnitAddTorus (Fin d),
          ‖-unitTorusGrad (periodicPoissonPotential (fun y ↦ (∫ v, fIn y v) - 1)) x‖ ^ 2 := rfl

/-- Descent of continuity along the quotient projection $\mathbb{R}^d \to \mathbb{T}^d$. -/
lemma landauDamping_continuous_of_toUnitAddTorus {α : Type*} [TopologicalSpace α]
    {u : UnitAddTorus (Fin d) → α}
    (hu : Continuous fun h : EuclideanSpace ℝ (Fin d) ↦ u (toUnitAddTorus h)) :
    Continuous u := by
  have hsurj : Function.Surjective
      (toUnitAddTorus : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d)) := fun x ↦
    ⟨WithLp.toLp 2 fun i ↦ Quotient.out (x i), by
      ext i; rw [toUnitAddTorus_apply]; exact Quotient.out_eq (x i)⟩
  have hopen : IsOpenMap (toUnitAddTorus : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d)) := by
    have heq : (toUnitAddTorus : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d)) =
        Pi.map (fun _ : Fin d ↦ (QuotientAddGroup.mk : ℝ → UnitAddCircle)) ∘
          (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ) := by
      ext v i; rw [toUnitAddTorus_apply]; rfl
    rw [heq]
    exact (IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
      (.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).toHomeomorph.isOpenMap
  rw [continuous_def]; intro s hs; rw [← hsurj.image_preimage (u ⁻¹' s)]
  exact hopen _ (hu.isOpen_preimage s hs)

/-- Compatibility of `torusFDeriv` with the Euclidean Fréchet derivative of a periodic lift. -/
lemma landauDamping_torusFDeriv_toUnitAddTorus {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : UnitAddTorus (Fin d) → F) (h : EuclideanSpace ℝ (Fin d)) :
    torusFDeriv u (toUnitAddTorus h) = fderiv ℝ (fun y ↦ u (toUnitAddTorus y)) h := by
  rw [torusFDeriv_def]
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ u (toUnitAddTorus h + toUnitAddTorus z)) =
      fun z ↦ u (toUnitAddTorus (h + z)) := funext fun _ ↦ congr_arg u (toUnitAddTorus_add _ _).symm
  rw [heq]
  simpa using (fderiv_comp_add_left (𝕜 := ℝ) (x := 0) (f := fun y ↦ u (toUnitAddTorus y)) h)

/-- Continuity of directional derivatives $x \mapsto D_x u(x)(w)$ for $C^1$ torus functions. -/
lemma landauDamping_continuous_torusFDeriv {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ x₀, ContDiff ℝ 1 (fun h : EuclideanSpace ℝ (Fin d) ↦ u (x₀ + toUnitAddTorus h)))
    (w : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : UnitAddTorus (Fin d) ↦ torusFDeriv u x w) := by
  have hu0 : ContDiff ℝ 1 (fun h : EuclideanSpace ℝ (Fin d) ↦ u (toUnitAddTorus h)) := by
    simpa using hu 0
  refine landauDamping_continuous_of_toUnitAddTorus ?_
  simp_rw [landauDamping_torusFDeriv_toUnitAddTorus]
  exact (hu0.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Coordinate directional derivative of a complexified $C^1$ torus function. -/
lemma landauDamping_hasDerivAt_translate_single {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ x₀, ContDiff ℝ 1 (fun h : EuclideanSpace ℝ (Fin d) ↦ u (x₀ + toUnitAddTorus h)))
    (i : Fin d) (x : UnitAddTorus (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (u (x + toUnitAddTorus (r • EuclideanSpace.single i 1)) : ℂ))
      (torusFDeriv u (x + toUnitAddTorus (s • EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1) : ℂ) s := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let y₀ := x + toUnitAddTorus (s • e)
  have hdiff : HasFDerivAt (fun h : EuclideanSpace ℝ (Fin d) ↦ u (y₀ + toUnitAddTorus h))
      (torusFDeriv u y₀) 0 := by
    rw [torusFDeriv_def]
    exact (((hu y₀).differentiable one_ne_zero).differentiableAt).hasFDerivAt
  have hlin : HasDerivAt (fun r : ℝ ↦ (r - s) • e) e s := by
    simpa using ((hasDerivAt_id s).sub_const s).smul_const e
  have h0 : (s - s) • e = (0 : EuclideanSpace ℝ (Fin d)) := by simp
  have hreal : HasDerivAt (fun r : ℝ ↦ u (x + toUnitAddTorus (r • e))) (torusFDeriv u y₀ e) s :=
    ((h0 ▸ hdiff).comp_hasDerivAt s hlin).congr_of_eventuallyEq (.of_forall fun r ↦ by
      dsimp only [Function.comp_apply, y₀]
      rw [add_assoc, ← toUnitAddTorus_add, ← add_smul, add_sub_cancel])
  simpa using hreal.ofReal_comp

private lemma torusSpatialMode_eq_integral (u : UnitAddTorus (Fin d) → ℝ) (k : Fin d → ℤ) :
    torusSpatialMode u k =
      ∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) x * (u x : ℂ) := by
  rw [torusSpatialMode_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp [smul_eq_mul]

/-- Coordinate translation identity for `UnitAddTorus.mFourier (-k)` on $\mathbb{T}^d$. -/
lemma mFourier_neg_translate_single (k : Fin d → ℤ) (i : Fin d)
    (x : UnitAddTorus (Fin d)) (r : ℝ) :
    UnitAddTorus.mFourier (-k) (x + toUnitAddTorus (r • EuclideanSpace.single i (1 : ℝ))) =
      UnitAddTorus.mFourier (-k) x *
        Complex.exp (-2 * Real.pi * Complex.I * (k i : ℂ) * (r : ℂ)) := by
  have hadd : UnitAddTorus.mFourier (-k)
      (x + toUnitAddTorus (r • EuclideanSpace.single i (1 : ℝ))) = UnitAddTorus.mFourier (-k) x *
        UnitAddTorus.mFourier (-k) (toUnitAddTorus (r • EuclideanSpace.single i (1 : ℝ))) := by
    simp [UnitAddTorus.mFourier, AddCircle.toCircle_add, Finset.prod_mul_distrib]
  rw [hadd, mFourier_neg_toUnitAddTorus]; congr 2
  rw [inner_smul_right, EuclideanSpace.inner_single_right, intModeToEuclid_apply]; simp; ring

/-- Fourier multiplier identity $\widehat{\partial_{x_i} u}(k) = 2\pi i k_i \widehat{u}(k)$. -/
lemma electricEnergy_torusSpatialMode_torusFDeriv {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ x₀, ContDiff ℝ 1 (fun h : EuclideanSpace ℝ (Fin d) ↦ u (x₀ + toUnitAddTorus h)))
    (i : Fin d) (k : Fin d → ℤ) :
    torusSpatialMode (fun x ↦ torusFDeriv u x (EuclideanSpace.single i 1)) k =
      2 * Real.pi * Complex.I * (k i : ℂ) * torusSpatialMode u k := by
  simp only [torusSpatialMode_eq_integral]
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hcu : Continuous u :=
    landauDamping_continuous_of_toUnitAddTorus (by simpa using (hu 0).continuous)
  have hcdu : Continuous (fun x ↦ torusFDeriv u x e) := landauDamping_continuous_torusFDeriv hu e
  obtain ⟨Cu, hCu⟩ := isCompact_univ.exists_bound_of_continuousOn hcu.continuousOn
  obtain ⟨Cdu, hCdu⟩ := isCompact_univ.exists_bound_of_continuousOn hcdu.continuousOn
  let F : ℝ → UnitAddTorus (Fin d) → ℂ := fun s x ↦
    UnitAddTorus.mFourier (-k) (x + toUnitAddTorus (s • e)) * (u (x + toUnitAddTorus (s • e)) : ℂ)
  let F' : ℝ → UnitAddTorus (Fin d) → ℂ := fun s x ↦
    UnitAddTorus.mFourier (-k) (x + toUnitAddTorus (s • e)) *
      ((torusFDeriv u (x + toUnitAddTorus (s • e)) e : ℂ) -
        2 * Real.pi * Complex.I * (k i : ℂ) * (u (x + toUnitAddTorus (s • e)) : ℂ))
  have hderiv_pt : ∀ x s, HasDerivAt (fun r ↦ F r x) (F' s x) s := fun x s ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ UnitAddTorus.mFourier (-k) (x + toUnitAddTorus (r • e)))
        (UnitAddTorus.mFourier (-k) x * (Complex.exp (-2 * Real.pi * Complex.I * (k i : ℂ) * s) *
          (-2 * Real.pi * Complex.I * (k i : ℂ)))) s := by
      dsimp only [e]; simp_rw [mFourier_neg_translate_single k i x]
      exact (((hasDerivAt_id s).ofReal_comp.const_mul _).cexp).const_mul _ |>.congr_deriv (by simp)
    exact (hd1.mul (landauDamping_hasDerivAt_translate_single hu i x s)).congr_deriv
      (by dsimp only [F', e]; rw [mFourier_neg_translate_single k i x s]; ring)
  have hbound : ∀ x s, ‖F' s x‖ ≤ Cdu + 2 * Real.pi * |(k i : ℝ)| * Cu := fun x s ↦ by
    have hmn : ‖UnitAddTorus.mFourier (-k) (x + toUnitAddTorus (s • e))‖ = 1 := by
      simp [UnitAddTorus.mFourier]
    dsimp only [F']; rw [norm_mul, hmn, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add (by rw [Complex.norm_real]; exact hCdu _ trivial) ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, ← Complex.ofReal_intCast,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hCu _ trivial) (by positivity)
  have hc : (fun s ↦ ∫ x, F s x) = fun _ ↦ ∫ x, F 0 x := funext fun s ↦ by
    simpa [F] using integral_add_right_eq_self (fun y ↦ UnitAddTorus.mFourier (-k) y * (u y : ℂ))
      (toUnitAddTorus (s • e))
  have heq0 : (∫ x : UnitAddTorus (Fin d), F' 0 x) = 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by unfold F; fun_prop))
      (Continuous.integrable_of_hasCompactSupport (by unfold F; fun_prop) (.of_compactSpace _))
      (Continuous.aestronglyMeasurable (by unfold F'; fun_prop))
      (.of_forall fun x s _ ↦ hbound x s) (integrable_const _)
      (.of_forall fun x s _ ↦ hderiv_pt x s)).2.unique
      (by simpa [hc] using hasDerivAt_const (0 : ℝ) (∫ x, F 0 x))
  have hcongr : (fun x ↦ F' 0 x) = fun x ↦ UnitAddTorus.mFourier (-k) x * (torusFDeriv u x e : ℂ) -
      (2 * Real.pi * Complex.I * (k i : ℂ)) * (UnitAddTorus.mFourier (-k) x * (u x : ℂ)) :=
    funext fun x ↦ by dsimp only [F']; simp [toUnitAddTorus_zero]; ring
  rw [hcongr, integral_sub (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.of_compactSpace _)) ((Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.of_compactSpace _)).const_mul _), integral_const_mul] at heq0
  exact sub_eq_zero.mp heq0

/-- Fourier multiplier identity $\widehat{-\Delta_x u}(k) = 4\pi^2 \lVert k \rVert^2
\widehat{u}(k)$ on $\mathbb{T}^d$. -/
lemma electricEnergy_torusSpatialMode_neg_torusLaplacian {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ x₀, ContDiff ℝ 2 (fun h : EuclideanSpace ℝ (Fin d) ↦ u (x₀ + toUnitAddTorus h)))
    (k : Fin d → ℤ) :
    torusSpatialMode (fun x ↦ -unitTorusLaplacian u x) k =
      ((4 * Real.pi ^ 2 * ‖intModeToEuclid k‖ ^ 2 : ℝ) : ℂ) * torusSpatialMode u k := by
  have hdu1 : ∀ (i : Fin d) x₀, ContDiff ℝ 1 (fun h : EuclideanSpace ℝ (Fin d) ↦
      torusFDeriv u (x₀ + toUnitAddTorus h) (EuclideanSpace.single i 1)) := fun i x₀ ↦ by
    have heq : (fun h : EuclideanSpace ℝ (Fin d) ↦
        torusFDeriv u (x₀ + toUnitAddTorus h) (EuclideanSpace.single i 1)) =
        fun h ↦ fderiv ℝ (fun y ↦ u (x₀ + toUnitAddTorus y)) h (EuclideanSpace.single i 1) := by
      ext h
      have hsub : (fun z : EuclideanSpace ℝ (Fin d) ↦
          u (x₀ + toUnitAddTorus h + toUnitAddTorus z)) =
          fun z ↦ u (x₀ + (toUnitAddTorus h + toUnitAddTorus z)) :=
        funext fun _ ↦ congr_arg u (add_assoc _ _ _)
      have hd := landauDamping_torusFDeriv_toUnitAddTorus (fun z ↦ u (x₀ + z)) h
      rw [torusFDeriv_def] at hd ⊢; rw [hsub]
      exact congr_arg (fun L ↦ L (EuclideanSpace.single i 1)) hd
    rw [heq]; exact ((hu x₀).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hmode_sum : torusSpatialMode (fun x ↦ -unitTorusLaplacian u x) k =
      -∑ i : Fin d, torusSpatialMode
        (fun x ↦ torusFDeriv (fun y ↦ torusFDeriv u y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) k := by
    simp only [torusSpatialMode_eq_integral, unitTorusLaplacian_def]
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable (fun x : UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-k) x *
          (torusFDeriv (fun y ↦ torusFDeriv u y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) : ℂ)) volume := fun i _ ↦
      Continuous.integrable_of_hasCompactSupport
        ((UnitAddTorus.mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp
          (landauDamping_continuous_torusFDeriv (hdu1 i) (EuclideanSpace.single i 1))))
        (.of_compactSpace _)
    have hcongr : (fun x : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-k) x *
        ((-∑ i : Fin d, torusFDeriv (fun y ↦ torusFDeriv u y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) : ℝ) : ℂ)) =
        fun x ↦ -∑ i : Fin d, UnitAddTorus.mFourier (-k) x *
          (torusFDeriv (fun y ↦ torusFDeriv u y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) : ℂ) := funext fun _ ↦ by push_cast; simp [Finset.mul_sum]
    rw [hcongr, integral_neg, integral_finsetSum Finset.univ hint]
  rw [hmode_sum]
  have hstep : ∀ i : Fin d, torusSpatialMode
      (fun x ↦ torusFDeriv (fun y ↦ torusFDeriv u y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) k =
      -(((4 * Real.pi ^ 2 * (k i : ℝ) ^ 2 : ℝ) : ℂ) * torusSpatialMode u k) := fun i ↦ by
    rw [electricEnergy_torusSpatialMode_torusFDeriv (hdu1 i) i k,
      electricEnergy_torusSpatialMode_torusFDeriv (fun x₀ ↦ (hu x₀).of_le one_le_two) i k]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hstep, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul]
  congr 1; rw [norm_sq_intModeToEuclid]; push_cast [Finset.mul_sum]; rfl

/-- Orthogonality integral of a multivariate Fourier character on $\mathbb{T}^d$. -/
lemma integral_mFourier_eq (k : Fin d → ℤ) :
    (∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier k x) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [UnitAddTorus.mFourier_zero]
  · simp only [hk, ↓reduceIte]; rw [show k = -(-k) from (neg_neg k).symm]
    exact integral_mFourier_neg_eq_zero (neg_ne_zero.mpr hk)

private lemma torusSpatialMode_const (c : ℝ) (k : Fin d → ℤ) :
    torusSpatialMode (fun _ : UnitAddTorus (Fin d) ↦ c) k = if k = 0 then (c : ℂ) else 0 := by
  rw [torusSpatialMode_eq_integral]
  simp_rw [mul_comm _ (c : ℂ), integral_const_mul, integral_mFourier_eq, neg_eq_zero]
  split_ifs <;> simp

/-- Spatial Fourier multiplier formula for the self-consistent electric field of any classical
Vlasov–Poisson solution: $\widehat{E_i[f]}(t, k) = 0$ for $k = 0$ and
$\widehat{E_i[f]}(t, k) = -\frac{i k_i}{2\pi \lVert k \rVert^2} \widehat{\rho[f]}(t, k)$ for
$k \ne 0$. -/
theorem electricEnergy_mFourierCoeff_vlasovElectricField
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f) (t : ℝ) (i : Fin d) (k : Fin d → ℤ) :
    torusSpatialMode (fun x ↦ vlasovElectricField f t x i) k =
      if k = 0 then 0
      else -(Complex.I * (k i : ℂ)) / (2 * Real.pi * (‖intModeToEuclid k‖ : ℂ) ^ 2) *
        torusSpatialMode (vlasovChargeFluctuation f t) k := by
  have hU2 := hf.contDiff_vlasovElectricPotential t
  have hU1 : ∀ x₀, ContDiff ℝ 1 (fun h : EuclideanSpace ℝ (Fin d) ↦
      vlasovElectricPotential f t (x₀ + toUnitAddTorus h)) := fun x₀ ↦ (hU2 x₀).of_le one_le_two
  have hE_eq : (fun x ↦ vlasovElectricField f t x i) =
      fun x ↦ -torusFDeriv (vlasovElectricPotential f t) x (EuclideanSpace.single i 1) :=
    funext fun x ↦ by rw [vlasovElectricField_def, PiLp.neg_apply, unitTorusGrad_apply]
  have hneg : torusSpatialMode
      (fun x ↦ -torusFDeriv (vlasovElectricPotential f t) x (EuclideanSpace.single i 1)) k =
      -torusSpatialMode
        (fun x ↦ torusFDeriv (vlasovElectricPotential f t) x (EuclideanSpace.single i 1)) k := by
    simp only [torusSpatialMode_eq_integral, Complex.ofReal_neg, mul_neg, integral_neg]
  rw [hE_eq, hneg, electricEnergy_torusSpatialMode_torusFDeriv hU1 i k]
  split_ifs with hk
  · subst hk; simp
  · have hlap := electricEnergy_torusSpatialMode_neg_torusLaplacian hU2 k
    have hpois : (fun x ↦ -unitTorusLaplacian (vlasovElectricPotential f t) x) =
        vlasovChargeFluctuation f t := funext (hf.neg_torusLaplacian_vlasovElectricPotential t)
    rw [hpois] at hlap
    have hne0 : (‖intModeToEuclid k‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (intModeToEuclid_eq_zero_iff.not.mpr hk))
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hlap]; push_cast; field_simp [hne0, hpi]; ring

/-- Plancherel inner-product identity on $\mathbb{T}^d$ for continuous complex-valued functions. -/
lemma hasSum_prod_mFourierCoeff_continuous (f g : C(UnitAddTorus (Fin d), ℂ)) :
    HasSum (fun k : Fin d → ℤ ↦ starRingEnd ℂ (UnitAddTorus.mFourierCoeff f k) *
      UnitAddTorus.mFourierCoeff g k)
      (∫ x : UnitAddTorus (Fin d), starRingEnd ℂ (f x) * g x) := by
  let e : (Fin d → ℤ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    fun n ↦ (UnitAddTorus.mFourier n).toLp 2 volume ℂ
  have horth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]; intro m n
    simp only [e, ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg,
      ← UnitAddTorus.mFourier_add]
    split_ifs with h
    · subst h; simp [UnitAddTorus.mFourier_zero]
    · rw [show n + -m = -(m - n) by abel]
      exact integral_mFourier_neg_eq_zero (sub_ne_zero.mpr h)
  have hdense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤ := by
    simpa only [e, Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
      Function.comp_def] using (ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) ℂ
        (volume : Measure (UnitAddTorus (Fin d))) ℂ
        ENNReal.ofNat_ne_top).topologicalClosure_map_submodule
        UnitAddTorus.span_mFourier_closure_eq_top
  let hb : HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
    HilbertBasis.mk horth hdense.ge
  have hinner : ∀ (h : C(UnitAddTorus (Fin d), ℂ)) (k : Fin d → ℤ),
      inner ℂ (hb k) (h.toLp 2 volume ℂ) = UnitAddTorus.mFourierCoeff h k := fun h k ↦ by
    rw [HilbertBasis.coe_mk]
    simp only [e, ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul, mul_comm]
  have hs := hb.hasSum_inner_mul_inner (f.toLp 2 volume ℂ) (g.toLp 2 volume ℂ)
  simp only [ContinuousMap.inner_toLp] at hs
  rw [show (∫ x : UnitAddTorus (Fin d), g x * starRingEnd ℂ (f x)) =
      ∫ x : UnitAddTorus (Fin d), starRingEnd ℂ (f x) * g x from
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [← inner_conj_symm (f.toLp 2 volume ℂ) (hb k), hinner f k, hinner g k]

/-- Scalar Parseval identity $\sum_{k \in \mathbb{Z}^d} \lvert \widehat{u}(k) \rvert^2 =
\int_{\mathbb{T}^d} \lvert u(x) \rvert^2 \, dx$ for continuous real-valued functions. -/
lemma hasSum_sq_torusSpatialMode_continuous {u : UnitAddTorus (Fin d) → ℝ} (hu : Continuous u) :
    HasSum (fun k : Fin d → ℤ ↦ ‖torusSpatialMode u k‖ ^ 2)
      (∫ x : UnitAddTorus (Fin d), ‖u x‖ ^ 2) := by
  let gC : C(UnitAddTorus (Fin d), ℂ) := ⟨fun x ↦ (u x : ℂ), Complex.continuous_ofReal.comp hu⟩
  have hs := Complex.reCLM.hasSum (hasSum_prod_mFourierCoeff_continuous gC gC)
  simp only [Complex.reCLM_apply] at hs
  have hre : (∫ x : UnitAddTorus (Fin d), starRingEnd ℂ (gC x) * gC x).re =
      ∫ x : UnitAddTorus (Fin d), ‖u x‖ ^ 2 := by
    have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ starRingEnd ℂ (gC x) * gC x) volume :=
      Continuous.integrable_of_hasCompactSupport
        ((Complex.continuous_conj.comp gC.continuous).mul gC.continuous) (.of_compactSpace _)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply, gC, ContinuousMap.coe_mk]
    rw [← RCLike.re_to_complex, ← RCLike.inner_apply', inner_self_eq_norm_sq, Complex.norm_real]
  rw [hre] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [← RCLike.re_to_complex, ← RCLike.inner_apply', inner_self_eq_norm_sq, torusSpatialMode_def]
  rfl

/-- Vector Parseval identity for the self-consistent electric field of a classical Vlasov–Poisson
solution on $\mathbb{T}^d$. -/
lemma hasSum_sq_vlasovElectricField
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f) (t : ℝ) :
    HasSum (fun k : Fin d → ℤ ↦ ∑ i : Fin d,
      ‖torusSpatialMode (fun x ↦ vlasovElectricField f t x i) k‖ ^ 2)
      (∫ x : UnitAddTorus (Fin d), ‖vlasovElectricField f t x‖ ^ 2) := by
  have hU1 : ∀ x₀, ContDiff ℝ 1 (fun h : EuclideanSpace ℝ (Fin d) ↦
      vlasovElectricPotential f t (x₀ + toUnitAddTorus h)) :=
    fun x₀ ↦ (hf.contDiff_vlasovElectricPotential t x₀).of_le one_le_two
  have hcE : ∀ i : Fin d, Continuous (fun x : UnitAddTorus (Fin d) ↦
      vlasovElectricField f t x i) := fun i ↦ by
    have heq : (fun x : UnitAddTorus (Fin d) ↦ vlasovElectricField f t x i) =
        fun x ↦ -torusFDeriv (vlasovElectricPotential f t) x (EuclideanSpace.single i 1) :=
      funext fun x ↦ by rw [vlasovElectricField_def, PiLp.neg_apply, unitTorusGrad_apply]
    rw [heq]; exact (landauDamping_continuous_torusFDeriv hU1 _).neg
  have hs := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hasSum_sq_torusSpatialMode_continuous (hcE i)
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x : UnitAddTorus (Fin d) ↦ ‖vlasovElectricField f t x i‖ ^ 2) volume :=
    fun i _ ↦ Continuous.integrable_of_hasCompactSupport ((hcE i).norm.pow 2) (.of_compactSpace _)
  rw [← integral_finsetSum Finset.univ hint_i,
    integral_congr_ae (.of_forall fun x ↦ (PiLp.norm_sq_eq_of_L2 _ _).symm)] at hs
  exact hs

/-- Parseval identity for the electrostatic energy of a classical periodic Vlasov–Poisson
solution: $\mathcal{E}_{\mathrm{elec}}(t) = \frac{1}{8\pi^2} \sum_{k \ne 0}
\frac{\lvert \widehat{\rho[f]}(t, k) \rvert^2}{\lVert k \rVert^2}$. -/
theorem electricEnergy_eq_tsum_of_isVlasovPoissonSolution
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f) (t : ℝ) :
    electricEnergy f t = (8 * Real.pi ^ 2)⁻¹ * ∑' k : Fin d → ℤ,
        if k = 0 then 0
        else ‖torusSpatialMode (vlasovChargeFluctuation f t) k‖ ^ 2 / ‖intModeToEuclid k‖ ^ 2 := by
  have hsum_tot := hasSum_sq_vlasovElectricField hf t
  have hterm : ∀ k : Fin d → ℤ,
      (∑ i : Fin d, ‖torusSpatialMode (fun x ↦ vlasovElectricField f t x i) k‖ ^ 2) =
        (4 * Real.pi ^ 2)⁻¹ * (if k = 0 then 0
          else ‖torusSpatialMode (vlasovChargeFluctuation f t) k‖ ^ 2 / ‖intModeToEuclid k‖ ^ 2) :=
    fun k ↦ by
      simp_rw [electricEnergy_mFourierCoeff_vlasovElectricField hf t _ k]
      by_cases hk : k = 0
      · simp [hk]
      · have hk_norm : ∀ i : Fin d, ‖(k i : ℂ)‖ ^ 2 = (k i : ℝ) ^ 2 := fun i ↦ by
          rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp only [hk, ↓reduceIte, norm_mul, norm_div, norm_neg, Complex.norm_I, one_mul,
          norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg (norm_nonneg _), mul_pow, div_pow, hk_norm]
        have hnorm_pos : 0 < ‖intModeToEuclid k‖ ^ 2 :=
          lt_of_lt_of_le zero_lt_one (penrose_one_le_norm_intModeToEuclid hk)
        rw [← Finset.sum_mul, ← Finset.sum_div, ← norm_sq_intModeToEuclid]
        field_simp [hnorm_pos.ne', Real.pi_ne_zero]; ring
  rw [electricEnergy_apply, ← hsum_tot.tsum_eq]
  simp_rw [hterm, tsum_mul_left]; ring

/-- For any classical Vlasov–Poisson solution with $E[f](t) \in H^r(\mathbb{T}^d; \mathbb{R}^d)$
and $r \ge 0$, the electrostatic energy is bounded by
$\frac{1}{2} \lVert E[f](t) \rVert_{H^r}^2$. -/
theorem electricEnergy_le_half_sq_vecSobolevNorm
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsVlasovPoissonSolution f) {r : ℝ} (hr : 0 ≤ r) (t : ℝ)
    (hmem : LandauDampingMemVecSobolev r (vlasovElectricField f t)) :
    electricEnergy f t ≤ (1 / 2) * landauDampingVecSobolevNorm r (vlasovElectricField f t) ^ 2 := by
  have hs := hasSum_sq_vlasovElectricField hf t
  have hen_lt : (∑' k : Fin d → ℤ, ENNReal.ofReal ((1 + ‖intModeToEuclid k‖ ^ 2) ^ r *
      ∑ i : Fin d, ‖torusSpatialMode (fun x ↦ vlasovElectricField f t x i) k‖ ^ 2)) ≠ ⊤ := by
    intro htop; have hlt := hmem.enorm_lt_top
    rw [landauDampingVecSobolevENorm_apply, htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl _ hlt
  have hsq_norm : landauDampingVecSobolevNorm r (vlasovElectricField f t) ^ 2 =
      (∑' k : Fin d → ℤ, ENNReal.ofReal ((1 + ‖intModeToEuclid k‖ ^ 2) ^ r *
        ∑ i : Fin d, ‖torusSpatialMode (fun x ↦ vlasovElectricField f t x i) k‖ ^ 2)).toReal := by
    rw [landauDampingVecSobolevNorm_apply, landauDampingVecSobolevENorm_apply,
      ← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  have hle_enn : ENNReal.ofReal (∫ x : UnitAddTorus (Fin d), ‖vlasovElectricField f t x‖ ^ 2) ≤
      ∑' k : Fin d → ℤ, ENNReal.ofReal ((1 + ‖intModeToEuclid k‖ ^ 2) ^ r *
        ∑ i : Fin d, ‖torusSpatialMode (fun x ↦ vlasovElectricField f t x i) k‖ ^ 2) := by
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hs.summable]
    refine tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ (1 + ‖intModeToEuclid k‖ ^ 2) ^ r :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖intModeToEuclid k‖]) hr
    simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hle_real := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hen_lt).mpr hle_enn
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), ← hsq_norm] at hle_real
  rw [electricEnergy_apply]; linarith

end PeriodicPoissonParseval

section PeriodicSobolevWitnesses

/-- The unit constant function on $\mathbb{T}^2$ belongs to $L^1(\mathbb{T}^2) \cap
H^r(\mathbb{T}^2)$ for every $r \in \mathbb{R}$. -/
theorem landauDampingMemTorusSobolev_const_one (r : ℝ) :
    LandauDampingMemTorusSobolev (d := 2) r (fun _ ↦ 1) := by
  refine ⟨integrable_const 1, ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_⟩
  have hterm : (fun k : Fin 2 → ℤ ↦ ENNReal.ofReal ((1 + ‖intModeToEuclid k‖ ^ 2) ^ r *
      ‖torusSpatialMode (fun _ : UnitAddTorus (Fin 2) ↦ (1 : ℝ)) k‖ ^ 2)) =
      fun k ↦ if k = 0 then 1 else 0 := by
    ext k; rw [torusSpatialMode_const]; by_cases hk : k = 0 <;> simp [hk]
  rw [hterm, tsum_ite_eq]; simp

/-- The unit constant function on $\mathbb{T}^2$ is not almost-everywhere zero with respect to
Haar probability measure. -/
theorem const_one_not_ae_eq_zero_unitAddTorus :
    ¬ ((fun _ : UnitAddTorus (Fin 2) ↦ (1 : ℝ)) =ᵐ[volume] 0) := fun hae ↦ by
  have h0 := integral_congr_ae (μ := volume) hae; simp [Measure.real] at h0

/-- Each constant standard basis vector field on $\mathbb{T}^2$ belongs to
$L^1(\mathbb{T}^2; \mathbb{R}^2) \cap H^r(\mathbb{T}^2; \mathbb{R}^2)$ for every $r \in
\mathbb{R}$. -/
theorem landauDampingMemVecSobolev_const_single (r : ℝ) (i : Fin 2) :
    LandauDampingMemVecSobolev r (fun _ : UnitAddTorus (Fin 2) ↦ EuclideanSpace.single i 1) := by
  refine ⟨integrable_const _, ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_⟩
  have hterm : (fun k : Fin 2 → ℤ ↦ ENNReal.ofReal ((1 + ‖intModeToEuclid k‖ ^ 2) ^ r *
      ∑ j : Fin 2, ‖torusSpatialMode
        (fun _ : UnitAddTorus (Fin 2) ↦ (EuclideanSpace.single i (1 : ℝ)).ofLp j) k‖ ^ 2)) =
      fun k ↦ if k = 0 then 1 else 0 := by
    ext k; simp_rw [torusSpatialMode_const]
    by_cases hk : k = 0
    · subst hk; fin_cases i <;> simp [EuclideanSpace.single]
    · simp [hk]
  rw [hterm, tsum_ite_eq]; simp

/-- Each constant standard basis vector field on $\mathbb{T}^2$ is not almost-everywhere zero. -/
theorem const_single_not_ae_eq_zero_unitAddTorus (i : Fin 2) :
    ¬ ((fun _ : UnitAddTorus (Fin 2) ↦ EuclideanSpace.single i (1 : ℝ)) =ᵐ[volume] 0) :=
  fun hae ↦ const_one_not_ae_eq_zero_unitAddTorus (hae.mono fun _ hx ↦ by
    simpa [EuclideanSpace.single, PiLp.single_apply] using congr_fun (congr_arg WithLp.ofLp hx) i)

private lemma not_integrable_inv_equivIco_unitAddTorus :
    ¬ Integrable (fun x : UnitAddTorus (Fin 2) ↦ ((AddCircle.equivIco (1 : ℝ) 0 (x 0)).val)⁻¹)
      volume := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hmp0 : MeasurePreserving (fun x : UnitAddTorus (Fin 2) ↦ x 0) volume volume :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ (volume : Measure UnitAddCircle)) 0
  have hmp1 : MeasurePreserving (QuotientAddGroup.mk : ℝ → UnitAddCircle)
      (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) volume := by
    simpa [AddCircle.volume_eq_smul_haarAddCircle] using AddCircle.measurePreserving_mk 1 0
  have hm : Measurable fun y : UnitAddCircle ↦ ((AddCircle.equivIco (1 : ℝ) 0 y).val)⁻¹ :=
    measurable_inv.comp (measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable)
  intro hint
  have hc := (hmp1.integrable_comp hm.aestronglyMeasurable).mpr
    ((hmp0.integrable_comp hm.aestronglyMeasurable).mp hint)
  have hae : ((fun y : UnitAddCircle ↦ ((AddCircle.equivIco (1 : ℝ) 0 y).val)⁻¹) ∘
        QuotientAddGroup.mk) =ᵐ[volume.restrict (Set.Ioc 0 (0 + 1))] fun s : ℝ ↦ s⁻¹ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp only [Function.comp_apply]; rw [AddCircle.equivIco_coe_eq ⟨hs.1.le, hs.2⟩]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (by simpa only [IntegrableOn, zero_add] using hc.congr hae)
  rcases intervalIntegrable_inv_iff.mp hi with h01 | hmem
  · norm_num at h01
  · exact hmem Set.left_mem_uIcc

/-- Negative non-tautology witness for `LandauDampingMemTorusSobolev` on $\mathbb{T}^2$. -/
theorem not_landauDampingMemTorusSobolev_inv_equivIco (r : ℝ) :
    ¬ LandauDampingMemTorusSobolev r
      (fun x : UnitAddTorus (Fin 2) ↦ ((AddCircle.equivIco (1 : ℝ) 0 (x 0)).val)⁻¹) :=
  fun h ↦ not_integrable_inv_equivIco_unitAddTorus h.integrable

/-- Negative non-tautology witness for `LandauDampingMemVecSobolev` on $\mathbb{T}^2$. -/
theorem not_landauDampingMemVecSobolev_inv_equivIco (r : ℝ) :
    ¬ LandauDampingMemVecSobolev r (fun x : UnitAddTorus (Fin 2) ↦
      EuclideanSpace.single (0 : Fin 2) (((AddCircle.equivIco (1 : ℝ) 0 (x 0)).val)⁻¹)) :=
  fun h ↦ not_integrable_inv_equivIco_unitAddTorus <|
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integrable_comp
      h.integrable).congr (.of_forall fun _ ↦ by simp [EuclideanSpace.proj, EuclideanSpace.single])

end PeriodicSobolevWitnesses

end MeasureTheory
