module

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.LaplaceTransform.Truncated
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Two-Sided Fourier--Laplace Interval Transform and Rapid Paley--Wiener Inversion

This module develops the two-sided compact-interval Fourier--Laplace transform on $[-R, R]$,
exponential-type entire functions, lower-half-plane contour vanishing, and two-sided rapid
Paley--Wiener inversion on Schwartz space `𝓢(ℝ, ℂ)`, following:
1. Symmetric compact-interval support `PaleyWiener.IsSupportedInIcc` on $[-R, R]$ and the
   two-sided Fourier--Laplace transform `PaleyWiener.fourierLaplaceInterval`, its holomorphy on
   $\mathbb{C}$, and quantitative $N$-fold integration-by-parts polynomial-exponential bounds
   `PaleyWiener.one_add_norm_pow_mul_fourierLaplaceInterval_le`.
2. Exponential-type entire functions `PaleyWiener.IsPaleyWienerEntire`, closure under addition,
   scalar multiplication, and complex differentiation (via Cauchy's derivative estimate on unit
   circles), real-axis and open-interval identity principles, and lower-half-plane rectangular
   contour vanishing `PaleyWiener.integral_real_eq_zero_of_lowerHalfPlane_bound`.
3. Rapid two-sided Paley--Wiener entire functions `PaleyWiener.IsRapidPaleyWiener`, their
   restriction embedding `PaleyWiener.schwartzOfRapidPaleyWiener` into `𝓢(ℝ, ℂ)`, compact support
   of the inverse Fourier transform in $[-R, R]$, and exact Fourier--Laplace recovery.

## Main declarations

- `PaleyWiener.IsSupportedInIcc`, `PaleyWiener.fourierLaplacePhase`,
  `PaleyWiener.fourierLaplaceInterval`, `PaleyWiener.differentiable_fourierLaplaceInterval`,
  `PaleyWiener.one_add_norm_pow_mul_fourierLaplaceInterval_le`
- `PaleyWiener.IsPaleyWienerEntire`, `PaleyWiener.IsPaleyWienerEntire.deriv`,
  `PaleyWiener.isPaleyWienerEntire_fourierLaplaceInterval`,
  `PaleyWiener.integral_real_eq_zero_of_lowerHalfPlane_bound`
- `PaleyWiener.IsRapidPaleyWiener`, `PaleyWiener.schwartzOfRapidPaleyWiener`,
  `PaleyWiener.isSupportedInIcc_fourierInv_schwartz`,
  `PaleyWiener.fourierLaplaceInterval_fourierInv_schwartz`
-/

@[expose] public section

section TwoSidedPaleyWiener

open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology FourierTransform SchwartzMap

namespace PaleyWiener

/-- A function $f : \mathbb{R} \to \mathbb{C}$ is supported in $[-R, R]$ if $f(x) = 0$ whenever
$|x| > R$. -/
def IsSupportedInIcc (R : ℝ) (f : ℝ → ℂ) : Prop := ∀ x : ℝ, R < |x| → f x = 0

/-- Unfolding characterization of `IsSupportedInIcc R f`. -/
@[simp, grind =]
theorem isSupportedInIcc_iff {R : ℝ} {f : ℝ → ℂ} :
    IsSupportedInIcc R f ↔ ∀ x : ℝ, R < |x| → f x = 0 := Iff.rfl

/-- `IsSupportedInIcc R f` is equivalent to `IsSupportedOnIcc f (-R) R`. -/
lemma isSupportedInIcc_iff_isSupportedOnIcc {R : ℝ} {f : ℝ → ℂ} :
    IsSupportedInIcc R f ↔ IsSupportedOnIcc f (-R) R := by
  simp only [isSupportedInIcc_iff, isSupportedOnIcc_iff, mem_Icc, ← abs_le, not_le]

/-- Every function satisfying `IsSupportedInIcc R f` has compact support. -/
lemma IsSupportedInIcc.hasCompactSupport {R : ℝ} {f : ℝ → ℂ} (hf : IsSupportedInIcc R f) :
    HasCompactSupport f :=
  (isSupportedInIcc_iff_isSupportedOnIcc.mp hf).hasCompactSupport

/-- Differentiation preserves `IsSupportedInIcc R`. -/
lemma IsSupportedInIcc.deriv {R : ℝ} {f : ℝ → ℂ} (hf : IsSupportedInIcc R f) :
    IsSupportedInIcc R (_root_.deriv f) :=
  isSupportedInIcc_iff_isSupportedOnIcc.mpr
    (isSupportedInIcc_iff_isSupportedOnIcc.mp hf).deriv

/-- Every $n$-th iterated derivative preserves `IsSupportedInIcc R`. -/
lemma IsSupportedInIcc.iteratedDeriv {R : ℝ} {f : ℝ → ℂ} (hf : IsSupportedInIcc R f) (n : ℕ) :
    IsSupportedInIcc R (_root_.iteratedDeriv n f) :=
  isSupportedInIcc_iff_isSupportedOnIcc.mpr
    ((isSupportedInIcc_iff_isSupportedOnIcc.mp hf).iteratedDeriv n)

/-- The canonical bump `posBump12` on $[1, 2]$ satisfies `IsSupportedInIcc 2`. -/
theorem isSupportedInIcc_two_posBump12 : IsSupportedInIcc 2 posBump12 := fun x hx ↦
  isSupportedOnIcc_posBump12 x fun hmem ↦ hx.not_ge <| abs_le.mpr
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- The constant function $1$ is not supported in $[-R, R]$ for any $R \in \mathbb{R}$. -/
theorem not_isSupportedInIcc_const_one (R : ℝ) :
    ¬ IsSupportedInIcc R (fun _ : ℝ ↦ (1 : ℂ)) := by
  rw [isSupportedInIcc_iff_isSupportedOnIcc]
  exact not_isSupportedOnIcc_const_one (-R) R

private lemma IsSupportedInIcc.apply_right_eq_zero {R : ℝ} {u : ℝ → ℂ}
    (hu_supp : IsSupportedInIcc R u) (hu_cont : Continuous u) : u R = 0 :=
  have hsub : Ioi R ⊆ {x : ℝ | u x = 0} := fun x hx ↦
    hu_supp x (lt_of_lt_of_le hx (le_abs_self x))
  closure_minimal hsub (isClosed_eq hu_cont continuous_const)
    (by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl)

private lemma IsSupportedInIcc.apply_neg_eq_zero {R : ℝ} (hR : 0 ≤ R) {u : ℝ → ℂ}
    (hu_supp : IsSupportedInIcc R u) (hu_cont : Continuous u) : u (-R) = 0 :=
  have hsub : Iio (-R) ⊆ {x : ℝ | u x = 0} := fun x hx ↦
    hu_supp x (by
      have hx' : x < -R := hx
      rw [abs_of_neg (hx'.trans_le (neg_nonpos.mpr hR))]; linarith)
  closure_minimal hsub (isClosed_eq hu_cont continuous_const)
    (by rw [closure_Iio]; exact mem_Iic.mpr le_rfl)

/-- Two-sided Fourier--Laplace phase $\mathrm{e}^{-2\pi\mathrm{i}\zeta x}$ for
$\zeta \in \mathbb{C}$ and $x \in \mathbb{R}$. -/
noncomputable def fourierLaplacePhase (ζ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ζ * (x : ℂ))

/-- Evaluating `fourierLaplacePhase ζ` at $x \in \mathbb{R}$ gives
$\mathrm{e}^{-2\pi\mathrm{i}\zeta x}$. -/
@[simp, grind =]
lemma fourierLaplacePhase_apply (ζ : ℂ) (x : ℝ) :
    fourierLaplacePhase ζ x = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ζ * (x : ℂ)) := rfl

/-- Definitional unfolding of `fourierLaplacePhase`. -/
lemma fourierLaplacePhase_def (ζ : ℂ) :
    fourierLaplacePhase ζ =
      fun x : ℝ ↦ Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ζ * (x : ℂ)) := rfl

private lemma norm_fourierLaplacePhase_le {R : ℝ} {x : ℝ} (hx : x ∈ Icc (-R) R) (ζ : ℂ) :
    ‖fourierLaplacePhase ζ x‖ ≤ Real.exp (2 * Real.pi * R * |ζ.im|) := by
  rw [fourierLaplacePhase_apply, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (-2 * (Real.pi : ℂ) * Complex.I * ζ * (x : ℂ)).re = 2 * Real.pi * ζ.im * x := by
    simp
  rw [hre]
  have hx_abs : |x| ≤ R := abs_le.mpr hx
  calc 2 * Real.pi * ζ.im * x
    _ ≤ |2 * Real.pi * ζ.im * x| := le_abs_self _
    _ = 2 * Real.pi * |ζ.im| * |x| := by
      rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    _ ≤ 2 * Real.pi * |ζ.im| * R :=
      mul_le_mul_of_nonneg_left hx_abs (mul_nonneg Real.two_pi_pos.le (abs_nonneg _))
    _ = 2 * Real.pi * R * |ζ.im| := by ring

/-- Two-sided Fourier--Laplace integral
$\int_{[-R, R]} f(x)\,\mathrm{e}^{-2\pi\mathrm{i}\zeta x}\,\mathrm{d}x$ over the compact
interval $[-R, R]$. -/
noncomputable def fourierLaplaceInterval (R : ℝ) (f : ℝ → ℂ) (ζ : ℂ) : ℂ :=
  ∫ x in Icc (-R) R, f x * fourierLaplacePhase ζ x

/-- Definitional unfolding of `fourierLaplaceInterval`. -/
lemma fourierLaplaceInterval_def (R : ℝ) (f : ℝ → ℂ) (ζ : ℂ) :
    fourierLaplaceInterval R f ζ = ∫ x in Icc (-R) R, f x * fourierLaplacePhase ζ x := rfl

/-- `fourierLaplaceInterval R` vanishes on the zero function. -/
@[simp, grind =]
lemma fourierLaplaceInterval_zero_right (R : ℝ) (ζ : ℂ) :
    fourierLaplaceInterval R 0 ζ = 0 := by
  simp [fourierLaplaceInterval_def]

/-- Homogeneity of `fourierLaplaceInterval R` under multiplication by a complex scalar $c$. -/
lemma fourierLaplaceInterval_smul (R : ℝ) (c : ℂ) (f : ℝ → ℂ) (ζ : ℂ) :
    fourierLaplaceInterval R (fun x ↦ c * f x) ζ = c * fourierLaplaceInterval R f ζ := by
  simp only [fourierLaplaceInterval_def, mul_assoc]
  exact integral_const_mul c _

/-- For $R \ge 0$, `fourierLaplaceInterval R f ζ` equals the interval integral over $[-R, R]$. -/
lemma fourierLaplaceInterval_eq_intervalIntegral {R : ℝ} (hR : 0 ≤ R) (f : ℝ → ℂ) (ζ : ℂ) :
    fourierLaplaceInterval R f ζ = ∫ x in (-R)..R, f x * fourierLaplacePhase ζ x := by
  rw [fourierLaplaceInterval_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

/-- If `IsSupportedInIcc R f`, then `fourierLaplaceInterval R f ζ` equals the full-line
integral $\int_{\mathbb{R}} f(x)\,\mathrm{e}^{-2\pi\mathrm{i}\zeta x}\,\mathrm{d}x$. -/
lemma fourierLaplaceInterval_eq_integral {R : ℝ} {f : ℝ → ℂ} (hf : IsSupportedInIcc R f)
    (ζ : ℂ) :
    fourierLaplaceInterval R f ζ = ∫ x : ℝ, f x * fourierLaplacePhase ζ x := by
  rw [fourierLaplaceInterval_def]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  rw [mem_Icc, ← abs_le, not_le] at hx
  simp [hf x hx]

/-- On the real axis, `fourierLaplaceInterval R f (ξ : ℂ)` agrees with Mathlib's Fourier
transform `𝓕 f ξ` whenever `IsSupportedInIcc R f`. -/
lemma fourierLaplaceInterval_ofReal_eq_fourier {R : ℝ} {f : ℝ → ℂ} (hf : IsSupportedInIcc R f)
    (ξ : ℝ) :
    fourierLaplaceInterval R f (ξ : ℂ) = 𝓕 f ξ := by
  rw [fourierLaplaceInterval_eq_integral hf, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [fourierLaplacePhase_apply, smul_eq_mul]
  rw [mul_comm]
  congr 1; congr 1; push_cast; ring

/-- The two-sided Fourier--Laplace transform `fourierLaplaceInterval R f` on $[-R, R]$ is entire
for every $R \in \mathbb{R}$ and $f : \mathbb{R} \to \mathbb{C}$. -/
theorem differentiable_fourierLaplaceInterval (R : ℝ) (f : ℝ → ℂ) :
    Differentiable ℂ (fourierLaplaceInterval R f) := by
  rcases le_or_gt 0 R with hR | hR
  · have heq : fourierLaplaceInterval R f = fun ζ : ℂ ↦
        ∫ x in (-R)..R, f x * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ζ) * (x : ℂ)) := by
      ext ζ
      rw [fourierLaplaceInterval_eq_intervalIntegral hR]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [fourierLaplacePhase_apply]
      congr 2; ring
    rw [heq]
    exact (TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul
      (f := f) (a := -R) (b := R)).comp (differentiable_id.const_mul _)
  · have hemp : Icc (-R) R = ∅ := Icc_eq_empty (by linarith)
    have heq : fourierLaplaceInterval R f = 0 := by
      ext ζ; simp [fourierLaplaceInterval_def, hemp]
    rw [heq]
    exact differentiable_const 0

private lemma norm_fourierLaplaceInterval_le {R : ℝ} {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc (-R) R) volume) (ζ : ℂ) :
    ‖fourierLaplaceInterval R f ζ‖ ≤
      (∫ x in Icc (-R) R, ‖f x‖) * Real.exp (2 * Real.pi * R * |ζ.im|) := by
  rw [fourierLaplaceInterval_def]
  calc ‖∫ x in Icc (-R) R, f x * fourierLaplacePhase ζ x‖
    _ ≤ ∫ x in Icc (-R) R, ‖f x * fourierLaplacePhase ζ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Icc (-R) R, ‖f x‖ * Real.exp (2 * Real.pi * R * |ζ.im|) := by
      refine setIntegral_mono_on ?_ (hf.norm.mul_const _) measurableSet_Icc fun x hx ↦ ?_
      · have hcont : Continuous (fourierLaplacePhase ζ) := by
          rw [fourierLaplacePhase_def]; fun_prop
        exact (hf.mul_continuousOn hcont.continuousOn isCompact_Icc).norm
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_fourierLaplacePhase_le hx ζ) (norm_nonneg _)
    _ = (∫ x in Icc (-R) R, ‖f x‖) * Real.exp (2 * Real.pi * R * |ζ.im|) :=
      integral_mul_const _ _

private lemma fourierLaplaceInterval_deriv_eq {R : ℝ} (hR : 0 ≤ R) {u : ℝ → ℂ}
    (hu_supp : IsSupportedInIcc R u) (hu : ContDiff ℝ 1 u) (ζ : ℂ) :
    fourierLaplaceInterval R (_root_.deriv u) ζ =
      (2 * (Real.pi : ℂ) * Complex.I * ζ) * fourierLaplaceInterval R u ζ := by
  let w : ℂ := -2 * (Real.pi : ℂ) * Complex.I * ζ
  have hphase : fourierLaplacePhase ζ = fun x : ℝ ↦ Complex.exp (w * (x : ℂ)) := rfl
  have hcont_phase : Continuous (fourierLaplacePhase ζ) := by
    rw [fourierLaplacePhase_def]; fun_prop
  have hcont_u : Continuous u := hu.continuous
  have hcont_du : Continuous (_root_.deriv u) := hu.continuous_deriv le_rfl
  have hd : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt (fun t : ℝ ↦ u t * fourierLaplacePhase ζ t)
      (_root_.deriv u x * fourierLaplacePhase ζ x +
        w * (u x * fourierLaplacePhase ζ x)) x := fun x _ ↦ by
    have hdu := (hu.differentiable one_ne_zero x).hasDerivAt
    have hdp : HasDerivAt (fourierLaplacePhase ζ) (w * fourierLaplacePhase ζ x) x := by
      rw [hphase]
      exact ((Complex.hasDerivAt_exp (w * (x : ℂ))).comp x
        (Complex.ofRealCLM.hasDerivAt.const_mul w)).congr_deriv (by simp [mul_comm])
    convert hdu.mul hdp using 1
    ring
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ _root_.deriv u x * fourierLaplacePhase ζ x)
      volume (-R) R := (hcont_du.mul hcont_phase).intervalIntegrable (-R) R
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ w * (u x * fourierLaplacePhase ζ x))
      volume (-R) R := (continuous_const.mul (hcont_u.mul hcont_phase)).intervalIntegrable (-R) R
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint1.add hint2)
  rw [hu_supp.apply_right_eq_zero hcont_u, hu_supp.apply_neg_eq_zero hR hcont_u,
    zero_mul, zero_mul, sub_self, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul,
    ← fourierLaplaceInterval_eq_intervalIntegral hR,
    ← fourierLaplaceInterval_eq_intervalIntegral hR] at hftc
  dsimp only [w] at hftc
  linear_combination hftc

private lemma fourierLaplaceInterval_iteratedDeriv_eq {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℂ}
    (hg_supp : IsSupportedInIcc R g) :
    ∀ {N : ℕ}, ContDiff ℝ N g → ∀ ζ : ℂ,
      fourierLaplaceInterval R (_root_.iteratedDeriv N g) ζ =
        (2 * (Real.pi : ℂ) * Complex.I * ζ) ^ N * fourierLaplaceInterval R g ζ
  | 0, _, ζ => by simp
  | N + 1, hg, ζ => by
    obtain ⟨hgN, hg1⟩ := contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hg
    rw [iteratedDeriv_succ, fourierLaplaceInterval_deriv_eq hR (hg_supp.iteratedDeriv N) hg1 ζ,
      fourierLaplaceInterval_iteratedDeriv_eq hR hg_supp hgN ζ, pow_succ']
    ring

/-- Quantitative $N$-fold integration-by-parts bound on `fourierLaplaceInterval R g ζ` for a
$C^N$ function $g : \mathbb{R} \to \mathbb{C}$ supported in $[-R, R]$ ($R \ge 0$). -/
theorem one_add_norm_pow_mul_fourierLaplaceInterval_le {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℂ}
    (hg_supp : IsSupportedInIcc R g) {N : ℕ} (hg_smooth : ContDiff ℝ N g) (ζ : ℂ) :
    (1 + ‖ζ‖) ^ N * ‖fourierLaplaceInterval R g ζ‖ ≤
      (2 : ℝ) ^ N *
        ((∫ x in Icc (-R) R, ‖iteratedDeriv 0 g x‖) +
          (2 * Real.pi)⁻¹ ^ N * ∫ x in Icc (-R) R, ‖iteratedDeriv N g x‖) *
        Real.exp (2 * Real.pi * R * |ζ.im|) := by
  have hint0 : IntegrableOn g (Icc (-R) R) volume :=
    hg_smooth.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hintN : IntegrableOn (_root_.iteratedDeriv N g) (Icc (-R) R) volume :=
    (hg_smooth.continuous_iteratedDeriv' N).continuousOn.integrableOn_compact isCompact_Icc
  have hb0 : ‖fourierLaplaceInterval R g ζ‖ ≤
      (∫ x in Icc (-R) R, ‖iteratedDeriv 0 g x‖) * Real.exp (2 * Real.pi * R * |ζ.im|) := by
    simpa only [iteratedDeriv_zero] using norm_fourierLaplaceInterval_le hint0 ζ
  have hbN : ‖ζ‖ ^ N * ‖fourierLaplaceInterval R g ζ‖ ≤
      (2 * Real.pi)⁻¹ ^ N * (∫ x in Icc (-R) R, ‖iteratedDeriv N g x‖) *
        Real.exp (2 * Real.pi * R * |ζ.im|) := by
    have hid := congr_arg norm (fourierLaplaceInterval_iteratedDeriv_eq hR hg_supp hg_smooth ζ)
    have hnorm_fac : ‖(2 * (Real.pi : ℂ) * Complex.I * ζ) ^ N‖ = (2 * Real.pi) ^ N * ‖ζ‖ ^ N := by
      rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, mul_pow]
    rw [norm_mul, hnorm_fac] at hid
    have hle := norm_fourierLaplaceInterval_le hintN ζ
    rw [hid] at hle
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ N)
    have hcancel : (2 * Real.pi)⁻¹ ^ N * ((2 * Real.pi) ^ N * ‖ζ‖ ^ N *
        ‖fourierLaplaceInterval R g ζ‖) = ‖ζ‖ ^ N * ‖fourierLaplaceInterval R g ζ‖ := by
      rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ Real.two_pi_pos.ne', one_pow,
        one_mul]
    rw [hcancel] at hm
    exact hm.trans_eq (by ring)
  have hpow : (1 + ‖ζ‖) ^ N ≤ (2 : ℝ) ^ N * (1 + ‖ζ‖ ^ N) := by
    have hmax : 1 + ‖ζ‖ ≤ 2 * max 1 ‖ζ‖ := by linarith [le_max_left 1 ‖ζ‖, le_max_right 1 ‖ζ‖]
    calc (1 + ‖ζ‖) ^ N
      _ ≤ (2 * max 1 ‖ζ‖) ^ N := pow_le_pow_left₀ (by positivity) hmax N
      _ = (2 : ℝ) ^ N * (max 1 ‖ζ‖) ^ N := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ N * (1 + ‖ζ‖ ^ N) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_cases (1 : ℝ) ‖ζ‖ with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm, one_pow]; exact le_add_of_nonneg_right (by positivity)
        · rw [hm]; exact le_add_of_nonneg_left zero_le_one
  calc (1 + ‖ζ‖) ^ N * ‖fourierLaplaceInterval R g ζ‖
    _ ≤ (2 : ℝ) ^ N * (1 + ‖ζ‖ ^ N) * ‖fourierLaplaceInterval R g ζ‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ N *
          (‖fourierLaplaceInterval R g ζ‖ + ‖ζ‖ ^ N * ‖fourierLaplaceInterval R g ζ‖) := by ring
    _ ≤ (2 : ℝ) ^ N *
          ((∫ x in Icc (-R) R, ‖iteratedDeriv 0 g x‖) * Real.exp (2 * Real.pi * R * |ζ.im|) +
            (2 * Real.pi)⁻¹ ^ N * (∫ x in Icc (-R) R, ‖iteratedDeriv N g x‖) *
              Real.exp (2 * Real.pi * R * |ζ.im|)) :=
      mul_le_mul_of_nonneg_left (add_le_add hb0 hbN) (by positivity)
    _ = (2 : ℝ) ^ N *
          ((∫ x in Icc (-R) R, ‖iteratedDeriv 0 g x‖) +
            (2 * Real.pi)⁻¹ ^ N * ∫ x in Icc (-R) R, ‖iteratedDeriv N g x‖) *
          Real.exp (2 * Real.pi * R * |ζ.im|) := by ring

/-- Entire function of exponential type $2\pi R$ in the imaginary direction: $F$ is entire and
satisfies $\|F(\zeta)\| \le C \mathrm{e}^{2\pi R |\mathrm{Im}\,\zeta|}$ for some $C \ge 0$. -/
def IsPaleyWienerEntire (R : ℝ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∃ C ≥ 0, ∀ ζ : ℂ, ‖F ζ‖ ≤ C * Real.exp (2 * Real.pi * R * |ζ.im|)

/-- Unfolding characterization of `IsPaleyWienerEntire R F`. -/
@[simp, grind =]
theorem isPaleyWienerEntire_iff {R : ℝ} {F : ℂ → ℂ} :
    IsPaleyWienerEntire R F ↔
      Differentiable ℂ F ∧
        ∃ C ≥ 0, ∀ ζ : ℂ, ‖F ζ‖ ≤ C * Real.exp (2 * Real.pi * R * |ζ.im|) := Iff.rfl

/-- The zero function satisfies `IsPaleyWienerEntire R` for every $R \in \mathbb{R}$. -/
lemma isPaleyWienerEntire_zero (R : ℝ) : IsPaleyWienerEntire R 0 :=
  ⟨differentiable_const 0, 0, le_rfl, fun _ ↦ by simp⟩

/-- The Gaussian $\zeta \mapsto \mathrm{e}^{-\zeta^2}$ fails `IsPaleyWienerEntire R` for every
$R \in \mathbb{R}$ because it grows as $\mathrm{e}^{t^2}$ along the imaginary axis
$\zeta = \mathrm{i} t$. -/
theorem not_isPaleyWienerEntire_cexp_neg_sq (R : ℝ) :
    ¬ IsPaleyWienerEntire R (fun ζ : ℂ ↦ Complex.exp (-(ζ ^ 2))) := by
  rintro ⟨_, C, hC, hb⟩
  let t : ℝ := max (2 * Real.pi * |R|) 0 + max (Real.log (C + 1)) 0 + 1
  have ht_pos : 0 < t := by
    dsimp [t]
    linarith [le_max_right (2 * Real.pi * |R|) 0, le_max_right (Real.log (C + 1)) 0]
  have ht_gt_one : 1 ≤ t := by
    dsimp [t]
    linarith [le_max_right (2 * Real.pi * |R|) 0, le_max_right (Real.log (C + 1)) 0]
  have h := hb ((t : ℂ) * Complex.I)
  have hre : (-(((t : ℂ) * Complex.I) ^ 2)).re = t ^ 2 := by simp [sq]
  have him : |((t : ℂ) * Complex.I).im| = t := by simp [abs_of_pos ht_pos]
  rw [Complex.norm_exp, hre, him] at h
  have hC_lt : C < Real.exp (max (Real.log (C + 1)) 0) := by
    calc C < C + 1 := by linarith
      _ = Real.exp (Real.log (C + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (max (Real.log (C + 1)) 0) := Real.exp_le_exp.mpr (le_max_left _ _)
  have hexp_le : C * Real.exp (2 * Real.pi * R * t) < Real.exp (t ^ 2) := by
    calc C * Real.exp (2 * Real.pi * R * t)
      _ < Real.exp (max (Real.log (C + 1)) 0) * Real.exp (2 * Real.pi * |R| * t) := by
        refine mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hC_lt (Real.exp_le_exp.mpr ?_) hC
          (Real.exp_pos _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_abs_self R) Real.two_pi_pos.le) ht_pos.le
      _ = Real.exp (max (Real.log (C + 1)) 0 + 2 * Real.pi * |R| * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (t ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : 2 * Real.pi * |R| ≤ max (2 * Real.pi * |R|) 0 := le_max_left _ _
        have h2 : max (Real.log (C + 1)) 0 ≤ max (Real.log (C + 1)) 0 * t :=
          le_mul_of_one_le_right (le_max_right _ _) ht_gt_one
        have h3 : max (2 * Real.pi * |R|) 0 * t + max (Real.log (C + 1)) 0 * t + 1 * t = t ^ 2 := by
          dsimp [t]; ring
        nlinarith
  exact hexp_le.not_ge h

/-- Pointwise addition preserves `IsPaleyWienerEntire R`. -/
lemma IsPaleyWienerEntire.add {R : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsPaleyWienerEntire R F₁) (h₂ : IsPaleyWienerEntire R F₂) :
    IsPaleyWienerEntire R (F₁ + F₂) := by
  obtain ⟨hd₁, C₁, hC₁, hb₁⟩ := h₁
  obtain ⟨hd₂, C₂, hC₂, hb₂⟩ := h₂
  refine ⟨hd₁.add hd₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun ζ ↦ ?_⟩
  calc ‖(F₁ + F₂) ζ‖
    _ ≤ ‖F₁ ζ‖ + ‖F₂ ζ‖ := norm_add_le _ _
    _ ≤ C₁ * Real.exp (2 * Real.pi * R * |ζ.im|) + C₂ * Real.exp (2 * Real.pi * R * |ζ.im|) :=
      add_le_add (hb₁ ζ) (hb₂ ζ)
    _ = (C₁ + C₂) * Real.exp (2 * Real.pi * R * |ζ.im|) := (add_mul _ _ _).symm

/-- Complex scalar multiplication preserves `IsPaleyWienerEntire R`. -/
lemma IsPaleyWienerEntire.smul {R : ℝ} {F : ℂ → ℂ} (hF : IsPaleyWienerEntire R F) (c : ℂ) :
    IsPaleyWienerEntire R (c • F) := by
  obtain ⟨hd, C, hC, hb⟩ := hF
  refine ⟨hd.const_smul c, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun ζ ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb ζ) (norm_nonneg c)

/-- Cauchy derivative closure for `IsPaleyWienerEntire R`: if $R \ge 0$ and $F$ belongs to
`IsPaleyWienerEntire R`, then its complex derivative $F'$ also belongs to
`IsPaleyWienerEntire R`. -/
theorem IsPaleyWienerEntire.deriv {R : ℝ} (hR : 0 ≤ R) {F : ℂ → ℂ}
    (hF : IsPaleyWienerEntire R F) :
    IsPaleyWienerEntire R (_root_.deriv F) := by
  obtain ⟨hd, C, hC, hb⟩ := hF
  have hd' : Differentiable ℂ (_root_.deriv F) :=
    differentiableOn_univ.mp (hd.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn
  refine ⟨hd', C * Real.exp (2 * Real.pi * R), by positivity, fun ζ ↦ ?_⟩
  have hbound : ∀ w ∈ Metric.sphere ζ 1,
      ‖F w‖ ≤ C * Real.exp (2 * Real.pi * R) * Real.exp (2 * Real.pi * R * |ζ.im|) := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have him : |w.im| ≤ |ζ.im| + 1 := by
      have hsub : |w.im| - |ζ.im| ≤ |(w - ζ).im| := by
        rw [Complex.sub_im]; exact abs_sub_abs_le_abs_sub w.im ζ.im
      have hle : |(w - ζ).im| ≤ ‖w - ζ‖ := Complex.abs_im_le_norm (w - ζ)
      linarith
    calc ‖F w‖
      _ ≤ C * Real.exp (2 * Real.pi * R * |w.im|) := hb w
      _ ≤ C * Real.exp (2 * Real.pi * R * (|ζ.im| + 1)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left him (mul_nonneg Real.two_pi_pos.le hR))) hC
      _ = C * Real.exp (2 * Real.pi * R) * Real.exp (2 * Real.pi * R * |ζ.im|) := by
        rw [mul_add, mul_one, Real.exp_add]; ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hd.diffContOnCl
    hbound
  simpa only [div_one] using hcauchy

/-- Real-axis identity principle: two functions in `IsPaleyWienerEntire` that agree on
$\mathbb{R}$ are equal on all of $\mathbb{C}$. -/
lemma IsPaleyWienerEntire.eq_of_forall_ofReal_eq {R₁ R₂ : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsPaleyWienerEntire R₁ F₁) (h₂ : IsPaleyWienerEntire R₂ F₂)
    (heq : ∀ x : ℝ, F₁ x = F₂ x) : F₁ = F₂ :=
  h₁.1.eq_of_ofReal_eq h₂.1 heq

/-- Open-interval identity principle: a function in `IsPaleyWienerEntire R` that vanishes on a
nonempty open real interval $(a, b)$ is identically zero on $\mathbb{C}$. -/
lemma IsPaleyWienerEntire.eq_zero_of_eqOn_Ioo {R : ℝ} {F : ℂ → ℂ}
    (hF : IsPaleyWienerEntire R F) {a b : ℝ} (hab : a < b)
    (hzero : ∀ x ∈ Ioo a b, F x = 0) : F = 0 := by
  let x₀ : ℝ := (a + b) / 2
  have hana : AnalyticOnNhd ℂ F univ := hF.1.differentiableOn.analyticOnNhd isOpen_univ
  have htend : Tendsto (fun n : ℕ ↦ (((x₀ + (b - a) / (4 * ((n : ℝ) + 1))) : ℝ) : ℂ))
      atTop (𝓝[≠] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h1 : Tendsto (fun n : ℕ ↦ x₀ + (b - a) / (4 * ((n : ℝ) + 1))) atTop (𝓝 x₀) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((b - a) / 4) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((b - a) / 4)
        have heq_fn : (fun n : ℕ ↦ x₀ + (b - a) / (4 * ((n : ℝ) + 1))) =
            fun n : ℕ ↦ x₀ + ((b - a) / 4) * (1 / ((n : ℝ) + 1)) := by
          ext n
          have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne]
        rw [heq_fn]
        simpa using hinv.const_add x₀
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto x₀).comp h1
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
      have hpos : 0 < (b - a) / (4 * ((n : ℝ) + 1)) :=
        div_pos (sub_pos.mpr hab) (by positivity)
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), F z = 0 :=
    htend.frequently <| Frequently.of_forall fun n ↦ hzero _ <| by
      have hn : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < (b - a) / (4 * ((n : ℝ) + 1)) :=
        div_pos (sub_pos.mpr hab) (by positivity)
      have hle : (b - a) / (4 * ((n : ℝ) + 1)) ≤ (b - a) / 4 :=
        div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity) (by linarith)
      dsimp [x₀]
      exact ⟨by linarith, by linarith⟩
  have heq0 := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ (x₀ : ℂ)) hfreq
  ext z
  exact heq0 (mem_univ z)

/-- For every integrable function $f$ on $[-R, R]$, `fourierLaplaceInterval R f` belongs to
`IsPaleyWienerEntire R`. -/
theorem isPaleyWienerEntire_fourierLaplaceInterval {R : ℝ} {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc (-R) R) volume) :
    IsPaleyWienerEntire R (fourierLaplaceInterval R f) :=
  ⟨differentiable_fourierLaplaceInterval R f, ∫ x in Icc (-R) R, ‖f x‖,
    integral_nonneg fun _ ↦ norm_nonneg _, norm_fourierLaplaceInterval_le hf⟩

/-- Rectangular Cauchy contour vanishing in the closed lower half-plane: if $g : \mathbb{C} \to
\mathbb{C}$ is complex differentiable at every point with $\mathrm{Im}\,\zeta \le 0$, its real-axis
restriction is integrable on $\mathbb{R}$, and $\|g(\zeta)\| \le D (1 + \|\zeta\|)^{-2}$ for all
$\mathrm{Im}\,\zeta \le 0$ ($D \ge 0$), then $\int_{\mathbb{R}} g(\xi)\,\mathrm{d}\xi = 0$. -/
theorem integral_real_eq_zero_of_lowerHalfPlane_bound {g : ℂ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ ζ : ℂ, ζ.im ≤ 0 → DifferentiableAt ℂ g ζ)
    (hint : Integrable (fun ξ : ℝ ↦ g ξ) volume)
    (hb : ∀ ζ : ℂ, ζ.im ≤ 0 → ‖g ζ‖ ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹) :
    (∫ ξ : ℝ, g ξ) = 0 := by
  have htend_int : Tendsto (fun T : ℝ ↦ ∫ x in (-T)..T, g x) atTop (𝓝 (∫ ξ : ℝ, g ξ)) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  suffices hzero : Tendsto (fun T : ℝ ↦ ∫ x in (-T)..T, g x) atTop (𝓝 0) from
    tendsto_nhds_unique htend_int hzero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul (4 * D))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [sub_zero]
  let z : ℂ := ((-T : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
  let w : ℂ := (T : ℂ) + ((0 : ℝ) : ℂ) * Complex.I
  have hz_re : z.re = -T := by simp [z]
  have hz_im : z.im = -T := by simp [z]
  have hw_re : w.re = T := by simp [w]
  have hw_im : w.im = 0 := by simp [w]
  have hdiff_rect : DifferentiableOn ℂ g (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    intro ζ hζ
    have him : ζ.im ≤ 0 := by
      have hmem : ζ.im ∈ Set.uIcc (-T) 0 := by simpa [hz_im, hw_im] using hζ.2
      rw [Set.uIcc_of_le (by linarith)] at hmem
      exact hmem.2
    exact (hd ζ him).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w hdiff_rect
  rw [hz_re, hz_im, hw_re, hw_im] at hrect
  have htop_eq : (∫ x : ℝ in (-T)..T, g ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
      ∫ x : ℝ in (-T)..T, g x := by simp
  rw [htop_eq] at hrect
  have hdecomp : (∫ x : ℝ in (-T)..T, g x) =
      (∫ x : ℝ in (-T)..T, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-T)..0, g ((T : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-T)..0, g (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    linear_combination -hrect
  let C : ℝ := D * ((1 + T) ^ 2)⁻¹
  have hpt : ∀ ζ : ℂ, ζ.im ≤ 0 → T ≤ ‖ζ‖ → ‖g ζ‖ ≤ C := fun ζ hζ_im hζ_norm ↦ by
    refine (hb ζ hζ_im).trans (mul_le_mul_of_nonneg_left ?_ hD)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hb_bot : ‖∫ x : ℝ in (-T)..T, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤
      C * |T - -T| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ hpt _ (by simp [hT.le]) ?_
    have him : |((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im| = T := by simp [abs_of_pos hT]
    exact him.symm.trans_le (Complex.abs_im_le_norm _)
  have hb_right : ‖Complex.I • ∫ y : ℝ in (-T)..0, g ((T : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      C * |0 - -T| := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hy
    refine hpt _ (by simpa using hy.2) ?_
    have hre : |((T : ℂ) + (y : ℂ) * Complex.I).re| = T := by simp [abs_of_pos hT]
    exact hre.symm.trans_le (Complex.abs_re_le_norm _)
  have hb_left : ‖Complex.I • ∫ y : ℝ in (-T)..0, g (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      C * |0 - -T| := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hy
    refine hpt _ (by simpa using hy.2) ?_
    have hre : |(((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I).re| = T := by simp [abs_of_pos hT]
    exact hre.symm.trans_le (Complex.abs_re_le_norm _)
  have habs1 : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  have habs2 : |0 - -T| = T := by rw [sub_neg_eq_add, zero_add, abs_of_pos hT]
  rw [habs1] at hb_bot
  rw [habs2] at hb_right hb_left
  calc ‖∫ x : ℝ in (-T)..T, g x‖
    _ ≤ ‖(∫ x : ℝ in (-T)..T, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) +
          Complex.I • (∫ y : ℝ in (-T)..0, g ((T : ℂ) + (y : ℂ) * Complex.I))‖ +
        ‖Complex.I • (∫ y : ℝ in (-T)..0, g (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by
      rw [hdecomp]; exact norm_sub_le _ _
    _ ≤ ‖∫ x : ℝ in (-T)..T, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ +
        ‖Complex.I • (∫ y : ℝ in (-T)..0, g ((T : ℂ) + (y : ℂ) * Complex.I))‖ +
        ‖Complex.I • (∫ y : ℝ in (-T)..0, g (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ C * (2 * T) + C * T + C * T := add_le_add (add_le_add hb_bot hb_right) hb_left
    _ = 4 * D * T * ((1 + T) ^ 2)⁻¹ := by dsimp [C]; ring
    _ ≤ 4 * D * T * (T ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left
        (inv_anti₀ (sq_pos_of_pos hT) (pow_le_pow_left₀ hT.le (by linarith) 2))
        (by positivity)
    _ = 4 * D * T⁻¹ := by
      rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel_right₀ hT.ne']

/-- Rapid two-sided Paley--Wiener predicate: every polynomial multiple
$\zeta \mapsto \zeta^k F(\zeta)$ belongs to `IsPaleyWienerEntire R`. -/
def IsRapidPaleyWiener (R : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ k : ℕ, IsPaleyWienerEntire R (fun ζ : ℂ ↦ ζ ^ k * F ζ)

/-- Unfolding characterization of `IsRapidPaleyWiener R F`. -/
@[simp, grind =]
theorem isRapidPaleyWiener_iff {R : ℝ} {F : ℂ → ℂ} :
    IsRapidPaleyWiener R F ↔ ∀ k : ℕ, IsPaleyWienerEntire R (fun ζ : ℂ ↦ ζ ^ k * F ζ) := Iff.rfl

/-- The zero function satisfies `IsRapidPaleyWiener R` for every $R \in \mathbb{R}$. -/
lemma isRapidPaleyWiener_zero (R : ℝ) : IsRapidPaleyWiener R 0 := fun _ ↦
  ⟨by simp [differentiable_const], 0, le_rfl, fun _ ↦ by simp⟩

/-- The constant function $1$ does not satisfy `IsRapidPaleyWiener R` for any $R \in \mathbb{R}$. -/
theorem not_isRapidPaleyWiener_const_one (R : ℝ) :
    ¬ IsRapidPaleyWiener R (fun _ : ℂ ↦ (1 : ℂ)) := fun h ↦ by
  obtain ⟨_, C, _, hb⟩ := h 1
  have hx := hb ((C + 1 : ℝ) : ℂ)
  simp only [pow_one, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero,
    mul_zero, Real.exp_zero] at hx
  linarith [le_abs_self (C + 1)]

/-- For $R \ge 0$ and any smooth function $g : \mathbb{R} \to \mathbb{C}$ supported in $[-R, R]$,
`fourierLaplaceInterval R g` satisfies `IsRapidPaleyWiener R`. -/
lemma isRapidPaleyWiener_fourierLaplaceInterval {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℂ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : IsSupportedInIcc R g) :
    IsRapidPaleyWiener R (fourierLaplaceInterval R g) := fun k ↦ by
  refine ⟨(differentiable_id.pow k).mul (differentiable_fourierLaplaceInterval R g),
    (2 : ℝ) ^ k *
      ((∫ x in Icc (-R) R, ‖iteratedDeriv 0 g x‖) +
        (2 * Real.pi)⁻¹ ^ k * ∫ x in Icc (-R) R, ‖iteratedDeriv k g x‖),
    by
      have h0 : 0 ≤ ∫ x in Icc (-R) R, ‖iteratedDeriv 0 g x‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have hk : 0 ≤ ∫ x in Icc (-R) R, ‖iteratedDeriv k g x‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      positivity,
    fun ζ ↦ ?_⟩
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg ζ) (by linarith : ‖ζ‖ ≤ 1 + ‖ζ‖) k) (norm_nonneg _)).trans ?_
  exact one_add_norm_pow_mul_fourierLaplaceInterval_le hR hg_supp
    (hg_smooth.of_le (by simp) : ContDiff ℝ k g) ζ

/-- Non-zero positive witness for `IsRapidPaleyWiener 2` given by the Fourier--Laplace transform of
`posBump12` on $[-2, 2]$. -/
theorem isRapidPaleyWiener_two_fourierLaplaceInterval_posBump12 :
    IsRapidPaleyWiener 2 (fourierLaplaceInterval 2 posBump12) :=
  isRapidPaleyWiener_fourierLaplaceInterval (by norm_num) contDiff_posBump12
    isSupportedInIcc_two_posBump12

/-- Every function satisfying `IsRapidPaleyWiener R F` is entire (`Differentiable ℂ F`). -/
lemma IsRapidPaleyWiener.differentiable {R : ℝ} {F : ℂ → ℂ} (hF : IsRapidPaleyWiener R F) :
    Differentiable ℂ F := by simpa using (hF 0).1

/-- For $R \ge 0$, complex differentiation preserves `IsRapidPaleyWiener R`. -/
lemma IsRapidPaleyWiener.deriv {R : ℝ} (hR : 0 ≤ R) {F : ℂ → ℂ} (hF : IsRapidPaleyWiener R F) :
    IsRapidPaleyWiener R (_root_.deriv F) := by
  intro k
  rcases k with _ | k
  · simpa using (hF 0).deriv hR
  · have hd1 : IsPaleyWienerEntire R (_root_.deriv fun ζ : ℂ ↦ ζ ^ (k + 1) * F ζ) :=
      (hF (k + 1)).deriv hR
    have hd2 : IsPaleyWienerEntire R ((-(k + 1 : ℂ)) • fun ζ : ℂ ↦ ζ ^ k * F ζ) :=
      (hF k).smul (-(k + 1 : ℂ))
    have hsum := hd1.add hd2
    have heq : (_root_.deriv fun ζ : ℂ ↦ ζ ^ (k + 1) * F ζ) +
        ((-(k + 1 : ℂ)) • fun ζ : ℂ ↦ ζ ^ k * F ζ) =
        fun ζ : ℂ ↦ ζ ^ (k + 1) * _root_.deriv F ζ := by
      ext ζ
      have hprod := ((hasDerivAt_pow (k + 1) ζ).mul (hF.differentiable ζ).hasDerivAt).deriv
      change _root_.deriv (fun w : ℂ ↦ w ^ (k + 1) * F w) ζ = _ at hprod
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hprod]
      push_cast; ring
    rwa [heq] at hsum

/-- For $R \ge 0$, every $m$-th iterated complex derivative preserves `IsRapidPaleyWiener R`. -/
lemma IsRapidPaleyWiener.iteratedDeriv {R : ℝ} (hR : 0 ≤ R) {F : ℂ → ℂ}
    (hF : IsRapidPaleyWiener R F) (m : ℕ) :
    IsRapidPaleyWiener R (_root_.iteratedDeriv m F) := by
  induction m with
  | zero => simpa using hF
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv hR

private lemma iteratedDeriv_ofReal_comp_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F) (m : ℕ)
    (x : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ F t) x = iteratedDeriv m F x := by
  induction m generalizing F x with
  | zero => rfl
  | succ m ih =>
    have hd_F : Differentiable ℂ (_root_.deriv F) := differentiableOn_univ.mp
      (hF.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn
    have hd_real : (_root_.deriv fun t : ℝ ↦ F t) = fun t : ℝ ↦ _root_.deriv F t :=
      funext fun t ↦ by simpa using ((hF t).hasDerivAt.comp_ofReal).deriv
    rw [iteratedDeriv_succ', hd_real, ih hd_F x, ← iteratedDeriv_succ']

/-- Restricting an entire function in `IsRapidPaleyWiener R` to $\mathbb{R}$ defines a Schwartz
function in `𝓢(ℝ, ℂ)`. -/
noncomputable def schwartzOfRapidPaleyWiener {R : ℝ} (hR : 0 ≤ R) {F : ℂ → ℂ}
    (hF : IsRapidPaleyWiener R F) : 𝓢(ℝ, ℂ) where
  toFun x := F x
  smooth' := by
    exact (hF.differentiable.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  decay' k n := by
    obtain ⟨_, C, _, hC⟩ := (hF.iteratedDeriv hR n) k
    refine ⟨C, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_ofReal_comp_entire hF.differentiable]
    simpa [norm_mul, norm_pow, Complex.norm_real] using hC (x : ℂ)

/-- Evaluating `schwartzOfRapidPaleyWiener hR hF` at $x \in \mathbb{R}$ gives $F(x)$. -/
@[simp, grind =]
lemma schwartzOfRapidPaleyWiener_apply {R : ℝ} (hR : 0 ≤ R) {F : ℂ → ℂ}
    (hF : IsRapidPaleyWiener R F) (x : ℝ) :
    schwartzOfRapidPaleyWiener hR hF x = F x := rfl

/-- Definitional unfolding of the underlying function of `schwartzOfRapidPaleyWiener`. -/
lemma schwartzOfRapidPaleyWiener_def {R : ℝ} (hR : 0 ≤ R) {F : ℂ → ℂ}
    (hF : IsRapidPaleyWiener R F) :
    (schwartzOfRapidPaleyWiener hR hF : ℝ → ℂ) = fun x : ℝ ↦ F x := rfl

/-- Quadratic decay bound $\|F(\zeta)\| \le D (1 + \|\zeta\|)^{-2}
\mathrm{e}^{2\pi R |\mathrm{Im}\,\zeta|}$ for every function satisfying
`IsRapidPaleyWiener R F`. -/
lemma one_add_norm_sq_mul_le_of_rapidPaleyWiener {R : ℝ} {F : ℂ → ℂ}
    (hF : IsRapidPaleyWiener R F) :
    ∃ D ≥ 0, ∀ ζ : ℂ, ‖F ζ‖ ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹ * Real.exp (2 * Real.pi * R * |ζ.im|) := by
  obtain ⟨_, C₀, hC₀, hb₀⟩ := hF 0
  obtain ⟨_, C₂, hC₂, hb₂⟩ := hF 2
  refine ⟨2 * (C₀ + C₂), by positivity, fun ζ ↦ ?_⟩
  have hsq : (1 + ‖ζ‖) ^ 2 ≤ 2 * (1 + ‖ζ‖ ^ 2) := by nlinarith [sq_nonneg (‖ζ‖ - 1)]
  have h0 : ‖F ζ‖ ≤ C₀ * Real.exp (2 * Real.pi * R * |ζ.im|) := by simpa using hb₀ ζ
  have h2 : ‖ζ‖ ^ 2 * ‖F ζ‖ ≤ C₂ * Real.exp (2 * Real.pi * R * |ζ.im|) := by
    simpa [norm_mul, norm_pow] using hb₂ ζ
  have hprod : (1 + ‖ζ‖) ^ 2 * ‖F ζ‖ ≤ 2 * (C₀ + C₂) * Real.exp (2 * Real.pi * R * |ζ.im|) :=
    (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans (by linarith)
  refine ((le_div_iff₀' (by positivity : 0 < (1 + ‖ζ‖) ^ 2)).mpr hprod).trans_eq ?_
  ring

/-- Inverse two-sided smooth Paley--Wiener support theorem: if `IsRapidPaleyWiener R F` ($R \ge 0$),
then $\mathcal{F}^{-1}(F|_{\mathbb{R}})$ is supported in $[-R, R]$. -/
theorem isSupportedInIcc_fourierInv_schwartz {R : ℝ} (hR : 0 ≤ R) {F : ℂ → ℂ}
    (hF : IsRapidPaleyWiener R F) :
    IsSupportedInIcc R ⇑(𝓕⁻ (schwartzOfRapidPaleyWiener hR hF) : 𝓢(ℝ, ℂ)) := by
  let h : 𝓢(ℝ, ℂ) := schwartzOfRapidPaleyWiener hR hF
  obtain ⟨D, hD, hbound⟩ := one_add_norm_sq_mul_le_of_rapidPaleyWiener hF
  intro x hx
  change (𝓕⁻ h) x = 0
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  have hint_base : Integrable (fun ξ : ℝ ↦
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) * F ξ) volume := by
    have hi := (Real.fourierIntegral_convergent_iff (f := (h : ℝ → ℂ)) (-x)).mpr
      (h.integrable (μ := volume))
    refine hi.congr (Eventually.of_forall fun ξ ↦ ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, h,
      schwartzOfRapidPaleyWiener_apply]; push_cast; ring_nf
  have hconv_eq : (∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * -x) * Complex.I) • (h : ℝ → ℂ) ξ) =
      ∫ ξ : ℝ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) * F ξ := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [smul_eq_mul, h, schwartzOfRapidPaleyWiener_apply]; push_cast; ring_nf
  rw [hconv_eq]
  rcases lt_abs.mp hx with hx_pos | hx_neg
  · have hneg_int : (∫ ξ : ℝ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
        F ξ) = ∫ ξ : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          F (-(ξ : ℂ)) := by
      have hm := Measure.integral_comp_mul_left (fun ξ : ℝ ↦
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) * F ξ) (-1)
      norm_num at hm
      rw [← hm]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); push_cast; ring_nf
    rw [hneg_int]
    refine integral_real_eq_zero_of_lowerHalfPlane_bound (g := fun ζ : ℂ ↦
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ζ * (x : ℂ)) * F (-ζ)) hD
      (fun ζ _ ↦ DifferentiableAt.mul (by fun_prop) (hF.differentiable.comp differentiable_neg ζ))
      (by simpa [neg_mul] using hint_base.comp_neg) fun ζ hζ ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * ζ * (x : ℂ)).re = 2 * Real.pi * x * ζ.im := by
      simp; ring
    rw [hre]
    have hb := hbound (-ζ); simp only [norm_neg, Complex.neg_im, abs_neg] at hb
    have hexp : Real.exp (2 * Real.pi * x * ζ.im) * Real.exp (2 * Real.pi * R * |ζ.im|) ≤ 1 := by
      rw [abs_of_nonpos hζ, ← Real.exp_add, Real.exp_le_one_iff]
      have hf : 2 * Real.pi * x * ζ.im + 2 * Real.pi * R * -ζ.im =
          2 * Real.pi * (x - R) * ζ.im := by ring
      rw [hf]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg Real.two_pi_pos.le (sub_nonneg.mpr hx_pos.le)) hζ
    calc Real.exp (2 * Real.pi * x * ζ.im) * ‖F (-ζ)‖
      _ ≤ Real.exp (2 * Real.pi * x * ζ.im) *
            (D * ((1 + ‖ζ‖) ^ 2)⁻¹ * Real.exp (2 * Real.pi * R * |ζ.im|)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
      _ = D * ((1 + ‖ζ‖) ^ 2)⁻¹ *
            (Real.exp (2 * Real.pi * x * ζ.im) * Real.exp (2 * Real.pi * R * |ζ.im|)) := by ring
      _ ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹ := by
        simpa using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹)
  · refine integral_real_eq_zero_of_lowerHalfPlane_bound (g := fun ζ : ℂ ↦
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ζ * (x : ℂ)) * F ζ) hD
      (fun ζ _ ↦ DifferentiableAt.mul (by fun_prop) (hF.differentiable ζ)) hint_base fun ζ hζ ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * ζ * (x : ℂ)).re = -2 * Real.pi * x * ζ.im := by
      simp; ring
    rw [hre]
    have hexp : Real.exp (-2 * Real.pi * x * ζ.im) * Real.exp (2 * Real.pi * R * |ζ.im|) ≤ 1 := by
      rw [abs_of_nonpos hζ, ← Real.exp_add, Real.exp_le_one_iff]
      have hf : -2 * Real.pi * x * ζ.im + 2 * Real.pi * R * -ζ.im =
          2 * Real.pi * (-x - R) * ζ.im := by ring
      rw [hf]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg Real.two_pi_pos.le (by linarith)) hζ
    calc Real.exp (-2 * Real.pi * x * ζ.im) * ‖F ζ‖
      _ ≤ Real.exp (-2 * Real.pi * x * ζ.im) *
            (D * ((1 + ‖ζ‖) ^ 2)⁻¹ * Real.exp (2 * Real.pi * R * |ζ.im|)) :=
        mul_le_mul_of_nonneg_left (hbound ζ) (Real.exp_nonneg _)
      _ = D * ((1 + ‖ζ‖) ^ 2)⁻¹ *
            (Real.exp (-2 * Real.pi * x * ζ.im) * Real.exp (2 * Real.pi * R * |ζ.im|)) := by ring
      _ ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹ := by
        simpa using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹)

/-- Inverse two-sided smooth Paley--Wiener Fourier--Laplace recovery:
the Fourier--Laplace transform of $\mathcal{F}^{-1}(F|_{\mathbb{R}})$ on $[-R, R]$ equals $F$. -/
theorem fourierLaplaceInterval_fourierInv_schwartz {R : ℝ} (hR : 0 ≤ R) {F : ℂ → ℂ}
    (hF : IsRapidPaleyWiener R F) :
    fourierLaplaceInterval R ⇑(𝓕⁻ (schwartzOfRapidPaleyWiener hR hF) : 𝓢(ℝ, ℂ)) = F := by
  let h : 𝓢(ℝ, ℂ) := schwartzOfRapidPaleyWiener hR hF
  let g : 𝓢(ℝ, ℂ) := 𝓕⁻ h
  have hpw_g : IsPaleyWienerEntire R (fourierLaplaceInterval R g) :=
    isPaleyWienerEntire_fourierLaplaceInterval (g.integrable (μ := volume)).integrableOn
  have hpw_F : IsPaleyWienerEntire R F := by simpa using hF 0
  refine hpw_g.eq_of_forall_ofReal_eq hpw_F fun ξ ↦ ?_
  rw [fourierLaplaceInterval_ofReal_eq_fourier (isSupportedInIcc_fourierInv_schwartz hR hF),
    ← SchwartzMap.fourier_coe]
  change (𝓕 (𝓕⁻ h)) ξ = F ξ
  rw [FourierInvPair.fourier_fourierInv_eq]; rfl

end PaleyWiener

end TwoSidedPaleyWiener
