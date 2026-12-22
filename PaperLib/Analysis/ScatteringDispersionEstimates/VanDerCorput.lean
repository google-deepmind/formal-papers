module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Van der Corput Oscillatory Integral Bounds and 1D Dispersive Kernel Decay

This module develops oscillatory interval integrals with real phase and vector-valued amplitude in
a complex normed space `E`, establishes the first- and second-derivative Van der Corput estimates,
and derives uniform spatial-decay bounds for one-dimensional frequency-localized dispersive
propagator kernels:

- Oscillatory interval integrals (`MeasureTheory.oscillatoryIntervalIntegral`) together with
  basic algebraic, symmetry, interval-additivity, and trivial $L^1$ amplitude bounds.
- First-derivative Van der Corput bounds
  (`MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_deriv_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_deriv_ge`) via integration by parts when
  $|\phi'| \ge m > 0$ and $\phi''$ has constant sign, lifted to $C^1$ vector-valued amplitudes via
  the reusable primitive-bound lemma `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_bound`.
- Second-derivative Van der Corput bounds
  (`MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_deriv2_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_abs_deriv2_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_deriv2_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_abs_deriv2_ge`) with explicit constant
  $4 \sqrt{2} (|\xi| \mu)^{-1/2}$ under non-vanishing curvature $|\phi''| \ge \mu > 0$.
- Uniform $O(|t|^{-1/2})$ decay for one-dimensional dispersive band kernels
  (`MeasureTheory.dispersiveBandKernel`, `MeasureTheory.norm_dispersiveBandKernel_le`) uniformly
  across all spatial positions $x \in \mathbb{R}$.
- Nontrivial quadratic-phase decay and flat-phase non-decay witnesses on $[0, 1]$ demonstrating
  non-vacuity and necessity of non-vanishing phase curvature.

## Main declarations

- `MeasureTheory.oscillatoryIntervalIntegral`: oscillatory interval integral
  $\int_a^b e^{i \xi \phi(x)} \psi(x) \, dx$ for $\psi : \mathbb{R} \to E$.
- `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_bound`: vector-valued integration-by-parts
  lifting of uniform pure-phase bounds on subintervals $[a, x]$ to $C^1$ amplitudes $\psi$.
- `MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_deriv_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_deriv_ge`: first-derivative Van der Corput
  bounds with upper bound $2 / (|\xi| m)$.
- `MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_deriv2_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_abs_deriv2_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_deriv2_ge`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_abs_deriv2_ge`: second-derivative Van der
  Corput bounds with upper bound $4 \sqrt{2} (|\xi| \mu)^{-1/2}$.
- `MeasureTheory.dispersiveBandKernel`, `MeasureTheory.norm_dispersiveBandKernel_le`:
  frequency-localized 1D dispersive propagator kernel and its uniform $O(|t|^{-1/2})$ spatial bound.
- `MeasureTheory.norm_oscillatoryIntervalIntegral_sq_one_le`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_zero_phase_one`,
  `MeasureTheory.not_tendsto_oscillatoryIntervalIntegral_zero_phase_one`: quadratic-phase positive
  decay witness and flat-phase negative non-decay sharpness witnesses on $[0, 1]$.

## References

* Laurent Clozel, Peter Sarnak, *A universal lower bound for certain quadratic integrals of
  automorphic L-functions*, arXiv:2203.12475 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology

namespace MeasureTheory

/-! ### Oscillatory interval integral and basic properties -/

section BasicAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The oscillatory interval integral $\int_a^b \exp(i \xi \phi(x)) \psi(x) \, dx$ of a real-valued
phase function $\phi : \mathbb{R} \to \mathbb{R}$ and an amplitude $\psi : \mathbb{R} \to E$ valued
in a complex normed space $E$ at frequency $\xi \in \mathbb{R}$ over the oriented interval $a..b$
with respect to Lebesgue measure. -/
noncomputable def oscillatoryIntervalIntegral (ϕ : ℝ → ℝ) (ψ : ℝ → E) (ξ a b : ℝ) : E :=
  ∫ x in a..b, Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • ψ x

/-- Definitional unfolding of `oscillatoryIntervalIntegral`. -/
lemma oscillatoryIntervalIntegral_def (ϕ : ℝ → ℝ) (ψ : ℝ → E) (ξ a b : ℝ) :
    oscillatoryIntervalIntegral ϕ ψ ξ a b =
      ∫ x in a..b, Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • ψ x :=
  rfl

/-- The oscillatory interval integral over a degenerate interval $a..a$ vanishes. -/
@[simp, grind =]
lemma oscillatoryIntervalIntegral_same (ϕ : ℝ → ℝ) (ψ : ℝ → E) (ξ a : ℝ) :
    oscillatoryIntervalIntegral ϕ ψ ξ a a = 0 := by
  simp [oscillatoryIntervalIntegral_def]

/-- At zero frequency $\xi = 0$, `oscillatoryIntervalIntegral` reduces to the Bochner interval
integral $\int_a^b \psi(x) \, dx$. -/
@[simp, grind =]
lemma oscillatoryIntervalIntegral_zero_freq (ϕ : ℝ → ℝ) (ψ : ℝ → E) (a b : ℝ) :
    oscillatoryIntervalIntegral ϕ ψ 0 a b = ∫ x in a..b, ψ x := by
  simp [oscillatoryIntervalIntegral_def]

/-- The oscillatory interval integral with identically zero amplitude vanishes. -/
@[simp, grind =]
lemma oscillatoryIntervalIntegral_zero_amp (ϕ : ℝ → ℝ) (ξ a b : ℝ) :
    oscillatoryIntervalIntegral ϕ (0 : ℝ → E) ξ a b = 0 := by
  simp [oscillatoryIntervalIntegral_def]

/-- Complex scalar homogeneity of `oscillatoryIntervalIntegral` in the amplitude. -/
lemma oscillatoryIntervalIntegral_const_smul (ϕ : ℝ → ℝ) (ψ : ℝ → E) (c : ℂ) (ξ a b : ℝ) :
    oscillatoryIntervalIntegral ϕ (fun x ↦ c • ψ x) ξ a b =
      c • oscillatoryIntervalIntegral ϕ ψ ξ a b := by
  simp only [oscillatoryIntervalIntegral_def, smul_comm _ c, intervalIntegral.integral_smul]

/-- Reversing the endpoints negates `oscillatoryIntervalIntegral`. -/
lemma oscillatoryIntervalIntegral_symm (ϕ : ℝ → ℝ) (ψ : ℝ → E) (ξ a b : ℝ) :
    oscillatoryIntervalIntegral ϕ ψ ξ b a = -oscillatoryIntervalIntegral ϕ ψ ξ a b :=
  intervalIntegral.integral_symm a b

/-- Negating the phase function in `oscillatoryIntervalIntegral` is equivalent to negating the
frequency parameter $\xi$. -/
lemma oscillatoryIntervalIntegral_neg_phase (ϕ : ℝ → ℝ) (ψ : ℝ → E) (ξ a b : ℝ) :
    oscillatoryIntervalIntegral (fun x ↦ -ϕ x) ψ ξ a b =
      oscillatoryIntervalIntegral ϕ ψ (-ξ) a b := by
  simp only [oscillatoryIntervalIntegral_def, mul_neg, neg_mul]

/-- Interval additivity of `oscillatoryIntervalIntegral` across adjacent intervals $a..b$ and $b..c$
when the oscillatory integrand is interval integrable on both segments. -/
lemma oscillatoryIntervalIntegral_add_adjacent_intervals {ϕ : ℝ → ℝ} {ψ : ℝ → E} {ξ a b c : ℝ}
    (hab : IntervalIntegrable (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • ψ x)
      volume a b)
    (hbc : IntervalIntegrable (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • ψ x)
      volume b c) :
    oscillatoryIntervalIntegral ϕ ψ ξ a b + oscillatoryIntervalIntegral ϕ ψ ξ b c =
      oscillatoryIntervalIntegral ϕ ψ ξ a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

/-- Pointwise triangle inequality for `oscillatoryIntervalIntegral`: for $a \le b$, the norm of the
oscillatory integral is at most $\int_a^b \|\psi(x)\| \, dx$. -/
theorem norm_oscillatoryIntervalIntegral_le_integral_norm {ϕ : ℝ → ℝ} {ψ : ℝ → E} {ξ a b : ℝ}
    (hab : a ≤ b) :
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤ ∫ x in a..b, ‖ψ x‖ := by
  calc
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤
        ∫ x in a..b, ‖Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • ψ x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ x in a..b, ‖ψ x‖ := by
      simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Trivial interval-length bound for the unit-amplitude oscillatory integral: for $a \le b$,
$\|\int_a^b e^{i \xi \phi(x)} \, dx\| \le b - a$. -/
theorem norm_oscillatoryIntervalIntegral_one_le {ϕ : ℝ → ℝ} {ξ a b : ℝ} (hab : a ≤ b) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤ b - a := by
  simpa using norm_oscillatoryIntervalIntegral_le_integral_norm (ϕ := ϕ)
    (ψ := fun _ ↦ (1 : ℂ)) (ξ := ξ) hab

end BasicAPI

/-! ### First-derivative Van der Corput lemma and amplitude lifting -/

private lemma const_sign_of_abs_ge {f : ℝ → ℝ} {a b m : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hf : ContinuousOn f (Set.Icc a b))
    (hge : ∀ x ∈ Set.Icc a b, m ≤ |f x|) :
    (∀ x ∈ Set.Icc a b, m ≤ f x) ∨ (∀ x ∈ Set.Icc a b, f x ≤ -m) := by
  rcases le_abs'.mp (hge a ⟨le_rfl, hab⟩) with ha | ha
  · right
    intro x hx
    rcases le_abs'.mp (hge x hx) with hx' | hx'
    · exact hx'
    · exfalso
      have h0 : (0 : ℝ) ∈ Set.Icc (f a) (f x) := ⟨by linarith, by linarith⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hx.1
        (hf.mono (Set.Icc_subset_Icc_right hx.2)) h0
      have hcm := hge c ⟨hc_mem.1, hc_mem.2.trans hx.2⟩
      rw [hc_eq, abs_zero] at hcm
      linarith
  · left
    intro x hx
    rcases le_abs'.mp (hge x hx) with hx' | hx'
    · exfalso
      have h0 : (0 : ℝ) ∈ Set.Icc (f x) (f a) := ⟨by linarith, by linarith⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hx.1
        (hf.mono (Set.Icc_subset_Icc_right hx.2)) h0
      have hcm := hge c ⟨hc_mem.1, hc_mem.2.trans hx.2⟩
      rw [hc_eq, abs_zero] at hcm
      linarith
    · exact hx'

private lemma continuousOn_exp_phase {ϕ : ℝ → ℝ} {a b : ℝ} (ξ : ℝ)
    (hϕ : ContinuousOn ϕ (Set.Icc a b)) :
    ContinuousOn (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I)) (Set.Icc a b) :=
  Complex.continuous_exp.comp_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hϕ)).mul continuousOn_const)

/-- **First-derivative Van der Corput lemma** (unit amplitude): if $a \le b$, $\xi \neq 0$, $m > 0$,
$\phi$ has derivative $\phi'$ and $\phi'$ has interval-integrable derivative $\phi''$ on $[a, b]$
such that $|\phi'(x)| \ge m$ everywhere on $[a, b]$ and $\phi''$ has constant sign on $[a, b]$
(so $\phi'$ is monotone), then
$\|\int_a^b e^{i \xi \phi(x)} \, dx\| \le \frac{2}{|\xi| m}$. -/
theorem norm_oscillatoryIntervalIntegral_one_le_of_deriv_ge
    {ϕ ϕ' ϕ'' : ℝ → ℝ} {ξ m a b : ℝ}
    (hab : a ≤ b) (hξ : ξ ≠ 0) (hm : 0 < m)
    (hϕ : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ (ϕ' x) x)
    (hϕ' : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ' (ϕ'' x) x)
    (hϕ''_int : IntervalIntegrable ϕ'' volume a b)
    (hϕ'_ge : ∀ x ∈ Set.Icc a b, m ≤ |ϕ' x|)
    (hmono : (∀ x ∈ Set.Icc a b, 0 ≤ ϕ'' x) ∨ (∀ x ∈ Set.Icc a b, ϕ'' x ≤ 0)) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤ 2 / (|ξ| * m) := by
  have hϕ'_cont : ContinuousOn ϕ' (Set.Icc a b) :=
    fun x hx ↦ (hϕ' x hx).continuousAt.continuousWithinAt
  have hϕ'_ne : ∀ x ∈ Set.Icc a b, ϕ' x ≠ 0 := by
    intro x hx h0
    have := hϕ'_ge x hx
    rw [h0, abs_zero] at this
    linarith
  let u : ℝ → ℂ := fun x ↦ (((ξ * ϕ' x : ℝ) : ℂ) * Complex.I)⁻¹
  let u' : ℝ → ℂ := fun x ↦
    -(((ξ * ϕ'' x : ℝ) : ℂ) * Complex.I) / (((ξ * ϕ' x : ℝ) : ℂ) * Complex.I) ^ 2
  let v : ℝ → ℂ := fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun x ↦ v x * (((ξ * ϕ' x : ℝ) : ℂ) * Complex.I)
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hu_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x := by
    rw [huIcc]
    intro x hx
    have hd1 : HasDerivAt (fun y ↦ (((ξ * ϕ' y : ℝ) : ℂ) * Complex.I))
        (((ξ * ϕ'' x : ℝ) : ℂ) * Complex.I) x :=
      ((hϕ' x hx).const_mul ξ).ofReal_comp.mul_const Complex.I
    have hne : (((ξ * ϕ' x : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hξ (hϕ'_ne x hx))) Complex.I_ne_zero
    exact hd1.inv hne
  have hv_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x := by
    rw [huIcc]
    exact fun x hx ↦ (((hϕ x hx).const_mul ξ).ofReal_comp.mul_const Complex.I).cexp
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    fun x hx ↦ (hv_deriv x (huIcc.symm ▸ hx)).continuousAt.continuousWithinAt
  have hv'_int : IntervalIntegrable v' volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab (hv_cont.mul ?_)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hϕ'_cont)).mul continuousOn_const
  have hu'_int : IntervalIntegrable u' volume a b := by
    have h1 : IntervalIntegrable (fun x ↦ ((ξ * ϕ'' x : ℝ) : ℂ) * Complex.I) volume a b := by
      have hr : IntervalIntegrable (fun x ↦ ξ * ϕ'' x) volume a b := hϕ''_int.const_mul ξ
      have hc : IntervalIntegrable (fun x ↦ ((ξ * ϕ'' x : ℝ) : ℂ)) volume a b :=
        ⟨Complex.ofRealCLM.integrable_comp hr.1, Complex.ofRealCLM.integrable_comp hr.2⟩
      exact hc.mul_const Complex.I
    have h2 : ContinuousOn (fun x ↦ -((((ξ * ϕ' x : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹)
        (Set.uIcc a b) := by
      rw [huIcc]
      refine ContinuousOn.neg (ContinuousOn.inv₀ ?_ fun x hx ↦ pow_ne_zero 2
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hξ (hϕ'_ne x hx)))
          Complex.I_ne_zero))
      exact ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul hϕ'_cont)).mul continuousOn_const).pow 2
    refine (h1.mul_continuousOn h2).congr fun x _ ↦ ?_
    simp only [u']
    ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hu_deriv hv_deriv hu'_int hv'_int
  have h_integrand : Set.EqOn
      (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • (1 : ℂ))
      (fun x ↦ u x * v' x) (Set.uIcc a b) := by
    rw [huIcc]
    intro x hx
    have hne : (((ξ * ϕ' x : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hξ (hϕ'_ne x hx))) Complex.I_ne_zero
    simp only [u, v, v', smul_eq_mul, mul_one]
    rw [mul_comm (v x), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [oscillatoryIntervalIntegral_def, intervalIntegral.integral_congr h_integrand, hibp]
  have hu_norm : ∀ x ∈ Set.Icc a b, ‖u x‖ = 1 / (|ξ| * |ϕ' x|) := by
    intro x _
    simp only [u, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, one_div]
  have hv_norm : ∀ x, ‖v x‖ = 1 := fun _ ↦ Complex.norm_exp_ofReal_mul_I _
  have hu'_norm : ∀ x ∈ Set.Icc a b, ‖u' x‖ = |ϕ'' x| / (|ξ| * (ϕ' x) ^ 2) := by
    intro x _
    have hξ_abs : |ξ| ≠ 0 := abs_ne_zero.mpr hξ
    simp only [u', norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, sq_abs (ϕ' x)]
    field_simp
  have h_inv_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ (ϕ' y)⁻¹) (-ϕ'' x / (ϕ' x) ^ 2) x := by
    rw [huIcc]
    exact fun x hx ↦ (hϕ' x hx).inv (hϕ'_ne x hx)
  have h_inv_int : IntervalIntegrable (fun x ↦ -ϕ'' x / (ϕ' x) ^ 2) volume a b := by
    have h_inv_sq : ContinuousOn (fun x ↦ -((ϕ' x) ^ 2)⁻¹) (Set.uIcc a b) := by
      rw [huIcc]
      exact ContinuousOn.neg (ContinuousOn.inv₀ (hϕ'_cont.pow 2)
        fun x hx ↦ pow_ne_zero 2 (hϕ'_ne x hx))
    refine (hϕ''_int.mul_continuousOn h_inv_sq).congr fun x _ ↦ ?_
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_inv_deriv h_inv_int
  have h_abs_int : IntervalIntegrable (fun x ↦ |ϕ'' x| / (|ξ| * (ϕ' x) ^ 2)) volume a b := by
    have h_inv_sq : ContinuousOn (fun x ↦ (|ξ| * (ϕ' x) ^ 2)⁻¹) (Set.uIcc a b) := by
      rw [huIcc]
      refine ContinuousOn.inv₀ (continuousOn_const.mul (hϕ'_cont.pow 2)) fun x hx ↦
        mul_ne_zero (abs_ne_zero.mpr hξ) (pow_ne_zero 2 (hϕ'_ne x hx))
    refine (hϕ''_int.norm.mul_continuousOn h_inv_sq).congr fun x _ ↦ ?_
    simp only [Real.norm_eq_abs, div_eq_mul_inv]
  have h_int_eval : ∫ x in a..b, |ϕ'' x| / (|ξ| * (ϕ' x) ^ 2) =
      |(ϕ' b)⁻¹ - (ϕ' a)⁻¹| / |ξ| := by
    rcases hmono with hpos | hneg
    · have hcongr : Set.EqOn (fun x ↦ |ϕ'' x| / (|ξ| * (ϕ' x) ^ 2))
          (fun x ↦ -(|ξ|⁻¹ * (-ϕ'' x / (ϕ' x) ^ 2))) (Set.uIcc a b) := by
        rw [huIcc]
        intro x hx
        dsimp only
        rw [abs_of_nonneg (hpos x hx)]
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, hftc]
      have h_anti : (ϕ' b)⁻¹ ≤ (ϕ' a)⁻¹ := by
        have hsub_nonpos : ∫ x in a..b, -ϕ'' x / (ϕ' x) ^ 2 ≤ 0 := by
          rw [← neg_nonneg, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_nonneg hab fun x hx ↦ ?_
          have heq : -(-ϕ'' x / (ϕ' x) ^ 2) = ϕ'' x / (ϕ' x) ^ 2 := by ring
          rw [heq]
          exact div_nonneg (hpos x hx) (sq_nonneg _)
        linarith
      have habs : |(ϕ' b)⁻¹ - (ϕ' a)⁻¹| = (ϕ' a)⁻¹ - (ϕ' b)⁻¹ := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h_anti)]
      rw [habs]
      ring
    · have hcongr : Set.EqOn (fun x ↦ |ϕ'' x| / (|ξ| * (ϕ' x) ^ 2))
          (fun x ↦ |ξ|⁻¹ * (-ϕ'' x / (ϕ' x) ^ 2)) (Set.uIcc a b) := by
        rw [huIcc]
        intro x hx
        dsimp only
        rw [abs_of_nonpos (hneg x hx)]
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hftc]
      have h_mono : (ϕ' a)⁻¹ ≤ (ϕ' b)⁻¹ := by
        have hsub_nonneg : 0 ≤ ∫ x in a..b, -ϕ'' x / (ϕ' x) ^ 2 := by
          refine intervalIntegral.integral_nonneg hab fun x hx ↦ ?_
          exact div_nonneg (neg_nonneg.mpr (hneg x hx)) (sq_nonneg _)
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr h_mono)]
      ring
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have h_tri : ‖u b * v b - u a * v a - ∫ x in a..b, u' x * v x‖ ≤
      (|ϕ' b|⁻¹ + |ϕ' a|⁻¹ + |(ϕ' b)⁻¹ - (ϕ' a)⁻¹|) / |ξ| := by
    calc
      ‖u b * v b - u a * v a - ∫ x in a..b, u' x * v x‖
        ≤ ‖u b * v b - u a * v a‖ + ‖∫ x in a..b, u' x * v x‖ := norm_sub_le _ _
      _ ≤ ‖u b * v b‖ + ‖u a * v a‖ + ∫ x in a..b, |ϕ'' x| / (|ξ| * (ϕ' x) ^ 2) := by
        gcongr
        · exact norm_sub_le _ _
        · refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ h_abs_int
          refine Filter.Eventually.of_forall fun x hx ↦ ?_
          rw [norm_mul, hv_norm, mul_one, hu'_norm x (Set.Ioc_subset_Icc_self hx)]
      _ = 1 / (|ξ| * |ϕ' b|) + 1 / (|ξ| * |ϕ' a|) + |(ϕ' b)⁻¹ - (ϕ' a)⁻¹| / |ξ| := by
        rw [norm_mul, hv_norm, mul_one, hu_norm b hb_mem,
          norm_mul, hv_norm, mul_one, hu_norm a ha_mem, h_int_eval]
      _ = (|ϕ' b|⁻¹ + |ϕ' a|⁻¹ + |(ϕ' b)⁻¹ - (ϕ' a)⁻¹|) / |ξ| := by ring
  refine h_tri.trans ?_
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have h_sum_le : |ϕ' b|⁻¹ + |ϕ' a|⁻¹ + |(ϕ' b)⁻¹ - (ϕ' a)⁻¹| ≤ 2 / m := by
    rw [div_eq_mul_inv]
    rcases const_sign_of_abs_ge hab hm hϕ'_cont hϕ'_ge with hpos | hneg
    · have hpb : 0 < ϕ' b := lt_of_lt_of_le hm (hpos b hb_mem)
      have hpa : 0 < ϕ' a := lt_of_lt_of_le hm (hpos a ha_mem)
      have h1 : (ϕ' b)⁻¹ ≤ m⁻¹ := inv_anti₀ hm (hpos b hb_mem)
      have h2 : (ϕ' a)⁻¹ ≤ m⁻¹ := inv_anti₀ hm (hpos a ha_mem)
      rw [abs_of_pos hpb, abs_of_pos hpa]
      rcases le_total (ϕ' a)⁻¹ (ϕ' b)⁻¹ with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
    · have hnb : ϕ' b < 0 := lt_of_le_of_lt (hneg b hb_mem) (neg_lt_zero.mpr hm)
      have hna : ϕ' a < 0 := lt_of_le_of_lt (hneg a ha_mem) (neg_lt_zero.mpr hm)
      have h1 : (-ϕ' b)⁻¹ ≤ m⁻¹ := inv_anti₀ hm (le_neg.mp (hneg b hb_mem))
      have h2 : (-ϕ' a)⁻¹ ≤ m⁻¹ := inv_anti₀ hm (le_neg.mp (hneg a ha_mem))
      rw [abs_of_neg hnb, abs_of_neg hna]
      have hinvb : (ϕ' b)⁻¹ = -(-ϕ' b)⁻¹ := by ring
      have hinva : (ϕ' a)⁻¹ = -(-ϕ' a)⁻¹ := by ring
      rw [hinvb, hinva]
      rcases le_total (-ϕ' b)⁻¹ (-ϕ' a)⁻¹ with hle | hle
      · have hsub : -(-ϕ' b)⁻¹ - -(-ϕ' a)⁻¹ = (-ϕ' a)⁻¹ - (-ϕ' b)⁻¹ := by ring
        rw [hsub, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
      · have hsub : -(-ϕ' b)⁻¹ - -(-ϕ' a)⁻¹ = -((-ϕ' b)⁻¹ - (-ϕ' a)⁻¹) := by ring
        rw [hsub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
  calc
    (|ϕ' b|⁻¹ + |ϕ' a|⁻¹ + |(ϕ' b)⁻¹ - (ϕ' a)⁻¹|) / |ξ|
      ≤ (2 / m) / |ξ| := div_le_div_of_nonneg_right h_sum_le hξ_pos.le
    _ = 2 / (|ξ| * m) := by rw [div_div, mul_comm m |ξ|]

section AmplitudeLifting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Vector-valued amplitude lifting** for oscillatory interval integrals: if $a \le b$, $\phi$ is
continuous on $[a, b]$, every pure-phase subinterval integral $\int_a^x e^{i \xi \phi(t)} \, dt$ for
$x \in [a, b]$ has norm at most $B$, and $\psi : \mathbb{R} \to E$ has an interval-integrable
derivative $\psi'$ on $[a, b]$, then
$\|\int_a^b e^{i \xi \phi(x)} \psi(x) \, dx\| \le B (\|\psi(b)\| + \int_a^b \|\psi'(x)\| \, dx)$. -/
theorem norm_oscillatoryIntervalIntegral_le_of_bound
    {ϕ : ℝ → ℝ} {ψ ψ' : ℝ → E} {ξ a b B : ℝ}
    (hab : a ≤ b)
    (hϕ : ContinuousOn ϕ (Set.Icc a b))
    (hB : ∀ x ∈ Set.Icc a b,
      ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a x‖ ≤ B)
    (hψ : ∀ x ∈ Set.Icc a b, HasDerivAt ψ (ψ' x) x)
    (hψ' : IntervalIntegrable ψ' volume a b) :
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤
      B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I)
  have hg_cont : ContinuousOn g (Set.Icc a b) := continuousOn_exp_phase ξ hϕ
  let F : ℝ → ℂ := fun x ↦ oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a x
  have hF_eq : ∀ x, F x = ∫ t in a..x, g t := fun x ↦ by
    simp only [F, g, oscillatoryIntervalIntegral_def, smul_eq_mul, mul_one]
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hF_deriv : ∀ x ∈ Set.uIcc a b, HasDerivWithinAt F (g x) (Set.uIcc a b) x := by
    rw [huIcc]
    intro x hx
    have hg_int_ax : IntervalIntegrable g volume a x :=
      (hg_cont.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have : Fact (x ∈ Set.Icc a b) := ⟨hx⟩
    have hg_meas : StronglyMeasurableAtFilter g (𝓝[Set.Icc a b] x) volume :=
      hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    have hd : HasDerivWithinAt (fun u ↦ ∫ t in a..u, g t) (g x) (Set.Icc a b) x :=
      intervalIntegral.integral_hasDerivWithinAt_right hg_int_ax hg_meas (hg_cont x hx)
    simpa only [funext hF_eq] using hd
  have hψ_deriv : ∀ x ∈ Set.uIcc a b, HasDerivWithinAt ψ (ψ' x) (Set.uIcc a b) x := by
    rw [huIcc]
    exact fun x hx ↦ (hψ x hx).hasDerivWithinAt
  have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab
  have hFa : F a = 0 := by simp [hF_eq]
  have h_ident : oscillatoryIntervalIntegral ϕ ψ ξ a b =
      F b • ψ b - ∫ x in a..b, F x • ψ' x := by
    rw [oscillatoryIntervalIntegral_def]
    have h1 : IntervalIntegrable (fun x ↦ g x • ψ x) volume a b :=
      hg_int.smul_continuousOn (fun x hx ↦ (hψ_deriv x hx).continuousWithinAt)
    have h2 : IntervalIntegrable (fun x ↦ F x • ψ' x) volume a b :=
      hψ'.continuousOn_smul (fun x hx ↦ (hF_deriv x hx).continuousWithinAt)
    have htot := intervalIntegral.integral_deriv_smul_eq_sub_of_hasDeriv_right
      (fun x hx ↦ (hF_deriv x hx).continuousWithinAt)
      (fun x hx ↦ (hψ_deriv x hx).continuousWithinAt)
      (fun x hx ↦ ((hF_deriv x (Set.mem_Icc_of_Ioo hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
      (fun x hx ↦ ((hψ_deriv x (Set.mem_Icc_of_Ioo hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
      hg_int hψ'
    rw [intervalIntegral.integral_add h1 h2] at htot
    rw [eq_sub_of_add_eq htot, hFa, zero_smul, sub_zero]
  rw [h_ident]
  calc
    ‖F b • ψ b - ∫ x in a..b, F x • ψ' x‖
      ≤ ‖F b • ψ b‖ + ‖∫ x in a..b, F x • ψ' x‖ := norm_sub_le _ _
    _ ≤ B * ‖ψ b‖ + ∫ x in a..b, B * ‖ψ' x‖ := by
      gcongr
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB b ⟨hab, le_rfl⟩) (norm_nonneg _)
      · refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hψ'.norm.const_mul B)
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right
          (hB x (Set.Ioc_subset_Icc_self hx)) (norm_nonneg _)
    _ = B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
      rw [intervalIntegral.integral_const_mul, mul_add]

/-- **First-derivative Van der Corput lemma** (vector-valued amplitude): under the phase assumptions
$a \le b$, $\xi \neq 0$, $m > 0$, $|\phi'| \ge m$, and constant-sign $\phi''$ on $[a, b]$, for any
complete complex normed space $E$ and differentiable amplitude $\psi : \mathbb{R} \to E$ with
interval-integrable derivative $\psi'$ on $[a, b]$,
$\|\int_a^b e^{i \xi \phi(x)} \psi(x) \, dx\| \le \frac{2}{|\xi| m}
(\|\psi(b)\| + \int_a^b \|\psi'(x)\| \, dx)$. -/
theorem norm_oscillatoryIntervalIntegral_le_of_deriv_ge
    {ϕ ϕ' ϕ'' : ℝ → ℝ} {ψ ψ' : ℝ → E} {ξ m a b : ℝ}
    (hab : a ≤ b) (hξ : ξ ≠ 0) (hm : 0 < m)
    (hϕ : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ (ϕ' x) x)
    (hϕ' : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ' (ϕ'' x) x)
    (hϕ''_int : IntervalIntegrable ϕ'' volume a b)
    (hϕ'_ge : ∀ x ∈ Set.Icc a b, m ≤ |ϕ' x|)
    (hmono : (∀ x ∈ Set.Icc a b, 0 ≤ ϕ'' x) ∨ (∀ x ∈ Set.Icc a b, ϕ'' x ≤ 0))
    (hψ : ∀ x ∈ Set.Icc a b, HasDerivAt ψ (ψ' x) x)
    (hψ' : IntervalIntegrable ψ' volume a b) :
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤
      (2 / (|ξ| * m)) * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
  have hϕ_cont : ContinuousOn ϕ (Set.Icc a b) :=
    fun x hx ↦ (hϕ x hx).continuousAt.continuousWithinAt
  refine norm_oscillatoryIntervalIntegral_le_of_bound hab hϕ_cont (fun x hx ↦ ?_) hψ hψ'
  have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
  have huIoc : Set.uIoc a x ⊆ Set.uIoc a b := by
    rw [Set.uIoc_of_le hx.1, Set.uIoc_of_le hab]
    exact Set.Ioc_subset_Ioc_right hx.2
  refine norm_oscillatoryIntervalIntegral_one_le_of_deriv_ge hx.1 hξ hm
    (fun y hy ↦ hϕ y (hsub hy))
    (fun y hy ↦ hϕ' y (hsub hy))
    (hϕ''_int.mono_set' huIoc)
    (fun y hy ↦ hϕ'_ge y (hsub hy)) ?_
  rcases hmono with hpos | hneg
  · exact Or.inl fun y hy ↦ hpos y (hsub hy)
  · exact Or.inr fun y hy ↦ hneg y (hsub hy)

end AmplitudeLifting

/-! ### Second-derivative Van der Corput lemma -/

private lemma sub_ge_mul_sub_of_deriv_ge {f f' : ℝ → ℝ} {a b μ : ℝ}
    (h : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hge : ∀ x ∈ Set.Icc a b, μ ≤ f' x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    μ * (y - x) ≤ f y - f x := by
  by_cases hlt : x < y
  · have hcont : ContinuousOn f (Set.Icc x y) :=
      fun z hz ↦ (h z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt f (f' z) z :=
      fun z hz ↦ h z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hc_Icc : c ∈ Set.Icc a b := ⟨hx.1.trans hc_mem.1.le, hc_mem.2.le.trans hy.2⟩
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have h1 : f' c * (y - x) = f y - f x := by
      rw [hc_eq]
      exact div_mul_cancel₀ _ hpos.ne'
    nlinarith [hge c hc_Icc]
  · have heq : x = y := le_antisymm hxy (not_lt.mp hlt)
    subst heq
    simp

private lemma interval_split_of_deriv_ge {f f' : ℝ → ℝ} {a b μ m : ℝ}
    (hab : a ≤ b) (hμ : 0 < μ) (hm : 0 < m)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hge : ∀ x ∈ Set.Icc a b, μ ≤ f' x) :
    ∃ c₁ c₂ : ℝ, a ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ b ∧
      (a < c₁ → ∀ x ∈ Set.Icc a c₁, m ≤ |f x|) ∧
      (c₂ - c₁ ≤ 2 * m / μ) ∧
      (c₂ < b → ∀ x ∈ Set.Icc c₂ b, m ≤ |f x|) := by
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hmono : ∀ ⦃x y⦄, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → f x ≤ f y := by
    intro x y hx hy hxy
    have := sub_ge_mul_sub_of_deriv_ge hf hge hx hy hxy
    have hnn : 0 ≤ μ * (y - x) := mul_nonneg hμ.le (sub_nonneg.mpr hxy)
    linarith
  have hex₁ : ∃ c₁ : ℝ, a ≤ c₁ ∧ c₁ ≤ b ∧
      (a < c₁ → ∀ x ∈ Set.Icc a c₁, f x ≤ -m) ∧
      (c₁ < b → -m ≤ f c₁) := by
    by_cases h1 : f b ≤ -m
    · refine ⟨b, hab, le_rfl, fun _ x hx ↦ ?_, fun hlt ↦ (lt_irrefl b hlt).elim⟩
      exact (hmono hx ⟨hab, le_rfl⟩ hx.2).trans h1
    · by_cases h2 : -m ≤ f a
      · exact ⟨a, le_rfl, hab, fun hlt ↦ (lt_irrefl a hlt).elim, fun _ ↦ h2⟩
      · have hmem : (-m : ℝ) ∈ Set.Icc (f a) (f b) := ⟨by linarith, by linarith⟩
        obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := intermediate_value_Icc hab hf_cont hmem
        refine ⟨c₁, hc₁_mem.1, hc₁_mem.2, fun _ x hx ↦ ?_, fun _ ↦ hc₁_eq.symm.le⟩
        exact (hmono ⟨hx.1, hx.2.trans hc₁_mem.2⟩ hc₁_mem hx.2).trans hc₁_eq.le
  obtain ⟨c₁, hac₁, hc₁b, hc₁_left, hc₁_right⟩ := hex₁
  have hex₂ : ∃ c₂ : ℝ, c₁ ≤ c₂ ∧ c₂ ≤ b ∧
      (c₁ < c₂ → f c₂ ≤ m) ∧
      (c₂ < b → ∀ x ∈ Set.Icc c₂ b, m ≤ f x) := by
    by_cases h1 : f b ≤ m
    · exact ⟨b, hc₁b, le_rfl, fun _ ↦ h1, fun hlt ↦ (lt_irrefl b hlt).elim⟩
    · by_cases h2 : m ≤ f c₁
      · refine ⟨c₁, le_rfl, hc₁b, fun hlt ↦ (lt_irrefl c₁ hlt).elim, fun _ x hx ↦ ?_⟩
        exact h2.trans (hmono ⟨hac₁, hc₁b⟩ ⟨hac₁.trans hx.1, hx.2⟩ hx.1)
      · have hmem : (m : ℝ) ∈ Set.Icc (f c₁) (f b) := ⟨by linarith, by linarith⟩
        have hsub := hf_cont.mono (Set.Icc_subset_Icc_left hac₁)
        obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := intermediate_value_Icc hc₁b hsub hmem
        refine ⟨c₂, hc₂_mem.1, hc₂_mem.2, fun _ ↦ hc₂_eq.le, fun _ x hx ↦ ?_⟩
        exact hc₂_eq.symm.le.trans (hmono ⟨hac₁.trans hc₂_mem.1, hc₂_mem.2⟩
          ⟨hac₁.trans (hc₂_mem.1.trans hx.1), hx.2⟩ hx.1)
  obtain ⟨c₂, hc₁c₂, hc₂b, hc₂_mid, hc₂_right⟩ := hex₂
  refine ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b, ?_, ?_, ?_⟩
  · exact fun hlt x hx ↦ le_abs'.mpr (Or.inl (hc₁_left hlt x hx))
  · by_cases hlt : c₁ < c₂
    · have hc₁_lt_b : c₁ < b := hlt.trans_le hc₂b
      have hfc₁ : -m ≤ f c₁ := hc₁_right hc₁_lt_b
      have hfc₂ : f c₂ ≤ m := hc₂_mid hlt
      have hmvt := sub_ge_mul_sub_of_deriv_ge hf hge
        ⟨hac₁, hc₁b⟩ ⟨hac₁.trans hc₁c₂, hc₂b⟩ hc₁c₂
      have hdiff : f c₂ - f c₁ ≤ 2 * m := by linarith
      exact (le_div_iff₀' hμ).mpr (hmvt.trans hdiff)
    · have heq : c₁ = c₂ := le_antisymm hc₁c₂ (not_lt.mp hlt)
      rw [heq, sub_self]
      positivity
  · exact fun hlt x hx ↦ le_abs'.mpr (Or.inr (hc₂_right hlt x hx))

private lemma norm_oscillatoryIntervalIntegral_one_le_of_deriv2_ge_pos
    {ϕ ϕ' ϕ'' : ℝ → ℝ} {ξ μ a b : ℝ}
    (hab : a ≤ b) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ (ϕ' x) x)
    (hϕ' : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ' (ϕ'' x) x)
    (hϕ''_int : IntervalIntegrable ϕ'' volume a b)
    (hcurv : ∀ x ∈ Set.Icc a b, μ ≤ ϕ'' x) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤
      4 * Real.sqrt 2 * (|ξ| * μ) ^ (-(1 / 2 : ℝ)) := by
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have hprod_pos : 0 < |ξ| * μ := mul_pos hξ_pos hμ
  have hfrac_pos : 0 < 2 / (|ξ| * μ) := div_pos two_pos hprod_pos
  let δ : ℝ := Real.sqrt (2 / (|ξ| * μ))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hfrac_pos
  let m : ℝ := μ * δ
  have hm_pos : 0 < m := mul_pos hμ hδ_pos
  obtain ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b, hleft, hmid, hright⟩ :=
    interval_split_of_deriv_ge hab hμ hm_pos hϕ' hcurv
  have hϕ_cont : ContinuousOn ϕ (Set.Icc a b) :=
    fun x hx ↦ (hϕ x hx).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn
      (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • (1 : ℂ)) (Set.Icc a b) :=
    (continuousOn_exp_phase ξ hϕ_cont).smul continuousOn_const
  have hac₂ : a ≤ c₂ := hac₁.trans hc₁c₂
  have hint_ac₁ : IntervalIntegrable
      (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • (1 : ℂ)) volume a c₁ :=
    (hg_cont.mono (Set.Icc_subset_Icc_right (hc₁c₂.trans hc₂b))).intervalIntegrable_of_Icc hac₁
  have hint_c₁c₂ : IntervalIntegrable
      (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • (1 : ℂ)) volume c₁ c₂ :=
    (hg_cont.mono (Set.Icc_subset_Icc hac₁ hc₂b)).intervalIntegrable_of_Icc hc₁c₂
  have hint_ac₂ : IntervalIntegrable
      (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • (1 : ℂ)) volume a c₂ :=
    hint_ac₁.trans hint_c₁c₂
  have hint_c₂b : IntervalIntegrable
      (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • (1 : ℂ)) volume c₂ b :=
    (hg_cont.mono (Set.Icc_subset_Icc_left hac₂)).intervalIntegrable_of_Icc hc₂b
  have hsplit : oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b =
      oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a c₁ +
        oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₁ c₂ +
        oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₂ b := by
    rw [oscillatoryIntervalIntegral_add_adjacent_intervals hint_ac₁ hint_c₁c₂,
      oscillatoryIntervalIntegral_add_adjacent_intervals hint_ac₂ hint_c₂b]
  have hbound₁ : ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a c₁‖ ≤ 2 / (|ξ| * m) := by
    by_cases hlt : a < c₁
    · have hsub : Set.Icc a c₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right (hc₁c₂.trans hc₂b)
      have huIoc : Set.uIoc a c₁ ⊆ Set.uIoc a b := by
        rw [Set.uIoc_of_le hac₁, Set.uIoc_of_le hab]
        exact Set.Ioc_subset_Ioc_right (hc₁c₂.trans hc₂b)
      exact norm_oscillatoryIntervalIntegral_one_le_of_deriv_ge hac₁ hξ hm_pos
        (fun x hx ↦ hϕ x (hsub hx))
        (fun x hx ↦ hϕ' x (hsub hx))
        (hϕ''_int.mono_set' huIoc)
        (hleft hlt)
        (Or.inl fun x hx ↦ hμ.le.trans (hcurv x (hsub hx)))
    · have heq : c₁ = a := le_antisymm (not_lt.mp hlt) hac₁
      rw [heq, oscillatoryIntervalIntegral_same, norm_zero]
      positivity
  have hbound₂ : ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₁ c₂‖ ≤ 2 * δ := by
    have hlen := norm_oscillatoryIntervalIntegral_one_le (ϕ := ϕ) (ξ := ξ) hc₁c₂
    have hm_div : 2 * m / μ = 2 * δ := by
      dsimp only [m]
      have : 2 * (μ * δ) = (2 * δ) * μ := by ring
      rw [this, mul_div_cancel_right₀ _ hμ.ne']
    exact hlen.trans (hm_div ▸ hmid)
  have hbound₃ : ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₂ b‖ ≤ 2 / (|ξ| * m) := by
    by_cases hlt : c₂ < b
    · have hsub : Set.Icc c₂ b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hac₂
      have huIoc : Set.uIoc c₂ b ⊆ Set.uIoc a b := by
        rw [Set.uIoc_of_le hc₂b, Set.uIoc_of_le hab]
        exact Set.Ioc_subset_Ioc_left hac₂
      exact norm_oscillatoryIntervalIntegral_one_le_of_deriv_ge hc₂b hξ hm_pos
        (fun x hx ↦ hϕ x (hsub hx))
        (fun x hx ↦ hϕ' x (hsub hx))
        (hϕ''_int.mono_set' huIoc)
        (hright hlt)
        (Or.inl fun x hx ↦ hμ.le.trans (hcurv x (hsub hx)))
    · have heq : c₂ = b := le_antisymm hc₂b (not_lt.mp hlt)
      rw [heq, oscillatoryIntervalIntegral_same, norm_zero]
      positivity
  have hδ_sq : δ ^ 2 = 2 / (|ξ| * μ) := Real.sq_sqrt hfrac_pos.le
  have hterm : 2 / (|ξ| * m) = δ := by
    dsimp only [m]
    have hne : |ξ| * (μ * δ) ≠ 0 := mul_ne_zero hξ_pos.ne' (mul_ne_zero hμ.ne' hδ_pos.ne')
    rw [div_eq_iff hne]
    calc
      2 = (2 / (|ξ| * μ)) * (|ξ| * μ) := (div_mul_cancel₀ 2 hprod_pos.ne').symm
      _ = δ ^ 2 * (|ξ| * μ) := by rw [hδ_sq]
      _ = δ * (|ξ| * (μ * δ)) := by ring
  have h4δ : 4 * δ = 4 * Real.sqrt 2 * (|ξ| * μ) ^ (-(1 / 2 : ℝ)) := by
    have hsqrt_div : δ = Real.sqrt 2 * (Real.sqrt (|ξ| * μ))⁻¹ := by
      dsimp only [δ]
      rw [Real.sqrt_div zero_le_two, div_eq_mul_inv]
    have hrpow : (Real.sqrt (|ξ| * μ))⁻¹ = (|ξ| * μ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hprod_pos.le]
    rw [hsqrt_div, hrpow]
    ring
  rw [hsplit]
  calc
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a c₁ +
        oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₁ c₂ +
        oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₂ b‖
      ≤ ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a c₁ +
          oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₁ c₂‖ +
        ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₂ b‖ := norm_add_le _ _
    _ ≤ ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a c₁‖ +
        ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₁ c₂‖ +
        ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ c₂ b‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ 2 / (|ξ| * m) + 2 * δ + 2 / (|ξ| * m) := by gcongr
    _ = 4 * δ := by rw [hterm]; ring
    _ = 4 * Real.sqrt 2 * (|ξ| * μ) ^ (-(1 / 2 : ℝ)) := h4δ

/-- **Second-derivative Van der Corput lemma** (unit amplitude, signed curvature): if $a \le b$,
$\xi \neq 0$, $\mu > 0$, $\phi$ has derivative $\phi'$ and $\phi'$ has interval-integrable
derivative $\phi''$ on $[a, b]$ satisfying either $\phi''(x) \ge \mu$ for all $x \in [a, b]$ or
$\phi''(x) \le -\mu$ for all $x \in [a, b]$, then
$\|\int_a^b e^{i \xi \phi(x)} \, dx\| \le 4 \sqrt{2} (|\xi| \mu)^{-1/2}$. -/
theorem norm_oscillatoryIntervalIntegral_one_le_of_deriv2_ge
    {ϕ ϕ' ϕ'' : ℝ → ℝ} {ξ μ a b : ℝ}
    (hab : a ≤ b) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ (ϕ' x) x)
    (hϕ' : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ' (ϕ'' x) x)
    (hϕ''_int : IntervalIntegrable ϕ'' volume a b)
    (hcurv : (∀ x ∈ Set.Icc a b, μ ≤ ϕ'' x) ∨ (∀ x ∈ Set.Icc a b, ϕ'' x ≤ -μ)) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤
      4 * Real.sqrt 2 * (|ξ| * μ) ^ (-(1 / 2 : ℝ)) := by
  rcases hcurv with hpos | hneg
  · exact norm_oscillatoryIntervalIntegral_one_le_of_deriv2_ge_pos
      hab hξ hμ hϕ hϕ' hϕ''_int hpos
  · have hrewrite : oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b =
        oscillatoryIntervalIntegral (fun x ↦ -ϕ x) (fun _ ↦ (1 : ℂ)) (-ξ) a b := by
      rw [oscillatoryIntervalIntegral_neg_phase, neg_neg]
    rw [hrewrite]
    have hbound := norm_oscillatoryIntervalIntegral_one_le_of_deriv2_ge_pos
      (ϕ := fun x ↦ -ϕ x) (ϕ' := fun x ↦ -ϕ' x) (ϕ'' := fun x ↦ -ϕ'' x)
      hab (neg_ne_zero.mpr hξ) hμ
      (fun x hx ↦ (hϕ x hx).fun_neg)
      (fun x hx ↦ (hϕ' x hx).fun_neg)
      hϕ''_int.neg
      (fun x hx ↦ le_neg.mpr (hneg x hx))
    simpa only [abs_neg] using hbound

/-- **Second-derivative Van der Corput lemma** (unit amplitude, continuous second derivative): if
$a \le b$, $\xi \neq 0$, $\mu > 0$, $\phi$ has derivative $\phi'$ and $\phi'$ has continuous
derivative $\phi''$ on $[a, b]$ with $|\phi''(x)| \ge \mu$ for all $x \in [a, b]$, then
$\|\int_a^b e^{i \xi \phi(x)} \, dx\| \le 4 \sqrt{2} (|\xi| \mu)^{-1/2}$. -/
theorem norm_oscillatoryIntervalIntegral_one_le_of_abs_deriv2_ge
    {ϕ ϕ' ϕ'' : ℝ → ℝ} {ξ μ a b : ℝ}
    (hab : a ≤ b) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ (ϕ' x) x)
    (hϕ' : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ' (ϕ'' x) x)
    (hϕ''_cont : ContinuousOn ϕ'' (Set.Icc a b))
    (hcurv : ∀ x ∈ Set.Icc a b, μ ≤ |ϕ'' x|) :
    ‖oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤
      4 * Real.sqrt 2 * (|ξ| * μ) ^ (-(1 / 2 : ℝ)) :=
  norm_oscillatoryIntervalIntegral_one_le_of_deriv2_ge hab hξ hμ hϕ hϕ'
    (hϕ''_cont.intervalIntegrable_of_Icc hab)
    (const_sign_of_abs_ge hab hμ hϕ''_cont hcurv)

section SecondDerivAmplitude

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Second-derivative Van der Corput lemma** (vector-valued amplitude, signed curvature): if
$a \le b$, $\xi \neq 0$, $\mu > 0$, $\phi$ has derivative $\phi'$ and $\phi'$ has
interval-integrable derivative $\phi''$ on $[a, b]$ satisfying either $\phi'' \ge \mu$ or
$\phi'' \le -\mu$ on $[a, b]$, and $\psi : \mathbb{R} \to E$ has an interval-integrable derivative
$\psi'$ on $[a, b]$, then
$\|\int_a^b e^{i \xi \phi(x)} \psi(x) \, dx\| \le 4 \sqrt{2} (|\xi| \mu)^{-1/2}
(\|\psi(b)\| + \int_a^b \|\psi'(x)\| \, dx)$. -/
theorem norm_oscillatoryIntervalIntegral_le_of_deriv2_ge
    {ϕ ϕ' ϕ'' : ℝ → ℝ} {ψ ψ' : ℝ → E} {ξ μ a b : ℝ}
    (hab : a ≤ b) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ (ϕ' x) x)
    (hϕ' : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ' (ϕ'' x) x)
    (hϕ''_int : IntervalIntegrable ϕ'' volume a b)
    (hcurv : (∀ x ∈ Set.Icc a b, μ ≤ ϕ'' x) ∨ (∀ x ∈ Set.Icc a b, ϕ'' x ≤ -μ))
    (hψ : ∀ x ∈ Set.Icc a b, HasDerivAt ψ (ψ' x) x)
    (hψ' : IntervalIntegrable ψ' volume a b) :
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤
      4 * Real.sqrt 2 * (|ξ| * μ) ^ (-(1 / 2 : ℝ)) *
        (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
  have hϕ_cont : ContinuousOn ϕ (Set.Icc a b) :=
    fun x hx ↦ (hϕ x hx).continuousAt.continuousWithinAt
  refine norm_oscillatoryIntervalIntegral_le_of_bound hab hϕ_cont (fun x hx ↦ ?_) hψ hψ'
  have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
  have huIoc : Set.uIoc a x ⊆ Set.uIoc a b := by
    rw [Set.uIoc_of_le hx.1, Set.uIoc_of_le hab]
    exact Set.Ioc_subset_Ioc_right hx.2
  refine norm_oscillatoryIntervalIntegral_one_le_of_deriv2_ge hx.1 hξ hμ
    (fun y hy ↦ hϕ y (hsub hy))
    (fun y hy ↦ hϕ' y (hsub hy))
    (hϕ''_int.mono_set' huIoc) ?_
  rcases hcurv with hpos | hneg
  · exact Or.inl fun y hy ↦ hpos y (hsub hy)
  · exact Or.inr fun y hy ↦ hneg y (hsub hy)

/-- **Second-derivative Van der Corput lemma** (vector-valued amplitude, continuous second
derivative): if $a \le b$, $\xi \neq 0$, $\mu > 0$, $\phi$ has derivative $\phi'$ and $\phi'$ has
continuous derivative $\phi''$ on $[a, b]$ with $|\phi''| \ge \mu$ on $[a, b]$, and
$\psi : \mathbb{R} \to E$ has an interval-integrable derivative $\psi'$ on $[a, b]$, then
$\|\int_a^b e^{i \xi \phi(x)} \psi(x) \, dx\| \le 4 \sqrt{2} (|\xi| \mu)^{-1/2}
(\|\psi(b)\| + \int_a^b \|\psi'(x)\| \, dx)$. -/
theorem norm_oscillatoryIntervalIntegral_le_of_abs_deriv2_ge
    {ϕ ϕ' ϕ'' : ℝ → ℝ} {ψ ψ' : ℝ → E} {ξ μ a b : ℝ}
    (hab : a ≤ b) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hϕ : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ (ϕ' x) x)
    (hϕ' : ∀ x ∈ Set.Icc a b, HasDerivAt ϕ' (ϕ'' x) x)
    (hϕ''_cont : ContinuousOn ϕ'' (Set.Icc a b))
    (hcurv : ∀ x ∈ Set.Icc a b, μ ≤ |ϕ'' x|)
    (hψ : ∀ x ∈ Set.Icc a b, HasDerivAt ψ (ψ' x) x)
    (hψ' : IntervalIntegrable ψ' volume a b) :
    ‖oscillatoryIntervalIntegral ϕ ψ ξ a b‖ ≤
      4 * Real.sqrt 2 * (|ξ| * μ) ^ (-(1 / 2 : ℝ)) *
        (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) :=
  norm_oscillatoryIntervalIntegral_le_of_deriv2_ge hab hξ hμ hϕ hϕ'
    (hϕ''_cont.intervalIntegrable_of_Icc hab)
    (const_sign_of_abs_ge hab hμ hϕ''_cont hcurv) hψ hψ'

end SecondDerivAmplitude

/-! ### Uniform 1D dispersive propagator kernel decay -/

section DispersiveKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- One-dimensional frequency-localized dispersive propagator kernel
$K(t, x) = \int_a^b \exp(i (t \omega(\xi) + x \xi)) \psi(\xi) \, d\xi$ associated with dispersion
relation $\omega : \mathbb{R} \to \mathbb{R}$ and spectral amplitude $\psi : \mathbb{R} \to E$ over
the frequency band $[a, b]$ at time $t \in \mathbb{R}$ and position $x \in \mathbb{R}$. -/
noncomputable def dispersiveBandKernel (ω : ℝ → ℝ) (ψ : ℝ → E) (a b t x : ℝ) : E :=
  ∫ ξ in a..b, Complex.exp (((t * ω ξ + x * ξ : ℝ) : ℂ) * Complex.I) • ψ ξ

/-- Definitional unfolding of `dispersiveBandKernel`. -/
lemma dispersiveBandKernel_def (ω : ℝ → ℝ) (ψ : ℝ → E) (a b t x : ℝ) :
    dispersiveBandKernel ω ψ a b t x =
      ∫ ξ in a..b, Complex.exp (((t * ω ξ + x * ξ : ℝ) : ℂ) * Complex.I) • ψ ξ :=
  rfl

/-- The dispersive band kernel over a degenerate frequency band $a..a$ vanishes. -/
@[simp, grind =]
lemma dispersiveBandKernel_same (ω : ℝ → ℝ) (ψ : ℝ → E) (a t x : ℝ) :
    dispersiveBandKernel ω ψ a a t x = 0 := by
  simp [dispersiveBandKernel_def]

/-- The dispersive band kernel with identically zero spectral amplitude vanishes. -/
@[simp, grind =]
lemma dispersiveBandKernel_zero_amp (ω : ℝ → ℝ) (a b t x : ℝ) :
    dispersiveBandKernel ω (0 : ℝ → E) a b t x = 0 := by
  simp [dispersiveBandKernel_def]

/-- For nonzero time $t \neq 0$, `dispersiveBandKernel ω ψ a b t x` is an oscillatory interval
integral at frequency parameter $t$ with linearly tilted phase
$\xi \mapsto \omega(\xi) + (x / t) \xi$, whose second derivative coincides with $\omega''$. -/
lemma dispersiveBandKernel_eq_oscillatoryIntervalIntegral
    (ω : ℝ → ℝ) (ψ : ℝ → E) (a b : ℝ) {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    dispersiveBandKernel ω ψ a b t x =
      oscillatoryIntervalIntegral (fun ξ ↦ ω ξ + (x / t) * ξ) ψ t a b := by
  simp only [dispersiveBandKernel_def, oscillatoryIntervalIntegral_def]
  congr 1 with ξ
  have hphase : t * ω ξ + x * ξ = t * (ω ξ + x / t * ξ) := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ x ht]
  rw [hphase]

/-- **Uniform $O(|t|^{-1/2})$ spatial decay of 1D dispersive band kernels**: if $a \le b$ and
$\mu > 0$, the dispersion relation $\omega$ has derivative $\omega'$ and $\omega'$ has integrable
group-velocity derivative $\omega''$ satisfying $\omega'' \ge \mu$ or $\omega'' \le -\mu$ on
$[a, b]$, and $\psi : \mathbb{R} \to E$ (for complete $E$) has an interval-integrable derivative
$\psi'$ on $[a, b]$, then for every nonzero time $t \neq 0$ and uniformly for all spatial points
$x \in \mathbb{R}$,
$\|K(t, x)\| \le 4 \sqrt{2} (|t| \mu)^{-1/2} (\|\psi(b)\| + \int_a^b \|\psi'(\xi)\| \, d\xi)$. -/
theorem norm_dispersiveBandKernel_le [CompleteSpace E]
    {ω ω' ω'' : ℝ → ℝ} {ψ ψ' : ℝ → E} {μ a b t : ℝ}
    (hab : a ≤ b) (ht : t ≠ 0) (hμ : 0 < μ)
    (hω : ∀ ξ ∈ Set.Icc a b, HasDerivAt ω (ω' ξ) ξ)
    (hω' : ∀ ξ ∈ Set.Icc a b, HasDerivAt ω' (ω'' ξ) ξ)
    (hω''_int : IntervalIntegrable ω'' volume a b)
    (hcurv : (∀ ξ ∈ Set.Icc a b, μ ≤ ω'' ξ) ∨ (∀ ξ ∈ Set.Icc a b, ω'' ξ ≤ -μ))
    (hψ : ∀ ξ ∈ Set.Icc a b, HasDerivAt ψ (ψ' ξ) ξ)
    (hψ' : IntervalIntegrable ψ' volume a b) (x : ℝ) :
    ‖dispersiveBandKernel ω ψ a b t x‖ ≤
      4 * Real.sqrt 2 * (|t| * μ) ^ (-(1 / 2 : ℝ)) *
        (‖ψ b‖ + ∫ ξ in a..b, ‖ψ' ξ‖) := by
  rw [dispersiveBandKernel_eq_oscillatoryIntervalIntegral ω ψ a b ht x]
  refine norm_oscillatoryIntervalIntegral_le_of_deriv2_ge hab ht hμ
    (ϕ' := fun ξ ↦ ω' ξ + x / t) (ϕ'' := ω'')
    (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_) hω''_int hcurv hψ hψ'
  · have hd : HasDerivAt (fun y : ℝ ↦ (x / t) * y) (x / t) ξ := by
      simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul (x / t)
    exact (hω ξ hξ).fun_add hd
  · exact (hω' ξ hξ).add_const (x / t)

end DispersiveKernel

/-! ### Non-vacuity and sharpness witnesses -/

/-- **Positive quadratic-phase witness on $[0, 1]$**: for the Schrödinger-type quadratic phase
$\phi(x) = x^2$ (with constant non-vanishing curvature $\phi''(x) = 2$) and unit amplitude
$1 \in \mathbb{C}$, the second-derivative Van der Corput bound gives
$\|\int_0^1 e^{i \xi x^2} \, dx\| \le 4 |\xi|^{-1/2}$ for every $\xi \neq 0$. -/
theorem norm_oscillatoryIntervalIntegral_sq_one_le {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖oscillatoryIntervalIntegral (fun x ↦ x ^ 2) (fun _ ↦ (1 : ℂ)) ξ 0 1‖ ≤
      4 * |ξ| ^ (-(1 / 2 : ℝ)) := by
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := fun x _ ↦ by
    simpa using (hasDerivAt_pow 2 x)
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := fun x _ ↦ by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hbound := norm_oscillatoryIntervalIntegral_one_le_of_deriv2_ge
    (zero_le_one : (0 : ℝ) ≤ 1) hξ two_pos h1 h2 intervalIntegrable_const
    (Or.inl fun _ _ ↦ le_rfl)
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have hsimp : 4 * Real.sqrt 2 * (|ξ| * 2) ^ (-(1 / 2 : ℝ)) = 4 * |ξ| ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow hξ_pos.le zero_le_two]
    have hsqrt : Real.sqrt 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]
      norm_num
    calc
      4 * Real.sqrt 2 * (|ξ| ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)))
        = 4 * (Real.sqrt 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) * |ξ| ^ (-(1 / 2 : ℝ)) := by ring
      _ = 4 * |ξ| ^ (-(1 / 2 : ℝ)) := by rw [hsqrt, mul_one]
  exact hsimp ▸ hbound

/-- **Flat-phase sharpness witness on $[0, 1]$**: when the phase $\phi \equiv 0$ is identically flat
($\phi' = \phi'' = 0$), the unit-amplitude oscillatory integral on $[0, 1]$ has constant norm $1$
for every frequency $\xi \in \mathbb{R}$, exhibiting failure of high-frequency decay without
derivative lower bounds. -/
theorem norm_oscillatoryIntervalIntegral_zero_phase_one (ξ : ℝ) :
    ‖oscillatoryIntervalIntegral (fun _ ↦ 0) (fun _ ↦ (1 : ℂ)) ξ 0 1‖ = 1 := by
  simp [oscillatoryIntervalIntegral_def]

/-- **Non-decay of the flat-phase oscillatory integral**: as $\xi \to +\infty$, the oscillatory
integral $\int_0^1 e^{i \xi \cdot 0} \, dx$ does not converge to $0$. -/
theorem not_tendsto_oscillatoryIntervalIntegral_zero_phase_one :
    ¬Filter.Tendsto
      (fun ξ : ℝ ↦ oscillatoryIntervalIntegral (fun _ ↦ 0) (fun _ ↦ (1 : ℂ)) ξ 0 1)
      Filter.atTop (nhds 0) := by
  have heq : (fun ξ : ℝ ↦ oscillatoryIntervalIntegral (fun _ ↦ 0) (fun _ ↦ (1 : ℂ)) ξ 0 1) =
      fun _ : ℝ ↦ (1 : ℂ) := by
    ext ξ
    simp [oscillatoryIntervalIntegral_def]
  rw [heq]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end MeasureTheory
