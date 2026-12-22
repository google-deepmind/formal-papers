module

public import PaperLib.NumericalAnalysis.Approximation.UnitaryRational.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Error, Smooth Phase Functions, and Sub-Maximal Phase Bounds

This module develops the uniform approximation error on $\mathrm{i}[-1,1]$, the canonical
smooth phase lift $g : \mathbb{R} \to \mathbb{R}$ satisfying $r(\mathrm{i}x) = e^{\mathrm{i}g(x)}$
for imaginary-axis unitary rational functions, the uniqueness and angle identity for the phase
error $g(x) - \omega x \in (-\pi,\pi)$ when $\|r - \exp(\omega\cdot)\| < 2$, the chord-length
formula $|r(\mathrm{i}x) - e^{\mathrm{i}\omega x}| = 2 \sin(|g(x) - \omega x|/2)$, and the
explicit derivative formula in the real-polynomial Cayley representation.

## Main declarations

* `RatFunc.imagUniformError`: uniform approximation error
  $\sup_{x \in [-1,1]} |r(\mathrm{i}x) - e^{\mathrm{i}\omega x}|$.
* `RatFunc.imagUniformDist`: uniform metric
  $\sup_{x \in [-1,1]} |r_1(\mathrm{i}x) - r_2(\mathrm{i}x)|$ between rational functions along
  $\mathrm{i}[-1,1]$.
* `RatFunc.phaseDeriv` and `RatFunc.phaseFun`: canonical smooth real phase function
  `x ↦ arg(r(0)) + ∫ t in 0..x, phaseDeriv r t` with `r(ix) = exp (I * phaseFun r x)`.
* `RatFunc.IsImagUnitary.existsUnique_phaseFun`, `RatFunc.IsImagUnitary.phaseFun_sub_eq_arg`,
  `RatFunc.IsImagUnitary.norm_sub_exp_eq_two_mul_sin_abs_phase`, and
  `RatFunc.IsImagUnitary.deriv_phaseFun_eq_of_realPoly_pair`: uniqueness of the branch in
  $(-\pi,\pi)$, angle formula, sine-of-half-phase identity, and rational derivative identity.
* `RatFunc.IsImagSymmetric.phaseFun_neg`: oddness `g(-x) = -g(x)` when symmetric with `r(0) ≠ -1`.

## References

* Tobias Jawecki, *Computing the unitary best approximant to the exponential function*,
  arXiv:2504.10062 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Real

namespace RatFunc

/-! ### Uniform Error and Uniform Distance on `i[-1, 1]` -/

/-- Uniform approximation error `max_{x ∈ [-1, 1]} ‖r(i x) - exp(i ω x)‖` of `r : RatFunc ℂ`. -/
noncomputable def imagUniformError (ω : ℝ) (r : RatFunc ℂ) : ℝ :=
  sSup ((fun x : ℝ ↦
    ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖) ''
      Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `RatFunc.imagUniformError`. -/
theorem imagUniformError_def (ω : ℝ) (r : RatFunc ℂ) :
    imagUniformError ω r =
      sSup ((fun x : ℝ ↦
        ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖) ''
          Set.Icc (-1 : ℝ) 1) := by rfl

/-- The uniform error `RatFunc.imagUniformError` is always nonnegative. -/
theorem imagUniformError_nonneg (ω : ℝ) (r : RatFunc ℂ) : 0 ≤ imagUniformError ω r := by
  rw [imagUniformError_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)

/-- Uniform distance `max_{x ∈ [-1, 1]} ‖r₁(i x) - r₂(i x)‖` along `i[-1, 1]`. -/
noncomputable def imagUniformDist (r₁ r₂ : RatFunc ℂ) : ℝ :=
  sSup ((fun x : ℝ ↦
    ‖r₁.eval (RingHom.id ℂ) (Complex.I * x) - r₂.eval (RingHom.id ℂ) (Complex.I * x)‖) ''
      Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `RatFunc.imagUniformDist`. -/
theorem imagUniformDist_def (r₁ r₂ : RatFunc ℂ) :
    imagUniformDist r₁ r₂ =
      sSup ((fun x : ℝ ↦
        ‖r₁.eval (RingHom.id ℂ) (Complex.I * x) - r₂.eval (RingHom.id ℂ) (Complex.I * x)‖) ''
          Set.Icc (-1 : ℝ) 1) := by rfl

/-- The uniform distance `RatFunc.imagUniformDist` is nonnegative. -/
theorem imagUniformDist_nonneg (r₁ r₂ : RatFunc ℂ) : 0 ≤ imagUniformDist r₁ r₂ := by
  rw [imagUniformDist_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)

/-- Self-distance is zero. -/
@[simp]
theorem imagUniformDist_self (r : RatFunc ℂ) : imagUniformDist r r = 0 := by
  rw [imagUniformDist_def]
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (Real.sSup_nonneg ?_)
  · rintro _ ⟨x, _, rfl⟩; simp
  · rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _

/-- Symmetry of `RatFunc.imagUniformDist`. -/
theorem imagUniformDist_symm (r₁ r₂ : RatFunc ℂ) :
    imagUniformDist r₁ r₂ = imagUniformDist r₂ r₁ := by
  simp only [imagUniformDist_def, norm_sub_rev]

private lemma continuous_imagErrorFn (ω : ℝ) {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    Continuous (fun x : ℝ ↦
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖) := by
  refine Continuous.norm (hr.continuous_eval_imag.sub ?_)
  exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal))

private lemma bddAbove_imagError (ω : ℝ) {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    BddAbove ((fun x : ℝ ↦
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖) ''
        Set.Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image (continuous_imagErrorFn ω hr)).bddAbove

/-- Pointwise bound by `RatFunc.imagUniformError` on `Set.Icc (-1 : ℝ) 1`. -/
theorem IsImagUnitary.norm_sub_exp_le_imagUniformError {ω : ℝ} {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖ ≤
      imagUniformError ω r :=
  le_csSup (bddAbove_imagError ω hr) ⟨x, hx, rfl⟩

/-- Attainment of `RatFunc.imagUniformError` at some point in `Set.Icc (-1 : ℝ) 1`. -/
theorem IsImagUnitary.exists_norm_sub_exp_eq_imagUniformError (ω : ℝ) {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖ =
        imagUniformError ω r := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_imagErrorFn ω hr).continuousOn
  refine ⟨x, hx, le_antisymm (hr.norm_sub_exp_le_imagUniformError hx) ?_⟩
  rw [imagUniformError_def]
  exact csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)

/-- Every unitary rational function satisfies `imagUniformError ω r ≤ 2`. -/
theorem IsImagUnitary.imagUniformError_le_two (ω : ℝ) {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    imagUniformError ω r ≤ 2 := by
  rw [imagUniformError_def]
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨x, _, rfl⟩
  have hexp : ‖Complex.exp (Complex.I * ω * x)‖ = 1 := by
    rw [show Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  calc ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖
      ≤ ‖r.eval (RingHom.id ℂ) (Complex.I * x)‖ + ‖Complex.exp (Complex.I * ω * x)‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [hr.norm_eval_imag x, hexp]; norm_num

/-- Upper-bound characterization of `RatFunc.imagUniformError`. -/
theorem IsImagUnitary.imagUniformError_le_iff {ω c : ℝ} {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) :
    imagUniformError ω r ≤ c ↔
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖ ≤ c := by
  constructor
  · exact fun h x hx ↦ (hr.norm_sub_exp_le_imagUniformError hx).trans h
  · intro h
    obtain ⟨x, hx, hEq⟩ := hr.exists_norm_sub_exp_eq_imagUniformError ω
    exact hEq ▸ h x hx

/-- Strict upper-bound characterization of `RatFunc.imagUniformError`. -/
theorem IsImagUnitary.imagUniformError_lt_iff {ω c : ℝ} {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) :
    imagUniformError ω r < c ↔
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖ < c := by
  constructor
  · exact fun h x hx ↦ (hr.norm_sub_exp_le_imagUniformError hx).trans_lt h
  · intro h
    obtain ⟨x, hx, hEq⟩ := hr.exists_norm_sub_exp_eq_imagUniformError ω
    exact hEq ▸ h x hx

private lemma bddAbove_imagDist {r₁ r₂ : RatFunc ℂ}
    (h₁ : r₁.IsImagUnitary) (h₂ : r₂.IsImagUnitary) :
    BddAbove ((fun x : ℝ ↦
      ‖r₁.eval (RingHom.id ℂ) (Complex.I * x) - r₂.eval (RingHom.id ℂ) (Complex.I * x)‖) ''
        Set.Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image
    (h₁.continuous_eval_imag.sub h₂.continuous_eval_imag).norm).bddAbove

/-- Pointwise bound by `RatFunc.imagUniformDist` on `Set.Icc (-1 : ℝ) 1`. -/
theorem IsImagUnitary.norm_eval_sub_le_imagUniformDist {r₁ r₂ : RatFunc ℂ}
    (h₁ : r₁.IsImagUnitary) (h₂ : r₂.IsImagUnitary) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖r₁.eval (RingHom.id ℂ) (Complex.I * x) - r₂.eval (RingHom.id ℂ) (Complex.I * x)‖ ≤
      imagUniformDist r₁ r₂ :=
  le_csSup (bddAbove_imagDist h₁ h₂) ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `RatFunc.imagUniformDist`. -/
theorem IsImagUnitary.imagUniformDist_le_iff {r₁ r₂ : RatFunc ℂ}
    (h₁ : r₁.IsImagUnitary) (h₂ : r₂.IsImagUnitary) {c : ℝ} (hc : 0 ≤ c) :
    imagUniformDist r₁ r₂ ≤ c ↔
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖r₁.eval (RingHom.id ℂ) (Complex.I * x) - r₂.eval (RingHom.id ℂ) (Complex.I * x)‖ ≤ c := by
  constructor
  · exact fun h x hx ↦ (h₁.norm_eval_sub_le_imagUniformDist h₂ hx).trans h
  · intro h
    rw [imagUniformDist_def]
    refine Real.sSup_le ?_ hc
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Reverse triangle bound
`|imagUniformError ω r₁ - imagUniformError ω r₂| ≤ imagUniformDist r₁ r₂`. -/
theorem IsImagUnitary.abs_imagUniformError_sub_le (ω : ℝ) {r₁ r₂ : RatFunc ℂ}
    (h₁ : r₁.IsImagUnitary) (h₂ : r₂.IsImagUnitary) :
    |imagUniformError ω r₁ - imagUniformError ω r₂| ≤ imagUniformDist r₁ r₂ := by
  have h12 : imagUniformError ω r₁ - imagUniformError ω r₂ ≤ imagUniformDist r₁ r₂ := by
    obtain ⟨x, hx, hEq⟩ := h₁.exists_norm_sub_exp_eq_imagUniformError ω
    have hx2 := h₂.norm_sub_exp_le_imagUniformError hx (ω := ω)
    have htri := norm_sub_norm_le
      (r₁.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x))
      (r₂.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x))
    rw [sub_sub_sub_cancel_right] at htri
    have hle := htri.trans (h₁.norm_eval_sub_le_imagUniformDist h₂ hx)
    linarith
  have h21 : imagUniformError ω r₂ - imagUniformError ω r₁ ≤ imagUniformDist r₁ r₂ := by
    obtain ⟨x, hx, hEq⟩ := h₂.exists_norm_sub_exp_eq_imagUniformError ω
    have hx1 := h₁.norm_sub_exp_le_imagUniformError hx (ω := ω)
    have htri := norm_sub_norm_le
      (r₂.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x))
      (r₁.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x))
    rw [sub_sub_sub_cancel_right] at htri
    have hle := htri.trans (h₂.norm_eval_sub_le_imagUniformDist h₁ hx)
    rw [imagUniformDist_symm] at hle
    linarith
  exact abs_le.mpr ⟨by linarith, h12⟩

/-! ### Chord-Length Identity on the Unit Circle -/

/-- Chord-length identity `‖exp (I * a) - exp (I * b)‖ = 2 * |Real.sin ((a - b) / 2)|`. -/
theorem norm_exp_I_mul_sub_exp_I_mul (a b : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ =
      2 * |Real.sin ((a - b) / 2)| := by
  set m : ℝ := (a + b) / 2
  set d : ℝ := (a - b) / 2
  have ha : Complex.I * (a : ℂ) = Complex.I * m + Complex.I * d := by push_cast [m, d]; ring
  have hb : Complex.I * (b : ℂ) = Complex.I * m - Complex.I * d := by push_cast [m, d]; ring
  have hdiff : Complex.exp (Complex.I * d) - Complex.exp (-(Complex.I * d)) =
      2 * Complex.I * (Real.sin d : ℂ) := by
    rw [mul_comm Complex.I (d : ℂ), Complex.exp_mul_I, show -((d : ℂ) * Complex.I) =
      ((-d : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  calc ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖
      = ‖Complex.exp (Complex.I * m) *
          (Complex.exp (Complex.I * d) - Complex.exp (-(Complex.I * d)))‖ := by
          rw [ha, hb, Complex.exp_add, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
          ring_nf
    _ = ‖Complex.exp (Complex.I * m)‖ * ‖(2 : ℂ) * Complex.I * (Real.sin d : ℂ)‖ := by
          rw [norm_mul, hdiff]
    _ = 1 * (2 * |Real.sin d|) := by
          rw [mul_comm Complex.I (m : ℂ), Complex.norm_exp_ofReal_mul_I,
            norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
    _ = 2 * |Real.sin ((a - b) / 2)| := by rw [one_mul]

/-! ### Smooth Phase Lift and Unique Phase Error Branch -/

private noncomputable def evalImagDeriv (r : RatFunc ℂ) (t : ℝ) : ℂ :=
  (r.num.derivative.eval (Complex.I * t) * Complex.I * r.denom.eval (Complex.I * t) -
    r.num.eval (Complex.I * t) * (r.denom.derivative.eval (Complex.I * t) * Complex.I)) /
    (r.denom.eval (Complex.I * t)) ^ 2

private lemma hasDerivAt_eval_imag_poly (p : ℂ[X]) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p.eval (Complex.I * s))
      (p.derivative.eval (Complex.I * t) * Complex.I) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ p.eval z) (p.derivative.eval (Complex.I * t))
      (Complex.I * t) := p.hasDerivAt (Complex.I * t)
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
  have h12 := h1.scomp t h2
  rw [smul_eq_mul, mul_comm] at h12
  exact h12

private lemma IsImagUnitary.hasDerivAt_eval_imag {r : RatFunc ℂ} (hr : r.IsImagUnitary) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ r.eval (RingHom.id ℂ) (Complex.I * s)) (evalImagDeriv r t) t := by
  have hfun : (fun s : ℝ ↦ r.eval (RingHom.id ℂ) (Complex.I * s)) =
      fun s : ℝ ↦ r.num.eval (Complex.I * s) / r.denom.eval (Complex.I * s) := by
    ext s; simp [RatFunc.eval]
  rw [hfun]
  exact (hasDerivAt_eval_imag_poly r.num t).div (hasDerivAt_eval_imag_poly r.denom t)
    (hr.denom_eval_imag_ne_zero t)

private lemma IsImagUnitary.continuous_evalImagDeriv {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    Continuous (evalImagDeriv r) := by
  unfold evalImagDeriv
  refine Continuous.div ?_ ?_ (fun t ↦ pow_ne_zero 2 (hr.denom_eval_imag_ne_zero t))
  · exact (((r.num.derivative.continuous.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const).mul
      (r.denom.continuous.comp (continuous_const.mul Complex.continuous_ofReal))).sub
      ((r.num.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        ((r.denom.derivative.continuous.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const))
  · exact (r.denom.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).pow 2

/-- Smooth phase derivative `(-I * deriv (r ∘ (I * ·)) t / r(I * t)).re` of an imaginary-axis
unitary rational function. -/
noncomputable def phaseDeriv (r : RatFunc ℂ) (t : ℝ) : ℝ :=
  (-(Complex.I * (evalImagDeriv r t / r.eval (RingHom.id ℂ) (Complex.I * t)))).re

/-- Explicit quotient formula for `RatFunc.phaseDeriv`. -/
theorem phaseDeriv_def (r : RatFunc ℂ) (t : ℝ) :
    phaseDeriv r t =
      (-(Complex.I *
        (((r.num.derivative.eval (Complex.I * t) * Complex.I * r.denom.eval (Complex.I * t) -
            r.num.eval (Complex.I * t) * (r.denom.derivative.eval (Complex.I * t) * Complex.I)) /
          (r.denom.eval (Complex.I * t)) ^ 2) /
          r.eval (RingHom.id ℂ) (Complex.I * t)))).re := by rfl

/-- Canonical smooth phase lift `g(x) = arg(r(0)) + ∫ t in 0..x, phaseDeriv r t`. -/
noncomputable def phaseFun (r : RatFunc ℂ) (x : ℝ) : ℝ :=
  Complex.arg (r.eval (RingHom.id ℂ) 0) + ∫ t in (0 : ℝ)..x, phaseDeriv r t

/-- Definitional unfolding of `RatFunc.phaseFun`. -/
theorem phaseFun_def (r : RatFunc ℂ) (x : ℝ) :
    phaseFun r x =
      Complex.arg (r.eval (RingHom.id ℂ) 0) + ∫ t in (0 : ℝ)..x, phaseDeriv r t := by rfl

@[simp]
theorem phaseFun_zero (r : RatFunc ℂ) :
    phaseFun r 0 = Complex.arg (r.eval (RingHom.id ℂ) 0) := by
  simp [phaseFun_def]

/-- Continuity of `RatFunc.phaseDeriv` for any imaginary-axis unitary rational function. -/
theorem IsImagUnitary.continuous_phaseDeriv {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    Continuous (phaseDeriv r) := by
  refine Complex.continuous_re.comp (Continuous.neg (continuous_const.mul ?_))
  exact hr.continuous_evalImagDeriv.div hr.continuous_eval_imag
    (fun t ↦ norm_ne_zero_iff.mp (by rw [hr.norm_eval_imag t]; norm_num))

/-- `RatFunc.phaseFun r` has derivative `RatFunc.phaseDeriv r` everywhere on `ℝ`. -/
theorem IsImagUnitary.hasDerivAt_phaseFun {r : RatFunc ℂ} (hr : r.IsImagUnitary) (x : ℝ) :
    HasDerivAt (phaseFun r) (phaseDeriv r x) x := by
  have hcont := hr.continuous_phaseDeriv
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 x) hcont.stronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt
  have hfun : phaseFun r =
      fun y ↦ Complex.arg (r.eval (RingHom.id ℂ) 0) + ∫ t in (0 : ℝ)..y, phaseDeriv r t :=
    funext (phaseFun_def r)
  rw [hfun]
  exact hint.const_add (Complex.arg (r.eval (RingHom.id ℂ) 0))

/-- Continuity of `RatFunc.phaseFun r` on `ℝ`. -/
theorem IsImagUnitary.continuous_phaseFun {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    Continuous (phaseFun r) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hr.hasDerivAt_phaseFun x).continuousAt

/-- Differentiability of `RatFunc.phaseFun r` on `ℝ`. -/
theorem IsImagUnitary.differentiable_phaseFun {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    Differentiable ℝ (phaseFun r) := fun x ↦
  (hr.hasDerivAt_phaseFun x).differentiableAt

private lemma IsImagUnitary.logDeriv_re_eq_zero {r : RatFunc ℂ} (hr : r.IsImagUnitary) (t : ℝ) :
    (evalImagDeriv r t / r.eval (RingHom.id ℂ) (Complex.I * t)).re = 0 := by
  let u : ℝ → ℂ := fun s ↦ r.eval (RingHom.id ℂ) (Complex.I * s)
  have hu : ∀ s, HasDerivAt u (evalImagDeriv r s) s := hr.hasDerivAt_eval_imag
  have hconj : HasDerivAt (fun s ↦ starRingEnd ℂ (u s)) (starRingEnd ℂ (evalImagDeriv r t)) t :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hu t)
  have hprod := (hu t).mul hconj
  have hconst : u * (fun s ↦ starRingEnd ℂ (u s)) = fun _ ↦ (1 : ℂ) := by
    ext s
    change u s * starRingEnd ℂ (u s) = 1
    rw [Complex.mul_conj', hr.norm_eval_imag s]
    norm_num
  rw [hconst] at hprod
  have h0 : evalImagDeriv r t * starRingEnd ℂ (u t) +
      u t * starRingEnd ℂ (evalImagDeriv r t) = 0 :=
    hprod.unique (hasDerivAt_const t (1 : ℂ))
  have hstar_u : star (u t) = (u t)⁻¹ := by
    have hm : u t * star (u t) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hr.norm_eval_imag t]; norm_num
    exact (inv_eq_of_mul_eq_one_right hm).symm
  have hsum : evalImagDeriv r t / u t + star (evalImagDeriv r t / u t) = 0 := by
    rw [div_eq_mul_inv, star_mul, star_inv₀, hstar_u, inv_inv, ← hstar_u]
    simpa [Complex.star_def] using h0
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
  linarith

/-- Fundamental exponential representation: `exp (I * phaseFun r x) = r (I * x)` on all of `ℝ`.
-/
theorem IsImagUnitary.exp_I_mul_phaseFun {r : RatFunc ℂ} (hr : r.IsImagUnitary) (x : ℝ) :
    Complex.exp (Complex.I * phaseFun r x) = r.eval (RingHom.id ℂ) (Complex.I * x) := by
  let u : ℝ → ℂ := fun s ↦ r.eval (RingHom.id ℂ) (Complex.I * s)
  let F : ℝ → ℂ := fun s ↦ u s * Complex.exp (-Complex.I * phaseFun r s)
  have hF_deriv : ∀ s, HasDerivAt (fun t ↦ F t) 0 s := fun s ↦ by
    have hu := hr.hasDerivAt_eval_imag s
    have hg := hr.hasDerivAt_phaseFun s
    have hexp : HasDerivAt (fun t ↦ Complex.exp (-Complex.I * phaseFun r t))
        (Complex.exp (-Complex.I * phaseFun r s) * (-Complex.I * (phaseDeriv r s : ℂ))) s :=
      ((hg.ofReal_comp.const_mul (-Complex.I)).cexp).congr_deriv (by ring)
    have hu_ne : u s ≠ 0 := norm_ne_zero_iff.mp (by rw [hr.norm_eval_imag s]; norm_num)
    have hz : (evalImagDeriv r s / u s).re = 0 := hr.logDeriv_re_eq_zero s
    have hdiv : evalImagDeriv r s / u s = Complex.I * (phaseDeriv r s : ℂ) := by
      apply Complex.ext
      · simp [hz]
      · dsimp [u, phaseDeriv]; simp
    have hlog : evalImagDeriv r s = u s * (Complex.I * (phaseDeriv r s : ℂ)) :=
      (div_eq_iff hu_ne).mp hdiv |>.trans (mul_comm _ _)
    exact ((hu.mul hexp).congr_deriv (by dsimp [u] at hlog ⊢; rw [hlog]; ring))
  have hF_const : F x = F 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hF_deriv s).differentiableAt) (fun s ↦ (hF_deriv s).deriv) x 0
  have hF0 : F 0 = 1 := by
    dsimp [F, u]
    rw [phaseFun_zero, mul_zero]
    have h0 : ‖r.eval (RingHom.id ℂ) 0‖ = 1 := by simpa using hr.norm_eval_imag 0
    have harg := Complex.norm_mul_exp_arg_mul_I (r.eval (RingHom.id ℂ) 0)
    rw [h0, Complex.ofReal_one, one_mul] at harg
    calc r.eval (RingHom.id ℂ) 0 *
          Complex.exp (-Complex.I * (Complex.arg (r.eval (RingHom.id ℂ) 0)))
        = Complex.exp (Complex.arg (r.eval (RingHom.id ℂ) 0) * Complex.I) *
            Complex.exp (-(Complex.arg (r.eval (RingHom.id ℂ) 0) * Complex.I)) := by
            conv_lhs => arg 1; rw [← harg]
            ring_nf
      _ = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hFx : F x = 1 := hF_const.trans hF0
  dsimp [F, u] at hFx
  calc Complex.exp (Complex.I * phaseFun r x)
      = 1 * Complex.exp (Complex.I * phaseFun r x) := (one_mul _).symm
    _ = (r.eval (RingHom.id ℂ) (Complex.I * x) * Complex.exp (-Complex.I * phaseFun r x)) *
          Complex.exp (Complex.I * phaseFun r x) := by rw [hFx]
    _ = r.eval (RingHom.id ℂ) (Complex.I * x) := by
          rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Explicit derivative formula for `phaseFun r` in the real-polynomial Cayley form. -/
theorem IsImagUnitary.deriv_phaseFun_eq_of_realPoly_pair {r : RatFunc ℂ} (hr : r.IsImagUnitary)
    {θ : ℝ} {A B : ℝ[X]} (hpos : ∀ x : ℝ, 0 < A.eval x ^ 2 + B.eval x ^ 2)
    (hrep : ∀ x : ℝ, r.eval (RingHom.id ℂ) (Complex.I * x) =
      Complex.exp (Complex.I * θ) *
        ((((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) /
         (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ)))) (x : ℝ) :
    deriv (phaseFun r) x =
      2 * (A.eval x * B.derivative.eval x - A.derivative.eval x * B.eval x) /
        (A.eval x ^ 2 + B.eval x ^ 2) := by
  let f : ℝ → ℂ := fun t ↦ ((A.eval t : ℝ) : ℂ) + Complex.I * ((B.eval t : ℝ) : ℂ)
  let fb : ℝ → ℂ := fun t ↦ ((A.eval t : ℝ) : ℂ) - Complex.I * ((B.eval t : ℝ) : ℂ)
  have hf_deriv : HasDerivAt f (((A.derivative.eval x : ℝ) : ℂ) +
      Complex.I * ((B.derivative.eval x : ℝ) : ℂ)) x := by
    have hA : HasDerivAt (fun t : ℝ ↦ ((A.eval t : ℝ) : ℂ)) ((A.derivative.eval x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (A.hasDerivAt x)
    have hB : HasDerivAt (fun t : ℝ ↦ ((B.eval t : ℝ) : ℂ)) ((B.derivative.eval x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (B.hasDerivAt x)
    exact hA.add (hB.const_mul Complex.I)
  have hfb_deriv : HasDerivAt fb (((A.derivative.eval x : ℝ) : ℂ) -
      Complex.I * ((B.derivative.eval x : ℝ) : ℂ)) x := by
    have hA : HasDerivAt (fun t : ℝ ↦ ((A.eval t : ℝ) : ℂ)) ((A.derivative.eval x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (A.hasDerivAt x)
    have hB : HasDerivAt (fun t : ℝ ↦ ((B.eval t : ℝ) : ℂ)) ((B.derivative.eval x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (B.hasDerivAt x)
    exact hA.sub (hB.const_mul Complex.I)
  have hfb_ne : fb x ≠ 0 := fun h0 ↦ by
    have hx : A.eval x ^ 2 + B.eval x ^ 2 = 0 := by
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [fb, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re, Complex.sub_im,
        Complex.mul_im, one_mul, zero_add, zero_sub, neg_eq_zero, Complex.zero_im] at hre him
      rw [hre, him]; norm_num
    linarith [hpos x]
  have hf_ne : f x ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [f, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
    have : A.eval x ^ 2 + B.eval x ^ 2 = 0 := by rw [hre, him]; norm_num
    linarith [hpos x]
  have hrep_d : HasDerivAt (fun t : ℝ ↦ r.eval (RingHom.id ℂ) (Complex.I * t))
      (Complex.exp (Complex.I * θ) *
        ((((A.derivative.eval x : ℝ) : ℂ) + Complex.I * ((B.derivative.eval x : ℝ) : ℂ)) * fb x -
          f x * (((A.derivative.eval x : ℝ) : ℂ) -
            Complex.I * ((B.derivative.eval x : ℝ) : ℂ))) / (fb x ^ 2)) x := by
    have hfun : (fun t : ℝ ↦ r.eval (RingHom.id ℂ) (Complex.I * t)) =
        fun t ↦ Complex.exp (Complex.I * θ) * (f t / fb t) := by ext t; exact hrep t
    rw [hfun]
    exact ((hf_deriv.div hfb_deriv hfb_ne).const_mul (Complex.exp (Complex.I * θ))).congr_deriv
      (by ring)
  have hg_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * phaseFun r t))
      (Complex.exp (Complex.I * phaseFun r x) *
        (Complex.I * ((deriv (phaseFun r) x : ℝ) : ℂ))) x := by
    have hg := hr.hasDerivAt_phaseFun x
    rw [← hg.deriv] at hg
    exact ((hg.ofReal_comp.const_mul Complex.I).cexp).congr_deriv (by ring)
  have hEqFun : (fun t : ℝ ↦ Complex.exp (Complex.I * phaseFun r t)) =
      fun t : ℝ ↦ r.eval (RingHom.id ℂ) (Complex.I * t) := funext hr.exp_I_mul_phaseFun
  rw [hEqFun] at hg_d
  have hderiv_eq := hg_d.unique hrep_d
  rw [hr.exp_I_mul_phaseFun x, hrep x] at hderiv_eq
  have hexp_ne : Complex.exp (Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
  have hff : f x * fb x = ((A.eval x ^ 2 + B.eval x ^ 2 : ℝ) : ℂ) := by
    dsimp [f, fb]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hnum :
      (((A.derivative.eval x : ℝ) : ℂ) + Complex.I * ((B.derivative.eval x : ℝ) : ℂ)) * fb x -
        f x * (((A.derivative.eval x : ℝ) : ℂ) - Complex.I * ((B.derivative.eval x : ℝ) : ℂ)) =
      2 * Complex.I *
        ((A.eval x * B.derivative.eval x - A.derivative.eval x * B.eval x : ℝ) : ℂ) := by
    dsimp [f, fb]; push_cast; ring
  have h1 : (f x / fb x) * (Complex.I * ((deriv (phaseFun r) x : ℝ) : ℂ)) =
      (2 * Complex.I * ((A.eval x * B.derivative.eval x -
        A.derivative.eval x * B.eval x : ℝ) : ℂ)) / fb x ^ 2 := by
    apply mul_left_cancel₀ hexp_ne
    calc Complex.exp (Complex.I * θ) *
          ((f x / fb x) * (Complex.I * ((deriv (phaseFun r) x : ℝ) : ℂ)))
        = Complex.exp (Complex.I * θ) * (f x / fb x) *
            (Complex.I * ((deriv (phaseFun r) x : ℝ) : ℂ)) := by ring
      _ = Complex.exp (Complex.I * θ) *
            ((((A.derivative.eval x : ℝ) : ℂ) + Complex.I * ((B.derivative.eval x : ℝ) : ℂ)) *
                fb x -
              f x * (((A.derivative.eval x : ℝ) : ℂ) -
                Complex.I * ((B.derivative.eval x : ℝ) : ℂ))) / (fb x ^ 2) := hderiv_eq
      _ = Complex.exp (Complex.I * θ) * ((2 * Complex.I *
            ((A.eval x * B.derivative.eval x - A.derivative.eval x * B.eval x : ℝ) : ℂ)) /
              fb x ^ 2) := by rw [hnum, mul_div_assoc']
  have h3 := congrArg (· * fb x ^ 2) h1
  field_simp [hfb_ne] at h3
  rw [hff] at h3
  have hr_eq : deriv (phaseFun r) x * (A.eval x ^ 2 + B.eval x ^ 2) =
      2 * (A.eval x * B.derivative.eval x - A.derivative.eval x * B.eval x) := by
    rw [mul_comm]
    exact_mod_cast h3
  exact (eq_div_iff (hpos x).ne').mpr hr_eq

private lemma continuous_eq_const_of_exp_I_mul_eq_one {f : ℝ → ℝ} (hf : Continuous f)
    (hexp : ∀ t : ℝ, Complex.exp (Complex.I * f t) = 1) (x : ℝ) : f x = f 0 := by
  have h2pi : ∀ t : ℝ, ∃ k : ℤ, f t = 2 * Real.pi * k := fun t ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp t)
    rw [show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      Complex.I * ((2 * Real.pi * k : ℝ) : ℂ) by push_cast; ring] at hk
    exact ⟨k, Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hk)⟩
  have hno : ∀ t : ℝ, f t ≠ f 0 + Real.pi ∧ f t ≠ f 0 - Real.pi := fun t ↦ by
    constructor <;> intro heq
    · have h1 := hexp t
      rw [heq, Complex.ofReal_add, mul_add, Complex.exp_add, hexp 0, one_mul,
        mul_comm Complex.I, Complex.exp_pi_mul_I] at h1
      norm_num at h1
    · have h1 := hexp t
      rw [heq, Complex.ofReal_sub, mul_sub, Complex.exp_sub, hexp 0, one_div,
        mul_comm Complex.I, Complex.exp_pi_mul_I] at h1
      norm_num at h1
  have hlt : f x < f 0 + Real.pi := by
    by_contra! hge
    obtain ⟨t, _, ht⟩ := intermediate_value_uIcc (a := 0) (b := x) hf.continuousOn
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], hge⟩))
    exact (hno t).1 ht
  have hgt : f 0 - Real.pi < f x := by
    by_contra! hle
    obtain ⟨t, _, ht⟩ := intermediate_value_uIcc (a := 0) (b := x) hf.continuousOn
      (Set.mem_uIcc.mpr (Or.inr ⟨hle, by linarith [Real.pi_pos]⟩))
    exact (hno t).2 ht
  obtain ⟨kx, hkx⟩ := h2pi x
  obtain ⟨k0, hk0⟩ := h2pi 0
  have hdiff : f x - f 0 = 2 * Real.pi * (kx - k0 : ℤ) := by rw [hkx, hk0]; push_cast; ring
  have hzero : (kx - k0 : ℤ) = 0 := by
    by_contra hnz
    have habs : (1 : ℝ) ≤ |(kx - k0 : ℤ)| := by exact_mod_cast Int.one_le_abs hnz
    have hbd : 2 * Real.pi ≤ |f x - f 0| := by
      rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos]
      simpa using mul_le_mul_of_nonneg_left habs (by positivity)
    have hlt_pi : |f x - f 0| < Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith [Real.pi_pos]
  have h0' : f x - f 0 = 0 := by rw [hdiff, hzero, Int.cast_zero, mul_zero]
  linarith

/-- If `r` is symmetric and unitary on `iℝ` with `r(0) ≠ -1`, its canonical phase `phaseFun r`
is an odd function `g(-x) = -g(x)`. -/
theorem IsImagSymmetric.phaseFun_neg {r : RatFunc ℂ} (hsym : r.IsImagSymmetric)
    (hu : r.IsImagUnitary) (hne : r.eval (RingHom.id ℂ) 0 ≠ -1) (x : ℝ) :
    phaseFun r (-x) = -phaseFun r x := by
  have hr0_conj : star (r.eval (RingHom.id ℂ) 0) = r.eval (RingHom.id ℂ) 0 := by
    simpa using hsym.star_eval_neg_imag hu 0
  have hr0_im : (r.eval (RingHom.id ℂ) 0).im = 0 := by
    have := congrArg Complex.im hr0_conj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hr0_norm : ‖r.eval (RingHom.id ℂ) 0‖ = 1 := by simpa using hu.norm_eval_imag 0
  have hr0_one : r.eval (RingHom.id ℂ) 0 = 1 := by
    have hsq : (r.eval (RingHom.id ℂ) 0).re ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (r.eval (RingHom.id ℂ) 0)
      rw [hr0_norm, Complex.normSq_apply, hr0_im, mul_zero, add_zero, one_pow, ← sq] at h
      exact h
    rcases sq_eq_one_iff.mp hsq with hre | hre
    · exact Complex.ext hre hr0_im
    · exact absurd (Complex.ext hre (by simpa using hr0_im)) hne
  have hg0 : phaseFun r 0 = 0 := by rw [phaseFun_zero, hr0_one, Complex.arg_one]
  let h : ℝ → ℝ := fun t ↦ phaseFun r t + phaseFun r (-t)
  have hcont : Continuous h :=
    hu.continuous_phaseFun.add (hu.continuous_phaseFun.comp continuous_neg)
  have hexp : ∀ t : ℝ, Complex.exp (Complex.I * h t) = 1 := fun t ↦ by
    calc Complex.exp (Complex.I * h t)
        = Complex.exp (Complex.I * phaseFun r t + Complex.I * phaseFun r (-t)) := by
          dsimp [h]; rw [Complex.ofReal_add, mul_add]
      _ = Complex.exp (Complex.I * phaseFun r t) *
            Complex.exp (Complex.I * phaseFun r (-t)) :=
          Complex.exp_add _ _
      _ = r.eval (RingHom.id ℂ) (Complex.I * t) *
            r.eval (RingHom.id ℂ) (Complex.I * (-t : ℝ)) := by
          rw [hu.exp_I_mul_phaseFun t, hu.exp_I_mul_phaseFun (-t)]
      _ = star (r.eval (RingHom.id ℂ) (Complex.I * (-t : ℝ))) *
            r.eval (RingHom.id ℂ) (Complex.I * (-t : ℝ)) := by
          rw [hsym.star_eval_neg_imag hu t]
      _ = 1 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', hu.norm_eval_imag (-t)]
          norm_num
  have hx := continuous_eq_const_of_exp_I_mul_eq_one hcont hexp x
  dsimp [h] at hx
  rw [neg_zero, hg0, add_zero] at hx
  linarith

/-- Whenever `imagUniformError ω r < 2`, the canonical phase error satisfies
`|phaseFun r x - ω * x| < π` for every `x ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem IsImagUnitary.abs_phaseFun_sub_lt_pi {ω : ℝ} {r : RatFunc ℂ} (hr : r.IsImagUnitary)
    (hlt : imagUniformError ω r < 2) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |phaseFun r x - ω * x| < Real.pi := by
  let e : ℝ → ℝ := fun t ↦ phaseFun r t - ω * t
  have he_cont : Continuous e := hr.continuous_phaseFun.sub (continuous_const.mul continuous_id)
  have hr0_ne : r.eval (RingHom.id ℂ) 0 ≠ -1 := fun h0 ↦ by
    have hnorm := hr.norm_sub_exp_le_imagUniformError (ω := ω) (x := 0) (by norm_num)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, h0] at hnorm
    norm_num at hnorm
    linarith
  have he0_lt : |e 0| < Real.pi := by
    have harg_mem := Complex.arg_mem_Ioc (r.eval (RingHom.id ℂ) 0)
    have hlt_pi : Complex.arg (r.eval (RingHom.id ℂ) 0) < Real.pi := by
      rcases lt_or_eq_of_le harg_mem.2 with h | heq
      · exact h
      · exfalso
        have hr0_norm : ‖r.eval (RingHom.id ℂ) 0‖ = 1 := by simpa using hr.norm_eval_imag 0
        have harg := Complex.norm_mul_exp_arg_mul_I (r.eval (RingHom.id ℂ) 0)
        rw [hr0_norm, Complex.ofReal_one, one_mul, heq, Complex.exp_pi_mul_I] at harg
        exact hr0_ne harg.symm
    dsimp [e]
    rw [phaseFun_zero, mul_zero, sub_zero, abs_lt]
    exact ⟨harg_mem.1, hlt_pi⟩
  have hno_pm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, e t ≠ Real.pi ∧ e t ≠ -Real.pi := by
    intro t ht
    have hnorm : 2 * |Real.sin (e t / 2)| < 2 := by
      have h1 := (hr.norm_sub_exp_le_imagUniformError ht (ω := ω)).trans_lt hlt
      rwa [← hr.exp_I_mul_phaseFun t,
        show Complex.I * (ω : ℂ) * (t : ℂ) = Complex.I * ((ω * t : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_sub_exp_I_mul] at h1
    constructor <;> intro heq <;> rw [heq] at hnorm
    · simp [Real.sin_pi_div_two] at hnorm
    · simp [neg_div, Real.sin_neg, Real.sin_pi_div_two] at hnorm
  have hsub : Set.uIcc 0 x ⊆ Set.Icc (-1 : ℝ) 1 :=
    Set.uIcc_subset_Icc (by norm_num) hx
  have hup : e x < Real.pi := by
    by_contra! hge
    obtain ⟨t, ht, het⟩ := intermediate_value_uIcc (a := 0) (b := x) he_cont.continuousOn
      (Set.mem_uIcc.mpr (Or.inl ⟨(abs_lt.mp he0_lt).2.le, hge⟩))
    exact (hno_pm t (hsub ht)).1 het
  have hlo : -Real.pi < e x := by
    by_contra! hle
    obtain ⟨t, ht, het⟩ := intermediate_value_uIcc (a := 0) (b := x) he_cont.continuousOn
      (Set.mem_uIcc.mpr (Or.inr ⟨hle, (abs_lt.mp he0_lt).1.le⟩))
    exact (hno_pm t (hsub ht)).2 het
  exact abs_lt.mpr ⟨hlo, hup⟩

/-- **Existence and uniqueness of the phase function**: whenever `r` is unitary on `iℝ` and
`imagUniformError ω r < 2`, `RatFunc.phaseFun r` is the unique continuous function `g : ℝ → ℝ`
satisfying `r(i x) = exp (i g(x))` on `ℝ` and `|g(x) - ω x| < π` on `[-1, 1]`. -/
theorem IsImagUnitary.existsUnique_phaseFun {ω : ℝ} {r : RatFunc ℂ} (hr : r.IsImagUnitary)
    (hlt : imagUniformError ω r < 2) :
    ∃! g : ℝ → ℝ, Continuous g ∧
      (∀ x : ℝ, r.eval (RingHom.id ℂ) (Complex.I * x) = Complex.exp (Complex.I * g x)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x - ω * x| < Real.pi) := by
  refine ⟨phaseFun r, ⟨hr.continuous_phaseFun, fun x ↦ (hr.exp_I_mul_phaseFun x).symm,
    fun x hx ↦ hr.abs_phaseFun_sub_lt_pi hlt hx⟩, ?_⟩
  rintro g ⟨hg_cont, hg_exp, hg_bd⟩
  have hexp : ∀ t : ℝ, Complex.exp (Complex.I * ((g t - phaseFun r t : ℝ) : ℂ)) = 1 := fun t ↦ by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, ← hg_exp t, hr.exp_I_mul_phaseFun t,
      div_self (norm_ne_zero_iff.mp (by rw [hr.norm_eval_imag t]; norm_num))]
  have hconst : ∀ t : ℝ, g t - phaseFun r t = g 0 - phaseFun r 0 :=
    continuous_eq_const_of_exp_I_mul_eq_one (hg_cont.sub hr.continuous_phaseFun) hexp
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hdiff0 : |g 0 - phaseFun r 0| < 2 * Real.pi := by
    have h1 := hg_bd 0 h0_mem
    have h2 := hr.abs_phaseFun_sub_lt_pi hlt h0_mem
    rw [mul_zero, sub_zero] at h1 h2
    calc |g 0 - phaseFun r 0| ≤ |g 0| + |phaseFun r 0| := abs_sub _ _
      _ < Real.pi + Real.pi := add_lt_add h1 h2
      _ = 2 * Real.pi := by ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp 0)
  rw [show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
    Complex.I * ((2 * Real.pi * k : ℝ) : ℂ) by push_cast; ring] at hk
  have hk_eq : g 0 - phaseFun r 0 = 2 * Real.pi * k :=
    Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hk)
  have hk0 : k = 0 := by
    by_contra hnz
    have h1 : (1 : ℝ) ≤ |(k : ℤ)| := by exact_mod_cast Int.one_le_abs hnz
    have hge : 2 * Real.pi ≤ |g 0 - phaseFun r 0| := by
      rw [hk_eq, abs_mul, abs_of_pos Real.two_pi_pos]
      simpa using mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have h0_eq : g 0 - phaseFun r 0 = 0 := by rw [hk_eq, hk0, Int.cast_zero, mul_zero]
  ext x
  exact sub_eq_zero.mp ((hconst x).trans h0_eq)

/-- Angle identity `g(x) - ω * x = Complex.arg (r(i x) / exp(i ω x))` on `[-1, 1]` when
`imagUniformError ω r < 2`. -/
theorem IsImagUnitary.phaseFun_sub_eq_arg {ω : ℝ} {r : RatFunc ℂ} (hr : r.IsImagUnitary)
    (hlt : imagUniformError ω r < 2) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    phaseFun r x - ω * x =
      Complex.arg (r.eval (RingHom.id ℂ) (Complex.I * x) / Complex.exp (Complex.I * ω * x)) := by
  have hbd := abs_lt.mp (hr.abs_phaseFun_sub_lt_pi hlt hx)
  have hrat : r.eval (RingHom.id ℂ) (Complex.I * x) / Complex.exp (Complex.I * ω * x) =
      Complex.cos ((phaseFun r x - ω * x : ℝ) : ℂ) +
        Complex.sin ((phaseFun r x - ω * x : ℝ) : ℂ) * Complex.I := by
    rw [← hr.exp_I_mul_phaseFun x,
      show Complex.I * (ω : ℂ) * (x : ℂ) = Complex.I * ((ω * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.exp_sub, show Complex.I * (phaseFun r x : ℂ) - Complex.I * ((ω * x : ℝ) : ℂ) =
        ((phaseFun r x - ω * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  rw [hrat, Complex.arg_cos_add_sin_mul_I ⟨hbd.1, hbd.2.le⟩]

/-- Sine-of-half-phase formula `‖r(i x) - exp(i ω x)‖ = 2 * sin(|g(x) - ω x| / 2)` on `[-1, 1]`
when `imagUniformError ω r < 2`. -/
theorem IsImagUnitary.norm_sub_exp_eq_two_mul_sin_abs_phase {ω : ℝ} {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) (hlt : imagUniformError ω r < 2) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖ =
      2 * Real.sin (|phaseFun r x - ω * x| / 2) := by
  rw [← hr.exp_I_mul_phaseFun x,
    show Complex.I * (ω : ℂ) * (x : ℂ) = Complex.I * ((ω * x : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_sub_exp_I_mul]
  congr 1
  have hbd := hr.abs_phaseFun_sub_lt_pi hlt hx
  rcases le_total 0 (phaseFun r x - ω * x) with h | h
  · rw [abs_of_nonneg h]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [abs_lt.mp hbd]))
  · have hneg : Real.sin ((phaseFun r x - ω * x) / 2) ≤ 0 := by
      rw [← neg_nonneg, ← Real.sin_neg, ← neg_div]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_lt.mp hbd])
    rw [abs_of_nonpos hneg, abs_of_nonpos h, neg_div, Real.sin_neg]

end RatFunc

