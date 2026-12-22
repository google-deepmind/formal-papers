module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Averaging Theory and Oscillatory Integral Bounds for Ordinary Differential Equations

First-order Bogolyubov–Krylov–Mitropolsky (KBM) averaging estimates on real Banach spaces,
together with uniform time-averaging predicates, residual integral bounds, and explicit
trigonometric oscillatory integral bounds.

## Main declarations

* `ODE.HasTimeAverage`: uniform time-averaging predicate on a domain `D`, with closure under
  domain restriction, constants, addition, and scalar multiplication.
* `ODE.HasAveragingResidualBound`: uniform finite-horizon residual integral bound
  `‖∫₀ᵗ (f - fbar)‖ ≤ R`, yielding `ODE.HasTimeAverage.of_residualBound_const`.
* `ODE.abs_integral_cos_mul_le`, `ODE.abs_integral_sin_mul_le`,
  `ODE.abs_integral_cos_mul_sq_sub_le`, `ODE.abs_integral_sin_mul_sq_sub_le`,
  `ODE.abs_integral_sin_mul_cos_mul_le`, `ODE.norm_integral_cos_mul_smul_le`,
  `ODE.norm_integral_sin_mul_smul_le`, `ODE.hasTimeAverage_cos_mul_real`,
  `ODE.hasTimeAverage_sin_mul_real`: oscillatory trigonometric integral primitives.
* `ODE.norm_sub_le_of_averaging_partition`: `N`-subinterval partition error estimate comparing a
  slow-time solution `x' = p • f(t, x)` to the averaged flow `y' = p • fbar(y)` on `[0, L / p]`.
* `ODE.norm_sub_le_of_averaging_sqrt`, `ODE.norm_sub_le_of_averaging_order_sqrt`: optimized
  `O(√(p R))` and `O(√p)` Bogolyubov–KBM averaging theorems on real Banach spaces.
* `ODE.averaging_oscillatory_witness`, `ODE.not_averaging_close_without_matching_average`:
  active oscillatory and sharpness witnesses.

## References

* . I. Komech, E. A. Kopylova, *On single-frequency asymptotics for the Maxwell-Bloch equations:
  mixed states*, arXiv:2603.18772 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Topology

namespace ODE

section TimeAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A time-dependent vector field `f : ℝ → E → E` has uniform time average `fbar : E → E` on
`D : Set E` if `‖T⁻¹ • ∫ t in 0..T, (f t x - fbar x)‖ → 0` uniformly for `x ∈ D` as
`T → ∞`. -/
def HasTimeAverage (f : ℝ → E → E) (fbar : E → E) (D : Set E) : Prop :=
  ∀ ε > 0, ∃ T₀ > (0 : ℝ), ∀ T ≥ T₀, ∀ x ∈ D,
    ‖T⁻¹ • ∫ t in (0 : ℝ)..T, (f t x - fbar x)‖ ≤ ε

/-- Definitional unfolding of `ODE.HasTimeAverage`. -/
theorem hasTimeAverage_def (f : ℝ → E → E) (fbar : E → E) (D : Set E) :
    HasTimeAverage f fbar D =
      ∀ ε > 0, ∃ T₀ > (0 : ℝ), ∀ T ≥ T₀, ∀ x ∈ D,
        ‖T⁻¹ • ∫ t in (0 : ℝ)..T, (f t x - fbar x)‖ ≤ ε :=
  rfl

/-- Characterization of `ODE.HasTimeAverage`. -/
@[grind =]
theorem hasTimeAverage_iff (f : ℝ → E → E) (fbar : E → E) (D : Set E) :
    HasTimeAverage f fbar D ↔
      ∀ ε > 0, ∃ T₀ > (0 : ℝ), ∀ T ≥ T₀, ∀ x ∈ D,
        ‖T⁻¹ • ∫ t in (0 : ℝ)..T, (f t x - fbar x)‖ ≤ ε :=
  Iff.rfl

/-- Domain monotonicity for `ODE.HasTimeAverage`. -/
theorem HasTimeAverage.mono_domain {f : ℝ → E → E} {fbar : E → E} {D D' : Set E}
    (hf : HasTimeAverage f fbar D) (hD' : D' ⊆ D) : HasTimeAverage f fbar D' := by
  intro ε hε
  obtain ⟨T₀, hT₀, h⟩ := hf ε hε
  exact ⟨T₀, hT₀, fun T hT x hx ↦ h T hT x (hD' hx)⟩

/-- Any field trivially has every time average on the empty domain. -/
@[simp]
theorem hasTimeAverage_empty (f : ℝ → E → E) (fbar : E → E) :
    HasTimeAverage f fbar (∅ : Set E) :=
  fun _ _ ↦ ⟨1, one_pos, fun _ _ _ hx ↦ False.elim hx⟩

/-- A time-independent vector field has itself as its uniform time average. -/
@[simp]
theorem hasTimeAverage_const (fbar : E → E) (D : Set E) :
    HasTimeAverage (fun _ ↦ fbar) fbar D := by
  intro ε hε
  refine ⟨1, one_pos, fun T _ x _ ↦ ?_⟩
  simp [hε.le]

/-- Linearity (addition) for `ODE.HasTimeAverage` on interval-integrable vector fields. -/
theorem HasTimeAverage.add {f g : ℝ → E → E} {fbar gbar : E → E} {D : Set E}
    (hf : HasTimeAverage f fbar D) (hg : HasTimeAverage g gbar D)
    (hf_int : ∀ x ∈ D, ∀ T > 0, IntervalIntegrable (fun t ↦ f t x) volume 0 T)
    (hg_int : ∀ x ∈ D, ∀ T > 0, IntervalIntegrable (fun t ↦ g t x) volume 0 T) :
    HasTimeAverage (fun t x ↦ f t x + g t x) (fun x ↦ fbar x + gbar x) D := by
  intro ε hε
  obtain ⟨T₁, hT₁, h₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨T₂, hT₂, h₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨max T₁ T₂, lt_max_of_lt_left hT₁, fun T hT x hx ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (lt_max_of_lt_left hT₁) hT
  have h1 : IntervalIntegrable (fun t ↦ f t x - fbar x) volume 0 T :=
    (hf_int x hx T hT_pos).sub intervalIntegrable_const
  have h2 : IntervalIntegrable (fun t ↦ g t x - gbar x) volume 0 T :=
    (hg_int x hx T hT_pos).sub intervalIntegrable_const
  have heq : (fun t ↦ (f t x + g t x) - (fbar x + gbar x)) =
      (fun t ↦ (f t x - fbar x) + (g t x - gbar x)) := by ext t; abel
  rw [heq, intervalIntegral.integral_add h1 h2, smul_add]
  have htri := norm_add_le (T⁻¹ • ∫ t in (0 : ℝ)..T, (f t x - fbar x))
    (T⁻¹ • ∫ t in (0 : ℝ)..T, (g t x - gbar x))
  linarith [htri, h₁ T (le_trans (le_max_left _ _) hT) x hx,
    h₂ T (le_trans (le_max_right _ _) hT) x hx]

/-- Closure of `ODE.HasTimeAverage` under multiplication by a bounded spatial scalar factor. -/
theorem HasTimeAverage.smul {f : ℝ → E → E} {fbar : E → E} {D : Set E}
    (hf : HasTimeAverage f fbar D) {a : E → ℝ} {C : ℝ} (ha : ∀ x ∈ D, |a x| ≤ C) :
    HasTimeAverage (fun t x ↦ a x • f t x) (fun x ↦ a x • fbar x) D := by
  intro ε hε
  by_cases hC : C ≤ 0
  · refine ⟨1, one_pos, fun T _ x hx ↦ ?_⟩
    simp [abs_nonpos_iff.mp ((ha x hx).trans hC), hε.le]
  · have hC_pos : 0 < C := lt_of_not_ge hC
    obtain ⟨T₀, hT₀, h⟩ := hf (ε / C) (div_pos hε hC_pos)
    refine ⟨T₀, hT₀, fun T hT x hx ↦ ?_⟩
    have heq : (fun t ↦ a x • f t x - a x • fbar x) = fun t ↦ a x • (f t x - fbar x) := by
      ext t; rw [smul_sub]
    rw [heq, intervalIntegral.integral_smul, smul_comm, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (ha x hx) (h T hT x hx) (norm_nonneg _) hC_pos.le).trans_eq
      (mul_div_cancel₀ ε hC_pos.ne')

/-- Closure of `ODE.HasTimeAverage` under constant scalar multiplication. -/
theorem HasTimeAverage.const_smul {f : ℝ → E → E} {fbar : E → E} {D : Set E}
    (hf : HasTimeAverage f fbar D) (c : ℝ) :
    HasTimeAverage (fun t x ↦ c • f t x) (fun x ↦ c • fbar x) D :=
  hf.smul (a := fun _ ↦ c) (C := |c|) (fun _ _ ↦ le_rfl)

/-- A uniform finite-horizon residual integral bound: `‖∫₀ᵗ (f s x - fbar x) ds‖ ≤ R` for all
`x ∈ D` and `t ∈ [0, T]`. -/
def HasAveragingResidualBound (f : ℝ → E → E) (fbar : E → E) (D : Set E) (T R : ℝ) : Prop :=
  ∀ x ∈ D, ∀ t ∈ Set.Icc 0 T, ‖∫ s in (0 : ℝ)..t, (f s x - fbar x)‖ ≤ R

/-- Definitional unfolding of `ODE.HasAveragingResidualBound`. -/
theorem hasAveragingResidualBound_def (f : ℝ → E → E) (fbar : E → E) (D : Set E) (T R : ℝ) :
    HasAveragingResidualBound f fbar D T R =
      ∀ x ∈ D, ∀ t ∈ Set.Icc 0 T, ‖∫ s in (0 : ℝ)..t, (f s x - fbar x)‖ ≤ R :=
  rfl

/-- Characterization of `ODE.HasAveragingResidualBound`. -/
@[grind =]
theorem hasAveragingResidualBound_iff (f : ℝ → E → E) (fbar : E → E) (D : Set E) (T R : ℝ) :
    HasAveragingResidualBound f fbar D T R ↔
      ∀ x ∈ D, ∀ t ∈ Set.Icc 0 T, ‖∫ s in (0 : ℝ)..t, (f s x - fbar x)‖ ≤ R :=
  Iff.rfl

/-- Any residual bound holds trivially on the empty domain. -/
@[simp]
theorem hasAveragingResidualBound_empty (f : ℝ → E → E) (fbar : E → E) (T R : ℝ) :
    HasAveragingResidualBound f fbar (∅ : Set E) T R :=
  fun _ hx ↦ False.elim hx

/-- A time-independent vector field satisfies any nonnegative residual bound against itself. -/
theorem hasAveragingResidualBound_self (fbar : E → E) (D : Set E) (T : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    HasAveragingResidualBound (fun _ ↦ fbar) fbar D T R :=
  fun _ _ _ _ ↦ by simpa using hR

/-- Domain monotonicity for `ODE.HasAveragingResidualBound`. -/
theorem HasAveragingResidualBound.mono_domain {f : ℝ → E → E} {fbar : E → E} {D D' : Set E}
    {T R : ℝ} (h : HasAveragingResidualBound f fbar D T R) (hD' : D' ⊆ D) :
    HasAveragingResidualBound f fbar D' T R :=
  fun x hx ↦ h x (hD' hx)

/-- Horizon monotonicity for `ODE.HasAveragingResidualBound`. -/
theorem HasAveragingResidualBound.mono_time {f : ℝ → E → E} {fbar : E → E} {D : Set E}
    {T T' R : ℝ} (h : HasAveragingResidualBound f fbar D T R) (hT : T' ≤ T) :
    HasAveragingResidualBound f fbar D T' R :=
  fun x hx t ht ↦ h x hx t (Set.Icc_subset_Icc_right hT ht)

/-- Bound monotonicity for `ODE.HasAveragingResidualBound`. -/
theorem HasAveragingResidualBound.mono_bound {f : ℝ → E → E} {fbar : E → E} {D : Set E}
    {T R R' : ℝ} (h : HasAveragingResidualBound f fbar D T R) (hR : R ≤ R') :
    HasAveragingResidualBound f fbar D T R' :=
  fun x hx t ht ↦ (h x hx t ht).trans hR

/-- Triangle inequality for residual bounds on interval-integrable vector fields. -/
theorem HasAveragingResidualBound.add {f g : ℝ → E → E} {fbar gbar : E → E} {D : Set E}
    {T R₁ R₂ : ℝ} (hf : HasAveragingResidualBound f fbar D T R₁)
    (hg : HasAveragingResidualBound g gbar D T R₂)
    (hf_int : ∀ x ∈ D, ∀ t ∈ Set.Icc 0 T, IntervalIntegrable (fun s ↦ f s x) volume 0 t)
    (hg_int : ∀ x ∈ D, ∀ t ∈ Set.Icc 0 T, IntervalIntegrable (fun s ↦ g s x) volume 0 t) :
    HasAveragingResidualBound (fun s x ↦ f s x + g s x) (fun x ↦ fbar x + gbar x)
      D T (R₁ + R₂) := by
  intro x hx t ht
  have h1 : IntervalIntegrable (fun s ↦ f s x - fbar x) volume 0 t :=
    (hf_int x hx t ht).sub intervalIntegrable_const
  have h2 : IntervalIntegrable (fun s ↦ g s x - gbar x) volume 0 t :=
    (hg_int x hx t ht).sub intervalIntegrable_const
  have heq : (fun s ↦ (f s x + g s x) - (fbar x + gbar x)) =
      (fun s ↦ (f s x - fbar x) + (g s x - gbar x)) := by ext s; abel
  rw [heq, intervalIntegral.integral_add h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf x hx t ht) (hg x hx t ht))

/-- Scaling property for `ODE.HasAveragingResidualBound`. -/
theorem HasAveragingResidualBound.smul {f : ℝ → E → E} {fbar : E → E} {D : Set E}
    {T R : ℝ} (hf : HasAveragingResidualBound f fbar D T R) (c : ℝ) :
    HasAveragingResidualBound (fun s x ↦ c • f s x) (fun x ↦ c • fbar x) D T (|c| * R) := by
  intro x hx t ht
  have heq : (fun s ↦ c • f s x - c • fbar x) = fun s ↦ c • (f s x - fbar x) := by
    ext s; rw [smul_sub]
  rw [heq, intervalIntegral.integral_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf x hx t ht) (abs_nonneg c)

/-- A horizon-independent residual bound implies `ODE.HasTimeAverage`. -/
theorem HasTimeAverage.of_residualBound_const {f : ℝ → E → E} {fbar : E → E} {D : Set E} {R : ℝ}
    (h : ∀ T > 0, HasAveragingResidualBound f fbar D T R) : HasTimeAverage f fbar D := by
  intro ε hε
  refine ⟨max 1 ((|R| + 1) / ε), lt_max_of_lt_left one_pos, fun T hT x hx ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hT)
  have hT_div : (|R| + 1) / ε ≤ T := (le_max_right _ _).trans hT
  have hres := h T hT_pos x hx T ⟨hT_pos.le, le_rfl⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT_pos)]
  calc
    T⁻¹ * ‖∫ t in (0 : ℝ)..T, (f t x - fbar x)‖ ≤ T⁻¹ * R :=
      mul_le_mul_of_nonneg_left hres (inv_nonneg.mpr hT_pos.le)
    _ ≤ T⁻¹ * (|R| + 1) := by gcongr; linarith [le_abs_self R]
    _ = (|R| + 1) / T := by rw [inv_mul_eq_div]
    _ ≤ ε := (div_le_iff₀ hT_pos).mpr (by rwa [div_le_iff₀ hε, mul_comm] at hT_div)

end TimeAverage

section OscillatoryTrig

/-- Uniform oscillatory bound `|∫ₐᵇ cos (ω * s) ds| ≤ 2 / |ω|` for `ω ≠ 0`. -/
theorem abs_integral_cos_mul_le {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    |∫ s in a..b, Real.cos (ω * s)| ≤ 2 / |ω| := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ Real.sin (ω * t) / ω) (Real.cos (ω * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t ↦ ω * t) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    simpa [Function.comp_def, mul_div_cancel_right₀ _ hω] using
      ((Real.hasDerivAt_sin (ω * s)).comp s h1).div_const ω
  have hint : IntervalIntegrable (fun s ↦ Real.cos (ω * s)) volume a b :=
    (by fun_prop : Continuous fun s ↦ Real.cos (ω * s)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (ω * b), Real.abs_sin_le_one (ω * a)])

/-- Uniform oscillatory bound `|∫ₐᵇ sin (ω * s) ds| ≤ 2 / |ω|` for `ω ≠ 0`. -/
theorem abs_integral_sin_mul_le {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    |∫ s in a..b, Real.sin (ω * s)| ≤ 2 / |ω| := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ (-Real.cos (ω * t)) / ω) (Real.sin (ω * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t ↦ ω * t) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    simpa [Function.comp_def, mul_div_cancel_right₀ _ hω] using
      (((Real.hasDerivAt_cos (ω * s)).comp s h1).neg).div_const ω
  have hint : IntervalIntegrable (fun s ↦ Real.sin (ω * s)) volume a b :=
    (by fun_prop : Continuous fun s ↦ Real.sin (ω * s)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  have htri := (abs_sub _ _).trans_eq (by simp only [abs_neg] :
    |-Real.cos (ω * b)| + |-Real.cos (ω * a)| = |Real.cos (ω * b)| + |Real.cos (ω * a)|)
  exact htri.trans (by linarith [Real.abs_cos_le_one (ω * b), Real.abs_cos_le_one (ω * a)])

/-- For `ω ≠ 0`, `cos (ω * t)` has uniform time average `0` on `ℝ`. -/
theorem hasTimeAverage_cos_mul_real {ω : ℝ} (hω : ω ≠ 0) (D : Set ℝ) :
    HasTimeAverage (fun t _ ↦ Real.cos (ω * t)) 0 D :=
  HasTimeAverage.of_residualBound_const (R := 2 / |ω|) fun _ _ _ _ t _ ↦ by
    simpa using abs_integral_cos_mul_le hω 0 t

/-- For `ω ≠ 0`, `sin (ω * t)` has uniform time average `0` on `ℝ`. -/
theorem hasTimeAverage_sin_mul_real {ω : ℝ} (hω : ω ≠ 0) (D : Set ℝ) :
    HasTimeAverage (fun t _ ↦ Real.sin (ω * t)) 0 D :=
  HasTimeAverage.of_residualBound_const (R := 2 / |ω|) fun _ _ _ _ t _ ↦ by
    simpa using abs_integral_sin_mul_le hω 0 t

/-- Oscillatory bound `|∫ₐᵇ (cos (ω * s) ^ 2 - 1 / 2) ds| ≤ 1 / (2 * |ω|)` for `ω ≠ 0`. -/
theorem abs_integral_cos_mul_sq_sub_le {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    |∫ s in a..b, (Real.cos (ω * s) ^ 2 - 1 / 2)| ≤ 1 / (2 * |ω|) := by
  have heq : (fun s ↦ Real.cos (ω * s) ^ 2 - 1 / 2) =
      fun s ↦ (1 / 2 : ℝ) * Real.cos ((2 * ω) * s) := by
    ext s; rw [show (2 * ω) * s = 2 * (ω * s) by ring, Real.cos_two_mul]; ring
  rw [heq, intervalIntegral.integral_const_mul, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (abs_integral_cos_mul_le (mul_ne_zero two_ne_zero hω) a b) (by positivity)).trans_eq ?_
  rw [abs_mul, abs_of_pos two_pos]; field_simp

/-- Oscillatory bound `|∫ₐᵇ (sin (ω * s) ^ 2 - 1 / 2) ds| ≤ 1 / (2 * |ω|)` for `ω ≠ 0`. -/
theorem abs_integral_sin_mul_sq_sub_le {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    |∫ s in a..b, (Real.sin (ω * s) ^ 2 - 1 / 2)| ≤ 1 / (2 * |ω|) := by
  have heq : (fun s ↦ Real.sin (ω * s) ^ 2 - 1 / 2) =
      fun s ↦ (-(1 / 2 : ℝ)) * Real.cos ((2 * ω) * s) := by
    ext s; have h := Real.cos_two_mul (ω * s); have hcs := Real.sin_sq_add_cos_sq (ω * s)
    rw [show (2 * ω) * s = 2 * (ω * s) by ring, h]; linarith
  rw [heq, intervalIntegral.integral_const_mul, abs_mul, abs_neg, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (abs_integral_cos_mul_le (mul_ne_zero two_ne_zero hω) a b) (by positivity)).trans_eq ?_
  rw [abs_mul, abs_of_pos two_pos]; field_simp

/-- Oscillatory bound `|∫ₐᵇ sin (ω * s) * cos (ω * s) ds| ≤ 1 / |ω|` for `ω ≠ 0`. -/
theorem abs_integral_sin_mul_cos_mul_le {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    |∫ s in a..b, Real.sin (ω * s) * Real.cos (ω * s)| ≤ 1 / |ω| := by
  have heq : (fun s ↦ Real.sin (ω * s) * Real.cos (ω * s)) =
      fun s ↦ (1 / 2 : ℝ) * Real.sin ((2 * ω) * s) := by
    ext s; rw [show (2 * ω) * s = 2 * (ω * s) by ring, Real.sin_two_mul]; ring
  rw [heq, intervalIntegral.integral_const_mul, abs_mul, abs_of_pos (by positivity)]
  calc
    (1 / 2 : ℝ) * |∫ s in a..b, Real.sin ((2 * ω) * s)| ≤ (1 / 2 : ℝ) * (2 / |2 * ω|) :=
      mul_le_mul_of_nonneg_left (abs_integral_sin_mul_le (mul_ne_zero two_ne_zero hω) a b)
        (by positivity)
    _ = 1 / (2 * |ω|) := by rw [abs_mul, abs_of_pos two_pos]; field_simp
    _ ≤ 1 / |ω| := by have hpos : 0 < |ω| := abs_pos.mpr hω; gcongr; linarith

/-- Banach-space oscillatory integral bound for `cos (ω * s) • v`. -/
theorem norm_integral_cos_mul_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) (v : E) :
    ‖∫ s in a..b, Real.cos (ω * s) • v‖ ≤ (2 / |ω|) * ‖v‖ := by
  rw [intervalIntegral.integral_smul_const, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_integral_cos_mul_le hω a b) (norm_nonneg v)

/-- Banach-space oscillatory integral bound for `sin (ω * s) • v`. -/
theorem norm_integral_sin_mul_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) (v : E) :
    ‖∫ s in a..b, Real.sin (ω * s) • v‖ ≤ (2 / |ω|) * ‖v‖ := by
  rw [intervalIntegral.integral_smul_const, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_integral_sin_mul_le hω a b) (norm_nonneg v)

end OscillatoryTrig

section AveragingTheorem

private theorem continuousOn_comp_right {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} {D : Set E} {K : ℝ≥0} {x : ℝ → E} {I : Set ℝ}
    (hx_cont : ContinuousOn x I) (hx_mem : ∀ t ∈ I, x t ∈ D)
    (hf_cont : ∀ u ∈ D, ContinuousOn (fun t ↦ f t u) I)
    (hf_lip : ∀ t ∈ I, LipschitzOnWith K (f t) D) :
    ContinuousOn (fun t ↦ f t (x t)) I := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ :=
    Metric.continuousOn_iff.mp (hf_cont (x s₀) (hx_mem s₀ hs₀)) s₀ hs₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ :=
    Metric.continuousOn_iff.mp hx_cont s₀ hs₀ ((ε / 2) / ((K : ℝ) + 1))
      (div_pos (half_pos hε) (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  have hK_lt : (K : ℝ) * ((ε / 2) / ((K : ℝ) + 1)) < ε / 2 := by
    calc
      (K : ℝ) * ((ε / 2) / ((K : ℝ) + 1)) < ((K : ℝ) + 1) * ((ε / 2) / ((K : ℝ) + 1)) := by
        gcongr; exact lt_add_one (K : ℝ)
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) (by positivity)
  have hfirst : dist (f s (x s)) (f s (x s₀)) < ε / 2 := by
    calc
      dist (f s (x s)) (f s (x s₀)) ≤ (K : ℝ) * dist (x s) (x s₀) :=
        (hf_lip s hs).dist_le_mul (x s) (hx_mem s hs) (x s₀) (hx_mem s₀ hs₀)
      _ ≤ (K : ℝ) * ((ε / 2) / ((K : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (h2 s hs (lt_of_lt_of_le hdist (min_le_right _ _))).le
          K.coe_nonneg
      _ < ε / 2 := hK_lt
  calc
    dist (f s (x s)) (f s₀ (x s₀))
      ≤ dist (f s (x s)) (f s (x s₀)) + dist (f s (x s₀)) (f s₀ (x s₀)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfirst (h1 s hs (lt_of_lt_of_le hdist (min_le_left _ _)))
    _ = ε := add_halves ε

private theorem sub_eq_smul_integral_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x g : ℝ → E} {p T a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (p • g t) (Set.Ici t) t)
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) :
    x b - x a = p • ∫ s in a..b, g s := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha hb
  have hx_uIcc : ContinuousOn x (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]; exact hx_cont.mono hsub
  have hderiv_Ioo : ∀ t ∈ Set.Ioo (min a b) (max a b),
      HasDerivWithinAt x (p • g t) (Set.Ioi t) t := by
    rw [min_eq_left hab, max_eq_right hab]
    exact fun t ht ↦ (hx_deriv t ⟨ha.trans ht.1.le, ht.2.trans_le hb⟩).mono Set.Ioi_subset_Ici_self
  have hint_pg : IntervalIntegrable (fun s ↦ p • g s) volume a b :=
    ((hg_cont.mono hsub).intervalIntegrable_of_Icc hab).smul p
  rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right hx_uIcc hderiv_Ioo hint_pg,
    intervalIntegral.integral_smul]

/-- `N`-subinterval partition error estimate comparing a slow-time trajectory `x' = p • f(t, x)`
to the averaged trajectory `y' = p • fbar(y)` over `[0, L / p]`. -/
theorem norm_sub_le_of_averaging_partition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {fbar : E → E} {D : Set E} {K : ℝ≥0} {p L M R : ℝ}
    {x y : ℝ → E} {N : ℕ}
    (hp : 0 < p) (hL : 0 ≤ L) (hN : 1 ≤ N) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hx_cont : ContinuousOn x (Set.Icc 0 (L / p)))
    (hx_mem : ∀ t ∈ Set.Icc 0 (L / p), x t ∈ D)
    (hx_deriv : ∀ t ∈ Set.Ico 0 (L / p), HasDerivWithinAt x (p • f t (x t)) (Set.Ici t) t)
    (hy_cont : ContinuousOn y (Set.Icc 0 (L / p)))
    (hy_mem : ∀ t ∈ Set.Icc 0 (L / p), y t ∈ D)
    (hy_deriv : ∀ t ∈ Set.Ico 0 (L / p), HasDerivWithinAt y (p • fbar (y t)) (Set.Ici t) t)
    (hf_cont : ∀ u ∈ D, ContinuousOn (fun t ↦ f t u) (Set.Icc 0 (L / p)))
    (hf_bound : ∀ t ∈ Set.Icc 0 (L / p), ∀ u ∈ D, ‖f t u‖ ≤ M)
    (hf_lip : ∀ t ∈ Set.Icc 0 (L / p), LipschitzOnWith K (f t) D)
    (hfbar_lip : LipschitzOnWith K fbar D)
    (hres : HasAveragingResidualBound f fbar D (L / p) R) :
    ∀ t ∈ Set.Icc 0 (L / p),
      ‖x t - y t‖ ≤
        (‖x 0 - y 0‖ + 2 * (K : ℝ) * M * L ^ 2 / N + 2 * N * (p * R)) *
          Real.exp ((K : ℝ) * L) := by
  let T : ℝ := L / p
  have hfx_cont : ContinuousOn (fun s ↦ f s (x s)) (Set.Icc 0 T) :=
    continuousOn_comp_right hx_cont hx_mem hf_cont hf_lip
  have hfxbar_cont : ContinuousOn (fun s ↦ fbar (x s)) (Set.Icc 0 T) :=
    hfbar_lip.continuousOn.comp hx_cont hx_mem
  have hfybar_cont : ContinuousOn (fun s ↦ fbar (y s)) (Set.Icc 0 T) :=
    hfbar_lip.continuousOn.comp hy_cont hy_mem
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hosc_bound : ∀ τ ∈ Set.Icc 0 T,
      ‖p • ∫ s in (0 : ℝ)..τ, (f s (x s) - fbar (x s))‖ ≤
        2 * (K : ℝ) * M * L ^ 2 / N + 2 * N * (p * R) := by
    intro τ hτ
    let tk : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ) * τ
    have htk_mem : ∀ k ≤ N, tk k ∈ Set.Icc 0 T := fun k hk ↦
      ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg k) hN_pos.le) hτ.1,
        ((mul_le_mul_of_nonneg_right ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hk))
          hτ.1).trans_eq (one_mul τ)).trans hτ.2⟩
    have htk_mono : ∀ k : ℕ, tk k ≤ tk (k + 1) := fun k ↦
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hN_pos.le) hτ.1
    have htk_diff : ∀ k : ℕ, tk (k + 1) - tk k = τ / N := fun k ↦ by
      simp only [tk, Nat.cast_add, Nat.cast_one]; ring
    let g : ℝ → E := fun s ↦ f s (x s) - fbar (x s)
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := hfx_cont.sub hfxbar_cont
    have hsplit : ∑ k ∈ Finset.range N, ∫ s in tk k..tk (k + 1), g s =
        ∫ s in (0 : ℝ)..τ, g s := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := tk) (n := N)
        (μ := volume) (f := g) fun k hk ↦
          (hg_cont.mono (Set.Icc_subset_Icc (htk_mem k hk.le).1
            (htk_mem (k + 1) hk).2)).intervalIntegrable_of_Icc (htk_mono k)
      simpa [tk, div_self hN_pos.ne'] using hsum
    have hsubint_bound : ∀ k ∈ Finset.range N,
        ‖∫ s in tk k..tk (k + 1), g s‖ ≤ 2 * (K : ℝ) * p * M * (τ / N) ^ 2 + 2 * R := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      have htk_le : tk k ≤ tk (k + 1) := htk_mono k
      have hk_mem : tk k ∈ Set.Icc 0 T := htk_mem k hk_lt.le
      have hk1_mem : tk (k + 1) ∈ Set.Icc 0 T := htk_mem (k + 1) hk_lt
      let z : E := x (tk k)
      have hz_mem : z ∈ D := hx_mem (tk k) hk_mem
      have hz_cont : ContinuousOn (fun s ↦ f s z) (Set.Icc 0 T) := hf_cont z hz_mem
      have hsub_Icc : Set.Icc (tk k) (tk (k + 1)) ⊆ Set.Icc 0 T :=
        Set.Icc_subset_Icc hk_mem.1 hk1_mem.2
      have h1_int : IntervalIntegrable (fun s ↦ f s (x s) - f s z) volume (tk k) (tk (k + 1)) :=
        ((hfx_cont.sub hz_cont).mono hsub_Icc).intervalIntegrable_of_Icc htk_le
      have h2_int : IntervalIntegrable (fun s ↦ f s z - fbar z) volume (tk k) (tk (k + 1)) :=
        ((hz_cont.sub continuousOn_const).mono hsub_Icc).intervalIntegrable_of_Icc htk_le
      have h3_int : IntervalIntegrable (fun s ↦ fbar z - fbar (x s)) volume (tk k) (tk (k + 1)) :=
        ((continuousOn_const.sub hfxbar_cont).mono hsub_Icc).intervalIntegrable_of_Icc htk_le
      have hdecomp : (fun s ↦ g s) =
          fun s ↦ ((f s (x s) - f s z) + (f s z - fbar z)) + (fbar z - fbar (x s)) := by
        ext s; simp only [g]; abel
      have hint_eq : ∫ s in tk k..tk (k + 1), g s =
          (∫ s in tk k..tk (k + 1), (f s (x s) - f s z)) +
            (∫ s in tk k..tk (k + 1), (f s z - fbar z)) +
            (∫ s in tk k..tk (k + 1), (fbar z - fbar (x s))) := by
        rw [hdecomp, intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
          intervalIntegral.integral_add h1_int h2_int]
      have hx_inc : ∀ s ∈ Set.Icc (tk k) (tk (k + 1)), ‖x s - z‖ ≤ p * M * (τ / N) := by
        intro s hs
        have hsub_xs : x s - z = p • ∫ u in tk k..s, f u (x u) :=
          sub_eq_smul_integral_of_deriv hk_mem.1 hs.1 (hsub_Icc hs).2 hx_cont hx_deriv hfx_cont
        rw [hsub_xs, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
        have hint_norm : ‖∫ u in tk k..s, f u (x u)‖ ≤ M * |s - tk k| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
          rw [Set.uIoc_of_le hs.1] at hu
          have hu_mem : u ∈ Set.Icc 0 T :=
            ⟨hk_mem.1.trans hu.1.le, (hu.2.trans hs.2).trans hk1_mem.2⟩
          exact hf_bound u hu_mem (x u) (hx_mem u hu_mem)
        have hdist : |s - tk k| ≤ τ / N := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1), ← htk_diff k]; linarith [hs.2]
        calc
          p * ‖∫ u in tk k..s, f u (x u)‖ ≤ p * (M * |s - tk k|) :=
            mul_le_mul_of_nonneg_left hint_norm hp.le
          _ ≤ p * (M * (τ / N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hM) hp.le
          _ = p * M * (τ / N) := by ring
      have hI1 : ‖∫ s in tk k..tk (k + 1), (f s (x s) - f s z)‖ ≤
          (K : ℝ) * p * M * (τ / N) ^ 2 := by
        have hbound : ∀ s ∈ Set.uIoc (tk k) (tk (k + 1)),
            ‖f s (x s) - f s z‖ ≤ (K : ℝ) * (p * M * (τ / N)) := fun s hs ↦ by
          rw [Set.uIoc_of_le htk_le] at hs
          have hs_Icc : s ∈ Set.Icc (tk k) (tk (k + 1)) := ⟨hs.1.le, hs.2⟩
          have hs_mem : s ∈ Set.Icc 0 T := hsub_Icc hs_Icc
          calc
            ‖f s (x s) - f s z‖ = dist (f s (x s)) (f s z) := (dist_eq_norm _ _).symm
            _ ≤ (K : ℝ) * dist (x s) z :=
                (hf_lip s hs_mem).dist_le_mul (x s) (hx_mem s hs_mem) z hz_mem
            _ = (K : ℝ) * ‖x s - z‖ := by rw [dist_eq_norm]
            _ ≤ (K : ℝ) * (p * M * (τ / N)) :=
                mul_le_mul_of_nonneg_left (hx_inc s hs_Icc) K.coe_nonneg
        exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq <| by
          rw [htk_diff k, abs_of_nonneg (div_nonneg hτ.1 hN_pos.le)]; ring
      have hI3 : ‖∫ s in tk k..tk (k + 1), (fbar z - fbar (x s))‖ ≤
          (K : ℝ) * p * M * (τ / N) ^ 2 := by
        have hbound : ∀ s ∈ Set.uIoc (tk k) (tk (k + 1)),
            ‖fbar z - fbar (x s)‖ ≤ (K : ℝ) * (p * M * (τ / N)) := fun s hs ↦ by
          rw [Set.uIoc_of_le htk_le] at hs
          have hs_Icc : s ∈ Set.Icc (tk k) (tk (k + 1)) := ⟨hs.1.le, hs.2⟩
          calc
            ‖fbar z - fbar (x s)‖ = dist (fbar z) (fbar (x s)) := (dist_eq_norm _ _).symm
            _ ≤ (K : ℝ) * dist z (x s) :=
                hfbar_lip.dist_le_mul z hz_mem (x s) (hx_mem s (hsub_Icc hs_Icc))
            _ = (K : ℝ) * ‖x s - z‖ := by rw [dist_comm, dist_eq_norm]
            _ ≤ (K : ℝ) * (p * M * (τ / N)) :=
                mul_le_mul_of_nonneg_left (hx_inc s hs_Icc) K.coe_nonneg
        exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq <| by
          rw [htk_diff k, abs_of_nonneg (div_nonneg hτ.1 hN_pos.le)]; ring
      have hI2 : ‖∫ s in tk k..tk (k + 1), (f s z - fbar z)‖ ≤ 2 * R := by
        have h0k_int : IntervalIntegrable (fun s ↦ f s z - fbar z) volume 0 (tk k) :=
          ((hz_cont.sub continuousOn_const).mono
            (Set.Icc_subset_Icc le_rfl hk_mem.2)).intervalIntegrable_of_Icc hk_mem.1
        rw [eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h0k_int h2_int)]
        exact (norm_sub_le _ _).trans <| by
          linarith [hres z hz_mem (tk (k + 1)) hk1_mem, hres z hz_mem (tk k) hk_mem]
      rw [hint_eq]
      have htri := (norm_add_le _ _).trans (add_le_add
        (norm_add_le (∫ s in tk k..tk (k + 1), (f s (x s) - f s z))
          (∫ s in tk k..tk (k + 1), (f s z - fbar z)))
        (le_refl ‖∫ s in tk k..tk (k + 1), (fbar z - fbar (x s))‖))
      linarith [htri, hI1, hI2, hI3]
    have hsum_norm : ‖∫ s in (0 : ℝ)..τ, g s‖ ≤
        (N : ℝ) * (2 * (K : ℝ) * p * M * (τ / N) ^ 2 + 2 * R) := by
      rw [← hsplit]
      calc
        ‖∑ k ∈ Finset.range N, ∫ s in tk k..tk (k + 1), g s‖
          ≤ ∑ k ∈ Finset.range N, ‖∫ s in tk k..tk (k + 1), g s‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, (2 * (K : ℝ) * p * M * (τ / N) ^ 2 + 2 * R) :=
            Finset.sum_le_sum hsubint_bound
        _ = (N : ℝ) * (2 * (K : ℝ) * p * M * (τ / N) ^ 2 + 2 * R) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpτ : p * τ ≤ L :=
      (mul_le_mul_of_nonneg_left hτ.2 hp.le).trans_eq (mul_div_cancel₀ L hp.ne')
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    calc
      p * ‖∫ s in (0 : ℝ)..τ, g s‖
        ≤ p * ((N : ℝ) * (2 * (K : ℝ) * p * M * (τ / N) ^ 2 + 2 * R)) :=
          mul_le_mul_of_nonneg_left hsum_norm hp.le
      _ = 2 * (K : ℝ) * M * (p * τ) ^ 2 / N + 2 * N * (p * R) := by field_simp
      _ ≤ 2 * (K : ℝ) * M * L ^ 2 / N + 2 * N * (p * R) := by
          have hsq : (p * τ) ^ 2 ≤ L ^ 2 := by nlinarith [mul_nonneg hp.le hτ.1]
          gcongr
  let c : ℝ := ‖x 0 - y 0‖ + 2 * (K : ℝ) * M * L ^ 2 / N + 2 * N * (p * R)
  have hgron : ∀ τ ∈ Set.Icc 0 T,
      ‖x τ - y τ‖ ≤ c + (p * (K : ℝ)) * ∫ s in (0 : ℝ)..τ, ‖x s - y s‖ := by
    intro τ hτ
    have hsubτ : Set.Icc 0 τ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl hτ.2
    have hx_sub : x τ - x 0 = p • ∫ s in (0 : ℝ)..τ, f s (x s) :=
      sub_eq_smul_integral_of_deriv le_rfl hτ.1 hτ.2 hx_cont hx_deriv hfx_cont
    have hy_sub : y τ - y 0 = p • ∫ s in (0 : ℝ)..τ, fbar (y s) :=
      sub_eq_smul_integral_of_deriv le_rfl hτ.1 hτ.2 hy_cont hy_deriv hfybar_cont
    have h1_int : IntervalIntegrable (fun s ↦ f s (x s) - fbar (x s)) volume 0 τ :=
      ((hfx_cont.sub hfxbar_cont).mono hsubτ).intervalIntegrable_of_Icc hτ.1
    have h2_int : IntervalIntegrable (fun s ↦ fbar (x s) - fbar (y s)) volume 0 τ :=
      ((hfxbar_cont.sub hfybar_cont).mono hsubτ).intervalIntegrable_of_Icc hτ.1
    have hdiff_int : (∫ s in (0 : ℝ)..τ, f s (x s)) - (∫ s in (0 : ℝ)..τ, fbar (y s)) =
        (∫ s in (0 : ℝ)..τ, (f s (x s) - fbar (x s))) +
          (∫ s in (0 : ℝ)..τ, (fbar (x s) - fbar (y s))) := by
      have hf_int : IntervalIntegrable (fun s ↦ f s (x s)) volume 0 τ :=
        (hfx_cont.mono hsubτ).intervalIntegrable_of_Icc hτ.1
      have hfy_int : IntervalIntegrable (fun s ↦ fbar (y s)) volume 0 τ :=
        (hfybar_cont.mono hsubτ).intervalIntegrable_of_Icc hτ.1
      rw [← intervalIntegral.integral_sub hf_int hfy_int,
        ← intervalIntegral.integral_add h1_int h2_int]
      congr 1; ext s; abel
    have heq_xy : x τ - y τ = (x 0 - y 0) + (p • ∫ s in (0 : ℝ)..τ, (f s (x s) - fbar (x s))) +
        (p • ∫ s in (0 : ℝ)..τ, (fbar (x s) - fbar (y s))) := by
      calc
        x τ - y τ = (x 0 - y 0) + ((x τ - x 0) - (y τ - y 0)) := by abel
        _ = (x 0 - y 0) + p • ((∫ s in (0 : ℝ)..τ, f s (x s)) -
              ∫ s in (0 : ℝ)..τ, fbar (y s)) := by rw [hx_sub, hy_sub, ← smul_sub]
        _ = (x 0 - y 0) + (p • ∫ s in (0 : ℝ)..τ, (f s (x s) - fbar (x s))) +
              (p • ∫ s in (0 : ℝ)..τ, (fbar (x s) - fbar (y s))) := by
            rw [hdiff_int, smul_add, add_assoc]
    have hlip_int : ‖∫ s in (0 : ℝ)..τ, (fbar (x s) - fbar (y s))‖ ≤
        (K : ℝ) * ∫ s in (0 : ℝ)..τ, ‖x s - y s‖ := by
      have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun s ↦ fbar (x s) - fbar (y s)) hτ.1
      have hmono : ∫ s in (0 : ℝ)..τ, ‖fbar (x s) - fbar (y s)‖ ≤
          ∫ s in (0 : ℝ)..τ, (K : ℝ) * ‖x s - y s‖ := by
        refine intervalIntegral.integral_mono_on hτ.1 h2_int.norm ?_ fun s hs ↦ ?_
        · exact ((ContinuousOn.mul continuousOn_const ((hx_cont.sub hy_cont).norm)).mono
            hsubτ).intervalIntegrable_of_Icc hτ.1
        · have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact hfbar_lip.dist_le_mul (x s) (hx_mem s hs_mem) (y s) (hy_mem s hs_mem)
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hnorm_le.trans hmono
    have hlast : ‖p • ∫ s in (0 : ℝ)..τ, (fbar (x s) - fbar (y s))‖ ≤
        p * ((K : ℝ) * ∫ s in (0 : ℝ)..τ, ‖x s - y s‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left hlip_int hp.le
    rw [heq_xy]
    have htri := (norm_add_le _ _).trans (add_le_add
      (norm_add_le (x 0 - y 0) (p • ∫ s in (0 : ℝ)..τ, (f s (x s) - fbar (x s))))
      (le_refl ‖p • ∫ s in (0 : ℝ)..τ, (fbar (x s) - fbar (y s))‖))
    have hosc := hosc_bound τ hτ
    calc
      ‖(x 0 - y 0) + (p • ∫ s in (0 : ℝ)..τ, (f s (x s) - fbar (x s))) +
          (p • ∫ s in (0 : ℝ)..τ, (fbar (x s) - fbar (y s)))‖
        ≤ (‖x 0 - y 0‖ + (2 * (K : ℝ) * M * L ^ 2 / N + 2 * N * (p * R))) +
            p * ((K : ℝ) * ∫ s in (0 : ℝ)..τ, ‖x s - y s‖) := by linarith
      _ = c + (p * (K : ℝ)) * ∫ s in (0 : ℝ)..τ, ‖x s - y s‖ := by simp only [c]; ring
  intro t ht
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral
    (hx_cont.sub hy_cont).norm.integrableOn_Icc
    (mul_nonneg hp.le K.coe_nonneg)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hgron))
    ht (hgron t ht)
  have hc_nonneg : 0 ≤ c := by positivity
  have hexp : (p * (K : ℝ)) * (t - 0) ≤ (K : ℝ) * L := by
    have hpt : p * t ≤ L :=
      (mul_le_mul_of_nonneg_left ht.2 hp.le).trans_eq (mul_div_cancel₀ L hp.ne')
    calc
      (p * (K : ℝ)) * (t - 0) = (K : ℝ) * (p * t) := by ring
      _ ≤ (K : ℝ) * L := mul_le_mul_of_nonneg_left hpt K.coe_nonneg
  exact hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hc_nonneg)

/-- Bogolyubov–KBM first-order averaging theorem on a real Banach space (`O(√(p R))` bound). -/
theorem norm_sub_le_of_averaging_sqrt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {fbar : E → E} {D : Set E} {K : ℝ≥0} {p L M R : ℝ}
    {x y : ℝ → E}
    (hp : 0 < p) (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hx_cont : ContinuousOn x (Set.Icc 0 (L / p)))
    (hx_mem : ∀ t ∈ Set.Icc 0 (L / p), x t ∈ D)
    (hx_deriv : ∀ t ∈ Set.Ico 0 (L / p), HasDerivWithinAt x (p • f t (x t)) (Set.Ici t) t)
    (hy_cont : ContinuousOn y (Set.Icc 0 (L / p)))
    (hy_mem : ∀ t ∈ Set.Icc 0 (L / p), y t ∈ D)
    (hy_deriv : ∀ t ∈ Set.Ico 0 (L / p), HasDerivWithinAt y (p • fbar (y t)) (Set.Ici t) t)
    (hf_cont : ∀ u ∈ D, ContinuousOn (fun t ↦ f t u) (Set.Icc 0 (L / p)))
    (hf_bound : ∀ t ∈ Set.Icc 0 (L / p), ∀ u ∈ D, ‖f t u‖ ≤ M)
    (hf_lip : ∀ t ∈ Set.Icc 0 (L / p), LipschitzOnWith K (f t) D)
    (hfbar_lip : LipschitzOnWith K fbar D)
    (hres : HasAveragingResidualBound f fbar D (L / p) R) :
    ∀ t ∈ Set.Icc 0 (L / p),
      ‖x t - y t‖ ≤
        (‖x 0 - y 0‖ + (2 * (K : ℝ) * M * L ^ 2 + 2) * Real.sqrt (p * R) + 2 * (p * R)) *
          Real.exp ((K : ℝ) * L) := by
  intro t ht
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp only [mul_zero, Real.sqrt_zero, add_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let A : ℝ := 2 * (K : ℝ) * M * L ^ 2 * Real.exp ((K : ℝ) * L)
    let N : ℕ := Nat.ceil (A / ε) + 1
    have hN : 1 ≤ N := Nat.le_add_left 1 _
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN_ge : A / ε ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have hA_div : A / N ≤ ε := (div_le_iff₀ hN_pos).mpr (by rwa [div_le_iff₀ hε, mul_comm] at hN_ge)
    have hpart := norm_sub_le_of_averaging_partition hp hL hN hM le_rfl hx_cont hx_mem hx_deriv
      hy_cont hy_mem hy_deriv hf_cont hf_bound hf_lip hfbar_lip hres t ht
    calc
      ‖x t - y t‖ ≤ (‖x 0 - y 0‖ + 2 * (K : ℝ) * M * L ^ 2 / N + 2 * N * (p * 0)) *
          Real.exp ((K : ℝ) * L) := hpart
      _ = ‖x 0 - y 0‖ * Real.exp ((K : ℝ) * L) + A / N := by simp only [A]; ring
      _ ≤ ‖x 0 - y 0‖ * Real.exp ((K : ℝ) * L) + ε := add_le_add le_rfl hA_div
  · have hpR_pos : 0 < p * R := mul_pos hp hR_pos
    let s : ℝ := Real.sqrt (p * R)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpR_pos
    have hs_sq : s ^ 2 = p * R := Real.sq_sqrt hpR_pos.le
    let N : ℕ := Nat.ceil (1 / s)
    have hN : 1 ≤ N := Nat.ceil_pos.mpr (one_div_pos.mpr hs_pos)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hinv_le : 1 / (N : ℝ) ≤ s := by
      have h1 : 1 / s ≤ (N : ℝ) := Nat.le_ceil (1 / s)
      exact (div_le_iff₀ hN_pos).mpr (by rwa [div_le_iff₀ hs_pos, mul_comm] at h1)
    have hN_lt : (N : ℝ) < 1 / s + 1 := Nat.ceil_lt_add_one (one_div_nonneg.mpr hs_pos.le)
    have hpart := norm_sub_le_of_averaging_partition hp hL hN hM hR hx_cont hx_mem hx_deriv
      hy_cont hy_mem hy_deriv hf_cont hf_bound hf_lip hfbar_lip hres t ht
    have hterm1 : 2 * (K : ℝ) * M * L ^ 2 / N ≤ 2 * (K : ℝ) * M * L ^ 2 * s := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    have hterm2 : 2 * (N : ℝ) * (p * R) ≤ 2 * s + 2 * (p * R) := by
      calc
        2 * (N : ℝ) * (p * R) ≤ 2 * (1 / s + 1) * (p * R) := by gcongr
        _ = 2 * (1 / s + 1) * s ^ 2 := by rw [hs_sq]
        _ = 2 * s + 2 * s ^ 2 := by field_simp
        _ = 2 * s + 2 * (p * R) := by rw [hs_sq]
    exact hpart.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- `O(√p)` specialization of `ODE.norm_sub_le_of_averaging_sqrt` for `0 < p ≤ p₀` when
`x 0 = y 0`. -/
theorem norm_sub_le_of_averaging_order_sqrt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {fbar : E → E} {D : Set E} {K : ℝ≥0} {p p₀ L M R : ℝ}
    {x y : ℝ → E}
    (hp : 0 < p) (hp_le : p ≤ p₀) (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hxy0 : x 0 = y 0)
    (hx_cont : ContinuousOn x (Set.Icc 0 (L / p)))
    (hx_mem : ∀ t ∈ Set.Icc 0 (L / p), x t ∈ D)
    (hx_deriv : ∀ t ∈ Set.Ico 0 (L / p), HasDerivWithinAt x (p • f t (x t)) (Set.Ici t) t)
    (hy_cont : ContinuousOn y (Set.Icc 0 (L / p)))
    (hy_mem : ∀ t ∈ Set.Icc 0 (L / p), y t ∈ D)
    (hy_deriv : ∀ t ∈ Set.Ico 0 (L / p), HasDerivWithinAt y (p • fbar (y t)) (Set.Ici t) t)
    (hf_cont : ∀ u ∈ D, ContinuousOn (fun t ↦ f t u) (Set.Icc 0 (L / p)))
    (hf_bound : ∀ t ∈ Set.Icc 0 (L / p), ∀ u ∈ D, ‖f t u‖ ≤ M)
    (hf_lip : ∀ t ∈ Set.Icc 0 (L / p), LipschitzOnWith K (f t) D)
    (hfbar_lip : LipschitzOnWith K fbar D)
    (hres : HasAveragingResidualBound f fbar D (L / p) R) :
    ∀ t ∈ Set.Icc 0 (L / p),
      ‖x t - y t‖ ≤
        (((2 * (K : ℝ) * M * L ^ 2 + 2) * Real.sqrt R + 2 * Real.sqrt p₀ * R) *
          Real.exp ((K : ℝ) * L)) * Real.sqrt p := by
  intro t ht
  have hsqrt := norm_sub_le_of_averaging_sqrt hp hL hM hR hx_cont hx_mem hx_deriv hy_cont hy_mem
    hy_deriv hf_cont hf_bound hf_lip hfbar_lip hres t ht
  have h0 : ‖x 0 - y 0‖ = 0 := by simp [hxy0]
  have hmul_sqrt : Real.sqrt (p * R) = Real.sqrt R * Real.sqrt p := by
    rw [Real.sqrt_mul hp.le, mul_comm]
  have hp_sq : p * R ≤ Real.sqrt p₀ * R * Real.sqrt p := by
    calc
      p * R = Real.sqrt p * Real.sqrt p * R := by rw [Real.mul_self_sqrt hp.le]
      _ = Real.sqrt p * R * Real.sqrt p := by ring
      _ ≤ Real.sqrt p₀ * R * Real.sqrt p := by gcongr
  have hlin : (2 * (K : ℝ) * M * L ^ 2 + 2) * Real.sqrt (p * R) + 2 * (p * R) ≤
      ((2 * (K : ℝ) * M * L ^ 2 + 2) * Real.sqrt R + 2 * Real.sqrt p₀ * R) * Real.sqrt p := by
    rw [hmul_sqrt]
    have hcoeff : 0 ≤ 2 * (K : ℝ) * M * L ^ 2 + 2 := by positivity
    linarith
  rw [h0, zero_add] at hsqrt
  calc
    ‖x t - y t‖ ≤ ((2 * (K : ℝ) * M * L ^ 2 + 2) * Real.sqrt (p * R) + 2 * (p * R)) *
        Real.exp ((K : ℝ) * L) := hsqrt
    _ ≤ (((2 * (K : ℝ) * M * L ^ 2 + 2) * Real.sqrt R + 2 * Real.sqrt p₀ * R) * Real.sqrt p) *
        Real.exp ((K : ℝ) * L) := by gcongr
    _ = (((2 * (K : ℝ) * M * L ^ 2 + 2) * Real.sqrt R + 2 * Real.sqrt p₀ * R) *
        Real.exp ((K : ℝ) * L)) * Real.sqrt p := by ring

end AveragingTheorem

section Witnesses

/-- Active oscillatory averaging witness: `x' = p (-x + cos ^ 2 t)` and its averaged flow
`y' = p (-y + 1 / 2)` satisfy all theorem hypotheses on `[-4, 4]` and stay `O(√p)`-close on
`[0, 1 / p]` for every `p ∈ (0, 1]`. -/
theorem averaging_oscillatory_witness :
    ∃ (f : ℝ → ℝ → ℝ) (fbar : ℝ → ℝ) (D : Set ℝ) (x y : ℝ → ℝ → ℝ) (C : ℝ),
      0 < C ∧ f 0 0 ≠ fbar 0 ∧ HasTimeAverage f fbar D ∧
      ∀ p ∈ Set.Ioc (0 : ℝ) 1,
        x p 0 = y p 0 ∧
        (∀ t ∈ Set.Icc 0 (1 / p), x p t ∈ D ∧ y p t ∈ D) ∧
        (∀ t ∈ Set.Ico 0 (1 / p),
          HasDerivWithinAt (x p) (p • f t (x p t)) (Set.Ici t) t ∧
          HasDerivWithinAt (y p) (p • fbar (y p t)) (Set.Ici t) t) ∧
        (∀ t ∈ Set.Icc 0 (1 / p), ‖x p t - y p t‖ ≤ C * Real.sqrt p) := by
  let f : ℝ → ℝ → ℝ := fun t u ↦ -u + Real.cos t ^ 2
  let fbar : ℝ → ℝ := fun u ↦ -u + 1 / 2
  let D : Set ℝ := Set.Icc (-4 : ℝ) 4
  let x : ℝ → ℝ → ℝ := fun p t ↦
    1 / 2 + (2 / (p ^ 2 + 4)) * Real.exp (-p * t) +
      (p / 2) * (p * Real.cos (2 * t) + 2 * Real.sin (2 * t)) / (p ^ 2 + 4)
  let y : ℝ → ℝ → ℝ := fun p t ↦ 1 / 2 + (1 / 2) * Real.exp (-p * t)
  let C : ℝ := ((2 * ((1 : ℝ≥0) : ℝ) * 5 * 1 ^ 2 + 2) * Real.sqrt (1 / 2) +
      2 * Real.sqrt 1 * (1 / 2)) * Real.exp (((1 : ℝ≥0) : ℝ) * 1)
  have hres_all : ∀ T > 0, HasAveragingResidualBound f fbar D T (1 / 2) := fun _ _ u _ t _ ↦ by
    have heq : (fun s ↦ f s u - fbar u) = fun s ↦ Real.cos (1 * s) ^ 2 - 1 / 2 := by
      ext s; simp only [f, fbar, one_mul]; ring
    rw [heq, Real.norm_eq_abs]
    simpa using abs_integral_cos_mul_sq_sub_le one_ne_zero 0 t
  refine ⟨f, fbar, D, x, y, C, by positivity, ?_,
    HasTimeAverage.of_residualBound_const hres_all, fun p hp ↦ ?_⟩
  · simp only [f, fbar, Real.cos_zero, neg_zero, zero_add]; norm_num
  have hp_pos : 0 < p := hp.1
  have hp_le : p ≤ 1 := hp.2
  have hden_pos : 0 < p ^ 2 + 4 := by positivity
  have hxy0 : x p 0 = y p 0 := by
    simp only [x, y, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero]
    field_simp; ring
  have hx_mem : ∀ t ∈ Set.Icc 0 (1 / p), x p t ∈ D := fun t ht ↦ by
    have hexp2 : Real.exp (-p * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have htrig : |p * Real.cos (2 * t) + 2 * Real.sin (2 * t)| ≤ 3 := by
      have h1 : |p * Real.cos (2 * t)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hp_pos]
        exact (mul_le_mul hp_le (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      have h2 : |2 * Real.sin (2 * t)| ≤ 2 := by
        rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) zero_le_two).trans_eq (mul_one 2)
      exact (abs_add_le _ _).trans (by linarith)
    have hterm1 : |(2 / (p ^ 2 + 4)) * Real.exp (-p * t)| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hfrac : 2 / (p ^ 2 + 4) ≤ 1 / 2 :=
        (div_le_iff₀ hden_pos).mpr (by nlinarith [sq_nonneg p])
      exact (mul_le_mul hfrac hexp2 (Real.exp_pos _).le (by norm_num)).trans_eq (by norm_num)
    have hterm2 :
        |(p / 2) * (p * Real.cos (2 * t) + 2 * Real.sin (2 * t)) / (p ^ 2 + 4)| ≤ 3 / 8 := by
      rw [abs_div, abs_mul, abs_of_pos hden_pos, abs_of_pos (half_pos hp_pos)]
      have hnum : (p / 2) * |p * Real.cos (2 * t) + 2 * Real.sin (2 * t)| ≤ 3 / 2 :=
        (mul_le_mul (show p / 2 ≤ 1 / 2 by linarith) htrig (abs_nonneg _) (by norm_num)).trans_eq
          (by norm_num)
      exact (div_le_iff₀ hden_pos).mpr (by nlinarith [sq_nonneg p])
    exact abs_le.mp <| by
      calc
        |x p t| ≤ |1 / 2 + (2 / (p ^ 2 + 4)) * Real.exp (-p * t)| +
            |(p / 2) * (p * Real.cos (2 * t) + 2 * Real.sin (2 * t)) / (p ^ 2 + 4)| :=
            abs_add_le _ _
        _ ≤ (|(1 / 2 : ℝ)| + |(2 / (p ^ 2 + 4)) * Real.exp (-p * t)|) +
            |(p / 2) * (p * Real.cos (2 * t) + 2 * Real.sin (2 * t)) / (p ^ 2 + 4)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (1 / 2 + 1 / 2) + 3 / 8 := by rw [abs_of_pos (by positivity)]; linarith
        _ ≤ 4 := by norm_num
  have hy_mem : ∀ t ∈ Set.Icc 0 (1 / p), y p t ∈ D := fun t ht ↦ by
    have hexp1 : 0 < Real.exp (-p * t) := Real.exp_pos _
    have hexp2 : Real.exp (-p * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    constructor <;> dsimp [y] <;> linarith
  have hx_deriv : ∀ t ∈ Set.Ico 0 (1 / p),
      HasDerivWithinAt (x p) (p • f t (x p t)) (Set.Ici t) t := fun t _ ↦ by
    have hmp : HasDerivAt (fun s ↦ -p * s) (-p) t := by
      simpa using (hasDerivAt_id t).const_mul (-p)
    have hexp : HasDerivAt (fun s ↦ (2 / (p ^ 2 + 4)) * Real.exp (-p * s))
        ((2 / (p ^ 2 + 4)) * (Real.exp (-p * t) * (-p))) t := by
      simpa [Function.comp_def] using
        (((Real.hasDerivAt_exp (-p * t)).comp t hmp).const_mul (2 / (p ^ 2 + 4)))
    have h2 : HasDerivAt (fun s ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hcos2 : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_cos (2 * t)).comp t h2)
    have hsin2 : HasDerivAt (fun s ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_sin (2 * t)).comp t h2)
    have hfull := ((hasDerivAt_const t (1 / 2 : ℝ)).add hexp).add
      ((((hcos2.const_mul p).add (hsin2.const_mul 2)).const_mul (p / 2)).div_const (p ^ 2 + 4))
    have heq_deriv :
        0 + (2 / (p ^ 2 + 4)) * (Real.exp (-p * t) * (-p)) +
            (p / 2) * (p * (-Real.sin (2 * t) * 2) + 2 * (Real.cos (2 * t) * 2)) / (p ^ 2 + 4) =
          p • f t (x p t) := by
      have hcos_sq : Real.cos t ^ 2 = (1 + Real.cos (2 * t)) / 2 := by
        have h := Real.cos_two_mul t; linarith
      simp only [f, x, smul_eq_mul]; rw [hcos_sq]; field_simp; ring
    rw [heq_deriv] at hfull; exact hfull.hasDerivWithinAt
  have hy_deriv : ∀ t ∈ Set.Ico 0 (1 / p),
      HasDerivWithinAt (y p) (p • fbar (y p t)) (Set.Ici t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ -p * s) (-p) t := by
      simpa using (hasDerivAt_id t).const_mul (-p)
    have hexp : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.exp (-p * s))
        ((1 / 2 : ℝ) * (Real.exp (-p * t) * (-p))) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_exp (-p * t)).comp t h1).const_mul (1 / 2 : ℝ)
    have hfull := (hasDerivAt_const t (1 / 2 : ℝ)).add hexp
    have heq_deriv : 0 + (1 / 2 : ℝ) * (Real.exp (-p * t) * (-p)) = p • fbar (y p t) := by
      simp only [fbar, y, smul_eq_mul]; ring
    rw [heq_deriv] at hfull; exact hfull.hasDerivWithinAt
  have hx_cont : ContinuousOn (x p) (Set.Icc 0 (1 / p)) := by dsimp only [x]; fun_prop
  have hy_cont : ContinuousOn (y p) (Set.Icc 0 (1 / p)) := by dsimp only [y]; fun_prop
  have hf_cont : ∀ u ∈ D, ContinuousOn (fun t ↦ f t u) (Set.Icc 0 (1 / p)) := fun u _ ↦ by
    dsimp [f]; fun_prop
  have hf_bound : ∀ t ∈ Set.Icc 0 (1 / p), ∀ u ∈ D, ‖f t u‖ ≤ 5 := fun t _ u hu ↦ by
    rw [Real.norm_eq_abs]
    have hu_abs : |u| ≤ 4 := abs_le.mpr hu
    have hcos_sq : |Real.cos t ^ 2| ≤ 1 := by
      rw [abs_pow]; nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  have hf_lip : ∀ t ∈ Set.Icc 0 (1 / p), LipschitzOnWith 1 (f t) D := fun t _ u _ v _ ↦ by
    simp only [f, edist_dist, dist_eq_norm, Real.norm_eq_abs, ENNReal.coe_one, one_mul]
    rw [show (-u + Real.cos t ^ 2) - (-v + Real.cos t ^ 2) = -(u - v) by ring, abs_neg]
  have hfbar_lip : LipschitzOnWith 1 fbar D := fun u _ v _ ↦ by
    simp only [fbar, edist_dist, dist_eq_norm, Real.norm_eq_abs, ENNReal.coe_one, one_mul]
    rw [show (-u + 1 / 2) - (-v + 1 / 2) = -(u - v) by ring, abs_neg]
  refine ⟨hxy0, fun t ht ↦ ⟨hx_mem t ht, hy_mem t ht⟩,
    fun t ht ↦ ⟨hx_deriv t ht, hy_deriv t ht⟩, ?_⟩
  exact norm_sub_le_of_averaging_order_sqrt hp_pos hp_le zero_le_one (by norm_num) (by norm_num)
    hxy0 hx_cont hx_mem hx_deriv hy_cont hy_mem hy_deriv hf_cont hf_bound hf_lip hfbar_lip
    (hres_all (1 / p) (one_div_pos.mpr hp_pos))

/-- Sharpness witness: dropping the matching-average / bounded-residual assumption breaks `O(√p)`
closeness on `[0, L / p]` even for smooth, bounded, Lipschitz oscillatory vector fields. -/
theorem not_averaging_close_without_matching_average :
    ∃ (f : ℝ → ℝ → ℝ) (fbar : ℝ → ℝ) (L M : ℝ) (K : ℝ≥0)
      (x y : ℝ → ℝ → ℝ),
      0 ≤ L ∧ 0 ≤ M ∧
      (∀ u ∈ Set.univ, ContinuousOn (fun t ↦ f t u) Set.univ) ∧
      (∀ t u, ‖f t u‖ ≤ M) ∧
      (∀ t, LipschitzOnWith K (f t) Set.univ) ∧
      LipschitzOnWith K fbar Set.univ ∧
      ¬ HasTimeAverage f fbar Set.univ ∧
      (∀ p > 0, x p 0 = y p 0 ∧
        ContinuousOn (x p) (Set.Icc 0 (L / p)) ∧
        (∀ t ∈ Set.Ico 0 (L / p),
          HasDerivWithinAt (x p) (p • f t (x p t)) (Set.Ici t) t) ∧
        ContinuousOn (y p) (Set.Icc 0 (L / p)) ∧
        (∀ t ∈ Set.Ico 0 (L / p),
          HasDerivWithinAt (y p) (p • fbar (y p t)) (Set.Ici t) t)) ∧
      (∀ p₀ > 0, ∀ C : ℝ, ∃ p ∈ Set.Ioc 0 p₀, ∃ t ∈ Set.Icc 0 (L / p),
        C * Real.sqrt p < ‖x p t - y p t‖) := by
  let f : ℝ → ℝ → ℝ := fun t _ ↦ Real.cos t ^ 2
  let fbar : ℝ → ℝ := fun _ ↦ 0
  let L : ℝ := 2
  let M : ℝ := 1
  let K : ℝ≥0 := 0
  let x : ℝ → ℝ → ℝ := fun p t ↦ p * (t / 2 + Real.sin (2 * t) / 4)
  let y : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  refine ⟨f, fbar, L, M, K, x, y, by norm_num, by norm_num,
    fun u _ ↦ by dsimp [f]; fun_prop,
    fun t u ↦ by
      rw [Real.norm_eq_abs, abs_pow]; nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)],
    fun t u _ v _ ↦ by simp [f, K],
    fun u _ v _ ↦ by simp [fbar, K], ?_, ?_, ?_⟩
  · intro havg
    obtain ⟨T₀, _, h⟩ := havg (1 / 8) (by norm_num)
    let T : ℝ := max T₀ 2
    have hT2 : 2 ≤ T := le_max_right _ _
    have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) hT2
    have hspec := h T (le_max_left _ _) 0 (Set.mem_univ 0)
    have heq : (fun t ↦ f t 0 - fbar 0) = fun t ↦ (Real.cos (1 * t) ^ 2 - 1 / 2) + 1 / 2 := by
      ext t; simp only [f, fbar, one_mul]; ring
    have hint1 : IntervalIntegrable (fun t ↦ Real.cos (1 * t) ^ 2 - 1 / 2) volume 0 T :=
      (by fun_prop : Continuous fun t ↦ Real.cos (1 * t) ^ 2 - 1 / 2).intervalIntegrable 0 T
    rw [heq, intervalIntegral.integral_add hint1 intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul,
      Real.norm_eq_abs] at hspec
    have hosc : |∫ t in (0 : ℝ)..T, (Real.cos (1 * t) ^ 2 - 1 / 2)| ≤ 1 / 2 := by
      simpa using abs_integral_cos_mul_sq_sub_le one_ne_zero 0 T
    have hosc_div : |T⁻¹ * ∫ t in (0 : ℝ)..T, (Real.cos (1 * t) ^ 2 - 1 / 2)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
      exact (mul_le_mul (inv_anti₀ (by norm_num) hT2) hosc (abs_nonneg _)
        (by norm_num)).trans_eq (by norm_num)
    have hmain : T⁻¹ * ((∫ t in (0 : ℝ)..T, (Real.cos (1 * t) ^ 2 - 1 / 2)) + T * (1 / 2)) =
        1 / 2 + T⁻¹ * ∫ t in (0 : ℝ)..T, (Real.cos (1 * t) ^ 2 - 1 / 2) := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul, add_comm]
    rw [hmain] at hspec
    have hlow := abs_sub_abs_le_abs_add (1 / 2 : ℝ)
      (T⁻¹ * ∫ t in (0 : ℝ)..T, (Real.cos (1 * t) ^ 2 - 1 / 2))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hlow
    linarith
  · intro p _
    refine ⟨by simp [x, y], by dsimp only [x]; fun_prop, fun t _ ↦ ?_,
      by dsimp only [y]; fun_prop, fun t _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun s ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hsin : HasDerivAt (fun s ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t := by
        simpa [Function.comp_def] using ((Real.hasDerivAt_sin (2 * t)).comp t h1)
      have hx_deriv := (((hasDerivAt_id t).div_const 2).add (hsin.div_const 4)).const_mul p
      have hcos_sq : Real.cos t ^ 2 = (1 + Real.cos (2 * t)) / 2 := by
        have h := Real.cos_two_mul t; linarith
      rw [show p * (1 / 2 + Real.cos (2 * t) * 2 / 4) = p • f t (x p t) by
        simp only [f, smul_eq_mul]; rw [hcos_sq]; ring] at hx_deriv
      exact hx_deriv.hasDerivWithinAt
    · simpa [fbar, y] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · intro p₀ hp₀ C
    let p : ℝ := min p₀ (min 1 (1 / (4 * (|C| + 1) ^ 2)))
    have hp_pos : 0 < p := lt_min hp₀ (lt_min one_pos (by positivity))
    have hp_le_1 : p ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hp_le_C : p ≤ 1 / (4 * (|C| + 1) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨p, ⟨hp_pos, min_le_left _ _⟩, 2 / p, ⟨(div_pos two_pos hp_pos).le, le_rfl⟩, ?_⟩
    have hsqrt_le : Real.sqrt p ≤ 1 / (2 * (|C| + 1)) := by
      refine (Real.sqrt_le_sqrt hp_le_C).trans_eq ?_
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
        show (4 : ℝ) * (|C| + 1) ^ 2 = (2 * (|C| + 1)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hC_lt : C * Real.sqrt p < 1 / 2 := by
      have h1 : C * Real.sqrt p ≤ |C| * (1 / (2 * (|C| + 1))) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg p)).trans
          (mul_le_mul_of_nonneg_left hsqrt_le (abs_nonneg C))
      have h2 : |C| / (2 * (|C| + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
      linarith [h1, show |C| * (1 / (2 * (|C| + 1))) = |C| / (2 * (|C| + 1)) by ring]
    have hval : x p (2 / p) - y p (2 / p) = 1 + (p / 4) * Real.sin (2 * (2 / p)) := by
      simp only [x, y, sub_zero]; field_simp
    have hsin_bound : |(p / 4) * Real.sin (2 * (2 / p))| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul (show p / 4 ≤ 1 / 4 by linarith) (Real.abs_sin_le_one _) (abs_nonneg _)
        (by norm_num)).trans_eq (by norm_num)
    have hnorm_ge : 3 / 4 ≤ ‖x p (2 / p) - y p (2 / p)‖ := by
      rw [Real.norm_eq_abs, hval]
      have := (abs_le.mp hsin_bound).1
      exact (show (3 / 4 : ℝ) ≤ 1 + (p / 4) * Real.sin (2 * (2 / p)) by linarith).trans
        (le_abs_self _)
    linarith

end Witnesses

end ODE
