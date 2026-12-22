module

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rational Stability Functions and Second-Order $L_0$-Stable Propagators

Reusable real-axis stability and order-of-accuracy theory for rational amplification functions of
linear ordinary differential equation time-stepping schemes $\dot{x} = A x$:

1. Real-axis $A_0$-stability (`IsA0Stable`), $L_0$-stability (`IsL0Stable`), their link to complex
   $A$-stability (`Dahlquist.IsAStableAmplification`), and asymptotic order of approximation to the
   exponential (`HasExpOrder`, with general order-1 and order-2 criteria).
2. The one-parameter $\theta$-method / Padé rational amplification family `thetaAmplification`,
   special cases ($a = 0$ explicit Euler, $a = 1$ implicit Euler, $a = 1/2$ Crank–Nicolson with
   oscillation witness), and complete $A_0$- and $L_0$-stability parameter classifications.
3. The Twizell–Gumel–Arigu (1996) second-order $L_0$-stable (SOL0S) rational family
   `twizellAmplification`: discriminant `twizellDiscriminant`, factored poles `twizellR1` /
   `twizellR2`, Vieta identities, second-order accuracy, unconditional $A_0$- and $L_0$-stability
   on $(1/2, 2 - \sqrt{2}]$, and parameter-regime sharpness witnesses.
4. Matrix-valued rational propagators `matrixThetaPropagator` and `matrixTwizellPropagator`
   (diagonal action, similarity invariance, eigenvector action) alongside the exact matrix
   exponential ODE derivative and semigroup law (`hasDerivAt_exp_smul_mulVec`,
   `exp_add_smul_mulVec`).

## Main declarations

- `NumericalAnalysis.IsA0Stable`, `NumericalAnalysis.IsL0Stable`,
  `NumericalAnalysis.IsL0Stable.isA0Stable`, `NumericalAnalysis.IsL0Stable.tendsto_atBot_zero`,
  `NumericalAnalysis.isA0Stable_of_isAStableAmplification`.
- `NumericalAnalysis.HasExpOrder`, `NumericalAnalysis.hasExpOrder_one_iff`,
  `NumericalAnalysis.hasExpOrder_two_iff`.
- `NumericalAnalysis.thetaAmplification`, `NumericalAnalysis.thetaAmplification_zero`,
  `NumericalAnalysis.thetaAmplification_one`, `NumericalAnalysis.thetaAmplification_half`,
  `NumericalAnalysis.thetaAmplification_zero_hasExpOrder_one`,
  `NumericalAnalysis.not_thetaAmplification_zero_hasExpOrder_two`,
  `NumericalAnalysis.not_isA0Stable_thetaAmplification_zero`,
  `NumericalAnalysis.not_isL0Stable_thetaAmplification_zero`,
  `NumericalAnalysis.thetaAmplification_one_hasExpOrder_one`,
  `NumericalAnalysis.not_thetaAmplification_one_hasExpOrder_two`,
  `NumericalAnalysis.isA0Stable_thetaAmplification_one`,
  `NumericalAnalysis.isL0Stable_thetaAmplification_one`,
  `NumericalAnalysis.thetaAmplification_one_pos`,
  `NumericalAnalysis.thetaAmplification_half_hasExpOrder_two`,
  `NumericalAnalysis.isA0Stable_thetaAmplification_half`,
  `NumericalAnalysis.not_isL0Stable_thetaAmplification_half`,
  `NumericalAnalysis.thetaAmplification_half_neg`,
  `NumericalAnalysis.tendsto_thetaAmplification_atBot`,
  `NumericalAnalysis.isA0Stable_thetaAmplification_iff`,
  `NumericalAnalysis.isL0Stable_thetaAmplification_iff`.
- `NumericalAnalysis.twizellDiscriminant`, `NumericalAnalysis.twizellR1`,
  `NumericalAnalysis.twizellR2`, `NumericalAnalysis.twizellR1_add_twizellR2`,
  `NumericalAnalysis.twizellR1_mul_twizellR2`,
  `NumericalAnalysis.one_sub_twizellR1_mul_one_sub_twizellR2`,
  `NumericalAnalysis.twizellDiscriminant_nonneg`, `NumericalAnalysis.twizellDiscriminant_pos`,
  `NumericalAnalysis.twizellR1_pos`, `NumericalAnalysis.twizellR2_pos`,
  `NumericalAnalysis.twizellR1_lt_twizellR2`, `NumericalAnalysis.twizell_param_eps`,
  `NumericalAnalysis.twizellDiscriminant_boundary`, `NumericalAnalysis.twizellR1_boundary`,
  `NumericalAnalysis.twizellR2_boundary`, `NumericalAnalysis.twizellAmplification`,
  `NumericalAnalysis.twizellAmplification_eq_poly_div`,
  `NumericalAnalysis.twizellAmplification_hasExpOrder_two`,
  `NumericalAnalysis.twizellAmplification_denom_pos`,
  `NumericalAnalysis.twizellAmplification_isA0Stable`,
  `NumericalAnalysis.twizellAmplification_tendsto_atBot_zero`,
  `NumericalAnalysis.twizellAmplification_isL0Stable`,
  `NumericalAnalysis.twizellR1_neg_of_lt_half`, `NumericalAnalysis.twizellR1_real_pole`,
  `NumericalAnalysis.twizellDiscriminant_neg`.
- `NumericalAnalysis.matrixThetaPropagator`, `NumericalAnalysis.matrixTwizellPropagator`,
  `NumericalAnalysis.matrixThetaPropagator_diagonal`,
  `NumericalAnalysis.matrixTwizellPropagator_diagonal`,
  `NumericalAnalysis.matrixThetaPropagator_conj`,
  `NumericalAnalysis.matrixTwizellPropagator_conj`,
  `NumericalAnalysis.matrixThetaPropagator_mulVec_eigen`,
  `NumericalAnalysis.matrixTwizellPropagator_mulVec_eigen`,
  `NumericalAnalysis.hasDerivAt_exp_smul_mulVec`,
  `NumericalAnalysis.exp_add_smul_mulVec`.

## References

* Alexander Köhler, Michael Breuß, *Towards Efficient Time Stepping for Numerical Shape
  Correspondence*, arXiv:2312.13841 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology Matrix
open Filter Asymptotics

namespace NumericalAnalysis

/-! ### Real-Axis Stability Notions and Order of Approximation to the Exponential -/

section RealAxisStability

/-- A real amplification function `R : ℝ → ℝ` is $A_0$-stable if `|R x| ≤ 1` for all `x ≤ 0`. -/
def IsA0Stable (R : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, x ≤ 0 → |R x| ≤ 1

lemma isA0Stable_def (R : ℝ → ℝ) : IsA0Stable R = ∀ x : ℝ, x ≤ 0 → |R x| ≤ 1 := rfl

@[simp, grind =] lemma isA0Stable_iff {R : ℝ → ℝ} :
    IsA0Stable R ↔ ∀ x : ℝ, x ≤ 0 → |R x| ≤ 1 := Iff.rfl

/-- A real amplification function `R : ℝ → ℝ` is $L_0$-stable if it is $A_0$-stable and vanishes at
$-\infty$ (`Filter.Tendsto R Filter.atBot (𝓝 0)`). -/
def IsL0Stable (R : ℝ → ℝ) : Prop :=
  IsA0Stable R ∧ Tendsto R atBot (𝓝 0)

lemma isL0Stable_def (R : ℝ → ℝ) :
    IsL0Stable R = (IsA0Stable R ∧ Tendsto R atBot (𝓝 0)) := rfl

@[simp, grind =] lemma isL0Stable_iff {R : ℝ → ℝ} :
    IsL0Stable R ↔ IsA0Stable R ∧ Tendsto R atBot (𝓝 0) := Iff.rfl

/-- Every $L_0$-stable amplification function is $A_0$-stable. -/
theorem IsL0Stable.isA0Stable {R : ℝ → ℝ} (hR : IsL0Stable R) : IsA0Stable R := hR.1

/-- Every $L_0$-stable amplification function tends to `0` as `x → -∞`. -/
theorem IsL0Stable.tendsto_atBot_zero {R : ℝ → ℝ} (hR : IsL0Stable R) :
    Tendsto R atBot (𝓝 0) := hR.2

/-- If a complex $A$-stable amplification function `R : ℂ → ℂ` restricts to `r : ℝ → ℝ` on the real
axis, then `r` is $A_0$-stable. -/
theorem isA0Stable_of_isAStableAmplification {R : ℂ → ℂ} {r : ℝ → ℝ}
    (hA : Dahlquist.IsAStableAmplification R) (hr : ∀ x : ℝ, R x = (r x : ℂ)) :
    IsA0Stable r := by
  intro x hx
  have h1 : ‖R (x : ℂ)‖ ≤ 1 := hA (x : ℂ) (by simpa using hx)
  simpa [hr x, Complex.norm_real] using h1

/-- An amplification function `R : ℝ → ℝ` approximates `Real.exp` to order `p` at `0` if
`R z - Real.exp z = O(z ^ (p + 1))` as `z → 0`. -/
def HasExpOrder (R : ℝ → ℝ) (p : ℕ) : Prop :=
  (fun z : ℝ ↦ R z - Real.exp z) =O[𝓝 0] (fun z : ℝ ↦ z ^ (p + 1))

lemma hasExpOrder_def (R : ℝ → ℝ) (p : ℕ) :
    HasExpOrder R p =
      ((fun z : ℝ ↦ R z - Real.exp z) =O[𝓝 0] (fun z : ℝ ↦ z ^ (p + 1))) := rfl

@[simp, grind =] lemma hasExpOrder_iff {R : ℝ → ℝ} {p : ℕ} :
    HasExpOrder R p ↔ (fun z : ℝ ↦ R z - Real.exp z) =O[𝓝 0] (fun z : ℝ ↦ z ^ (p + 1)) := Iff.rfl

private lemma exp_sub_linear_isBigO :
    (fun z : ℝ ↦ Real.exp z - (1 + z)) =O[𝓝 0] (fun z : ℝ ↦ z ^ 2) := by
  have h := Real.exp_sub_sum_range_isBigO_pow 2
  refine h.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
  simp [Finset.sum_range_succ]

private lemma exp_sub_quad_isBigO :
    (fun z : ℝ ↦ Real.exp z - (1 + z + z ^ 2 / 2)) =O[𝓝 0] (fun z : ℝ ↦ z ^ 3) := by
  have h := Real.exp_sub_sum_range_isBigO_pow 3
  refine h.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
    Nat.cast_one, pow_zero, div_one, zero_add, Nat.factorial_one, pow_one, Nat.factorial_two,
    Nat.cast_ofNat]

/-- Order-1 criterion: `R` approximates `Real.exp` to order `1` at `0` if and only if
`R z - (1 + z) = O(z ^ 2)` as `z → 0`. -/
theorem hasExpOrder_one_iff {R : ℝ → ℝ} :
    HasExpOrder R 1 ↔ (fun z : ℝ ↦ R z - (1 + z)) =O[𝓝 0] (fun z : ℝ ↦ z ^ 2) := by
  constructor
  · intro h
    have hsum := h.add exp_sub_linear_isBigO
    refine hsum.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
    ring
  · intro h
    have hdiff := h.sub exp_sub_linear_isBigO
    refine hdiff.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
    ring

/-- Order-2 criterion: `R` approximates `Real.exp` to order `2` at `0` if and only if
`R z - (1 + z + z ^ 2 / 2) = O(z ^ 3)` as `z → 0`. -/
theorem hasExpOrder_two_iff {R : ℝ → ℝ} :
    HasExpOrder R 2 ↔ (fun z : ℝ ↦ R z - (1 + z + z ^ 2 / 2)) =O[𝓝 0] (fun z : ℝ ↦ z ^ 3) := by
  constructor
  · intro h
    have hsum := h.add exp_sub_quad_isBigO
    refine hsum.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
    ring
  · intro h
    have hdiff := h.sub exp_sub_quad_isBigO
    refine hdiff.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
    ring

private lemma not_isBigO_const_mul_sq_cube {c : ℝ} (hc : c ≠ 0) :
    ¬ (fun z : ℝ ↦ c * z ^ 2) =O[𝓝 0] (fun z : ℝ ↦ z ^ 3) := by
  intro h
  rw [isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨ε, hε, hball⟩ := hC
  let t : ℝ := min (ε / 2) (|c| / (2 * (|C| + 1)))
  have ht_pos : 0 < t := by
    refine lt_min (half_pos hε) ?_
    exact div_pos (abs_pos.mpr hc) (by positivity)
  have ht_lt : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hle := hball ht_lt
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht_pos] at hle
  have hC_le : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hbound : |c| * t ^ 2 ≤ (|C| + 1) * t ^ 3 :=
    hle.trans (mul_le_mul_of_nonneg_right hC_le (pow_nonneg ht_pos.le 3))
  have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have h1 : |c| ≤ (|C| + 1) * t := by
    have : |c| * t ^ 2 ≤ ((|C| + 1) * t) * t ^ 2 := by
      calc |c| * t ^ 2 ≤ (|C| + 1) * t ^ 3 := hbound
        _ = ((|C| + 1) * t) * t ^ 2 := by ring
    exact le_of_mul_le_mul_right this ht_sq_pos
  have ht_le : t ≤ |c| / (2 * (|C| + 1)) := min_le_right _ _
  have hpos_denom : 0 < |C| + 1 := by positivity
  have h2 : (|C| + 1) * t ≤ |c| / 2 := by
    calc (|C| + 1) * t ≤ (|C| + 1) * (|c| / (2 * (|C| + 1))) :=
          mul_le_mul_of_nonneg_left ht_le hpos_denom.le
      _ = |c| / 2 := by field_simp
  linarith [abs_pos.mpr hc]

private lemma isBigO_mul_pow_div_of_denom_ne_zero {p : ℕ} {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) :
    (fun z : ℝ ↦ f z * z ^ p / g z) =O[𝓝 0] (fun z : ℝ ↦ z ^ p) := by
  have hquot : ContinuousAt (fun z ↦ f z / g z) 0 := hf.div hg hg0
  have hbd : (fun z : ℝ ↦ f z / g z) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    hquot.norm.isBoundedUnder_le.isBigO_one ℝ
  have hmul := hbd.mul (isBigO_refl (fun z : ℝ ↦ z ^ p) (𝓝 0))
  refine hmul.congr' (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ by ring)
  ring

private lemma isBigO_const_mul_pow_div_of_denom_ne_zero {p : ℕ} {g : ℝ → ℝ} (c : ℝ)
    (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) :
    (fun z : ℝ ↦ c * z ^ p / g z) =O[𝓝 0] (fun z : ℝ ↦ z ^ p) :=
  isBigO_mul_pow_div_of_denom_ne_zero continuousAt_const hg hg0

end RealAxisStability

/-! ### One-Parameter Theta-Method Rational Amplification Family -/

section ThetaAmplification

/-- Amplification function `R_a(z) = (1 + (1 - a) z) / (1 - a z)` of the one-parameter
$\theta$-method `(I - a τ A)⁻¹ (I + (1 - a) τ A)` on the scalar test equation $\dot{x} = \lambda x$
with $z = \tau \lambda$. -/
noncomputable def thetaAmplification (a z : ℝ) : ℝ :=
  (1 + (1 - a) * z) / (1 - a * z)

lemma thetaAmplification_def (a z : ℝ) :
    thetaAmplification a z = (1 + (1 - a) * z) / (1 - a * z) := rfl

@[simp, grind =] lemma thetaAmplification_eval_zero (a : ℝ) : thetaAmplification a 0 = 1 := by
  simp [thetaAmplification_def]

@[simp, grind =] lemma thetaAmplification_zero (z : ℝ) : thetaAmplification 0 z = 1 + z := by
  simp [thetaAmplification_def]

@[simp, grind =] lemma thetaAmplification_one (z : ℝ) : thetaAmplification 1 z = (1 - z)⁻¹ := by
  simp [thetaAmplification_def, one_div]

lemma thetaAmplification_half (z : ℝ) :
    thetaAmplification (1 / 2) z = (1 + z / 2) / (1 - z / 2) := by
  rw [thetaAmplification_def]; ring

/-- Explicit Euler (`a = 0`) has approximation order `1` to `Real.exp`. -/
theorem thetaAmplification_zero_hasExpOrder_one : HasExpOrder (thetaAmplification 0) 1 := by
  rw [hasExpOrder_one_iff]
  have h0 : (fun z : ℝ ↦ thetaAmplification 0 z - (1 + z)) = fun _ ↦ (0 : ℝ) := by
    ext z; simp
  rw [h0]
  exact isBigO_zero _ _

/-- Explicit Euler (`a = 0`) does not have approximation order `2` to `Real.exp`. -/
theorem not_thetaAmplification_zero_hasExpOrder_two : ¬ HasExpOrder (thetaAmplification 0) 2 := by
  rw [hasExpOrder_two_iff]
  intro h
  have h1 : (fun z : ℝ ↦ (-1 / 2 : ℝ) * z ^ 2) =O[𝓝 0] (fun z : ℝ ↦ z ^ 3) := by
    refine h.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
    simp only [thetaAmplification_zero]; ring
  exact not_isBigO_const_mul_sq_cube (by norm_num) h1

/-- Explicit Euler (`a = 0`) is not $A_0$-stable. -/
theorem not_isA0Stable_thetaAmplification_zero : ¬ IsA0Stable (thetaAmplification 0) := by
  intro h
  have h3 := h (-3) (by norm_num)
  rw [thetaAmplification_zero] at h3
  norm_num at h3

/-- Explicit Euler (`a = 0`) is not $L_0$-stable. -/
theorem not_isL0Stable_thetaAmplification_zero : ¬ IsL0Stable (thetaAmplification 0) :=
  fun h ↦ not_isA0Stable_thetaAmplification_zero h.isA0Stable

/-- Implicit Euler (`a = 1`) has approximation order `1` to `Real.exp`. -/
theorem thetaAmplification_one_hasExpOrder_one : HasExpOrder (thetaAmplification 1) 1 := by
  rw [hasExpOrder_one_iff]
  let g : ℝ → ℝ := fun z ↦ 1 - z
  have hg : ContinuousAt g 0 := by fun_prop
  have hg0 : g 0 ≠ 0 := by simp [g]
  have hO := isBigO_const_mul_pow_div_of_denom_ne_zero (p := 2) (1 : ℝ) hg hg0
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [hg.eventually_ne hg0] with z hz
  dsimp [g] at hz ⊢
  rw [thetaAmplification_one]
  have hmul : (1 - z)⁻¹ * (1 - z) = 1 := inv_mul_cancel₀ hz
  exact (div_eq_iff hz).mpr (by linear_combination -hmul)

/-- Implicit Euler (`a = 1`) does not have approximation order `2` to `Real.exp`. -/
theorem not_thetaAmplification_one_hasExpOrder_two : ¬ HasExpOrder (thetaAmplification 1) 2 := by
  rw [hasExpOrder_two_iff]
  intro h
  let g : ℝ → ℝ := fun z ↦ 1 - z
  have hg : ContinuousAt g 0 := by fun_prop
  have hg0 : g 0 ≠ 0 := by simp [g]
  have hbd : g =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := hg.norm.isBoundedUnder_le.isBigO_one ℝ
  have hprod : (fun z : ℝ ↦ (thetaAmplification 1 z - (1 + z + z ^ 2 / 2)) * g z) =O[𝓝 0]
      (fun z : ℝ ↦ z ^ 3) := by
    refine (h.mul hbd).congr' EventuallyEq.rfl (Eventually.of_forall fun z ↦ by ring)
  have hcube : (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 3) =O[𝓝 0] (fun z : ℝ ↦ z ^ 3) :=
    isBigO_const_mul_self (1 / 2 : ℝ) _ _
  have hsq : (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) =O[𝓝 0] (fun z : ℝ ↦ z ^ 3) := by
    refine (hprod.sub hcube).congr' ?_ EventuallyEq.rfl
    filter_upwards [hg.eventually_ne hg0] with z hz
    dsimp [g] at hz ⊢
    rw [thetaAmplification_one]
    have hmul : (1 - z)⁻¹ * (1 - z) = 1 := inv_mul_cancel₀ hz
    linear_combination hmul
  exact not_isBigO_const_mul_sq_cube (by norm_num) hsq

/-- Implicit Euler (`a = 1`) has strictly positive amplification factor for every `z ≤ 0`. -/
theorem thetaAmplification_one_pos {z : ℝ} (hz : z ≤ 0) : 0 < thetaAmplification 1 z := by
  rw [thetaAmplification_one]
  exact inv_pos.mpr (by linarith)

/-- Complete $A_0$-stability classification for the one-parameter $\theta$-method:
`thetaAmplification a` is $A_0$-stable if and only if `1 / 2 ≤ a`. -/
theorem isA0Stable_thetaAmplification_iff {a : ℝ} :
    IsA0Stable (thetaAmplification a) ↔ 1 / 2 ≤ a := by
  constructor
  · intro hA
    by_contra ha
    push Not at ha
    by_cases ha0 : a = 0
    · subst ha0
      exact not_isA0Stable_thetaAmplification_zero hA
    · by_cases ha_neg : a < 0
      · let x : ℝ := 2 / a
        have hx : x ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) ha_neg.le
        have hbd := hA x hx
        rw [thetaAmplification_def] at hbd
        have hax : a * x = 2 := mul_div_cancel₀ 2 ha0
        have h1 : 1 - a * x = -1 := by linarith
        have h2 : 1 + (1 - a) * x = x - 1 := by linear_combination -hax
        rw [h1, h2, div_neg, div_one, abs_neg] at hbd
        have hx_neg : x < 0 := div_neg_of_pos_of_neg (by norm_num) ha_neg
        linarith [(abs_le.mp hbd).1]
      · push Not at ha_neg
        have ha_pos : 0 < a := lt_of_le_of_ne ha_neg (Ne.symm ha0)
        let x : ℝ := -3 / (1 - 2 * a)
        have h12a : 0 < 1 - 2 * a := by linarith
        have hx : x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) h12a.le
        have hbd := hA x hx
        rw [thetaAmplification_def] at hbd
        have hden_pos : 0 < 1 - a * x := by nlinarith
        rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos] at hbd
        have hneg := (abs_le.mp hbd).1
        have hprod : (1 - 2 * a) * x = -3 := mul_div_cancel₀ (-3) h12a.ne'
        have hsum : (1 + (1 - a) * x) + (1 - a * x) = -1 := by linear_combination hprod
        linarith
  · intro ha x hx
    rw [thetaAmplification_def]
    have hden_pos : 0 < 1 - a * x := by nlinarith
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos, abs_le]
    constructor <;> nlinarith

/-- Implicit Euler (`a = 1`) is $A_0$-stable. -/
theorem isA0Stable_thetaAmplification_one : IsA0Stable (thetaAmplification 1) :=
  isA0Stable_thetaAmplification_iff.mpr (by norm_num)

/-- Crank–Nicolson (`a = 1 / 2`) is $A_0$-stable. -/
theorem isA0Stable_thetaAmplification_half : IsA0Stable (thetaAmplification (1 / 2)) :=
  isA0Stable_thetaAmplification_iff.mpr le_rfl

/-- Limit at $-\infty$ of `thetaAmplification a`: when `a ≠ 0`, `thetaAmplification a z → 1 - a⁻¹`
as `z → -∞`. -/
theorem tendsto_thetaAmplification_atBot {a : ℝ} (ha : a ≠ 0) :
    Tendsto (thetaAmplification a) atBot (𝓝 (1 - a⁻¹)) := by
  have hinv : Tendsto (fun z : ℝ ↦ z⁻¹) atBot (𝓝 0) := tendsto_inv_atBot_zero
  have hnum : Tendsto (fun z : ℝ ↦ z⁻¹ + (1 - a)) atBot (𝓝 (0 + (1 - a))) :=
    hinv.add tendsto_const_nhds
  have hden : Tendsto (fun z : ℝ ↦ z⁻¹ - a) atBot (𝓝 (0 - a)) :=
    hinv.sub tendsto_const_nhds
  have hquot : Tendsto (fun z : ℝ ↦ (z⁻¹ + (1 - a)) / (z⁻¹ - a)) atBot
      (𝓝 ((0 + (1 - a)) / (0 - a))) := hnum.div hden (by simpa using neg_ne_zero.mpr ha)
  have hlim : (0 + (1 - a)) / (0 - a) = 1 - a⁻¹ := by field_simp [ha]; ring
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
  rw [thetaAmplification_def]
  have hz0 : z ≠ 0 := hz.ne
  field_simp [hz0]

/-- Complete $L_0$-stability classification for the one-parameter $\theta$-method:
`thetaAmplification a` is $L_0$-stable if and only if `a = 1`. -/
theorem isL0Stable_thetaAmplification_iff {a : ℝ} :
    IsL0Stable (thetaAmplification a) ↔ a = 1 := by
  constructor
  · intro hL
    have ha_half : 1 / 2 ≤ a := isA0Stable_thetaAmplification_iff.mp hL.isA0Stable
    have ha0 : a ≠ 0 := by linarith
    have hlim1 := tendsto_thetaAmplification_atBot ha0
    have hlim2 := hL.tendsto_atBot_zero
    have heq : 1 - a⁻¹ = 0 := tendsto_nhds_unique hlim1 hlim2
    have hinv : a⁻¹ = 1 := by linarith
    calc a = (a⁻¹)⁻¹ := (inv_inv a).symm
      _ = 1 := by rw [hinv, inv_one]
  · rintro rfl
    refine ⟨isA0Stable_thetaAmplification_one, ?_⟩
    simpa using tendsto_thetaAmplification_atBot (a := 1) one_ne_zero

/-- Implicit Euler (`a = 1`) is $L_0$-stable. -/
theorem isL0Stable_thetaAmplification_one : IsL0Stable (thetaAmplification 1) :=
  isL0Stable_thetaAmplification_iff.mpr rfl

/-- Crank–Nicolson (`a = 1 / 2`) has approximation order `2` to `Real.exp`. -/
theorem thetaAmplification_half_hasExpOrder_two : HasExpOrder (thetaAmplification (1 / 2)) 2 := by
  rw [hasExpOrder_two_iff]
  let g : ℝ → ℝ := fun z ↦ 1 - z / 2
  have hg : ContinuousAt g 0 := by fun_prop
  have hg0 : g 0 ≠ 0 := by simp [g]
  have hO := isBigO_const_mul_pow_div_of_denom_ne_zero (p := 3) (1 / 4 : ℝ) hg hg0
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [hg.eventually_ne hg0] with z hz
  dsimp [g] at hz ⊢
  rw [thetaAmplification_half, div_sub' hz]
  exact (div_eq_div_iff hz hz).mpr (by ring)

/-- Crank–Nicolson (`a = 1 / 2`) is not $L_0$-stable (its limit at $-\infty$ is `-1`). -/
theorem not_isL0Stable_thetaAmplification_half : ¬ IsL0Stable (thetaAmplification (1 / 2)) := by
  rw [isL0Stable_thetaAmplification_iff]
  norm_num

/-- Sign-oscillation witness for Crank–Nicolson: `thetaAmplification (1 / 2) z < 0` whenever
`z < -2`. -/
theorem thetaAmplification_half_neg {z : ℝ} (hz : z < -2) :
    thetaAmplification (1 / 2) z < 0 := by
  rw [thetaAmplification_half]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

end ThetaAmplification

/-! ### Twizell–Gumel–Arigu (1996) Second-Order $L_0$-Stable (SOL0S) Rational Family -/

section TwizellFamily

/-- Discriminant `a ^ 2 - 4 * a + 2` governing the real factorization of the denominator
`1 - a z + (a - 1/2) z ^ 2` of the Twizell–Gumel–Arigu (1996) rational family. -/
def twizellDiscriminant (a : ℝ) : ℝ :=
  a ^ 2 - 4 * a + 2

lemma twizellDiscriminant_def (a : ℝ) : twizellDiscriminant a = a ^ 2 - 4 * a + 2 := rfl

/-- Smaller factored pole parameter `r₁(a) = (a - √(a² - 4a + 2)) / 2` of the Twizell–Gumel–Arigu
rational stability function. -/
noncomputable def twizellR1 (a : ℝ) : ℝ :=
  (a - Real.sqrt (twizellDiscriminant a)) / 2

lemma twizellR1_def (a : ℝ) : twizellR1 a = (a - Real.sqrt (twizellDiscriminant a)) / 2 := rfl

/-- Larger factored pole parameter `r₂(a) = (a + √(a² - 4a + 2)) / 2` of the Twizell–Gumel–Arigu
rational stability function. -/
noncomputable def twizellR2 (a : ℝ) : ℝ :=
  (a + Real.sqrt (twizellDiscriminant a)) / 2

lemma twizellR2_def (a : ℝ) : twizellR2 a = (a + Real.sqrt (twizellDiscriminant a)) / 2 := rfl

/-- First Vieta identity: `twizellR1 a + twizellR2 a = a`. -/
@[simp, grind =] theorem twizellR1_add_twizellR2 (a : ℝ) :
    twizellR1 a + twizellR2 a = a := by
  rw [twizellR1_def, twizellR2_def]; ring

/-- Second Vieta identity: when `0 ≤ twizellDiscriminant a`,
`twizellR1 a * twizellR2 a = a - 1 / 2`. -/
theorem twizellR1_mul_twizellR2 {a : ℝ} (hd : 0 ≤ twizellDiscriminant a) :
    twizellR1 a * twizellR2 a = a - 1 / 2 := by
  rw [twizellR1_def, twizellR2_def]
  have hsq : (Real.sqrt (twizellDiscriminant a)) ^ 2 = a ^ 2 - 4 * a + 2 := by
    rw [Real.sq_sqrt hd, twizellDiscriminant_def]
  calc (a - Real.sqrt (twizellDiscriminant a)) / 2 * ((a + Real.sqrt (twizellDiscriminant a)) / 2)
      = (a ^ 2 - (Real.sqrt (twizellDiscriminant a)) ^ 2) / 4 := by ring
    _ = (a ^ 2 - (a ^ 2 - 4 * a + 2)) / 4 := by rw [hsq]
    _ = a - 1 / 2 := by ring

/-- Quadratic denominator factorization: when `0 ≤ twizellDiscriminant a`,
`(1 - r₁ z) * (1 - r₂ z) = 1 - a z + (a - 1/2) z ^ 2`. -/
theorem one_sub_twizellR1_mul_one_sub_twizellR2 {a : ℝ} (hd : 0 ≤ twizellDiscriminant a) (z : ℝ) :
    (1 - twizellR1 a * z) * (1 - twizellR2 a * z) = 1 - a * z + (a - 1 / 2) * z ^ 2 := by
  calc (1 - twizellR1 a * z) * (1 - twizellR2 a * z)
      = 1 - (twizellR1 a + twizellR2 a) * z + (twizellR1 a * twizellR2 a) * z ^ 2 := by ring
    _ = 1 - a * z + (a - 1 / 2) * z ^ 2 := by
        rw [twizellR1_add_twizellR2, twizellR1_mul_twizellR2 hd]

/-- Nonnegativity of `twizellDiscriminant a` for `a ≤ 2 - √2`. -/
theorem twizellDiscriminant_nonneg {a : ℝ} (ha : a ≤ 2 - Real.sqrt 2) :
    0 ≤ twizellDiscriminant a := by
  rw [twizellDiscriminant_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfac : a ^ 2 - 4 * a + 2 = (2 - a - Real.sqrt 2) * (2 - a + Real.sqrt 2) := by
    nlinarith [h2]
  rw [hfac]
  exact mul_nonneg (by linarith) (by linarith [Real.sqrt_nonneg 2])

/-- Strict positivity of `twizellDiscriminant a` for `a < 2 - √2`. -/
theorem twizellDiscriminant_pos {a : ℝ} (ha : a < 2 - Real.sqrt 2) :
    0 < twizellDiscriminant a := by
  rw [twizellDiscriminant_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfac : a ^ 2 - 4 * a + 2 = (2 - a - Real.sqrt 2) * (2 - a + Real.sqrt 2) := by
    nlinarith [h2]
  rw [hfac]
  exact mul_pos (by linarith) (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])

/-- Positivity of `twizellR1 a` in the SOL0S regime `1 / 2 < a ≤ 2 - √2`. -/
theorem twizellR1_pos {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a ≤ 2 - Real.sqrt 2) :
    0 < twizellR1 a := by
  rw [twizellR1_def]
  have hd : 0 ≤ twizellDiscriminant a := twizellDiscriminant_nonneg ha2
  have hlt : twizellDiscriminant a < a ^ 2 := by
    rw [twizellDiscriminant_def]; linarith
  have hsqrt : Real.sqrt (twizellDiscriminant a) < a := by
    calc Real.sqrt (twizellDiscriminant a)
        < Real.sqrt (a ^ 2) := Real.sqrt_lt_sqrt hd hlt
      _ = a := Real.sqrt_sq (by linarith)
  linarith

/-- Positivity of `twizellR2 a` in the SOL0S regime `1 / 2 < a ≤ 2 - √2`. -/
theorem twizellR2_pos {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a ≤ 2 - Real.sqrt 2) :
    0 < twizellR2 a :=
  lt_of_lt_of_le (twizellR1_pos ha1 ha2)
    (by
      rw [twizellR1_def, twizellR2_def]
      linarith [Real.sqrt_nonneg (twizellDiscriminant a)])

/-- Strict separation `twizellR1 a < twizellR2 a` whenever `a < 2 - √2`. -/
theorem twizellR1_lt_twizellR2 {a : ℝ} (ha : a < 2 - Real.sqrt 2) :
    twizellR1 a < twizellR2 a := by
  rw [twizellR1_def, twizellR2_def]
  have hpos : 0 < Real.sqrt (twizellDiscriminant a) :=
    Real.sqrt_pos.mpr (twizellDiscriminant_pos ha)
  linarith

/-- Concrete $\varepsilon$-perturbation parameterization: for `0 < ε < 3 / 2 - √2`, the parameter
`a = 2 - √2 - ε` lies strictly inside `(1 / 2, 2 - √2)`. -/
theorem twizell_param_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 2 - Real.sqrt 2) :
    1 / 2 < 2 - Real.sqrt 2 - ε ∧ 2 - Real.sqrt 2 - ε < 2 - Real.sqrt 2 :=
  ⟨by linarith, by linarith⟩

/-- At the boundary `a = 2 - √2`, `twizellDiscriminant` vanishes. -/
@[simp, grind =] theorem twizellDiscriminant_boundary :
    twizellDiscriminant (2 - Real.sqrt 2) = 0 := by
  rw [twizellDiscriminant_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- At the boundary `a = 2 - √2`, `twizellR1` equals `1 - √2 / 2`. -/
@[simp, grind =] theorem twizellR1_boundary :
    twizellR1 (2 - Real.sqrt 2) = 1 - Real.sqrt 2 / 2 := by
  rw [twizellR1_def, twizellDiscriminant_boundary, Real.sqrt_zero]; ring

/-- At the boundary `a = 2 - √2`, `twizellR2` equals `1 - √2 / 2`. -/
@[simp, grind =] theorem twizellR2_boundary :
    twizellR2 (2 - Real.sqrt 2) = 1 - Real.sqrt 2 / 2 := by
  rw [twizellR2_def, twizellDiscriminant_boundary, Real.sqrt_zero]; ring

/-- The Twizell–Gumel–Arigu (1996) factored rational amplification function
`R_a(z) = (1 + (1 - a) z) / ((1 - r₁(a) z) (1 - r₂(a) z))`. -/
noncomputable def twizellAmplification (a z : ℝ) : ℝ :=
  (1 + (1 - a) * z) / ((1 - twizellR1 a * z) * (1 - twizellR2 a * z))

lemma twizellAmplification_def (a z : ℝ) :
    twizellAmplification a z =
      (1 + (1 - a) * z) / ((1 - twizellR1 a * z) * (1 - twizellR2 a * z)) := rfl

@[simp, grind =] lemma twizellAmplification_eval_zero (a : ℝ) : twizellAmplification a 0 = 1 := by
  simp [twizellAmplification_def]

/-- Rational polynomial-quotient representation of `twizellAmplification a z` when
`0 ≤ twizellDiscriminant a`. -/
theorem twizellAmplification_eq_poly_div {a : ℝ} (hd : 0 ≤ twizellDiscriminant a) (z : ℝ) :
    twizellAmplification a z = (1 + (1 - a) * z) / (1 - a * z + (a - 1 / 2) * z ^ 2) := by
  rw [twizellAmplification_def, one_sub_twizellR1_mul_one_sub_twizellR2 hd]

/-- Second-order accuracy: whenever `0 ≤ twizellDiscriminant a`, `twizellAmplification a`
approximates `Real.exp` to order `2` at `0`. -/
theorem twizellAmplification_hasExpOrder_two {a : ℝ} (hd : 0 ≤ twizellDiscriminant a) :
    HasExpOrder (twizellAmplification a) 2 := by
  rw [hasExpOrder_two_iff]
  let g : ℝ → ℝ := fun z ↦ 1 - a * z + (a - 1 / 2) * z ^ 2
  let f : ℝ → ℝ := fun z ↦ (1 / 2 - a / 2) - (a - 1 / 2) / 2 * z
  have hf : ContinuousAt f 0 := by fun_prop
  have hg : ContinuousAt g 0 := by fun_prop
  have hg0 : g 0 ≠ 0 := by simp [g]
  have hO := isBigO_mul_pow_div_of_denom_ne_zero (p := 3) hf hg hg0
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [hg.eventually_ne hg0] with z hz
  dsimp [f, g] at hz ⊢
  rw [twizellAmplification_eq_poly_div hd, div_sub' hz]
  exact (div_eq_div_iff hz hz).mpr (by ring)

/-- Strict positivity of the factored denominator of `twizellAmplification a z` on `z ≤ 0`
in the regime `1 / 2 < a ≤ 2 - √2`. -/
theorem twizellAmplification_denom_pos {a z : ℝ} (ha1 : 1 / 2 < a) (ha2 : a ≤ 2 - Real.sqrt 2)
    (hz : z ≤ 0) :
    0 < (1 - twizellR1 a * z) * (1 - twizellR2 a * z) := by
  have hr1 : 0 < twizellR1 a := twizellR1_pos ha1 ha2
  have hr2 : 0 < twizellR2 a := twizellR2_pos ha1 ha2
  exact mul_pos (by nlinarith) (by nlinarith)

/-- Every Twizell–Gumel–Arigu amplification function with `1 / 2 < a ≤ 2 - √2` is $A_0$-stable. -/
theorem twizellAmplification_isA0Stable {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a ≤ 2 - Real.sqrt 2) :
    IsA0Stable (twizellAmplification a) := by
  have hd : 0 ≤ twizellDiscriminant a := twizellDiscriminant_nonneg ha2
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ha_lt_one : a < 1 := by linarith
  intro z hz
  have hden_pos : 0 < 1 - a * z + (a - 1 / 2) * z ^ 2 := by
    rw [← one_sub_twizellR1_mul_one_sub_twizellR2 hd]
    exact twizellAmplification_denom_pos ha1 ha2 hz
  rw [twizellAmplification_eq_poly_div hd, abs_div, abs_of_pos hden_pos, div_le_one hden_pos,
    abs_le]
  constructor
  · have hsum : (1 - a * z + (a - 1 / 2) * z ^ 2) + (1 + (1 - a) * z) =
        (a - 1 / 2) * (z - 1) ^ 2 + (5 / 2 - a) := by ring
    have hnonneg : 0 ≤ (a - 1 / 2) * (z - 1) ^ 2 + (5 / 2 - a) := by
      nlinarith [sq_nonneg (z - 1)]
    linarith
  · have hdiff : (1 - a * z + (a - 1 / 2) * z ^ 2) - (1 + (1 - a) * z) =
        (-z) + (a - 1 / 2) * z ^ 2 := by ring
    have hnonneg : 0 ≤ (-z) + (a - 1 / 2) * z ^ 2 := by nlinarith [sq_nonneg z]
    linarith

/-- Decay at $-\infty$: for `1 / 2 < a ≤ 2 - √2`, `twizellAmplification a z → 0` as `z → -∞`. -/
theorem twizellAmplification_tendsto_atBot_zero {a : ℝ} (ha1 : 1 / 2 < a)
    (ha2 : a ≤ 2 - Real.sqrt 2) :
    Tendsto (twizellAmplification a) atBot (𝓝 0) := by
  have hd : 0 ≤ twizellDiscriminant a := twizellDiscriminant_nonneg ha2
  have hinv : Tendsto (fun z : ℝ ↦ z⁻¹) atBot (𝓝 0) := tendsto_inv_atBot_zero
  have hinv2 : Tendsto (fun z : ℝ ↦ (z⁻¹) ^ 2) atBot (𝓝 0) := by
    simpa using hinv.pow 2
  have hnum : Tendsto (fun z : ℝ ↦ (z⁻¹) ^ 2 + (1 - a) * z⁻¹) atBot (𝓝 (0 + (1 - a) * 0)) :=
    hinv2.add (tendsto_const_nhds.mul hinv)
  have hden : Tendsto (fun z : ℝ ↦ (z⁻¹) ^ 2 - a * z⁻¹ + (a - 1 / 2)) atBot
      (𝓝 (0 - a * 0 + (a - 1 / 2))) :=
    (hinv2.sub (tendsto_const_nhds.mul hinv)).add tendsto_const_nhds
  have hquot : Tendsto (fun z : ℝ ↦ ((z⁻¹) ^ 2 + (1 - a) * z⁻¹) /
      ((z⁻¹) ^ 2 - a * z⁻¹ + (a - 1 / 2))) atBot
      (𝓝 ((0 + (1 - a) * 0) / (0 - a * 0 + (a - 1 / 2)))) :=
    Filter.Tendsto.div hnum hden (by linarith)
  have hlim : (0 + (1 - a) * 0) / (0 - a * 0 + (a - 1 / 2)) = (0 : ℝ) := by simp
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
  rw [twizellAmplification_eq_poly_div hd]
  have hz0 : z ≠ 0 := hz.ne
  field_simp [hz0]

/-- Every Twizell–Gumel–Arigu amplification function with `1 / 2 < a ≤ 2 - √2` is $L_0$-stable. -/
theorem twizellAmplification_isL0Stable {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a ≤ 2 - Real.sqrt 2) :
    IsL0Stable (twizellAmplification a) :=
  ⟨twizellAmplification_isA0Stable ha1 ha2, twizellAmplification_tendsto_atBot_zero ha1 ha2⟩

/-- Sharpness at the lower endpoint `a = 1 / 2`: for `a < 1 / 2`, `twizellR1 a < 0`. -/
theorem twizellR1_neg_of_lt_half {a : ℝ} (ha : a < 1 / 2) : twizellR1 a < 0 := by
  rw [twizellR1_def]
  have hgt : a ^ 2 < twizellDiscriminant a := by
    rw [twizellDiscriminant_def]; linarith
  by_cases ha0 : 0 ≤ a
  · have hlt : a < Real.sqrt (twizellDiscriminant a) := by
      rw [Real.lt_sqrt ha0]; exact hgt
    linarith
  · push Not at ha0
    have hsq : 0 ≤ Real.sqrt (twizellDiscriminant a) := Real.sqrt_nonneg _
    linarith

/-- Sharpness at the lower endpoint `a = 1 / 2`: for `a < 1 / 2`, the denominator factor
`1 - twizellR1 a * z` vanishes at the strictly negative real point `z = (twizellR1 a)⁻¹ < 0`. -/
theorem twizellR1_real_pole {a : ℝ} (ha : a < 1 / 2) :
    (twizellR1 a)⁻¹ < 0 ∧ 1 - twizellR1 a * (twizellR1 a)⁻¹ = 0 := by
  have hr1 : twizellR1 a < 0 := twizellR1_neg_of_lt_half ha
  exact ⟨inv_lt_zero.mpr hr1, by rw [mul_inv_cancel₀ hr1.ne, sub_self]⟩

/-- Sharpness at the upper endpoint `a = 2 - √2`: for `2 - √2 < a < 2 + √2`, the discriminant
`twizellDiscriminant a` is strictly negative, so no real factorization exists. -/
theorem twizellDiscriminant_neg {a : ℝ} (ha1 : 2 - Real.sqrt 2 < a) (ha2 : a < 2 + Real.sqrt 2) :
    twizellDiscriminant a < 0 := by
  rw [twizellDiscriminant_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfac : a ^ 2 - 4 * a + 2 = (a - (2 - Real.sqrt 2)) * (a - (2 + Real.sqrt 2)) := by
    nlinarith [h2]
  rw [hfac]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

end TwizellFamily

/-! ### Matrix-Valued Rational Propagators and Exact Matrix Exponential Semigroup -/

section MatrixDiagonalShift

variable {n : Type*} [DecidableEq n]

private lemma one_sub_smul_diagonal (c : ℝ) (d : n → ℝ) :
    (1 : Matrix n n ℝ) - c • Matrix.diagonal d = Matrix.diagonal (fun i ↦ 1 - c * d i) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma one_add_smul_diagonal (c : ℝ) (d : n → ℝ) :
    (1 : Matrix n n ℝ) + c • Matrix.diagonal d = Matrix.diagonal (fun i ↦ 1 + c * d i) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

end MatrixDiagonalShift

section MatrixPropagators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One-step matrix propagator `(I - a τ A)⁻¹ (I + (1 - a) τ A)` of the one-parameter
$\theta$-method for the linear ODE system $\dot{x} = A x$. -/
noncomputable def matrixThetaPropagator (a τ : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - (a * τ) • A)⁻¹ * (1 + ((1 - a) * τ) • A)

lemma matrixThetaPropagator_def (a τ : ℝ) (A : Matrix n n ℝ) :
    matrixThetaPropagator a τ A = (1 - (a * τ) • A)⁻¹ * (1 + ((1 - a) * τ) • A) := rfl

@[simp, grind =] lemma matrixThetaPropagator_zero_step (a : ℝ) (A : Matrix n n ℝ) :
    matrixThetaPropagator a 0 A = 1 := by
  simp [matrixThetaPropagator_def]

@[simp, grind =] lemma matrixThetaPropagator_zero_matrix (a τ : ℝ) :
    matrixThetaPropagator a τ (0 : Matrix n n ℝ) = 1 := by
  simp [matrixThetaPropagator_def]

/-- One-step matrix propagator `(I - r₁(a) τ A)⁻¹ (I - r₂(a) τ A)⁻¹ (I + (1 - a) τ A)` of the
Twizell–Gumel–Arigu (1996) SOL0S scheme for $\dot{x} = A x$. -/
noncomputable def matrixTwizellPropagator (a τ : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - (twizellR1 a * τ) • A)⁻¹ * (1 - (twizellR2 a * τ) • A)⁻¹ * (1 + ((1 - a) * τ) • A)

lemma matrixTwizellPropagator_def (a τ : ℝ) (A : Matrix n n ℝ) :
    matrixTwizellPropagator a τ A =
      (1 - (twizellR1 a * τ) • A)⁻¹ * (1 - (twizellR2 a * τ) • A)⁻¹ *
        (1 + ((1 - a) * τ) • A) := rfl

@[simp, grind =] lemma matrixTwizellPropagator_zero_step (a : ℝ) (A : Matrix n n ℝ) :
    matrixTwizellPropagator a 0 A = 1 := by
  simp [matrixTwizellPropagator_def]

@[simp, grind =] lemma matrixTwizellPropagator_zero_matrix (a τ : ℝ) :
    matrixTwizellPropagator a τ (0 : Matrix n n ℝ) = 1 := by
  simp [matrixTwizellPropagator_def]

private lemma inv_diagonal_eq_inv {v : n → ℝ} (hv : ∀ i, v i ≠ 0) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i ↦ (v i)⁻¹) := by
  rw [Matrix.inv_diagonal]
  congr 1
  have hu : IsUnit v := Pi.isUnit_iff.mpr fun i ↦ (hv i).isUnit
  have h1 := Ring.mul_inverse_cancel v hu
  have h2 : (fun i ↦ (v i)⁻¹) * v = 1 := by
    ext i; exact inv_mul_cancel₀ (hv i)
  calc Ring.inverse v
      = 1 * Ring.inverse v := (one_mul _).symm
    _ = ((fun i ↦ (v i)⁻¹) * v) * Ring.inverse v := by rw [h2]
    _ = (fun i ↦ (v i)⁻¹) * (v * Ring.inverse v) := mul_assoc _ _ _
    _ = fun i ↦ (v i)⁻¹ := by rw [h1, mul_one]

/-- On a diagonal matrix `Matrix.diagonal d` with nonvanishing denominators `1 - a τ dᵢ ≠ 0`,
`matrixThetaPropagator a τ` acts diagonally via `thetaAmplification a (τ * dᵢ)`. -/
theorem matrixThetaPropagator_diagonal (a τ : ℝ) (d : n → ℝ)
    (hd : ∀ i, 1 - a * τ * d i ≠ 0) :
    matrixThetaPropagator a τ (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ thetaAmplification a (τ * d i)) := by
  rw [matrixThetaPropagator_def, one_sub_smul_diagonal, one_add_smul_diagonal,
    inv_diagonal_eq_inv hd, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rw [thetaAmplification_def, div_eq_inv_mul]
  ring

/-- On a diagonal matrix `Matrix.diagonal d` with nonvanishing factored denominators,
`matrixTwizellPropagator a τ` acts diagonally via `twizellAmplification a (τ * dᵢ)`. -/
theorem matrixTwizellPropagator_diagonal (a τ : ℝ) (d : n → ℝ)
    (hd1 : ∀ i, 1 - twizellR1 a * τ * d i ≠ 0) (hd2 : ∀ i, 1 - twizellR2 a * τ * d i ≠ 0) :
    matrixTwizellPropagator a τ (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ twizellAmplification a (τ * d i)) := by
  rw [matrixTwizellPropagator_def, one_sub_smul_diagonal, one_sub_smul_diagonal,
    one_add_smul_diagonal, inv_diagonal_eq_inv hd1, inv_diagonal_eq_inv hd2,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rw [twizellAmplification_def, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma inv_conj_matrix {P B : Matrix n n ℝ} (hP : IsUnit P.det) :
    (P⁻¹ * B * P)⁻¹ = P⁻¹ * B⁻¹ * P := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv P hP,
    Matrix.mul_assoc]

private lemma conj_one_sub_smul {P A : Matrix n n ℝ} (hP : IsUnit P.det) (c : ℝ) :
    P⁻¹ * (1 - c • A) * P = 1 - c • (P⁻¹ * A * P) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul P hP,
    Matrix.mul_smul, Matrix.smul_mul]

private lemma conj_one_add_smul {P A : Matrix n n ℝ} (hP : IsUnit P.det) (c : ℝ) :
    P⁻¹ * (1 + c • A) * P = 1 + c • (P⁻¹ * A * P) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.nonsing_inv_mul P hP,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Similarity invariance of `matrixThetaPropagator`: for any invertible matrix `P`,
`P⁻¹ * matrixThetaPropagator a τ A * P = matrixThetaPropagator a τ (P⁻¹ * A * P)`. -/
theorem matrixThetaPropagator_conj (a τ : ℝ) (A : Matrix n n ℝ) {P : Matrix n n ℝ}
    (hP : IsUnit P.det) :
    P⁻¹ * matrixThetaPropagator a τ A * P = matrixThetaPropagator a τ (P⁻¹ * A * P) := by
  rw [matrixThetaPropagator_def, matrixThetaPropagator_def,
    ← conj_one_sub_smul hP, ← conj_one_add_smul hP, inv_conj_matrix hP]
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  calc P⁻¹ * ((1 - (a * τ) • A)⁻¹ * (1 + ((1 - a) * τ) • A)) * P
      = P⁻¹ * (1 - (a * τ) • A)⁻¹ * 1 * (1 + ((1 - a) * τ) • A) * P := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = P⁻¹ * (1 - (a * τ) • A)⁻¹ * (P * P⁻¹) * (1 + ((1 - a) * τ) • A) * P := by rw [hPP]
    _ = P⁻¹ * (1 - (a * τ) • A)⁻¹ * P * (P⁻¹ * (1 + ((1 - a) * τ) • A) * P) := by
          simp only [Matrix.mul_assoc]

/-- Similarity invariance of `matrixTwizellPropagator`: for any invertible matrix `P`,
`P⁻¹ * matrixTwizellPropagator a τ A * P = matrixTwizellPropagator a τ (P⁻¹ * A * P)`. -/
theorem matrixTwizellPropagator_conj (a τ : ℝ) (A : Matrix n n ℝ) {P : Matrix n n ℝ}
    (hP : IsUnit P.det) :
    P⁻¹ * matrixTwizellPropagator a τ A * P = matrixTwizellPropagator a τ (P⁻¹ * A * P) := by
  rw [matrixTwizellPropagator_def, matrixTwizellPropagator_def,
    ← conj_one_sub_smul hP, ← conj_one_sub_smul hP, ← conj_one_add_smul hP,
    inv_conj_matrix hP, inv_conj_matrix hP]
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  calc P⁻¹ * ((1 - (twizellR1 a * τ) • A)⁻¹ * (1 - (twizellR2 a * τ) • A)⁻¹ *
          (1 + ((1 - a) * τ) • A)) * P
      = P⁻¹ * (1 - (twizellR1 a * τ) • A)⁻¹ * 1 *
          (1 - (twizellR2 a * τ) • A)⁻¹ * 1 *
          (1 + ((1 - a) * τ) • A) * P := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = P⁻¹ * (1 - (twizellR1 a * τ) • A)⁻¹ * (P * P⁻¹) *
          (1 - (twizellR2 a * τ) • A)⁻¹ * (P * P⁻¹) *
          (1 + ((1 - a) * τ) • A) * P := by rw [hPP]
    _ = P⁻¹ * (1 - (twizellR1 a * τ) • A)⁻¹ * P *
          (P⁻¹ * (1 - (twizellR2 a * τ) • A)⁻¹ * P) *
          (P⁻¹ * (1 + ((1 - a) * τ) • A) * P) := by
          simp only [Matrix.mul_assoc]

private lemma one_add_smul_mulVec_eigen {A : Matrix n n ℝ} {v : n → ℝ} {lam c : ℝ}
    (hv : A *ᵥ v = lam • v) :
    (1 + c • A) *ᵥ v = (1 + c * lam) • v := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv, smul_smul, add_smul, one_smul]

private lemma inv_one_sub_smul_mulVec_eigen {A : Matrix n n ℝ} {v : n → ℝ} {lam c : ℝ}
    (hv : A *ᵥ v = lam • v) (hinv : IsUnit (1 - c • A).det) (hc : 1 - c * lam ≠ 0) :
    (1 - c • A)⁻¹ *ᵥ v = (1 - c * lam)⁻¹ • v := by
  have h1 : (1 - c • A) *ᵥ v = (1 - c * lam) • v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv, smul_smul, sub_smul, one_smul]
  have h2 := congrArg (fun w ↦ (1 - c • A)⁻¹ *ᵥ w) h1
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec,
    Matrix.mulVec_smul] at h2
  have h3 := congrArg (fun w ↦ (1 - c * lam)⁻¹ • w) h2
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
  exact h3.symm

/-- Eigenvector action of `matrixThetaPropagator`: if `A *ᵥ v = lam • v` and `I - a τ A` is
invertible with `1 - a τ lam ≠ 0`, then
`matrixThetaPropagator a τ A *ᵥ v = thetaAmplification a (τ * lam) • v`. -/
theorem matrixThetaPropagator_mulVec_eigen (a τ : ℝ) {A : Matrix n n ℝ} {v : n → ℝ} {lam : ℝ}
    (hv : A *ᵥ v = lam • v) (hinv : IsUnit (1 - (a * τ) • A).det)
    (hden : 1 - a * (τ * lam) ≠ 0) :
    matrixThetaPropagator a τ A *ᵥ v = thetaAmplification a (τ * lam) • v := by
  have hden' : 1 - a * τ * lam ≠ 0 := by rwa [mul_assoc]
  rw [matrixThetaPropagator_def, ← Matrix.mulVec_mulVec, one_add_smul_mulVec_eigen hv,
    Matrix.mulVec_smul, inv_one_sub_smul_mulVec_eigen hv hinv hden', smul_smul,
    thetaAmplification_def, div_eq_mul_inv]
  congr 1
  ring

/-- Eigenvector action of `matrixTwizellPropagator`: if `A *ᵥ v = lam • v` and both shifted
matrices `I - r₁(a) τ A` and `I - r₂(a) τ A` are invertible with nonvanishing scalar denominators,
then `matrixTwizellPropagator a τ A *ᵥ v = twizellAmplification a (τ * lam) • v`. -/
theorem matrixTwizellPropagator_mulVec_eigen (a τ : ℝ) {A : Matrix n n ℝ} {v : n → ℝ} {lam : ℝ}
    (hv : A *ᵥ v = lam • v)
    (hinv1 : IsUnit (1 - (twizellR1 a * τ) • A).det)
    (hinv2 : IsUnit (1 - (twizellR2 a * τ) • A).det)
    (hden1 : 1 - twizellR1 a * (τ * lam) ≠ 0)
    (hden2 : 1 - twizellR2 a * (τ * lam) ≠ 0) :
    matrixTwizellPropagator a τ A *ᵥ v = twizellAmplification a (τ * lam) • v := by
  have hden1' : 1 - twizellR1 a * τ * lam ≠ 0 := by rwa [mul_assoc]
  have hden2' : 1 - twizellR2 a * τ * lam ≠ 0 := by rwa [mul_assoc]
  rw [matrixTwizellPropagator_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    one_add_smul_mulVec_eigen hv, Matrix.mulVec_smul, Matrix.mulVec_smul,
    inv_one_sub_smul_mulVec_eigen hv hinv2 hden2', Matrix.mulVec_smul,
    inv_one_sub_smul_mulVec_eigen hv hinv1 hden1', smul_smul, smul_smul,
    twizellAmplification_def, div_eq_mul_inv, mul_inv_rev]
  congr 1
  ring

/-- Exact linear ODE derivative for the matrix exponential: the flow
`t ↦ NormedSpace.exp (t • A) *ᵥ x₀` satisfies `x'(t) = A *ᵥ x(t)` at every `t : ℝ`. -/
theorem hasDerivAt_exp_smul_mulVec (A : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ x₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) t := by
  rw [Matrix.mulVec_mulVec]
  open scoped Matrix.Norms.Operator in
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ x₀
        map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ x₀
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M x₀ }
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  exact L.hasFDerivAt.comp_hasDerivAt t hexp

/-- Exact semigroup property for the matrix exponential flow:
`exp((t + τ) • A) *ᵥ x₀ = exp(τ • A) *ᵥ (exp(t • A) *ᵥ x₀)`. -/
theorem exp_add_smul_mulVec (A : Matrix n n ℝ) (x₀ : n → ℝ) (t τ : ℝ) :
    NormedSpace.exp ((t + τ) • A) *ᵥ x₀ =
      NormedSpace.exp (τ • A) *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀) := by
  have hcomm : Commute (τ • A) (t • A) :=
    ((Commute.refl A).smul_left τ).smul_right t
  rw [add_comm t τ, add_smul, Matrix.exp_add_of_commute _ _ hcomm, Matrix.mulVec_mulVec]

end MatrixPropagators

end NumericalAnalysis
