module

public import PaperLib.Probability.Concentration.SubGamma
public import TauCeti.Probability.Moments.SubExponential

import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Two-Parameter Sub-Exponential Random Variables and Wainwright's Bernstein Inequality

This module develops Martin Wainwright's two-parameter sub-exponential moment-generating function
class `ProbabilityTheory.HasSubexponentialParamMGF` with variance proxy `ν` and scale parameter `α`,
its closure properties and bridges to sub-Gaussian, Vershynin one-parameter sub-exponential, and
two-sided sub-gamma classes, and its sharp Gaussian-to-exponential Bernstein tail inequalities for
single variables, independent sums, and weighted linear combinations:

1. **Two-parameter sub-exponential MGF predicate**: `HasSubexponentialParamMGF X ν α μ` requires
   `0 ≤ ν`, `0 < α`, `Integrable X μ`, and `mgf (fun ω ↦ X ω - μ[X]) μ t ≤ exp (ν ^ 2 * t ^ 2 / 2)`
   with centered exponential integrability for all `|t| < α⁻¹`.
2. **Closure, bridges, and canonical witnesses**: congruence, constant/zero laws, centering,
   constant shifts, negation, monotonicity, exact and bounded-coefficient (`|c| ≤ B`) scaling,
   bridges with `HasSubgaussianMGF`, `TauCeti.Probability.HasSubexponentialMGF`, and
   `HasTwoSidedSubGammaMGF`, Laplace membership and non-sub-Gaussian separation, and a geometric
   heavy-tailed negative witness.
3. **Single-variable Chernoff bounds and independent linear combinations**: sub-Gaussian tail
   `exp (-t ^ 2 / (2 * ν ^ 2))` on `[0, ν ^ 2 / α]` and exponential tail `exp (-t / (2 * α))` on
   `[ν ^ 2 / α, ∞)` (via left-sided limits as `λ → (α⁻¹)⁻` with no endpoint integrability needed),
   independent sum closure, and two-regime Bernstein tail bounds for `∑ i, a i * X i`.

## Main declarations

* `ProbabilityTheory.HasSubexponentialParamMGF`, `ProbabilityTheory.hasSubexponentialParamMGF_def`,
  `ProbabilityTheory.hasSubexponentialParamMGF_iff`,
  `ProbabilityTheory.hasSubexponentialParamMGF_of_integral_eq_zero`
* `ProbabilityTheory.hasSubexponentialParamMGF_const`,
  `ProbabilityTheory.HasSubexponentialParamMGF.center`,
  `ProbabilityTheory.HasSubexponentialParamMGF.add_const`,
  `ProbabilityTheory.HasSubexponentialParamMGF.neg`,
  `ProbabilityTheory.HasSubexponentialParamMGF.mono`,
  `ProbabilityTheory.HasSubexponentialParamMGF.const_mul`,
  `ProbabilityTheory.HasSubexponentialParamMGF.const_mul_of_abs_le`
* `ProbabilityTheory.HasSubgaussianMGF.hasSubexponentialParamMGF_of_centered`,
  `ProbabilityTheory.HasSubgaussianMGF.hasSubexponentialParamMGF`,
  `ProbabilityTheory.HasSubexponentialParamMGF.of_hasSubexponentialMGF`,
  `ProbabilityTheory.HasSubexponentialParamMGF.hasSubexponentialMGF`,
  `ProbabilityTheory.HasTwoSidedSubGammaMGF.hasSubexponentialParamMGF_of_centered`,
  `ProbabilityTheory.HasTwoSidedSubGammaMGF.hasSubexponentialParamMGF`
* `ProbabilityTheory.HasSubexponentialParamMGF.measureReal_sub_ge_le_of_le`,
  `ProbabilityTheory.HasSubexponentialParamMGF.measureReal_abs_sub_ge_le_of_le`,
  `ProbabilityTheory.HasSubexponentialParamMGF.measureReal_abs_sub_gt_le_of_le`,
  `ProbabilityTheory.HasSubexponentialParamMGF.measureReal_sub_ge_le_of_ge`,
  `ProbabilityTheory.HasSubexponentialParamMGF.measureReal_abs_sub_ge_le_of_ge`,
  `ProbabilityTheory.HasSubexponentialParamMGF.measureReal_abs_sub_gt_le_of_ge`
* `ProbabilityTheory.HasSubexponentialParamMGF.sum_of_iIndepFun`,
  `ProbabilityTheory.iIndepFun.hasSubexponentialParamMGF_sum_mul_of_abs_le`,
  `ProbabilityTheory.iIndepFun.hasSubexponentialParamMGF_sum_mul_sup`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_sum_mul_gt_le_of_le`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_sum_mul_gt_le_of_ge`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_sum_mul_ge_le_of_le`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_sum_mul_ge_le_of_ge`
* `ProbabilityTheory.hasSubexponentialParamMGF_laplaceMeasure`,
  `ProbabilityTheory.exists_nontrivial_hasSubexponentialParamMGF_and_not_hasSubgaussianMGF`,
  `ProbabilityTheory.exists_nontrivial_not_hasSubexponentialParamMGF`

## References

* Takeru Matsuda, Yuji Nakatsukasa, *Polynomial approximation of noisy functions*,
  arXiv:2410.02317 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace ProbabilityTheory

/-! ### 1. Definition and basic projections -/

section Definitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real random variable `X` has a two-parameter sub-exponential moment-generating function with
variance proxy `ν` and scale parameter `α` under `μ` if `0 ≤ ν`, `0 < α`, `X` is `μ`-integrable,
and for every `t : ℝ` with `|t| < α⁻¹`, `exp (t * (X - μ[X]))` is `μ`-integrable and satisfies
`mgf (fun ω ↦ X ω - μ[X]) μ t ≤ exp (ν ^ 2 * t ^ 2 / 2)`. -/
def HasSubexponentialParamMGF (X : Ω → ℝ) (ν α : ℝ) (μ : Measure Ω := by volume_tac) : Prop :=
  0 ≤ ν ∧ 0 < α ∧ Integrable X μ ∧
    (∀ t : ℝ, |t| < α⁻¹ → Integrable (fun ω ↦ Real.exp (t * (X ω - μ[X]))) μ) ∧
    ∀ t : ℝ, |t| < α⁻¹ → mgf (fun ω ↦ X ω - μ[X]) μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2)

/-- Definitional unfolding of `HasSubexponentialParamMGF`. -/
lemma hasSubexponentialParamMGF_def (X : Ω → ℝ) (ν α : ℝ) (μ : Measure Ω) :
    HasSubexponentialParamMGF X ν α μ =
      (0 ≤ ν ∧ 0 < α ∧ Integrable X μ ∧
        (∀ t : ℝ, |t| < α⁻¹ → Integrable (fun ω ↦ Real.exp (t * (X ω - μ[X]))) μ) ∧
        ∀ t : ℝ, |t| < α⁻¹ → mgf (fun ω ↦ X ω - μ[X]) μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2)) := rfl

/-- Unfolding characterization of `HasSubexponentialParamMGF`. -/
@[simp, grind =]
lemma hasSubexponentialParamMGF_iff {X : Ω → ℝ} {ν α : ℝ} {μ : Measure Ω} :
    HasSubexponentialParamMGF X ν α μ ↔
      0 ≤ ν ∧ 0 < α ∧ Integrable X μ ∧
        (∀ t : ℝ, |t| < α⁻¹ → Integrable (fun ω ↦ Real.exp (t * (X ω - μ[X]))) μ) ∧
        ∀ t : ℝ, |t| < α⁻¹ → mgf (fun ω ↦ X ω - μ[X]) μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2) :=
  Iff.rfl

end Definitions

section BasicAPI
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {ν α : ℝ}

/-- Nonnegativity of the variance proxy `ν` for `HasSubexponentialParamMGF X ν α μ`. -/
lemma HasSubexponentialParamMGF.ν_nonneg (h : HasSubexponentialParamMGF X ν α μ) : 0 ≤ ν := h.1

/-- Strict positivity of the scale parameter `α` for `HasSubexponentialParamMGF X ν α μ`. -/
lemma HasSubexponentialParamMGF.α_pos (h : HasSubexponentialParamMGF X ν α μ) : 0 < α := h.2.1

/-- Integrability of `X` under `μ` from `HasSubexponentialParamMGF X ν α μ`. -/
lemma HasSubexponentialParamMGF.integrable (h : HasSubexponentialParamMGF X ν α μ) :
    Integrable X μ := h.2.2.1

/-- Almost-everywhere measurability of `X` from `HasSubexponentialParamMGF X ν α μ`. -/
lemma HasSubexponentialParamMGF.aemeasurable (h : HasSubexponentialParamMGF X ν α μ) :
    AEMeasurable X μ := h.integrable.aemeasurable

/-- Almost-everywhere strong measurability of `X` from `HasSubexponentialParamMGF X ν α μ`. -/
lemma HasSubexponentialParamMGF.aestronglyMeasurable (h : HasSubexponentialParamMGF X ν α μ) :
    AEStronglyMeasurable X μ := h.integrable.aestronglyMeasurable

/-- Centered exponential integrability for `HasSubexponentialParamMGF X ν α μ` when `|t| < α⁻¹`. -/
lemma HasSubexponentialParamMGF.integrable_exp_mul_centered (h : HasSubexponentialParamMGF X ν α μ)
    {t : ℝ} (ht : |t| < α⁻¹) : Integrable (fun ω ↦ Real.exp (t * (X ω - μ[X]))) μ := h.2.2.2.1 t ht

/-- Centered MGF upper bound for `HasSubexponentialParamMGF X ν α μ` when `|t| < α⁻¹`. -/
lemma HasSubexponentialParamMGF.centered_mgf_le (h : HasSubexponentialParamMGF X ν α μ) {t : ℝ}
    (ht : |t| < α⁻¹) : mgf (fun ω ↦ X ω - μ[X]) μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2) := h.2.2.2.2 t ht

/-- Constructor for `HasSubexponentialParamMGF` when `X` has zero expectation `μ[X] = 0`. -/
theorem hasSubexponentialParamMGF_of_integral_eq_zero (hν : 0 ≤ ν) (hα : 0 < α)
    (hX : Integrable X μ) (hmean : μ[X] = 0)
    (hint : ∀ t : ℝ, |t| < α⁻¹ → Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hmgf : ∀ t : ℝ, |t| < α⁻¹ → mgf X μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2)) :
    HasSubexponentialParamMGF X ν α μ :=
  ⟨hν, hα, hX, fun t ht ↦ by simpa only [hmean, sub_zero] using hint t ht,
    fun t ht ↦ by simpa only [hmean, sub_zero] using hmgf t ht⟩

/-- Uncentered exponential integrability for a zero-mean `(ν, α)`-sub-exponential variable. -/
theorem HasSubexponentialParamMGF.integrable_exp_mul_of_integral_eq_zero
    (h : HasSubexponentialParamMGF X ν α μ) (hmean : μ[X] = 0) {t : ℝ} (ht : |t| < α⁻¹) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  simpa only [hmean, sub_zero] using h.integrable_exp_mul_centered ht

/-- Uncentered MGF bound for a zero-mean `(ν, α)`-sub-exponential variable when `|t| < α⁻¹`. -/
theorem HasSubexponentialParamMGF.mgf_le_of_integral_eq_zero
    (h : HasSubexponentialParamMGF X ν α μ) (hmean : μ[X] = 0) {t : ℝ} (ht : |t| < α⁻¹) :
    mgf X μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2) := by
  simpa only [hmean, sub_zero] using h.centered_mgf_le ht

/-- Almost-everywhere congruence for `HasSubexponentialParamMGF`. -/
theorem HasSubexponentialParamMGF.congr (h : HasSubexponentialParamMGF X ν α μ) (hXY : X =ᵐ[μ] Y) :
    HasSubexponentialParamMGF Y ν α μ := by
  have hsub : (fun ω ↦ X ω - μ[X]) =ᵐ[μ] fun ω ↦ Y ω - μ[Y] :=
    hXY.mono fun ω hω ↦ by dsimp; rw [hω, integral_congr_ae hXY]
  exact ⟨h.ν_nonneg, h.α_pos, h.integrable.congr hXY, fun _ ht ↦
    (h.integrable_exp_mul_centered ht).congr
      (hsub.mono fun _ (hω : X _ - μ[X] = Y _ - μ[Y]) ↦ by dsimp; rw [hω]),
    fun _ ht ↦ (mgf_congr hsub.symm).trans_le (h.centered_mgf_le ht)⟩

/-- Almost-everywhere equivalence of `HasSubexponentialParamMGF`. -/
lemma hasSubexponentialParamMGF_congr (hXY : X =ᵐ[μ] Y) :
    HasSubexponentialParamMGF X ν α μ ↔ HasSubexponentialParamMGF Y ν α μ :=
  ⟨fun h ↦ h.congr hXY, fun h ↦ h.congr hXY.symm⟩
end BasicAPI

/-! ### 2. Closure properties, bridges, and canonical witnesses -/

section ClosureAndBridges
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {ν ν' α α' : ℝ}

/-- Every constant random variable `fun _ ↦ c` is `(ν, α)`-sub-exponential on a probability space
for any `0 ≤ ν` and `0 < α`. -/
theorem hasSubexponentialParamMGF_const [IsProbabilityMeasure μ] (c : ℝ) (hν : 0 ≤ ν)
    (hα : 0 < α) : HasSubexponentialParamMGF (fun _ ↦ c) ν α μ := by
  have hmean : μ[fun _ : Ω ↦ c] = c := by simp
  refine ⟨hν, hα, integrable_const c, fun _ _ ↦ by simp [hmean], fun _ _ ↦ ?_⟩
  rw [show (fun _ : Ω ↦ c - μ[fun _ : Ω ↦ c]) = 0 from funext fun _ ↦ by simp [hmean],
    mgf_zero_fun, probReal_univ]
  exact Real.one_le_exp (by positivity)

/-- The zero random variable is `(ν, α)`-sub-exponential on a probability space (`0 ≤ ν`, `0 < α`).
-/
theorem hasSubexponentialParamMGF_zero [IsProbabilityMeasure μ] (hν : 0 ≤ ν) (hα : 0 < α) :
    HasSubexponentialParamMGF (0 : Ω → ℝ) ν α μ := hasSubexponentialParamMGF_const 0 hν hα

/-- Centering a `(ν, α)`-sub-exponential random variable preserves its parameters `(ν, α)`. -/
theorem HasSubexponentialParamMGF.center [IsProbabilityMeasure μ]
    (h : HasSubexponentialParamMGF X ν α μ) :
    HasSubexponentialParamMGF (fun ω ↦ X ω - μ[X]) ν α μ :=
  hasSubexponentialParamMGF_of_integral_eq_zero h.ν_nonneg h.α_pos
    (h.integrable.sub (integrable_const _))
    (by rw [integral_sub h.integrable (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]) (fun _ ht ↦ h.integrable_exp_mul_centered ht) (fun _ ht ↦ h.centered_mgf_le ht)

/-- Shifting a `(ν, α)`-sub-exponential random variable by a constant `c` preserves `(ν, α)`. -/
theorem HasSubexponentialParamMGF.add_const [IsProbabilityMeasure μ]
    (h : HasSubexponentialParamMGF X ν α μ) (c : ℝ) :
    HasSubexponentialParamMGF (fun ω ↦ X ω + c) ν α μ := by
  have hcenter : (fun ω ↦ (X ω + c) - μ[fun ω ↦ X ω + c]) = fun ω ↦ X ω - μ[X] := by
    funext ω
    rw [integral_add h.integrable (integrable_const c), integral_const, probReal_univ, one_smul]
    ring
  refine ⟨h.ν_nonneg, h.α_pos, h.integrable.add (integrable_const c), fun t ht ↦ ?_,
    fun _ ht ↦ hcenter ▸ h.centered_mgf_le ht⟩
  rw [congrArg (fun f : Ω → ℝ ↦ fun ω ↦ Real.exp (t * f ω)) hcenter]
  exact h.integrable_exp_mul_centered ht

/-- Negating a `(ν, α)`-sub-exponential random variable preserves its parameters `(ν, α)`. -/
theorem HasSubexponentialParamMGF.neg (h : HasSubexponentialParamMGF X ν α μ) :
    HasSubexponentialParamMGF (-X) ν α μ := by
  have hmean : μ[-X] = -μ[X] := integral_neg X
  have hcenter : (fun ω ↦ (-X) ω - μ[-X]) = -(fun ω ↦ X ω - μ[X]) := by
    funext ω; rw [hmean]; simp only [Pi.neg_apply]; ring
  refine ⟨h.ν_nonneg, h.α_pos, h.integrable.neg, fun t ht ↦ ?_, fun _ ht ↦ ?_⟩
  · rw [show (fun ω ↦ Real.exp (t * ((-X) ω - μ[-X]))) =
        fun ω ↦ Real.exp ((-t) * (X ω - μ[X])) by
      funext ω; rw [hmean]; simp only [Pi.neg_apply]; congr 1; ring]
    exact h.integrable_exp_mul_centered (by simpa only [abs_neg] using ht)
  · rw [hcenter, mgf_neg]
    exact (h.centered_mgf_le (by simpa only [abs_neg] using ht)).trans_eq (by congr 1; ring)

/-- Monotonicity of `HasSubexponentialParamMGF` in both parameters (`ν ≤ ν'` and `α ≤ α'`). -/
theorem HasSubexponentialParamMGF.mono (h : HasSubexponentialParamMGF X ν α μ)
    (hν : ν ≤ ν') (hα : α ≤ α') : HasSubexponentialParamMGF X ν' α' μ := by
  have hinv : α'⁻¹ ≤ α⁻¹ := inv_anti₀ h.α_pos hα
  refine ⟨h.ν_nonneg.trans hν, h.α_pos.trans_le hα, h.integrable,
    fun _ ht ↦ h.integrable_exp_mul_centered (ht.trans_le hinv), fun _ ht ↦ ?_⟩
  refine (h.centered_mgf_le (ht.trans_le hinv)).trans (Real.exp_le_exp.mpr ?_)
  have hsq : ν ^ 2 ≤ ν' ^ 2 := sq_le_sq' (by linarith [h.ν_nonneg]) hν
  gcongr

/-- Non-zero scalar multiplication scales `(ν, α)` to `(|c| * ν, |c| * α)`. -/
theorem HasSubexponentialParamMGF.const_mul (h : HasSubexponentialParamMGF X ν α μ)
    {c : ℝ} (hc : c ≠ 0) :
    HasSubexponentialParamMGF (fun ω ↦ c * X ω) (|c| * ν) (|c| * α) μ := by
  have hc_abs : 0 < |c| := abs_pos.mpr hc
  have hmean : μ[fun ω ↦ c * X ω] = c * μ[X] := integral_const_mul c X
  have hcenter : (fun ω ↦ c * X ω - μ[fun ω ↦ c * X ω]) = fun ω ↦ c * (X ω - μ[X]) := by
    funext ω; rw [hmean]; ring
  have hct {t : ℝ} (ht : |t| < (|c| * α)⁻¹) : |c * t| < α⁻¹ := by
    rw [abs_mul]; rw [mul_inv] at ht; exact (lt_inv_mul_iff₀ hc_abs).mp ht
  refine ⟨mul_nonneg (abs_nonneg c) h.ν_nonneg, mul_pos hc_abs h.α_pos, h.integrable.const_mul c,
    fun t ht ↦ ?_, fun _ ht ↦ ?_⟩
  · rw [show (fun ω ↦ Real.exp (t * (c * X ω - μ[fun ω ↦ c * X ω]))) =
        fun ω ↦ Real.exp ((c * t) * (X ω - μ[X])) by funext ω; rw [hmean]; congr 1; ring]
    exact h.integrable_exp_mul_centered (hct ht)
  · rw [hcenter, mgf_const_mul]
    refine (h.centered_mgf_le (hct ht)).trans_eq ?_
    congr 1; rw [mul_pow, mul_pow, sq_abs]; ring

/-- Uniform bounded-coefficient scaling: if `X` is `(ν, α)`-sub-exponential on a probability space
and `|c| ≤ B` with `0 < B` (including `c = 0`), then `c * X` is `(|c| * ν, B * α)`-sub-exponential.
-/
theorem HasSubexponentialParamMGF.const_mul_of_abs_le [IsProbabilityMeasure μ]
    (h : HasSubexponentialParamMGF X ν α μ) {c B : ℝ} (hB : 0 < B) (hcB : |c| ≤ B) :
    HasSubexponentialParamMGF (fun ω ↦ c * X ω) (|c| * ν) (B * α) μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa only [abs_zero, zero_mul] using
      hasSubexponentialParamMGF_const 0 le_rfl (mul_pos hB h.α_pos)
  · exact (h.const_mul hc).mono le_rfl (mul_le_mul_of_nonneg_right hcB h.α_pos.le)

/-- **Sub-Gaussian bridge (centered)**: if `X` is integrable and `X - μ[X]` has a sub-Gaussian MGF
with variance proxy `σ ^ 2` (`0 ≤ σ`), then `HasSubexponentialParamMGF X σ α μ` for any `α > 0`. -/
theorem HasSubgaussianMGF.hasSubexponentialParamMGF_of_centered {σ α : ℝ} (hX : Integrable X μ)
    (hsg : HasSubgaussianMGF (fun ω ↦ X ω - μ[X]) ⟨σ ^ 2, sq_nonneg σ⟩ μ) (hσ : 0 ≤ σ)
    (hα : 0 < α) : HasSubexponentialParamMGF X σ α μ :=
  ⟨hσ, hα, hX, fun t _ ↦ hsg.integrable_exp_mul t, fun t _ ↦ hsg.mgf_le t⟩

/-- **Sub-Gaussian bridge (zero-mean)**: on a probability space, if `X` has a sub-Gaussian MGF with
variance proxy `σ ^ 2` (`0 ≤ σ`), then `HasSubexponentialParamMGF X σ α μ` for every `α > 0`. -/
theorem HasSubgaussianMGF.hasSubexponentialParamMGF [IsProbabilityMeasure μ] {σ α : ℝ}
    (hsg : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ μ) (hσ : 0 ≤ σ) (hα : 0 < α) :
    HasSubexponentialParamMGF X σ α μ :=
  HasSubgaussianMGF.hasSubexponentialParamMGF_of_centered hsg.integrable
    (by simpa only [hsg.integral_eq_zero, sub_zero] using hsg) hσ hα

/-- **Bridge from Vershynin's one-parameter `TauCeti.Probability.HasSubexponentialMGF`**:
if `X` is sub-exponential with parameter `K`, then `HasSubexponentialParamMGF X (√2 * K) K μ`. -/
theorem HasSubexponentialParamMGF.of_hasSubexponentialMGF [IsProbabilityMeasure μ] {K : ℝ}
    (h : TauCeti.Probability.HasSubexponentialMGF X K μ) :
    HasSubexponentialParamMGF X (√2 * K) K μ := by
  have hK : 0 < K := h.parameter_pos
  refine ⟨by positivity, hK, h.integrable, fun t ht ↦ h.integrable_exp_mul_centered t ht.le,
    fun t ht ↦ (h.centered_mgf_le t ht.le).trans_eq ?_⟩
  congr 1; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring

/-- **Bridge to Vershynin's one-parameter `TauCeti.Probability.HasSubexponentialMGF`**:
`HasSubexponentialParamMGF X ν α μ` implies `HasSubexponentialMGF X (max (ν / √2) (2 * α)) μ`. -/
theorem HasSubexponentialParamMGF.hasSubexponentialMGF [IsProbabilityMeasure μ]
    (h : HasSubexponentialParamMGF X ν α μ) :
    TauCeti.Probability.HasSubexponentialMGF X (max (ν / √2) (2 * α)) μ := by
  set K : ℝ := max (ν / √2) (2 * α)
  have hK_pos : 0 < K := (mul_pos two_pos h.α_pos).trans_le (le_max_right _ _)
  have hinv_lt : K⁻¹ < α⁻¹ :=
    (inv_lt_inv₀ hK_pos h.α_pos).mpr (by linarith [h.α_pos, le_max_right (ν / √2) (2 * α)])
  refine ⟨hK_pos, h.integrable,
    fun _ ht ↦ h.integrable_exp_mul_centered (ht.trans_lt hinv_lt), fun t ht ↦ ?_⟩
  refine (h.centered_mgf_le (ht.trans_lt hinv_lt)).trans (Real.exp_le_exp.mpr ?_)
  have hν_le : ν ≤ √2 * K :=
    mul_comm K √2 ▸ (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp (le_max_left _ _)
  have hsq : ν ^ 2 ≤ (√2 * K) ^ 2 := sq_le_sq' (by linarith [h.ν_nonneg]) hν_le
  rw [mul_pow, Real.sq_sqrt zero_le_two] at hsq; nlinarith [sq_nonneg t]

/-- **Sub-gamma bridge (centered)**: if `X` is `μ`-integrable and `X - μ[X]` satisfies
`HasTwoSidedSubGammaMGF` with `(v, c)` (`0 < c`), then `HasSubexponentialParamMGF X √(2*v) (2*c) μ`.
-/
theorem HasTwoSidedSubGammaMGF.hasSubexponentialParamMGF_of_centered {v c : ℝ≥0}
    (hX : Integrable X μ) (hsg : HasTwoSidedSubGammaMGF (fun ω ↦ X ω - μ[X]) v c μ) (hc : 0 < c) :
    HasSubexponentialParamMGF X √(2 * (v : ℝ)) (2 * (c : ℝ)) μ := by
  have hc' : (0 : ℝ) < c := hc
  have hct_half {t : ℝ} (ht : |t| < (2 * (c : ℝ))⁻¹) : (c : ℝ) * |t| < 1 / 2 := by
    rw [← one_div] at ht; linarith [(lt_div_iff₀' (by positivity : 0 < 2 * (c : ℝ))).mp ht]
  refine ⟨Real.sqrt_nonneg _, by positivity, hX,
    fun _ ht ↦ hsg.integrable_exp_mul (by linarith [hct_half ht]), fun t ht ↦ ?_⟩
  have hhalf : (c : ℝ) * |t| < 1 / 2 := hct_half ht
  refine (hsg.mgf_le (by linarith)).trans (Real.exp_le_exp.mpr ?_)
  rw [Real.sq_sqrt (by positivity)]
  exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)).trans_eq (by ring)

/-- **Sub-gamma bridge (zero-mean)**: on a probability space, `HasTwoSidedSubGammaMGF X v c μ`
(`0 < c`) implies `HasSubexponentialParamMGF X √(2 * v) (2 * c) μ`. -/
theorem HasTwoSidedSubGammaMGF.hasSubexponentialParamMGF [IsProbabilityMeasure μ] {v c : ℝ≥0}
    (hsg : HasTwoSidedSubGammaMGF X v c μ) (hc : 0 < c) :
    HasSubexponentialParamMGF X √(2 * (v : ℝ)) (2 * (c : ℝ)) μ :=
  HasTwoSidedSubGammaMGF.hasSubexponentialParamMGF_of_centered hsg.integrable
    (by simpa only [hsg.integral_eq_zero, sub_zero] using hsg) hc
end ClosureAndBridges

/-! ### 3. Single-variable Chernoff bounds (Wainwright Proposition 2.9) -/

section SingleVariableTail
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {ν α : ℝ}

private lemma measureReal_sub_ge_le_exp_tilt (h : HasSubexponentialParamMGF X ν α μ)
    (t : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hrα : r < α⁻¹) :
    μ.real {ω | t ≤ X ω - μ[X]} ≤ Real.exp (-r * t + ν ^ 2 * r ^ 2 / 2) := by
  have hr_abs : |r| < α⁻¹ := by rwa [abs_of_nonneg hr0]
  exact (measure_ge_le_exp_mul_mgf t hr0 (h.integrable_exp_mul_centered hr_abs)).trans
    ((mul_le_mul_of_nonneg_left (h.centered_mgf_le hr_abs) (Real.exp_nonneg _)).trans_eq
      (Real.exp_add _ _).symm)

private lemma measureReal_sub_ge_le_exp_limit (h : HasSubexponentialParamMGF X ν α μ) (t : ℝ) :
    μ.real {ω | t ≤ X ω - μ[X]} ≤ Real.exp (-t / α + ν ^ 2 / (2 * α ^ 2)) := by
  have hev : ∀ᶠ r in 𝓝[<] α⁻¹,
      μ.real {ω | t ≤ X ω - μ[X]} ≤ Real.exp (-r * t + ν ^ 2 * r ^ 2 / 2) := by
    filter_upwards [Ioo_mem_nhdsLT (inv_pos.mpr h.α_pos)] with r hr
    exact measureReal_sub_ge_le_exp_tilt h t hr.1.le hr.2
  have htend : Tendsto (fun r : ℝ ↦ Real.exp (-r * t + ν ^ 2 * r ^ 2 / 2)) (𝓝[<] α⁻¹)
      (𝓝 (Real.exp (-α⁻¹ * t + ν ^ 2 * (α⁻¹) ^ 2 / 2))) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  exact (ge_of_tendsto htend hev).trans_eq (by congr 1; field_simp)

/-- **One-sided sub-Gaussian regime (`0 ≤ t ≤ ν ^ 2 / α`)**: for a `(ν, α)`-sub-exponential
random variable `X` on a probability space,
`μ.real {ω | t ≤ X ω - μ[X]} ≤ exp (-t ^ 2 / (2 * ν ^ 2))`. -/
theorem HasSubexponentialParamMGF.measureReal_sub_ge_le_of_le
    (h : HasSubexponentialParamMGF X ν α μ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ ν ^ 2 / α) :
    μ.real {ω | t ≤ X ω - μ[X]} ≤ Real.exp (-t ^ 2 / (2 * ν ^ 2)) := by
  rcases h.ν_nonneg.eq_or_lt with rfl | hν_pos
  · have ht_eq : t = 0 := le_antisymm (by simpa using ht) ht0; subst ht_eq
    simp only [sq, mul_zero, neg_zero, zero_div, Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  · rcases ht.lt_or_eq with ht_lt | rfl
    · have hrα : t / ν ^ 2 < α⁻¹ := by
        rw [div_lt_iff₀ (sq_pos_of_pos hν_pos), ← div_eq_inv_mul]; exact ht_lt
      refine (measureReal_sub_ge_le_exp_tilt h t (by positivity) hrα).trans_eq ?_
      congr 1; field_simp; ring
    · refine (measureReal_sub_ge_le_exp_limit h (ν ^ 2 / α)).trans_eq ?_
      have hα0 : α ≠ 0 := h.α_pos.ne'; have hν0 : ν ≠ 0 := hν_pos.ne'
      congr 1; field_simp; ring

/-- **Two-sided sub-Gaussian regime (`0 ≤ t ≤ ν ^ 2 / α`, weak inequality)**:
`μ.real {ω | t ≤ |X ω - μ[X]|} ≤ 2 * exp (-t ^ 2 / (2 * ν ^ 2))`. -/
theorem HasSubexponentialParamMGF.measureReal_abs_sub_ge_le_of_le
    (h : HasSubexponentialParamMGF X ν α μ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ ν ^ 2 / α) :
    μ.real {ω | t ≤ |X ω - μ[X]|} ≤ 2 * Real.exp (-t ^ 2 / (2 * ν ^ 2)) := by
  have hneg_eq : {ω | t ≤ -(X ω - μ[X])} = {ω | t ≤ (-X) ω - μ[-X]} := by
    ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg]; ring_nf
  refine (TauCeti.measureReal_le_abs_le_add).trans ?_
  rw [hneg_eq]
  exact (add_le_add (h.measureReal_sub_ge_le_of_le ht0 ht)
    (h.neg.measureReal_sub_ge_le_of_le ht0 ht)).trans_eq (by ring)

/-- **Two-sided sub-Gaussian regime (`0 ≤ t ≤ ν ^ 2 / α`, strict inequality)**:
`μ.real {ω | t < |X ω - μ[X]|} ≤ 2 * exp (-t ^ 2 / (2 * ν ^ 2))`. -/
theorem HasSubexponentialParamMGF.measureReal_abs_sub_gt_le_of_le
    (h : HasSubexponentialParamMGF X ν α μ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ ν ^ 2 / α) :
    μ.real {ω | t < |X ω - μ[X]|} ≤ 2 * Real.exp (-t ^ 2 / (2 * ν ^ 2)) :=
  (measureReal_mono (s₁ := {ω | t < |X ω - μ[X]|}) (s₂ := {ω | t ≤ |X ω - μ[X]|})
    fun _ hω ↦ hω.out.le).trans (h.measureReal_abs_sub_ge_le_of_le ht0 ht)

/-- **One-sided exponential regime (`ν ^ 2 / α ≤ t`)**: for a `(ν, α)`-sub-exponential random
variable `X` on a probability space, `μ.real {ω | t ≤ X ω - μ[X]} ≤ exp (-t / (2 * α))`. -/
theorem HasSubexponentialParamMGF.measureReal_sub_ge_le_of_ge
    (h : HasSubexponentialParamMGF X ν α μ) {t : ℝ} (ht : ν ^ 2 / α ≤ t) :
    μ.real {ω | t ≤ X ω - μ[X]} ≤ Real.exp (-t / (2 * α)) := by
  refine (measureReal_sub_ge_le_exp_limit h t).trans (Real.exp_le_exp.mpr ?_)
  have hα : 0 < α := h.α_pos
  have hνt : ν ^ 2 ≤ t * α := (div_le_iff₀ hα).mp ht
  have hdiv : ν ^ 2 / (2 * α ^ 2) ≤ t / (2 * α) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hhalf : -t / α + t / (2 * α) = -t / (2 * α) := by have : α ≠ 0 := hα.ne'; field_simp; ring
  linarith

/-- **Two-sided exponential regime (`ν ^ 2 / α ≤ t`, weak inequality)**:
`μ.real {ω | t ≤ |X ω - μ[X]|} ≤ 2 * exp (-t / (2 * α))`. -/
theorem HasSubexponentialParamMGF.measureReal_abs_sub_ge_le_of_ge
    (h : HasSubexponentialParamMGF X ν α μ) {t : ℝ} (ht : ν ^ 2 / α ≤ t) :
    μ.real {ω | t ≤ |X ω - μ[X]|} ≤ 2 * Real.exp (-t / (2 * α)) := by
  have hneg_eq : {ω | t ≤ -(X ω - μ[X])} = {ω | t ≤ (-X) ω - μ[-X]} := by
    ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg]; ring_nf
  refine (TauCeti.measureReal_le_abs_le_add).trans ?_
  rw [hneg_eq]
  exact (add_le_add (h.measureReal_sub_ge_le_of_ge ht)
    (h.neg.measureReal_sub_ge_le_of_ge ht)).trans_eq (by ring)

/-- **Two-sided exponential regime (`ν ^ 2 / α ≤ t`, strict inequality)**:
`μ.real {ω | t < |X ω - μ[X]|} ≤ 2 * exp (-t / (2 * α))`. -/
theorem HasSubexponentialParamMGF.measureReal_abs_sub_gt_le_of_ge
    (h : HasSubexponentialParamMGF X ν α μ) {t : ℝ} (ht : ν ^ 2 / α ≤ t) :
    μ.real {ω | t < |X ω - μ[X]|} ≤ 2 * Real.exp (-t / (2 * α)) :=
  (measureReal_mono (s₁ := {ω | t < |X ω - μ[X]|}) (s₂ := {ω | t ≤ |X ω - μ[X]|})
    fun _ hω ↦ hω.out.le).trans (h.measureReal_abs_sub_ge_le_of_ge ht)

end SingleVariableTail

/-! ### 4. Independent sums and weighted linear combinations -/

section IndependentLinearCombinations
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **Independent sum stability**: if `(X i)` is mutually independent under `μ`, each `X i`
(`i ∈ s`) satisfies `HasSubexponentialParamMGF (X i) (ν i) (α i) μ`, and `α i ≤ B` (`0 < B`) for
all `i ∈ s`, then `∑ i ∈ s, X i` satisfies `HasSubexponentialParamMGF` with variance proxy
`√(∑ i ∈ s, (ν i) ^ 2)` and scale parameter `B`. -/
theorem HasSubexponentialParamMGF.sum_of_iIndepFun {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {ν α : ι → ℝ} {s : Finset ι} {B : ℝ}
    (hB : 0 < B) (hX : ∀ i ∈ s, HasSubexponentialParamMGF (X i) (ν i) (α i) μ)
    (hαB : ∀ i ∈ s, α i ≤ B) :
    HasSubexponentialParamMGF (fun ω ↦ ∑ i ∈ s, X i ω) √(∑ i ∈ s, (ν i) ^ 2) B μ := by
  let Y : ι → Ω → ℝ := fun i ↦ (fun x ↦ x - μ[X i]) ∘ X i
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun i x ↦ x - μ[X i]) fun _ ↦ measurable_id.sub_const _
  have hX_mono : ∀ i ∈ s, HasSubexponentialParamMGF (X i) (ν i) B μ :=
    fun i hi ↦ (hX i hi).mono le_rfl (hαB i hi)
  have hY_meas : ∀ i ∈ s, AEMeasurable (Y i) μ :=
    fun i hi ↦ (hX i hi).aemeasurable.sub_const _
  have hcenter : (fun ω ↦ (∑ i ∈ s, X i ω) - μ[fun ω ↦ ∑ i ∈ s, X i ω]) =
      fun ω ↦ ∑ i ∈ s, Y i ω := by
    funext ω
    rw [integral_finsetSum s fun i hi ↦ (hX i hi).integrable, ← Finset.sum_sub_distrib]; rfl
  refine ⟨Real.sqrt_nonneg _, hB, integrable_finsetSum s fun i hi ↦ (hX i hi).integrable,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [congrArg (fun f : Ω → ℝ ↦ fun ω ↦ Real.exp (t * f ω)) hcenter]
    exact hY_indep.integrable_exp_mul_fun_sum
      fun i hi ↦ (hX_mono i hi).integrable_exp_mul_centered ht
  · rw [hcenter, hY_indep.mgf_sum_of_aemeasurable hY_meas]
    calc ∏ i ∈ s, mgf (Y i) μ t
        ≤ ∏ i ∈ s, Real.exp ((ν i) ^ 2 * t ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg)
            fun i hi ↦ (hX_mono i hi).centered_mgf_le ht
      _ = Real.exp ((√(∑ i ∈ s, (ν i) ^ 2)) ^ 2 * t ^ 2 / 2) := by
          rw [← Real.exp_sum, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (ν i))]
          congr 1; rw [Finset.sum_mul, Finset.sum_div]

/-- **Weighted linear combination MGF bound (uniform coefficient bound `M`)**: if `(X i)` is
mutually independent on a finite index type `ι` with common parameters `(ν, α)` (`0 ≤ ν`, `0 < α`)
and `|a i| ≤ M` for all `i` with `0 < M`, then `∑ i, a i * X i` satisfies
`HasSubexponentialParamMGF` with parameters `(ν * √(∑ i, (a i) ^ 2), α * M)`. -/
theorem iIndepFun.hasSubexponentialParamMGF_sum_mul_of_abs_le [Fintype ι] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {ν α M : ℝ} (hν : 0 ≤ ν) (hα : 0 < α)
    (hX : ∀ i, HasSubexponentialParamMGF (X i) ν α μ)
    (a : ι → ℝ) (hM : 0 < M) (ha : ∀ i, |a i| ≤ M) :
    HasSubexponentialParamMGF (fun ω ↦ ∑ i : ι, a i * X i ω)
      (ν * √(∑ i : ι, (a i) ^ 2)) (α * M) μ := by
  have hsum := HasSubexponentialParamMGF.sum_of_iIndepFun
    (h_indep.comp (fun i x ↦ a i * x) fun _ ↦ measurable_const.mul measurable_id)
    (mul_pos hM hα) (s := Finset.univ)
    (fun i _ ↦ (hX i).const_mul_of_abs_le hM (ha i)) (fun _ _ ↦ le_rfl)
  have hparam : √(∑ i : ι, (|a i| * ν) ^ 2) = ν * √(∑ i : ι, (a i) ^ 2) := by
    have hrewrite : (∑ i : ι, (|a i| * ν) ^ 2) = ν ^ 2 * ∑ i : ι, (a i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, sq_abs, mul_comm]
    rw [hrewrite, Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν]
  rwa [hparam, mul_comm M α] at hsum

/-- **Weighted linear combination MGF bound (`L^∞` coefficient norm)**: on a nonempty finite index
type `ι`, if `(X i)` is mutually independent with common parameters `(ν, α)` and
`0 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)`, then `∑ i, a i * X i` satisfies
`HasSubexponentialParamMGF` with parameters
`(ν * √(∑ i, (a i) ^ 2), α * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|))`. -/
theorem iIndepFun.hasSubexponentialParamMGF_sum_mul_sup [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {ν α : ℝ}
    (hX : ∀ i, HasSubexponentialParamMGF (X i) ν α μ) (a : ι → ℝ)
    (hLinf : 0 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)) :
    HasSubexponentialParamMGF (fun ω ↦ ∑ i : ι, a i * X i ω)
      (ν * √(∑ i : ι, (a i) ^ 2))
      (α * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)) μ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact h_indep.hasSubexponentialParamMGF_sum_mul_of_abs_le (hX i₀).ν_nonneg (hX i₀).α_pos hX a
    hLinf (fun i ↦ Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i))

omit [IsProbabilityMeasure μ] in
private lemma integral_sum_mul_eq_zero_aux [Fintype ι] {X : ι → Ω → ℝ} {ν α : ℝ}
    (hX : ∀ i, HasSubexponentialParamMGF (X i) ν α μ) (hmean : ∀ i, μ[X i] = 0) (a : ι → ℝ) :
    μ[fun ω ↦ ∑ i : ι, a i * X i ω] = 0 := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hX i).integrable.const_mul (a i)]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean i, mul_zero]

/-- **Two-sided sub-Gaussian tail for weighted linear combinations (weak inequality, `0 < L∞`)**:
for independent zero-mean `(ν, α)`-sub-exponential coordinates `(X i)` on a nonempty finite index
type, with `L2 = √(∑ i, (a i) ^ 2)` and `Linf = sup_i |a i| > 0`, if
`0 ≤ t ≤ ν ^ 2 * L2 ^ 2 / (α * Linf)`, then
`μ.real {ω | t ≤ |∑ i, a i * X i ω|} ≤ 2 * exp (-t ^ 2 / (2 * ν ^ 2 * L2 ^ 2))`. -/
theorem iIndepFun.measureReal_abs_sum_mul_ge_le_of_le [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {ν α : ℝ}
    (hX : ∀ i, HasSubexponentialParamMGF (X i) ν α μ) (hmean : ∀ i, μ[X i] = 0) (a : ι → ℝ)
    (hLinf : 0 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|))
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ ν ^ 2 * (√(∑ i : ι, (a i) ^ 2)) ^ 2 /
      (α * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|))) :
    μ.real {ω | t ≤ |∑ i : ι, a i * X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ν ^ 2 * (√(∑ i : ι, (a i) ^ 2)) ^ 2)) := by
  have hS := h_indep.hasSubexponentialParamMGF_sum_mul_sup hX a hLinf
  have ht' : t ≤ (ν * √(∑ i : ι, (a i) ^ 2)) ^ 2 /
      (α * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)) := by rwa [mul_pow]
  simpa only [integral_sum_mul_eq_zero_aux hX hmean a, sub_zero, mul_pow, ← mul_assoc] using
    hS.measureReal_abs_sub_ge_le_of_le ht0 ht'

/-- **Two-sided exponential tail for weighted linear combinations (weak inequality, `0 < L∞`)**:
for independent zero-mean `(ν, α)`-sub-exponential coordinates `(X i)` on a nonempty finite index
type, with `L2 = √(∑ i, (a i) ^ 2)` and `Linf = sup_i |a i| > 0`, if
`ν ^ 2 * L2 ^ 2 / (α * Linf) ≤ t`, then
`μ.real {ω | t ≤ |∑ i, a i * X i ω|} ≤ 2 * exp (-t / (2 * α * Linf))`. -/
theorem iIndepFun.measureReal_abs_sum_mul_ge_le_of_ge [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {ν α : ℝ}
    (hX : ∀ i, HasSubexponentialParamMGF (X i) ν α μ) (hmean : ∀ i, μ[X i] = 0) (a : ι → ℝ)
    (hLinf : 0 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|))
    {t : ℝ}
    (ht : ν ^ 2 * (√(∑ i : ι, (a i) ^ 2)) ^ 2 /
      (α * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)) ≤ t) :
    μ.real {ω | t ≤ |∑ i : ι, a i * X i ω|} ≤
      2 * Real.exp (-t / (2 * α * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|))) := by
  have hS := h_indep.hasSubexponentialParamMGF_sum_mul_sup hX a hLinf
  have ht' : (ν * √(∑ i : ι, (a i) ^ 2)) ^ 2 /
      (α * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)) ≤ t := by rwa [mul_pow]
  simpa only [integral_sum_mul_eq_zero_aux hX hmean a, sub_zero, ← mul_assoc] using
    hS.measureReal_abs_sub_ge_le_of_ge ht'

/-- **Unconditional strict sub-Gaussian tail for weighted linear combinations**:
for independent zero-mean `(ν, α)`-sub-exponential coordinates `(X i)` on a nonempty finite index
type, let `L2 = √(∑ i, (a i) ^ 2)` and `Linf = sup_i |a i|` (allowing `Linf = 0`). For every
`0 ≤ t` satisfying `t * (α * Linf) ≤ ν ^ 2 * L2 ^ 2`,
`μ.real {ω | t < |∑ i, a i * X i ω|} ≤ 2 * exp (-t ^ 2 / (2 * ν ^ 2 * L2 ^ 2))`. -/
theorem iIndepFun.measureReal_abs_sum_mul_gt_le_of_le [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {ν α : ℝ}
    (hX : ∀ i, HasSubexponentialParamMGF (X i) ν α μ) (hmean : ∀ i, μ[X i] = 0) (a : ι → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * (α * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)) ≤
      ν ^ 2 * (√(∑ i : ι, (a i) ^ 2)) ^ 2) :
    μ.real {ω | t < |∑ i : ι, a i * X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ν ^ 2 * (√(∑ i : ι, (a i) ^ 2)) ^ 2)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set Linf : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)
  have hLinf0 : 0 ≤ Linf :=
    (abs_nonneg (a i₀)).trans (Finset.le_sup' (fun i ↦ |a i|) (Finset.mem_univ i₀))
  rcases hLinf0.eq_or_lt with h0 | hpos
  · have ha0 : ∀ i, a i = 0 := fun i ↦ abs_eq_zero.mp (le_antisymm
      ((Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i)).trans_eq h0.symm) (abs_nonneg _))
    rw [show {ω : Ω | t < |∑ i : ι, a i * X i ω|} = ∅ by ext; simp [ha0, ht0], measureReal_empty]
    positivity
  · exact (measureReal_mono (s₁ := {ω | t < |∑ i, a i * X i ω|})
      (s₂ := {ω | t ≤ |∑ i, a i * X i ω|}) fun _ hω ↦ hω.out.le).trans
      (h_indep.measureReal_abs_sum_mul_ge_le_of_le hX hmean a hpos ht0
        ((le_div_iff₀ (mul_pos (hX i₀).α_pos hpos)).mpr ht))

/-- **Unconditional strict exponential tail for weighted linear combinations**: for independent
zero-mean `(ν, α)`-sub-exponential coordinates `(X i)` on a nonempty finite index type, let
`L2 = √(∑ i, (a i) ^ 2)` and `Linf = sup_i |a i|` (allowing `Linf = 0`). If
`ν ^ 2 * L2 ^ 2 ≤ t * (α * Linf)` and `0 < t ∨ 0 < Linf`, then
`μ.real {ω | t < |∑ i, a i * X i ω|} ≤ 2 * exp (-t / (2 * α * Linf))`. -/
theorem iIndepFun.measureReal_abs_sum_mul_gt_le_of_ge [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {ν α : ℝ}
    (hX : ∀ i, HasSubexponentialParamMGF (X i) ν α μ) (hmean : ∀ i, μ[X i] = 0) (a : ι → ℝ) {t : ℝ}
    (ht : ν ^ 2 * (√(∑ i : ι, (a i) ^ 2)) ^ 2 ≤
      t * (α * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)))
    (htL : 0 < t ∨ 0 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)) :
    μ.real {ω | t < |∑ i : ι, a i * X i ω|} ≤
      2 * Real.exp (-t / (2 * α * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|))) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set Linf : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)
  rcases ((abs_nonneg (a i₀)).trans (Finset.le_sup' (fun i ↦ |a i|) (Finset.mem_univ i₀))).eq_or_lt
    with h0 | hpos
  · have ht_pos : 0 < t := htL.resolve_right (by linarith)
    have ha0 : ∀ i, a i = 0 := fun i ↦ abs_eq_zero.mp (le_antisymm
      ((Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i)).trans_eq h0.symm) (abs_nonneg _))
    rw [show {ω : Ω | t < |∑ i : ι, a i * X i ω|} = ∅ by ext; simp [ha0, ht_pos.le],
      measureReal_empty]; positivity
  · exact (measureReal_mono (s₁ := {ω | t < |∑ i, a i * X i ω|})
      (s₂ := {ω | t ≤ |∑ i, a i * X i ω|}) fun _ hω ↦ hω.out.le).trans
      (h_indep.measureReal_abs_sum_mul_ge_le_of_ge hX hmean a hpos
        ((div_le_iff₀ (mul_pos (hX i₀).α_pos hpos)).mpr ht))
end IndependentLinearCombinations

/-! ### 5. Canonical Laplace bridge and `[Nontrivial]` separation witnesses -/

section Witnesses

/-- **Laplace membership**: for any location `m : ℝ` and positive scale `b : ℝ≥0` (`0 < b`), under
`TauCeti.Probability.laplaceMeasure m b`, the coordinate variable `id : ℝ → ℝ` satisfies
`HasSubexponentialParamMGF id (2 * b) (2 * b) (TauCeti.Probability.laplaceMeasure m b)`. -/
theorem hasSubexponentialParamMGF_laplaceMeasure (m : ℝ) {b : ℝ≥0} (hb : 0 < b) :
    HasSubexponentialParamMGF (fun x : ℝ ↦ x) (2 * (b : ℝ)) (2 * (b : ℝ))
      (TauCeti.Probability.laplaceMeasure m b) := by
  have hb' : (0 : ℝ) < b := hb
  have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure m b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb' m
  have hsg := hasTwoSidedSubGammaMGF_sub_laplaceMeasure m hb
  have hmean : (TauCeti.Probability.laplaceMeasure m b)[fun x : ℝ ↦ x] = m :=
    TauCeti.Probability.integral_id_laplaceMeasure hb' m
  have hint : Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.laplaceMeasure m b) :=
    (hsg.integrable.add (integrable_const m)).congr (.of_forall fun x ↦ sub_add_cancel x m)
  have hparam := HasTwoSidedSubGammaMGF.hasSubexponentialParamMGF_of_centered hint
    (by simpa only [hmean] using hsg) hb
  have hsqrt : √(2 * ((2 * b ^ 2 : ℝ≥0) : ℝ)) = 2 * (b : ℝ) := by
    rw [show 2 * ((2 * b ^ 2 : ℝ≥0) : ℝ) = (2 * (b : ℝ)) ^ 2 by push_cast; ring,
      Real.sqrt_sq (by positivity)]
  rwa [hsqrt] at hparam

/-- **Strict separation witness**: on the nontrivial measurable space `ℝ`, the standard Laplace law
`TauCeti.Probability.laplaceMeasure 0 1` is a probability measure under which `id : ℝ → ℝ` has mean
zero and satisfies `HasSubexponentialParamMGF id 2 2`, yet fails `HasSubgaussianMGF id σ` for every
variance proxy `σ : ℝ≥0`. -/
theorem exists_nontrivial_hasSubexponentialParamMGF_and_not_hasSubgaussianMGF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω) (X : Ω → ℝ),
      IsProbabilityMeasure μ ∧ μ[X] = 0 ∧ HasSubexponentialParamMGF X 2 2 μ ∧
        ∀ σ : ℝ≥0, ¬ HasSubgaussianMGF X σ μ :=
  ⟨ℝ, inferInstance, inferInstance, TauCeti.Probability.laplaceMeasure 0 1, fun x ↦ x,
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0,
    TauCeti.Probability.integral_id_laplaceMeasure zero_lt_one 0,
    by simpa using hasSubexponentialParamMGF_laplaceMeasure 0 (b := 1) zero_lt_one,
    fun σ ↦ by simpa using not_hasSubgaussianMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one σ⟩

/-- **Negative non-tautology witness**: on the nontrivial measurable space `ℕ`, under the fair
geometric probability measure `P({n}) = 2^{-(n+1)}`, the random variable `X n = 2 ^ n` is measurable
yet fails `HasSubexponentialParamMGF X ν α P` for all parameters `ν α : ℝ`. -/
theorem exists_nontrivial_not_hasSubexponentialParamMGF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (X : Ω → ℝ),
      IsProbabilityMeasure P ∧ Measurable X ∧
        ∀ ν α : ℝ, ¬ HasSubexponentialParamMGF X ν α P := by
  let P : Measure ℕ := Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n
  have hP_univ : P Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [show ∀ n : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n) Set.univ =
        (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n from fun _ ↦ by simp [pow_succ'],
      ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.add_halves 1, one_div]
      exact ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr two_ne_zero)
    rw [hsub, ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.mpr two_ne_zero)]
  let X : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  refine ⟨ℕ, inferInstance, inferInstance, P, X, ⟨hP_univ⟩, measurable_of_countable X,
    fun _ _ hsub ↦ ?_⟩
  have hlin_top : ∫⁻ n, ‖X n‖ₑ ∂P = ⊤ := by
    rw [lintegral_countable']
    have hterm (n : ℕ) : ‖X n‖ₑ * P {n} = (2 : ℝ≥0∞)⁻¹ := by
      have hPn : P {n} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
        rw [Measure.sum_apply _ (measurableSet_singleton n),
          tsum_eq_single n fun m hmn ↦ by simp [hmn]]; simp
      rw [hPn, Real.eNorm_eq_ofReal (by dsimp [X]; positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, pow_succ, ← mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
    simp_rw [hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  have hlin_lt : ∫⁻ n, ‖X n‖ₑ ∂P < ⊤ := hsub.integrable.2
  exact lt_irrefl ⊤ (hlin_top ▸ hlin_lt)

end Witnesses

end ProbabilityTheory
