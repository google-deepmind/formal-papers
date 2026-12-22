module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Statistics.TimeSeries.MartingaleSmallBall
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Self-Normalized Vector Martingales via Gaussian Method of Mixtures

This module formalizes conditionally sub-Gaussian vector martingale differences and self-normalized
matrix martingale concentration via the Gaussian method of mixtures (Abbasi-Yadkori, Pál, and
Szepesvári, 2011; Simchowitz, Mania, Tu, Jordan, and Recht, 2018), proved under standard Lean
axioms without `[StandardBorelSpace Ω]`.

## Main declarations

- `ProbabilityTheory.IsCondSubgaussianVec`: conditionally $\kappa$-sub-Gaussian vector martingale
  differences with `isCondSubgaussianVec_def`, `isCondSubgaussianVec_iff`, `.nonneg`,
  `.stronglyMeasurable_succ`, `.integrable_exp`, `.condExp_exp_le`, `.integrable_exp_inner`,
  `.condExp_exp_inner_le`, `.ae_eq_zero_of_zero`, `.of_hasCondSubgaussianMGF`, and
  `.of_indep_hasSubgaussianMGF`.
- `ProbabilityTheory.IsCondSubgaussianVec.lintegral_gaussianMixture_le_one` and
  `ProbabilityTheory.IsCondSubgaussianVec.measureReal_selfNormalized_spectralNorm_gt_le`:
  Gaussian method-of-mixtures bound and spectral-norm concentration on Loewner-sandwiched events.
-/

public section

open Filter Finset Matrix MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Conditionally Sub-Gaussian Vector Martingale Differences -/

section CondSubgaussianVec

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {d : ℕ}

/-- A sequence $w : \mathbb{N} \to \Omega \to \mathbb{R}^d$ is a **conditionally
$\kappa$-sub-Gaussian vector martingale difference sequence** with respect to $\mathcal{F}$ and
$\mu$ if $\kappa \ge 0$, each $w_t$ is $\mathcal{F}_{t + 1}$-strongly measurable, and for every
$t \in \mathbb{N}$, unit vector $u \in \mathbb{R}^d$ ($\|u\|_2 = 1$), and $s \in \mathbb{R}$,
$\exp(s \langle u, w_t\rangle)$ is $\mu$-integrable and satisfies
$\mu[\exp(s \langle u, w_t\rangle) \mid \mathcal{F}_t] \le \exp(\kappa^2 s^2 / 2)$ $\mu$-a.e. -/
def IsCondSubgaussianVec (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ℱ : Filtration ℕ m₀)
    (μ : Measure Ω) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ (∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (w t)) ∧
    ∀ (t : ℕ) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 → ∀ s : ℝ,
      Integrable (fun ω ↦ Real.exp (s * ⟪u, w t ω⟫_ℝ)) μ ∧
        μ[fun ω ↦ Real.exp (s * ⟪u, w t ω⟫_ℝ) | ℱ t] ≤ᵐ[μ] fun _ ↦ Real.exp (κ ^ 2 * s ^ 2 / 2)

/-- Definitional unfolding of `ProbabilityTheory.IsCondSubgaussianVec`. -/
theorem isCondSubgaussianVec_def (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ℱ : Filtration ℕ m₀)
    (μ : Measure Ω) (κ : ℝ) :
    IsCondSubgaussianVec w ℱ μ κ = (0 ≤ κ ∧ (∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (w t)) ∧
      ∀ (t : ℕ) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 → ∀ s : ℝ,
        Integrable (fun ω ↦ Real.exp (s * ⟪u, w t ω⟫_ℝ)) μ ∧
          μ[fun ω ↦ Real.exp (s * ⟪u, w t ω⟫_ℝ) | ℱ t] ≤ᵐ[μ]
            fun _ ↦ Real.exp (κ ^ 2 * s ^ 2 / 2)) := by rfl

section Projections

variable {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ m₀} {μ : Measure Ω} {κ : ℝ}

/-- Logical equivalence unfolding `ProbabilityTheory.IsCondSubgaussianVec`. -/
@[simp, grind =]
theorem isCondSubgaussianVec_iff :
    IsCondSubgaussianVec w ℱ μ κ ↔ 0 ≤ κ ∧ (∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (w t)) ∧
      ∀ (t : ℕ) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 → ∀ s : ℝ,
        Integrable (fun ω ↦ Real.exp (s * ⟪u, w t ω⟫_ℝ)) μ ∧
          μ[fun ω ↦ Real.exp (s * ⟪u, w t ω⟫_ℝ) | ℱ t] ≤ᵐ[μ]
            fun _ ↦ Real.exp (κ ^ 2 * s ^ 2 / 2) := by rfl

/-- The sub-Gaussian scale parameter $\kappa$ is nonnegative. -/
theorem IsCondSubgaussianVec.nonneg (h : IsCondSubgaussianVec w ℱ μ κ) : 0 ≤ κ := h.1

/-- Each vector $w_t$ is $\mathcal{F}_{t + 1}$-strongly measurable. -/
theorem IsCondSubgaussianVec.stronglyMeasurable_succ (h : IsCondSubgaussianVec w ℱ μ κ) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)] (w t) := h.2.1 t

/-- Exponential moment integrability along any unit direction $u$. -/
theorem IsCondSubgaussianVec.integrable_exp (h : IsCondSubgaussianVec w ℱ μ κ) (t : ℕ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (s : ℝ) :
    Integrable (fun ω ↦ Real.exp (s * ⟪u, w t ω⟫_ℝ)) μ := (h.2.2 t u hu s).1

/-- Almost-everywhere conditional MGF bound along any unit direction $u$. -/
theorem IsCondSubgaussianVec.condExp_exp_le (h : IsCondSubgaussianVec w ℱ μ κ) (t : ℕ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (s : ℝ) :
    μ[fun ω ↦ Real.exp (s * ⟪u, w t ω⟫_ℝ) | ℱ t] ≤ᵐ[μ]
      fun _ ↦ Real.exp (κ ^ 2 * s ^ 2 / 2) := (h.2.2 t u hu s).2

private lemma inner_unit_rescaled {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 ∧
      ∀ y : EuclideanSpace ℝ (Fin d), ⟪v, y⟫_ℝ = ‖v‖ * ⟪‖v‖⁻¹ • v, y⟫_ℝ := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne'],
    fun y ↦ by rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]⟩

/-- Exponential moment integrability for an arbitrary vector $v \in \mathbb{R}^d$. -/
theorem IsCondSubgaussianVec.integrable_exp_inner [IsFiniteMeasure μ]
    (h : IsCondSubgaussianVec w ℱ μ κ) (t : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ Real.exp ⟪v, w t ω⟫_ℝ) μ := by
  by_cases hv : v = 0
  · subst hv; simp only [inner_zero_left, Real.exp_zero]; exact integrable_const (1 : ℝ)
  · obtain ⟨hu, hsc⟩ := inner_unit_rescaled hv
    simpa only [← hsc] using h.integrable_exp t hu ‖v‖

/-- Homogeneous conditional MGF bound for an arbitrary vector $v \in \mathbb{R}^d$:
$\mu[\exp(\langle v, w_t\rangle) \mid \mathcal{F}_t] \le \exp(\kappa^2 \|v\|_2^2 / 2)$ a.e. -/
theorem IsCondSubgaussianVec.condExp_exp_inner_le [IsFiniteMeasure μ]
    (h : IsCondSubgaussianVec w ℱ μ κ) (t : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    μ[fun ω ↦ Real.exp ⟪v, w t ω⟫_ℝ | ℱ t] ≤ᵐ[μ] fun _ ↦ Real.exp (κ ^ 2 * ‖v‖ ^ 2 / 2) := by
  by_cases hv : v = 0
  · subst hv; simp only [inner_zero_left, Real.exp_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div]; rw [condExp_const (ℱ.le t)]
  · obtain ⟨hu, hsc⟩ := inner_unit_rescaled hv
    simpa only [← hsc] using h.condExp_exp_le t hu ‖v‖

/-- A conditionally $0$-sub-Gaussian vector martingale difference vanishes $\mu$-a.e. -/
theorem IsCondSubgaussianVec.ae_eq_zero_of_zero [IsFiniteMeasure μ]
    (h : IsCondSubgaussianVec w ℱ μ 0) (t : ℕ) : w t =ᵐ[μ] 0 := by
  have hcoord : ∀ i : Fin d, ∀ᵐ ω ∂μ, (w t ω).ofLp i = 0 := fun i ↦ by
    set u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hu : ‖u‖ = 1 := by simp [u]
    let X : Ω → ℝ := fun ω ↦ ⟪u, w t ω⟫_ℝ
    have hint_le : ∀ s : ℝ, ∫ ω, Real.exp (s * X ω) ∂μ ≤ μ.real Set.univ := fun s ↦ by
      have hce := h.condExp_exp_le t hu s
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        Real.exp_zero] at hce
      exact (integral_condExp (ℱ.le t)).symm.trans_le
        ((integral_mono_ae integrable_condExp (integrable_const 1) hce).trans_eq (by simp))
    have hsq_le : ∀ (s : ℝ), 0 ≤ s → ∀ x : ℝ,
        s ^ 2 * x ^ 2 / 2 ≤ Real.exp (s * x) + Real.exp ((-s) * x) := fun s hs x ↦ by
      have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg hs (abs_nonneg x)) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hexp
      norm_num at hexp; have habs : (s * |x|) ^ 2 = s ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs]
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hexp habs; rw [habs] at hexp
        linarith [mul_nonneg hs hx0, Real.exp_pos ((-s) * x)]
      · rw [abs_of_nonpos hx0, show s * -x = (-s) * x by ring] at hexp habs; rw [habs] at hexp
        linarith [mul_nonneg hs (neg_nonneg.mpr hx0), Real.exp_pos (s * x)]
    have hX2_int : Integrable (fun ω ↦ X ω ^ 2) μ :=
      ((h.integrable_exp t hu 2).add (h.integrable_exp t hu (-2))).mono'
        (((continuous_const.inner continuous_id).measurable.comp
          (((h.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).measurable)).pow_const
            2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
          change X ω ^ 2 ≤ Real.exp (2 * X ω) + Real.exp ((-2) * X ω)
          linarith [hsq_le 2 (by norm_num) (X ω), sq_nonneg (X ω)])
    have hX2_zero : ∫ ω, X ω ^ 2 ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      by_contra hpos; push Not at hpos
      set c : ℝ := ∫ ω, X ω ^ 2 ∂μ; set s : ℝ := Real.sqrt (4 * μ.real Set.univ / c + 1)
      have hbnd : s ^ 2 / 2 * c ≤ 2 * μ.real Set.univ :=
        calc s ^ 2 / 2 * c = ∫ ω, (s ^ 2 / 2 * X ω ^ 2) ∂μ := (integral_const_mul _ _).symm
          _ ≤ ∫ ω, (Real.exp (s * X ω) + Real.exp ((-s) * X ω)) ∂μ :=
              integral_mono (hX2_int.const_mul (s ^ 2 / 2))
                ((h.integrable_exp t hu s).add (h.integrable_exp t hu (-s)))
                fun ω ↦ by linarith [hsq_le s (Real.sqrt_nonneg _) (X ω)]
          _ = (∫ ω, Real.exp (s * X ω) ∂μ) + ∫ ω, Real.exp ((-s) * X ω) ∂μ :=
              integral_add (h.integrable_exp t hu s) (h.integrable_exp t hu (-s))
          _ ≤ 2 * μ.real Set.univ := by linarith [hint_le s, hint_le (-s)]
      have hs2 : s ^ 2 = 4 * μ.real Set.univ / c + 1 := Real.sq_sqrt (by positivity)
      have hgt : 2 * μ.real Set.univ < s ^ 2 / 2 * c := by
        rw [hs2]; field_simp [hpos.ne']; linarith
      linarith
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hX2_int).mp hX2_zero] with ω hω
    have hX0 : X ω = 0 := sq_eq_zero_iff.mp hω
    have hin : X ω = (w t ω).ofLp i := by simp [X, u, PiLp.inner_apply, EuclideanSpace.single]
    linarith
  rw [Filter.eventuallyEq_iff_exists_mem]
  exact ⟨{ω | ∀ i : Fin d, (w t ω).ofLp i = 0}, ae_all_iff.mpr hcoord, fun ω hω ↦ by
    ext i; exact hω i⟩

/-- Bridge from Mathlib's kernel-based `HasCondSubgaussianMGF` to `IsCondSubgaussianVec`. -/
theorem IsCondSubgaussianVec.of_hasCondSubgaussianMGF [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    (hκ : 0 ≤ κ) (hmeas : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hmgf : ∀ (t : ℕ) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
      HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (fun ω ↦ ⟪u, w t ω⟫_ℝ) ⟨κ ^ 2, sq_nonneg κ⟩ μ) :
    IsCondSubgaussianVec w ℱ μ κ :=
  ⟨hκ, hmeas, fun t u hu s ↦ ⟨(hmgf t u hu).integrable_exp_mul s, (hmgf t u hu).ae_condExp_le s⟩⟩

/-- Bridge from independence and unconditional `HasSubgaussianMGF` to `IsCondSubgaussianVec`
without any `[StandardBorelSpace Ω]` hypothesis. -/
theorem IsCondSubgaussianVec.of_indep_hasSubgaussianMGF [IsFiniteMeasure μ]
    (hκ : 0 ≤ κ) (hmeas : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hindep : ∀ t : ℕ, Indep (MeasurableSpace.comap (w t) inferInstance) (ℱ t) μ)
    (hmgf : ∀ (t : ℕ) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
      HasSubgaussianMGF (fun ω ↦ ⟪u, w t ω⟫_ℝ) ⟨κ ^ 2, sq_nonneg κ⟩ μ) :
    IsCondSubgaussianVec w ℱ μ κ := by
  refine ⟨hκ, hmeas, fun t u hu s ↦ ⟨(hmgf t u hu).integrable_exp_mul s, ?_⟩⟩
  have hf_meas : StronglyMeasurable[MeasurableSpace.comap (w t) inferInstance]
      (fun ω ↦ Real.exp (s * ⟪u, w t ω⟫_ℝ)) :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.inner continuous_id))).measurable.comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have _ : IsFiniteMeasure (μ.trim (ℱ.le t)) := isFiniteMeasure_trim (ℱ.le t)
  filter_upwards [condExp_indep_eq (((hmeas t).mono (ℱ.le (t + 1))).measurable).comap_le (ℱ.le t)
    hf_meas (hindep t)] with ω hω
  exact hω ▸ (hmgf t u hu).mgf_le s

end Projections
end CondSubgaussianVec

/-! ### 2. Self-Normalized Vector Martingales via Method of Mixtures -/

section SelfNormalizedMartingale

private def gramWin {Ω : Type*} {dx : ℕ} (x : ℕ → Ω → EuclideanSpace ℝ (Fin dx))
    (t₀ T : ℕ) (ω : Ω) : Matrix (Fin dx) (Fin dx) ℝ :=
  ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp

private def crossWin {Ω : Type*} {dx dy : ℕ} (w : ℕ → Ω → EuclideanSpace ℝ (Fin dy))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin dx)) (t₀ T : ℕ) (ω : Ω) : Matrix (Fin dy) (Fin dx) ℝ :=
  ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (w t ω).ofLp (x t ω).ofLp

private lemma gramWin_def {Ω : Type*} {dx : ℕ} (x : ℕ → Ω → EuclideanSpace ℝ (Fin dx))
    (t₀ T : ℕ) (ω : Ω) :
    gramWin x t₀ T ω = ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp :=
  rfl

private lemma crossWin_def {Ω : Type*} {dx dy : ℕ} (w : ℕ → Ω → EuclideanSpace ℝ (Fin dy))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin dx)) (t₀ T : ℕ) (ω : Ω) :
    crossWin w x t₀ T ω =
      ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (w t ω).ofLp (x t ω).ofLp := rfl

private lemma inner_toEuclideanLin_eq_dot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪v, Aᵀ.toEuclideanLin u⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]; exact dotProduct_comm _ _

private lemma inner_vecMulVec_apply {m n : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (Matrix.vecMulVec a.ofLp b.ofLp).toEuclideanLin v⟫_ℝ = ⟪v, b⟫_ℝ * ⟪u, a⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot, mul_comm ⟪v, b⟫_ℝ]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_sum_vecMulVec {d : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, Matrix.vecMulVec (v i).ofLp (v i).ofLp).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun z ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ext r c; simp [Matrix.vecMulVec_apply, mul_comm]
  · rw [star_trivial, ← WithLp.ofLp_toLp 2 z,
      ← inner_toEuclideanLin_eq_dot _ (WithLp.toLp 2 z) (WithLp.toLp 2 z),
      map_sum, LinearMap.sum_apply, inner_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by rw [inner_vecMulVec_apply]; exact mul_self_nonneg _

private lemma inner_le_inner_of_loewner {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hab : A ≤ B) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪z, A.toEuclideanLin z⟫_ℝ ≤ ⟪z, B.toEuclideanLin z⟫_ℝ := by
  have h : 0 ≤ ⟪z, (B - A).toEuclideanLin z⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot]
    simpa using (Matrix.le_iff.mp hab).re_dotProduct_nonneg z.ofLp
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at h; linarith

private lemma posDef_cfc_sqrt_mat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  refine ((CFC.sqrt_nonneg A).posSemidef).posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
  have hpos : (0 : ℝ) < A.det := hA.det_pos
  rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos; exact lt_irrefl (0 : ℝ) hpos

private lemma inv_sqrt_mul_inv_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  set R := CFC.sqrt A
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr (posDef_cfc_sqrt_mat hA).det_pos.ne'
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc R⁻¹ * R⁻¹ = R⁻¹ * R⁻¹ * (A * A⁻¹) := by
        rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
    _ = R⁻¹ * (R⁻¹ * R) * R * A⁻¹ := by rw [← hRR]; simp only [Matrix.mul_assoc]
    _ = A⁻¹ := by rw [Matrix.nonsing_inv_mul R hR_unit, Matrix.mul_one,
          Matrix.nonsing_inv_mul R hR_unit, Matrix.one_mul]

private lemma transpose_inv_sqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := by
  have hsymm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((CFC.sqrt_nonneg A).posSemidef).isHermitian.eq
  rw [Matrix.transpose_nonsing_inv, hsymm]

private lemma norm_sq_inv_sqrt_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖(CFC.sqrt A)⁻¹.toEuclideanLin z‖ ^ 2 = ⟪z, A⁻¹.toEuclideanLin z⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, transpose_inv_sqrt]
  simp only [toEuclideanLin, toLpLin_apply, mulVec_mulVec, inv_sqrt_mul_inv_sqrt hA]

private lemma smul_posDef_inv {d : ℕ} {c : ℝ} (hc : 0 < c) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hcA_unit : IsUnit (c • A).det := isUnit_iff_ne_zero.mpr (hA.smul hc).det_pos.ne'
  calc (c • A)⁻¹ = (c • A)⁻¹ * ((c • A) * (c⁻¹ • A⁻¹)) := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_smul,
          Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
    _ = c⁻¹ • A⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (c • A) hcA_unit, one_mul]

private lemma lintegral_mul_exp_step_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {dy : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin dy)} {ℱ : Filtration ℕ m₀} {μ : Measure Ω}
    [IsFiniteMeasure μ] {κ : ℝ} (hw : IsCondSubgaussianVec w ℱ μ κ) (hκ : 0 < κ)
    {u : EuclideanSpace ℝ (Fin dy)} (hu : ‖u‖ = 1) (t : ℕ) {P Z : Ω → ℝ}
    (hP_meas : Measurable[ℱ t] P) (hP_nn : ∀ ω, 0 ≤ P ω) (hZ_meas : Measurable[ℱ t] Z) :
    ∫⁻ ω, ENNReal.ofReal (P ω * Real.exp (Z ω * (⟪u, w t ω⟫_ℝ / κ) - Z ω ^ 2 / 2)) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (P ω) ∂μ := by
  classical
  set Y : Ω → ℝ := fun ω ↦ ⟪u, w t ω⟫_ℝ / κ
  have hY_meas : Measurable Y := ((continuous_const.inner continuous_id).measurable.comp
    (((hw.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).measurable)).div_const κ
  have hP_m₀ : Measurable P := hP_meas.mono (ℱ.le t) le_rfl
  have hconst_step : ∀ c : ℝ, Integrable (fun ω ↦ Real.exp (c * Y ω - c ^ 2 / 2)) μ ∧
      μ[fun ω ↦ Real.exp (c * Y ω - c ^ 2 / 2) | ℱ t] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := fun c ↦ by
    have heq : (fun ω ↦ Real.exp (c * Y ω - c ^ 2 / 2)) =
        fun ω ↦ Real.exp (-(c ^ 2 / 2)) * Real.exp ((c / κ) * ⟪u, w t ω⟫_ℝ) := by
      ext ω; rw [← Real.exp_add]; congr 1; simp only [Y]; field_simp [hκ.ne']; ring
    rw [heq]; refine ⟨(hw.integrable_exp t hu (c / κ)).const_mul _, ?_⟩
    filter_upwards [condExp_smul (Real.exp (-(c ^ 2 / 2)))
      (fun ω ↦ Real.exp ((c / κ) * ⟪u, w t ω⟫_ℝ)) (ℱ t) (μ := μ),
      hw.condExp_exp_le t hu (c / κ)] with ω h1 h2
    change (μ[Real.exp (-(c ^ 2 / 2)) • fun ω' ↦ Real.exp ((c / κ) * ⟪u, w t ω'⟫_ℝ) | ℱ t]) ω ≤ 1
    rw [h1, Pi.smul_apply, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, show -(c ^ 2 / 2) + κ ^ 2 * (c / κ) ^ 2 / 2 = 0 by
      field_simp [hκ.ne']; ring, Real.exp_zero]
  have hbdd_simple : ∀ (Q : Ω → ℝ) (_hQm : StronglyMeasurable[ℱ t] Q) (_hQnn : ∀ ω, 0 ≤ Q ω)
      (M : ℝ) (_hQbdd : ∀ ω, Q ω ≤ M) (a : @SimpleFunc Ω (ℱ t) ℝ),
      Integrable Q μ ∧ Integrable (fun ω ↦ Q ω * Real.exp (a ω * Y ω - a ω ^ 2 / 2)) μ ∧
        ∫ ω, Q ω * Real.exp (a ω * Y ω - a ω ^ 2 / 2) ∂μ ≤ ∫ ω, Q ω ∂μ := by
    intro Q hQm hQnn M hQbdd a
    have hQ_int : Integrable Q μ := (integrable_const (|M|)).mono'
      (hQm.mono (ℱ.le t)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hQnn ω)]; exact (hQbdd ω).trans (le_abs_self M))
    let slice : ℝ → Ω → ℝ := fun c ω ↦ (a ⁻¹' {c}).indicator Q ω
    have hslice_sm : ∀ c, StronglyMeasurable[ℱ t] (slice c) := fun c ↦
      hQm.indicator (@SimpleFunc.measurableSet_fiber Ω ℝ (ℱ t) a c)
    have hslice_nn : ∀ c ω, 0 ≤ slice c ω := fun _ ω ↦ Set.indicator_nonneg (fun _ _ ↦ hQnn _) ω
    have hslice_int : ∀ c, Integrable (slice c) μ := fun c ↦
      hQ_int.indicator (ℱ.le t _ (@SimpleFunc.measurableSet_fiber Ω ℝ (ℱ t) a c))
    have hprod_int : ∀ c, Integrable (fun ω ↦ slice c ω * Real.exp (c * Y ω - c ^ 2 / 2)) μ :=
      fun c ↦ (hconst_step c).1.bdd_mul (c := |M|)
        ((hslice_sm c).mono (ℱ.le t)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hslice_nn c ω)]; dsimp only [slice]
          by_cases hmem : ω ∈ a ⁻¹' {c}
          · rw [Set.indicator_of_mem hmem]; exact (hQbdd ω).trans (le_abs_self M)
          · rw [Set.indicator_of_notMem hmem]; exact abs_nonneg M)
    have hterm_le : ∀ c,
        ∫ ω, slice c ω * Real.exp (c * Y ω - c ^ 2 / 2) ∂μ ≤ ∫ ω, slice c ω ∂μ := fun c ↦
      (integral_condExp (ℱ.le t)).symm.trans_le (integral_mono_ae integrable_condExp
        (hslice_int c) (by
          filter_upwards [condExp_mul_of_stronglyMeasurable_left (hslice_sm c) (hprod_int c)
            (hconst_step c).1, (hconst_step c).2] with ω h1 h2
          change (μ[slice c * fun ω' ↦ Real.exp (c * Y ω' - c ^ 2 / 2) | ℱ t]) ω ≤ slice c ω
          rw [h1, Pi.mul_apply]
          exact (mul_le_mul_of_nonneg_left h2 (hslice_nn c ω)).trans_eq (mul_one _)))
    have hfin : ∀ S_c : Finset ℝ,
        Integrable (fun ω ↦ ∑ c ∈ S_c, slice c ω * Real.exp (c * Y ω - c ^ 2 / 2)) μ ∧
        Integrable (fun ω ↦ ∑ c ∈ S_c, slice c ω) μ ∧
        ∫ ω, (∑ c ∈ S_c, slice c ω * Real.exp (c * Y ω - c ^ 2 / 2)) ∂μ ≤
          ∫ ω, (∑ c ∈ S_c, slice c ω) ∂μ := fun S_c ↦ by
      induction S_c using Finset.induction_on with
      | empty => simp
      | @insert c s' hc ih =>
        have h1 : (fun ω ↦ ∑ c' ∈ insert c s', slice c' ω * Real.exp (c' * Y ω - c' ^ 2 / 2)) =
            (fun ω ↦ slice c ω * Real.exp (c * Y ω - c ^ 2 / 2)) +
              fun ω ↦ ∑ c' ∈ s', slice c' ω * Real.exp (c' * Y ω - c' ^ 2 / 2) := by
          ext ω; simp [Finset.sum_insert hc]
        have h2 : (fun ω ↦ ∑ c' ∈ insert c s', slice c' ω) =
            slice c + fun ω ↦ ∑ c' ∈ s', slice c' ω := by ext ω; simp [Finset.sum_insert hc]
        refine ⟨h1 ▸ (hprod_int c).add ih.1, h2 ▸ (hslice_int c).add ih.2.1, ?_⟩
        simp only [Finset.sum_insert hc]
        rw [integral_add (hprod_int c) ih.1, integral_add (hslice_int c) ih.2.1]
        exact add_le_add (hterm_le c) ih.2.2
    have hpart : ∀ (K : ℝ → Ω → ℝ), (fun ω ↦ Q ω * K (a ω) ω) =
        fun ω ↦ ∑ c ∈ @SimpleFunc.range Ω ℝ (ℱ t) a, slice c ω * K c ω := fun K ↦ by
      ext ω; rw [Finset.sum_eq_single (a ω)]
      · simp [slice]
      · intro c _ hne; simp [slice, hne.symm]
      · intro hnot; exact absurd (@SimpleFunc.mem_range_self Ω ℝ (ℱ t) a ω) hnot
    obtain ⟨hintL, _, hle_sum⟩ := hfin (@SimpleFunc.range Ω ℝ (ℱ t) a)
    have hL := hpart fun c ω ↦ Real.exp (c * Y ω - c ^ 2 / 2)
    have hR : Q = fun ω ↦ ∑ c ∈ @SimpleFunc.range Ω ℝ (ℱ t) a, slice c ω := by
      simpa only [mul_one] using hpart fun _ _ ↦ (1 : ℝ)
    exact ⟨hQ_int, hL ▸ hintL, by rw [hL, show ∫ ω, Q ω ∂μ =
      ∫ ω, (∑ c ∈ @SimpleFunc.range Ω ℝ (ℱ t) a, slice c ω) ∂μ by rw [hR]]; exact hle_sum⟩
  have hsimple : ∀ a : @SimpleFunc Ω (ℱ t) ℝ,
      ∫⁻ ω, ENNReal.ofReal (P ω * Real.exp (a ω * Y ω - a ω ^ 2 / 2)) ∂μ ≤
        ∫⁻ ω, ENNReal.ofReal (P ω) ∂μ := fun a ↦ by
    have ha_m₀ : Measurable a := (@SimpleFunc.measurable Ω ℝ (ℱ t) _ a).mono (ℱ.le t) le_rfl
    let f : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
      ENNReal.ofReal (min (P ω) (m : ℝ) * Real.exp (a ω * Y ω - a ω ^ 2 / 2))
    have hf_meas : ∀ m, Measurable (f m) := fun _ ↦ ENNReal.measurable_ofReal.comp
      ((hP_m₀.min measurable_const).mul (Real.continuous_exp.measurable.comp
        ((ha_m₀.mul hY_meas).sub ((ha_m₀.pow_const 2).div_const 2))))
    have hf_mono : Monotone f := fun _ _ hm ω ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (min_le_min_left (P ω) (Nat.cast_le.mpr hm)) (Real.exp_pos _).le)
    have hf_iSup : ∀ ω, (⨆ m : ℕ, f m ω) =
        ENNReal.ofReal (P ω * Real.exp (a ω * Y ω - a ω ^ 2 / 2)) := fun ω ↦
      le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le))
        (let ⟨m, hm⟩ := exists_nat_ge (P ω); le_iSup_of_le m (by simp [f, min_eq_left hm]))
    rw [← lintegral_congr hf_iSup, lintegral_iSup hf_meas hf_mono]; refine iSup_le fun m ↦ ?_
    have hQnn : ∀ ω, 0 ≤ min (P ω) (m : ℝ) := fun ω ↦ le_min (hP_nn ω) (Nat.cast_nonneg m)
    obtain ⟨hQ_int, hLHS_int, hint_le⟩ := hbdd_simple _
      (hP_meas.min (@measurable_const ℝ Ω _ (ℱ t) (m : ℝ))).stronglyMeasurable
      hQnn m (fun _ ↦ min_le_right _ _) a
    calc ∫⁻ ω, f m ω ∂μ
        = ENNReal.ofReal (∫ ω, min (P ω) (m : ℝ) * Real.exp (a ω * Y ω - a ω ^ 2 / 2) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hLHS_int
            (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (hQnn ω) (Real.exp_pos _).le)).symm
      _ ≤ ENNReal.ofReal (∫ ω, min (P ω) (m : ℝ) ∂μ) := ENNReal.ofReal_le_ofReal hint_le
      _ = ∫⁻ ω, ENNReal.ofReal (min (P ω) (m : ℝ)) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hQ_int (Filter.Eventually.of_forall hQnn)
      _ ≤ ∫⁻ ω, ENNReal.ofReal (P ω) ∂μ :=
          lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
  let approx : ℕ → @SimpleFunc Ω (ℱ t) ℝ := fun n ↦
    @SimpleFunc.approxOn ℝ Ω _ _ _ (ℱ t) Z hZ_meas Set.univ 0 (Set.mem_univ 0) inferInstance n
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (P ω * Real.exp (approx n ω * Y ω - approx n ω ^ 2 / 2))
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ ENNReal.measurable_ofReal.comp
    (hP_m₀.mul (Real.continuous_exp.measurable.comp
      ((((@SimpleFunc.measurable Ω ℝ (ℱ t) _ (approx n)).mono (ℱ.le t) le_rfl).mul hY_meas).sub
        ((((@SimpleFunc.measurable Ω ℝ (ℱ t) _ (approx n)).mono (ℱ.le t) le_rfl).pow_const
          2).div_const 2))))
  have hlim : ∀ ω, ENNReal.ofReal (P ω * Real.exp (Z ω * Y ω - Z ω ^ 2 / 2)) =
      liminf (fun n ↦ g n ω) atTop := fun ω ↦
    (((ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_id.mul continuous_const).sub ((continuous_id.pow 2).div_const
        2))))).tendsto (Z ω)).comp (@SimpleFunc.tendsto_approxOn ℝ Ω _ _ _ (ℱ t) Z hZ_meas
          Set.univ 0 (Set.mem_univ 0) inferInstance ω (by simp))).liminf_eq.symm
  exact (lintegral_congr hlim).trans_le ((lintegral_liminf_le hg_meas).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hsimple (approx n))))

private lemma lintegral_exp_martingale_le_one {Ω : Type*} {m₀ : MeasurableSpace Ω} {dx dy : ℕ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin dx)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin dy)}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : ℝ}
    (hx : StronglyAdapted ℱ x) (hw : IsCondSubgaussianVec w ℱ μ κ) (hκ : 0 < κ)
    {u : EuclideanSpace ℝ (Fin dy)} (hu : ‖u‖ = 1) (t₀ T : ℕ) (ξ : EuclideanSpace ℝ (Fin dx)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / κ) * ⟪u, (crossWin w x t₀ T ω).toEuclideanLin ξ⟫_ℝ -
      (1 / 2) * ⟪ξ, (gramWin x t₀ T ω).toEuclideanLin ξ⟫_ℝ)) ∂μ ≤ 1 := by
  have hsum_le : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ t ∈ Finset.Ico t₀ (t₀ + n),
      (⟪ξ, x t ω⟫_ℝ * (⟪u, w t ω⟫_ℝ / κ) - ⟪ξ, x t ω⟫_ℝ ^ 2 / 2))) ∂μ ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp only [add_zero, Finset.Ico_self, Finset.sum_empty, Real.exp_zero,
        ENNReal.ofReal_one, lintegral_one, measure_univ, le_refl]
    | succ n ih =>
      have hIco : Finset.Ico t₀ (t₀ + (n + 1)) = insert (t₀ + n) (Finset.Ico t₀ (t₀ + n)) := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      let P : Ω → ℝ := fun ω ↦ Real.exp (∑ t ∈ Finset.Ico t₀ (t₀ + n),
        (⟪ξ, x t ω⟫_ℝ * (⟪u, w t ω⟫_ℝ / κ) - ⟪ξ, x t ω⟫_ℝ ^ 2 / 2))
      have hP_meas : Measurable[ℱ (t₀ + n)] P := by
        refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun s hs ↦ ?_)
        have hs_lt : s < t₀ + n := (Finset.mem_Ico.mp hs).2
        have hxs : Measurable[ℱ (t₀ + n)] (fun ω ↦ ⟪ξ, x s ω⟫_ℝ) :=
          (continuous_const.inner continuous_id).measurable.comp
            (((hx s).mono (ℱ.mono (Nat.le_of_lt hs_lt))).measurable)
        have hws : Measurable[ℱ (t₀ + n)] (fun ω ↦ ⟪u, w s ω⟫_ℝ / κ) :=
          (((continuous_const.inner continuous_id).measurable.comp
            (((hw.stronglyMeasurable_succ s).mono (ℱ.mono hs_lt)).measurable)).div_const κ)
        exact (hxs.mul hws).sub ((hxs.pow_const 2).div_const 2)
      have hZ_meas : Measurable[ℱ (t₀ + n)] (fun ω ↦ ⟪ξ, x (t₀ + n) ω⟫_ℝ) :=
        (continuous_const.inner continuous_id).measurable.comp ((hx (t₀ + n)).measurable)
      have hcongr : ∀ ω, Real.exp (∑ t ∈ Finset.Ico t₀ (t₀ + (n + 1)),
            (⟪ξ, x t ω⟫_ℝ * (⟪u, w t ω⟫_ℝ / κ) - ⟪ξ, x t ω⟫_ℝ ^ 2 / 2)) =
          P ω * Real.exp (⟪ξ, x (t₀ + n) ω⟫_ℝ * (⟪u, w (t₀ + n) ω⟫_ℝ / κ) -
            ⟪ξ, x (t₀ + n) ω⟫_ℝ ^ 2 / 2) := fun ω ↦ by
        rw [hIco, Finset.sum_insert (by simp), add_comm, Real.exp_add]
      exact (lintegral_congr fun ω ↦ by rw [hcongr ω]).trans_le
        ((lintegral_mul_exp_step_le hw hκ hu (t₀ + n) hP_meas
          (fun _ ↦ (Real.exp_pos _).le) hZ_meas).trans ih)
  refine (lintegral_congr fun ω ↦ ?_).trans_le (hsum_le T)
  congr 2; rw [crossWin_def, gramWin_def, map_sum, LinearMap.sum_apply, inner_sum, Finset.mul_sum,
    map_sum, LinearMap.sum_apply, inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [inner_vecMulVec_apply, inner_vecMulVec_apply]; ring

private lemma gaussian_mixture_inner_integral {dx : ℕ} {V G : Matrix (Fin dx) (Fin dx) ℝ}
    (hV : V.PosDef) (hG : G.PosSemidef) (κ : ℝ) (z : EuclideanSpace ℝ (Fin dx)) :
    (∫⁻ ξ : EuclideanSpace ℝ (Fin dx), ENNReal.ofReal (Real.exp ((1 / κ) * ⟪ξ, z⟫_ℝ -
        (1 / 2) * ⟪ξ, G.toEuclideanLin ξ⟫_ℝ)) ∂(multivariateGaussian 0 V⁻¹)) =
      ENNReal.ofReal (Real.sqrt (V.det / (V + G).det) *
        Real.exp ((1 / (2 * κ ^ 2)) * ⟪z, (V + G)⁻¹.toEuclideanLin z⟫_ℝ)) := by
  set W : Matrix (Fin dx) (Fin dx) ℝ := V + G
  have hW : W.PosDef := hV.add_posSemidef hG
  have hW_unit : IsUnit W.det := isUnit_iff_ne_zero.mpr hW.det_pos.ne'
  set m : EuclideanSpace ℝ (Fin dx) := W⁻¹.toEuclideanLin ((1 / κ) • z)
  have hdet_rpow : ∀ {M : Matrix (Fin dx) (Fin dx) ℝ}, M.PosDef →
      (M⁻¹).det ^ (-(1 : ℝ) / 2) = Real.sqrt M.det := fun {M} hM ↦ by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hM.det_pos.le,
      ← Real.rpow_neg hM.det_pos.le, show -(-(1 : ℝ) / 2) = 1 / 2 by ring, Real.sqrt_eq_rpow]
  set C : ℝ := Real.sqrt (V.det / W.det) *
    Real.exp ((1 / (2 * κ ^ 2)) * ⟪z, W⁻¹.toEuclideanLin z⟫_ℝ)
  have hWm : W.toEuclideanLin m = (1 / κ) • z := by
    simp only [m, toEuclideanLin, toLpLin_apply, mulVec_mulVec, Matrix.mul_nonsing_inv W hW_unit,
      Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hW_symm : ∀ p q, ⟪p, W.toEuclideanLin q⟫_ℝ = ⟪q, W.toEuclideanLin p⟫_ℝ := fun p q ↦ by
    rw [inner_toEuclideanLin_transpose]
    rw [show Wᵀ = W by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isHermitian.eq]
  have hpoint : ∀ ξ : EuclideanSpace ℝ (Fin dx),
      TauCeti.Probability.multivariateGaussianPDFReal 0 V⁻¹ ξ *
        Real.exp ((1 / κ) * ⟪ξ, z⟫_ℝ - (1 / 2) * ⟪ξ, G.toEuclideanLin ξ⟫_ℝ) =
      C * TauCeti.Probability.multivariateGaussianPDFReal m W⁻¹ ξ := fun ξ ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, Matrix.nonsing_inv_nonsing_inv V (isUnit_iff_ne_zero.mpr hV.det_pos.ne'),
      Matrix.nonsing_inv_nonsing_inv W hW_unit, hdet_rpow hV, hdet_rpow hW]
    have hexp_eq : -⟪ξ, V.toEuclideanLin ξ⟫_ℝ / 2 +
          ((1 / κ) * ⟪ξ, z⟫_ℝ - 1 / 2 * ⟪ξ, G.toEuclideanLin ξ⟫_ℝ) =
        (1 / (2 * κ ^ 2)) * ⟪z, W⁻¹.toEuclideanLin z⟫_ℝ +
          (-⟪ξ - m, W.toEuclideanLin (ξ - m)⟫_ℝ / 2) := by
      have h1 : (1 / κ) * ⟪ξ, z⟫_ℝ = ⟪ξ, W.toEuclideanLin m⟫_ℝ := by
        rw [hWm, real_inner_smul_right]
      have h2 : ⟪ξ, V.toEuclideanLin ξ⟫_ℝ + ⟪ξ, G.toEuclideanLin ξ⟫_ℝ =
          ⟪ξ, W.toEuclideanLin ξ⟫_ℝ := by
        simp only [W, map_add, LinearMap.add_apply, inner_add_right]
      have h3 : ⟪ξ - m, W.toEuclideanLin (ξ - m)⟫_ℝ = ⟪ξ, W.toEuclideanLin ξ⟫_ℝ -
          2 * ⟪ξ, W.toEuclideanLin m⟫_ℝ + ⟪m, W.toEuclideanLin m⟫_ℝ := by
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hW_symm m ξ]; ring
      have h4 : ⟪m, W.toEuclideanLin m⟫_ℝ / 2 = (1 / (2 * κ ^ 2)) * ⟪z, W⁻¹.toEuclideanLin z⟫_ℝ :=
        by rw [hWm, real_inner_comm ((1 / κ) • z) m]
           simp only [m, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      linarith
    calc (2 * Real.pi) ^ (-(Fintype.card (Fin dx) : ℝ) / 2) * Real.sqrt V.det *
            Real.exp (-⟪ξ, V.toEuclideanLin ξ⟫_ℝ / 2) *
            Real.exp ((1 / κ) * ⟪ξ, z⟫_ℝ - 1 / 2 * ⟪ξ, G.toEuclideanLin ξ⟫_ℝ)
        = (2 * Real.pi) ^ (-(Fintype.card (Fin dx) : ℝ) / 2) *
            (Real.sqrt (V.det / W.det) * Real.sqrt W.det) *
            Real.exp (-⟪ξ, V.toEuclideanLin ξ⟫_ℝ / 2 +
              ((1 / κ) * ⟪ξ, z⟫_ℝ - 1 / 2 * ⟪ξ, G.toEuclideanLin ξ⟫_ℝ)) := by
          rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, Real.sqrt_div hV.det_pos.le,
            div_mul_cancel₀ _ (Real.sqrt_pos.mpr hW.det_pos).ne']
      _ = C * ((2 * Real.pi) ^ (-(Fintype.card (Fin dx) : ℝ) / 2) * Real.sqrt W.det *
            Real.exp (-⟪ξ - m, W.toEuclideanLin (ξ - m)⟫_ℝ / 2)) := by
          rw [hexp_eq, Real.exp_add]; dsimp only [C]; ring
  have hmeas_exp : Measurable (fun ξ : EuclideanSpace ℝ (Fin dx) ↦
      ENNReal.ofReal (Real.exp ((1 / κ) * ⟪ξ, z⟫_ℝ - (1 / 2) * ⟪ξ, G.toEuclideanLin ξ⟫_ℝ))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (((continuous_const.mul (continuous_id.inner continuous_const)).sub (continuous_const.mul
        (continuous_id.inner G.toEuclideanLin.continuous_of_finiteDimensional))).measurable))
  have hpdf_int_one :
      (∫⁻ ξ, TauCeti.Probability.multivariateGaussianPDF m W⁻¹ ξ ∂volume) = 1 := by
    rw [← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hW.inv m]; exact measure_univ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hV.inv 0,
    lintegral_withDensity_eq_lintegral_mul _
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 V⁻¹) hmeas_exp]
  have hcongr : ∀ ξ, (TauCeti.Probability.multivariateGaussianPDF 0 V⁻¹ * fun ξ' ↦
      ENNReal.ofReal (Real.exp ((1 / κ) * ⟪ξ', z⟫_ℝ - (1 / 2) * ⟪ξ', G.toEuclideanLin ξ'⟫_ℝ))) ξ =
      ENNReal.ofReal C * TauCeti.Probability.multivariateGaussianPDF m W⁻¹ ξ := fun ξ ↦ by
    rw [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDF_def]; dsimp only
    rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 V⁻¹ ξ),
      hpoint ξ, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr hcongr, lintegral_const_mul _
    (TauCeti.Probability.measurable_multivariateGaussianPDF m W⁻¹), hpdf_int_one, mul_one]

private lemma measurable_gaussianMixture_integrand {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {dx dy : ℕ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin dx)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin dy)}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} {κ : ℝ} (hx : StronglyAdapted ℱ x)
    (hw : IsCondSubgaussianVec w ℱ μ κ) {V : Matrix (Fin dx) (Fin dx) ℝ} (hV : V.PosDef)
    (u : EuclideanSpace ℝ (Fin dy)) (t₀ T : ℕ) :
    Measurable (Function.uncurry fun ω (ξ : EuclideanSpace ℝ (Fin dx)) ↦ ENNReal.ofReal (Real.exp
      ((1 / κ) * ⟪ξ, (crossWin w x t₀ T ω)ᵀ.toEuclideanLin u⟫_ℝ -
        (1 / 2) * ⟪ξ, (gramWin x t₀ T ω).toEuclideanLin ξ⟫_ℝ))) ∧
    Measurable (fun ω : Ω ↦ ENNReal.ofReal (Real.sqrt (V.det / (V + gramWin x t₀ T ω).det) *
      Real.exp ((1 / (2 * κ ^ 2)) * ⟪(crossWin w x t₀ T ω)ᵀ.toEuclideanLin u,
        (V + gramWin x t₀ T ω)⁻¹.toEuclideanLin
          ((crossWin w x t₀ T ω)ᵀ.toEuclideanLin u)⟫_ℝ))) := by
  let F : Ω → EuclideanSpace ℝ (Fin dx) → ℝ≥0∞ := fun ω ξ ↦ ENNReal.ofReal (Real.exp
    ((1 / κ) * ⟪ξ, (crossWin w x t₀ T ω)ᵀ.toEuclideanLin u⟫_ℝ -
      (1 / 2) * ⟪ξ, (gramWin x t₀ T ω).toEuclideanLin ξ⟫_ℝ))
  have hF : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F = fun p : Ω × EuclideanSpace ℝ (Fin dx) ↦
        ENNReal.ofReal (Real.exp (∑ t ∈ Finset.Ico t₀ (t₀ + T),
          ((1 / κ) * (⟪p.2, x t p.1⟫_ℝ * ⟪u, w t p.1⟫_ℝ) -
            (1 / 2) * (⟪p.2, x t p.1⟫_ℝ * ⟪p.2, x t p.1⟫_ℝ)))) := by
      ext ⟨ω, ξ⟩
      simp only [Function.uncurry, F, ← inner_toEuclideanLin_transpose _ u ξ, crossWin_def,
        gramWin_def]
      congr 2; rw [map_sum, LinearMap.sum_apply, inner_sum, Finset.mul_sum, map_sum,
        LinearMap.sum_apply, inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [inner_vecMulVec_apply, inner_vecMulVec_apply]
    rw [heq]; refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (Finset.measurable_sum _ fun t _ ↦ ?_))
    have hxt : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin dx) ↦ x t p.1) :=
      (((hx t).mono (ℱ.le t)).measurable).comp measurable_fst
    have hwt : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin dx) ↦ w t p.1) :=
      (((hw.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).measurable).comp measurable_fst
    have hin_x : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin dx) ↦ ⟪p.2, x t p.1⟫_ℝ) :=
      (continuous_fst.inner continuous_snd).measurable.comp (measurable_snd.prodMk hxt)
    have hin_w : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin dx) ↦ ⟪u, w t p.1⟫_ℝ) :=
      (continuous_const.inner continuous_id).measurable.comp hwt
    exact (measurable_const.mul (hin_x.mul hin_w)).sub (measurable_const.mul (hin_x.mul hin_x))
  have hM_eq : (fun ω : Ω ↦ ∫⁻ ξ, F ω ξ ∂(multivariateGaussian 0 V⁻¹)) = _ := funext fun ω ↦
    gaussian_mixture_inner_integral hV (posSemidef_sum_vecMulVec _ fun t ↦ x t ω) κ _
  exact ⟨hF, hM_eq ▸ hF.lintegral_prod_right'⟩

/-- **Gaussian method-of-mixtures supermartingale expectation bound** (Abbasi-Yadkori, Pál, and
Szepesvári, 2011, Theorem 1): for adapted covariates $x$, conditionally $\kappa$-sub-Gaussian
disturbances $w$ ($\kappa > 0$), prior $V \succ 0$, and unit vector $u \in \mathbb{R}^{d_y}$, the
self-normalized Laplace mixture over $[t_0, t_0 + T)$ has expectation at most $1$. -/
theorem IsCondSubgaussianVec.lintegral_gaussianMixture_le_one
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {dx dy : ℕ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin dx)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin dy)}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : ℝ}
    (hx : StronglyAdapted ℱ x) (hw : IsCondSubgaussianVec w ℱ μ κ) (hκ : 0 < κ)
    {V : Matrix (Fin dx) (Fin dx) ℝ} (hV : V.PosDef)
    {u : EuclideanSpace ℝ (Fin dy)} (hu : ‖u‖ = 1) (t₀ T : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.sqrt (V.det / (V + ∑ t ∈ Finset.Ico t₀ (t₀ + T),
        Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp).det) * Real.exp ((1 / (2 * κ ^ 2)) *
      ⟪(∑ t ∈ Finset.Ico t₀ (t₀ + T),
          Matrix.vecMulVec (w t ω).ofLp (x t ω).ofLp)ᵀ.toEuclideanLin u,
        (V + ∑ t ∈ Finset.Ico t₀ (t₀ + T),
          Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp)⁻¹.toEuclideanLin
          ((∑ t ∈ Finset.Ico t₀ (t₀ + T),
            Matrix.vecMulVec (w t ω).ofLp (x t ω).ofLp)ᵀ.toEuclideanLin u)⟫_ℝ)) ∂μ ≤ 1 := by
  set ν : Measure (EuclideanSpace ℝ (Fin dx)) := multivariateGaussian 0 V⁻¹
  let F : Ω → EuclideanSpace ℝ (Fin dx) → ℝ≥0∞ := fun ω ξ ↦ ENNReal.ofReal (Real.exp
    ((1 / κ) * ⟪ξ, (crossWin w x t₀ T ω)ᵀ.toEuclideanLin u⟫_ℝ -
      (1 / 2) * ⟪ξ, (gramWin x t₀ T ω).toEuclideanLin ξ⟫_ℝ))
  have hF_meas := (@measurable_gaussianMixture_integrand Ω m₀ dx dy x w ℱ μ κ hx hw V hV u t₀ T).1
  calc ∫⁻ ω, ENNReal.ofReal (Real.sqrt (V.det / (V + gramWin x t₀ T ω).det) *
          Real.exp ((1 / (2 * κ ^ 2)) * ⟪(crossWin w x t₀ T ω)ᵀ.toEuclideanLin u,
            (V + gramWin x t₀ T ω)⁻¹.toEuclideanLin
              ((crossWin w x t₀ T ω)ᵀ.toEuclideanLin u)⟫_ℝ)) ∂μ
      = ∫⁻ ω, ∫⁻ ξ, F ω ξ ∂ν ∂μ := lintegral_congr fun ω ↦
          (gaussian_mixture_inner_integral hV (posSemidef_sum_vecMulVec _ fun t ↦ x t ω) κ _).symm
    _ = ∫⁻ ξ, ∫⁻ ω, F ω ξ ∂μ ∂ν := lintegral_lintegral_swap hF_meas.aemeasurable
    _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun ξ ↦ by
          have hcongr : (fun ω ↦ F ω ξ) = fun ω ↦ ENNReal.ofReal (Real.exp ((1 / κ) *
              ⟪u, (crossWin w x t₀ T ω).toEuclideanLin ξ⟫_ℝ -
              (1 / 2) * ⟪ξ, (gramWin x t₀ T ω).toEuclideanLin ξ⟫_ℝ)) := by
            ext ω; simp only [F, inner_toEuclideanLin_transpose (crossWin w x t₀ T ω) u ξ]
          exact hcongr ▸ lintegral_exp_martingale_le_one hx hw hκ hu t₀ T ξ
    _ = 1 := by rw [lintegral_one, measure_univ]

private lemma spectralNorm_le_two_mul_of_sphere_half_cover {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) {N : Finset (EuclideanSpace ℝ (Fin n))}
    (hcov : IsCover (1 / 2 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (N : Set _))
    {C : ℝ} (hC : 0 ≤ C) (hN : ∀ u ∈ N, ‖B.toEuclideanLin u‖ ≤ C) :
    Matrix.spectralNorm B ≤ 2 * C := by
  set s := Matrix.spectralNorm B; have hs_nn : 0 ≤ s := Matrix.spectralNorm_nonneg B
  have hhalf : s ≤ C + (1 / 2 : ℝ) * s := by
    refine (Matrix.spectralNorm_le_iff (by positivity)).mpr fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv; set w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hw_sph : w ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hv_pos).le,
        inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨u, huN_set, hdist⟩ := hcov hw_sph ; have hwu_le : ‖w - u‖ ≤ 1 / 2 := by
      have hed : edist w u ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := hdist
      have hrhs : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp
      rw [edist_dist, dist_eq_norm, hrhs] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hed
    have hBw : ‖B.toEuclideanLin w‖ ≤ C + (1 / 2 : ℝ) * s :=
      calc ‖B.toEuclideanLin w‖
          = ‖B.toEuclideanLin u + B.toEuclideanLin (w - u)‖ := by rw [← map_add, add_sub_cancel]
        _ ≤ ‖B.toEuclideanLin u‖ + ‖B.toEuclideanLin (w - u)‖ := norm_add_le _ _
        _ ≤ C + s * ‖w - u‖ := add_le_add (hN u (Finset.mem_coe.mp huN_set))
            (Matrix.norm_toEuclideanLin_le_spectralNorm B (w - u))
        _ ≤ C + (1 / 2 : ℝ) * s := by nlinarith
    have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    calc ‖B.toEuclideanLin v‖ = ‖v‖ * ‖B.toEuclideanLin w‖ := by
          conv_lhs => rw [hv_eq] ; rw [map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le]
      _ ≤ (C + (1 / 2 : ℝ) * s) * ‖v‖ := by nlinarith
  linarith

private lemma log_five_le_two : Real.log 5 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
  linarith

private lemma ae_finset_all_zero {Ω α : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [Zero α]
    {s : Finset ℕ} {f : ℕ → Ω → α} (hf : ∀ t ∈ s, f t =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, ∀ t ∈ s, f t ω = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
  | @insert a s' _ ih =>
    filter_upwards [hf a (Finset.mem_insert_self a s'),
      ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht)] with ω h1 h2 t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact h1
    · exact h2 t ht'

/-- **High-probability spectral-norm concentration for self-normalized matrix martingales**
(Simchowitz, Mania, Tu, Jordan, and Recht, 2018, Lemma 4.2): on $V \preceq G(\omega) \preceq
V_{\max}$ with $V \succ 0$ and $V_{\max} - V \succeq 0$, the self-normalized matrix
$S(\omega) G(\omega)^{-1/2}$ exceeds
$4\kappa\sqrt{2 d_y + \frac{1}{2}(d_x \log 2 + \log\det(V_{\max} V^{-1})) + \log(1 / \delta)}$
in spectral norm with probability at most $\delta$. -/
theorem IsCondSubgaussianVec.measureReal_selfNormalized_spectralNorm_gt_le
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {dx dy : ℕ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin dx)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin dy)}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : ℝ}
    (hx : StronglyAdapted ℱ x) (hw : IsCondSubgaussianVec w ℱ μ κ)
    {V V_max : Matrix (Fin dx) (Fin dx) ℝ} (hV : V.PosDef)
    (hVmax_le : (V_max - V).PosSemidef) {δ : ℝ} (hδ : 0 < δ) (t₀ T : ℕ) :
    μ.real {ω | V ≤ ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ∧
      ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ≤ V_max ∧
      4 * κ * Real.sqrt (2 * (dy : ℝ) +
          ((dx : ℝ) * Real.log 2 + Real.log (V_max * V⁻¹).det) / 2 + Real.log (1 / δ)) <
        Matrix.spectralNorm
          ((∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (w t ω).ofLp (x t ω).ofLp) *
            (CFC.sqrt (∑ t ∈ Finset.Ico t₀ (t₀ + T),
              Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp))⁻¹)} ≤ δ := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · exact ((measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq
      probReal_univ).trans hδ1
  push Not at hδ1
  have hVmax : V_max.PosDef := by simpa only [add_sub_cancel] using hV.add_posSemidef hVmax_le
  have hdet_ge : 1 ≤ (V_max * V⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← div_eq_mul_inv,
      one_le_div hV.det_pos]; exact hV.posSemidef.det_le_det (Matrix.le_iff.mpr hVmax_le)
  have hrad_nn : 0 ≤ 2 * (dy : ℝ) + ((dx : ℝ) * Real.log 2 + Real.log (V_max * V⁻¹).det) / 2 +
      Real.log (1 / δ) := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have := Real.log_nonneg hdet_ge
    have := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le); positivity
  set rad : ℝ := 2 * (dy : ℝ) + ((dx : ℝ) * Real.log 2 + Real.log (V_max * V⁻¹).det) / 2 +
    Real.log (1 / δ)
  set τ : ℝ := 4 * κ * Real.sqrt rad
  have hτ_nn : 0 ≤ τ := mul_nonneg (mul_nonneg (by norm_num) hw.nonneg) (Real.sqrt_nonneg _)
  let G := gramWin x t₀ T; let S := crossWin w x t₀ T
  change μ.real {ω | V ≤ G ω ∧ G ω ≤ V_max ∧
    τ < Matrix.spectralNorm (S ω * (CFC.sqrt (G ω))⁻¹)} ≤ δ
  by_cases hdy : dy = 0
  · subst hdy
    have hempty : {ω | V ≤ G ω ∧ G ω ≤ V_max ∧
        τ < Matrix.spectralNorm (S ω * (CFC.sqrt (G ω))⁻¹)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ _ hlt; have hzero : S ω * (CFC.sqrt (G ω))⁻¹ = 0 := by ext i _; exact Fin.elim0 i
      rw [hzero, Matrix.spectralNorm_zero] at hlt; linarith
    rw [hempty, measureReal_empty]; exact hδ.le
  by_cases hκ0 : κ = 0
  · have hw' : IsCondSubgaussianVec w ℱ μ 0 := hκ0 ▸ hw
    have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.Ico t₀ (t₀ + T), w t ω = 0 :=
      ae_finset_all_zero fun t _ ↦ hw'.ae_eq_zero_of_zero t
    have hnull : μ {ω | V ≤ G ω ∧ G ω ≤ V_max ∧
        τ < Matrix.spectralNorm (S ω * (CFC.sqrt (G ω))⁻¹)} = 0 :=
      measure_mono_null (t := {ω | ¬ ∀ t ∈ Finset.Ico t₀ (t₀ + T), w t ω = 0})
        (fun ω hω hall_ω ↦ by
          have hS0 : S ω = 0 := Finset.sum_eq_zero fun t ht ↦ by
            rw [hall_ω t ht]; ext i j; simp [Matrix.vecMulVec_apply]
          have hlt : τ < Matrix.spectralNorm (S ω * (CFC.sqrt (G ω))⁻¹) := hω.2.2
          rw [hS0, Matrix.zero_mul, Matrix.spectralNorm_zero] at hlt; linarith) (ae_iff.mp hall)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ.le
  have hκ_pos : 0 < κ := lt_of_le_of_ne hw.nonneg (Ne.symm hκ0)
  obtain ⟨Ny, hNy_sph, hNy_cov, hNy_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin dy))
      (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
  have hNy_card_le : (Ny.card : ℝ) ≤ 5 ^ dy := by
    simpa only [finrank_euclideanSpace_fin,
      show (1 + 2 / ((1 / 2 : ℝ≥0) : ℝ)) = 5 by norm_num] using hNy_card
  let bad : EuclideanSpace ℝ (Fin dy) → Set Ω := fun u ↦
    {ω | V ≤ G ω ∧ G ω ≤ V_max ∧ τ / 2 < ‖((S ω * (CFC.sqrt (G ω))⁻¹)ᵀ).toEuclideanLin u‖}
  have hsub : {ω | V ≤ G ω ∧ G ω ≤ V_max ∧
      τ < Matrix.spectralNorm (S ω * (CFC.sqrt (G ω))⁻¹)} ⊆ ⋃ u ∈ Ny, bad u := by
    intro ω ⟨hVG, hGVm, hlt⟩; by_contra hnot; rw [Set.mem_iUnion₂] at hnot; push Not at hnot
    have hle := spectralNorm_le_two_mul_of_sphere_half_cover ((S ω * (CFC.sqrt (G ω))⁻¹)ᵀ) hNy_cov
      (by positivity) (fun u hu ↦ le_of_not_gt fun hgt ↦ hnot u hu ⟨hVG, hGVm, hgt⟩)
    rw [Matrix.spectralNorm_transpose] at hle; linarith
  have hbad_le : ∀ u ∈ Ny, μ.real (bad u) ≤ δ * Real.exp (-2 * (dy : ℝ)) := fun u huNy ↦ by
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNy_sph huNy)
    let M_u : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.sqrt (V.det / (V + G ω).det) *
      Real.exp ((1 / (2 * κ ^ 2)) *
        ⟪(S ω)ᵀ.toEuclideanLin u, (V + G ω)⁻¹.toEuclideanLin ((S ω)ᵀ.toEuclideanLin u)⟫_ℝ))
    set K : ℝ := Real.exp (2 * (dy : ℝ) + Real.log (1 / δ)); have hK_pos : 0 < K := Real.exp_pos _
    have hpoint_ge : bad u ⊆ {ω | ENNReal.ofReal K ≤ M_u ω} := fun ω ⟨hVG, hGVm, hgt⟩ ↦ by
      change ENNReal.ofReal K ≤ M_u ω; refine ENNReal.ofReal_le_ofReal ?_
      have hG_pd : (G ω).PosDef := by
        simpa only [add_sub_cancel] using hV.add_posSemidef (Matrix.le_iff.mp hVG)
      have hW_pd : (V + G ω).PosDef :=
        hV.add_posSemidef (posSemidef_sum_vecMulVec _ fun t ↦ x t ω)
      have hinv_ge : (1 / 2 : ℝ) • (G ω)⁻¹ ≤ (V + G ω)⁻¹ := by
        have h1 := Matrix.PosDef.inv_le_inv hW_pd (Matrix.le_iff.mpr (by
          rw [show (2 : ℝ) • G ω - (V + G ω) = G ω - V by
            ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring]
          exact Matrix.le_iff.mp hVG))
        rwa [smul_posDef_inv (by norm_num : (0 : ℝ) < 2) hG_pd, ← one_div] at h1
      set z : EuclideanSpace ℝ (Fin dx) := (S ω)ᵀ.toEuclideanLin u
      have hnorm_eq : ‖((S ω * (CFC.sqrt (G ω))⁻¹)ᵀ).toEuclideanLin u‖ ^ 2 =
          ⟪z, (G ω)⁻¹.toEuclideanLin z⟫_ℝ := by
        have heq : ((S ω * (CFC.sqrt (G ω))⁻¹)ᵀ).toEuclideanLin u =
            (CFC.sqrt (G ω))⁻¹.toEuclideanLin z := by
          rw [Matrix.transpose_mul, transpose_inv_sqrt]
          simp only [z, toEuclideanLin, toLpLin_apply, mulVec_mulVec]
        rw [heq, norm_sq_inv_sqrt_apply hG_pd]
      have hquad_lb : rad ≤ (1 / (2 * κ ^ 2)) * ⟪z, (V + G ω)⁻¹.toEuclideanLin z⟫_ℝ := by
        have hsq : (τ / 2) ^ 2 ≤ ⟪z, (G ω)⁻¹.toEuclideanLin z⟫_ℝ := by
          rw [← hnorm_eq]; exact pow_le_pow_left₀ (by positivity) hgt.le 2
        have hloew := inner_le_inner_of_loewner hinv_ge z
        rw [map_smul, LinearMap.smul_apply, real_inner_smul_right] at hloew
        have hτ_sq : (1 / (2 * κ ^ 2)) * ((1 / 2 : ℝ) * (τ / 2) ^ 2) = rad := by
          simp only [τ]; field_simp [hκ_pos.ne']; nlinarith [Real.sq_sqrt hrad_nn]
        calc rad = (1 / (2 * κ ^ 2)) * ((1 / 2 : ℝ) * (τ / 2) ^ 2) := hτ_sq.symm
          _ ≤ (1 / (2 * κ ^ 2)) * ((1 / 2 : ℝ) * ⟪z, (G ω)⁻¹.toEuclideanLin z⟫_ℝ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num))
                (by positivity)
          _ ≤ (1 / (2 * κ ^ 2)) * ⟪z, (V + G ω)⁻¹.toEuclideanLin z⟫_ℝ :=
              mul_le_mul_of_nonneg_left hloew (by positivity)
      have hdet_W_le : (V + G ω).det ≤ 2 ^ dx * V_max.det := by
        have hle := hW_pd.posSemidef.det_le_det (Matrix.le_iff.mpr (by
          rw [show (2 : ℝ) • V_max - (V + G ω) = (V_max - V) + (V_max - G ω) by
            ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring]
          exact hVmax_le.add (Matrix.le_iff.mp hGVm)))
        simpa only [Matrix.det_smul, Fintype.card_fin] using hle
      have hdet_ratio_lb : Real.exp (-(((dx : ℝ) * Real.log 2 +
            Real.log (V_max * V⁻¹).det) / 2)) ≤ Real.sqrt (V.det / (V + G ω).det) := by
        have hexp_sq : Real.exp (-((dx : ℝ) * Real.log 2 + Real.log (V_max * V⁻¹).det)) =
            V.det / (2 ^ dx * V_max.det) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
            show (dx : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ dx) by rw [Real.log_pow],
            Real.exp_log (by positivity), Real.exp_log (by linarith),
            show V_max.det / V.det = (V_max * V⁻¹).det by
              rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
                div_eq_mul_inv] |>.symm]
          field_simp [hV.det_pos.ne', hVmax.det_pos.ne']
        have hsqrt := Real.sqrt_le_sqrt ((show (Real.exp (-(((dx : ℝ) * Real.log 2 +
            Real.log (V_max * V⁻¹).det) / 2))) ^ 2 = Real.exp (-((dx : ℝ) * Real.log 2 +
              Real.log (V_max * V⁻¹).det)) by rw [sq, ← Real.exp_add]; congr 1; ring).trans_le
          (hexp_sq.trans_le (div_le_div_of_nonneg_left hV.det_pos.le hW_pd.det_pos hdet_W_le)))
        rwa [Real.sqrt_sq (Real.exp_pos _).le] at hsqrt
      rw [show K = Real.exp (-(((dx : ℝ) * Real.log 2 +
            Real.log (V_max * V⁻¹).det) / 2)) * Real.exp rad by
          rw [← Real.exp_add]; simp only [K, rad]; congr 1; ring]
      exact mul_le_mul hdet_ratio_lb (Real.exp_le_exp.mpr hquad_lb)
        (Real.exp_pos _).le (Real.sqrt_nonneg _)
    have hμ_le : μ (bad u) ≤ ENNReal.ofReal (K⁻¹) :=
      calc μ (bad u) ≤ μ {ω | ENNReal.ofReal K ≤ M_u ω} := measure_mono hpoint_ge
        _ ≤ (∫⁻ ω, M_u ω ∂μ) / ENNReal.ofReal K := meas_ge_le_lintegral_div
            (@measurable_gaussianMixture_integrand Ω m₀ dx dy x w ℱ μ κ hx hw V hV
              u t₀ T).2.aemeasurable
            (ENNReal.ofReal_ne_zero_iff.mpr hK_pos) ENNReal.ofReal_ne_top
        _ ≤ 1 / ENNReal.ofReal K := ENNReal.div_le_div_right
            (hw.lintegral_gaussianMixture_le_one hx hκ_pos hV hu_norm t₀ T) _
        _ = ENNReal.ofReal (K⁻¹) := by rw [one_div, ← ENNReal.ofReal_inv_of_pos hK_pos]
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le).trans_eq
      (ENNReal.toReal_ofReal (inv_pos.mpr hK_pos).le)).trans_eq (by
        simp only [K]; rw [← Real.exp_neg, show -(2 * (dy : ℝ) + Real.log (1 / δ)) =
          Real.log δ + (-2 * (dy : ℝ)) by rw [one_div, Real.log_inv]; ring,
          Real.exp_add, Real.exp_log hδ])
  have hbi_gen : ∀ S_fin : Finset (EuclideanSpace ℝ (Fin dy)),
      μ.real (⋃ u ∈ S_fin, bad u) ≤ ∑ u ∈ S_fin, μ.real (bad u) := fun S_fin ↦ by
    induction S_fin using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
      exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
  have h5_exp : (5 : ℝ) ^ dy ≤ Real.exp (2 * (dy : ℝ)) := by
    rw [show (5 : ℝ) ^ dy = Real.exp ((dy : ℝ) * Real.log 5) by
      conv_lhs => rw [show (5 : ℝ) = Real.exp (Real.log 5) from
        (Real.exp_log (by norm_num)).symm, ← exp_natCast_mul]]
    exact Real.exp_le_exp.mpr (by nlinarith [log_five_le_two, Nat.cast_nonneg (α := ℝ) dy])
  calc μ.real {ω | V ≤ G ω ∧ G ω ≤ V_max ∧ τ < Matrix.spectralNorm (S ω * (CFC.sqrt (G ω))⁻¹)}
      ≤ μ.real (⋃ u ∈ Ny, bad u) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ u ∈ Ny, μ.real (bad u) := hbi_gen Ny
    _ ≤ ∑ _ ∈ Ny, (δ * Real.exp (-2 * (dy : ℝ))) := Finset.sum_le_sum hbad_le
    _ = (Ny.card : ℝ) * (δ * Real.exp (-2 * (dy : ℝ))) := by simp
    _ ≤ 5 ^ dy * (δ * Real.exp (-2 * (dy : ℝ))) :=
        mul_le_mul_of_nonneg_right hNy_card_le (by positivity)
    _ ≤ Real.exp (2 * (dy : ℝ)) * (δ * Real.exp (-2 * (dy : ℝ))) :=
        mul_le_mul_of_nonneg_right h5_exp (by positivity)
    _ = δ := by rw [mul_left_comm, ← Real.exp_add]; simp

end SelfNormalizedMartingale
end ProbabilityTheory
