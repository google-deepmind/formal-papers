module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.PoissonSemigroup
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Poisson Extension Harmonicity, Odd-Reflection Liouville, and Vertical-Shift Representation

This module establishes the harmonic analysis of `poissonExtension f` under the Poisson tail
integrability condition `Integrable (fun y ↦ (1 + ‖y‖)^{-(n + 1)} * |f y|) volume`:

1. Local domination, tail integrability bridges (from `MemSquareCampanato α f`, `MemLp g 2`,
   `Integrable g`, and horizontal slices of `u ∈ H^{α, 2}` for `α < 1`), continuity, harmonicity
   `IsHarmonicOnUpperHalfSpace (poissonExtension f)`, and differentiation under the integral sign.
2. Boundary convergence `poissonExtension f x t → f x₀` at continuity points and odd-reflection
   Liouville uniqueness for bounded harmonic functions on `E × (0, ∞)`.
3. Exact vertical-shift Poisson representation ( (iii)):
   for `α < 1`, `u ∈ H^{α, 2}`, and `δ > 0`, `u(x, t + δ) = poissonExtension (u · δ) x t`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma withLp_ext_pr {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

section PoissonExtensionTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma poissonKernel_le_const_mul_add_rpow {t : ℝ} (ht : 0 < t) (x : E) :
    poissonKernel t x ≤
      ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
        (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * t *
        (‖x‖ + t) ^ (-((finrank ℝ E : ℝ) + 1)) := by
  have hsq : (‖x‖ + t) ^ 2 / 2 ≤ t ^ 2 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - t)]
  have hrpow : (t ^ 2 + ‖x‖ ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) ≤
      (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * (‖x‖ + t) ^ (-((finrank ℝ E : ℝ) + 1)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsq
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg,
      ← Real.rpow_natCast (‖x‖ + t) 2, ← Real.rpow_mul (by positivity), mul_comm]
    congr 2; push_cast; ring
  have hc : 0 ≤ ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) * t :=
    mul_nonneg (ProbabilityTheory.cauchyPoissonConst_nonneg _) ht.le
  calc poissonKernel t x
    _ = ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) * t *
          (t ^ 2 + ‖x‖ ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) := by
        rw [poissonKernel_eq_cauchyPoissonHeatKernel ht,
          ProbabilityTheory.cauchyPoissonHeatKernel_of_pos ht, div_eq_mul_inv,
          ← Real.rpow_neg (by positivity), mul_assoc]
    _ ≤ ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) * t *
          ((2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * (‖x‖ + t) ^ (-((finrank ℝ E : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hrpow hc
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma local_tail_domination (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {z : WithLp 2 (E × ℝ)} (hz : z ∈ ball (WithLp.toLp 2 (x₀, t₀)) (t₀ / 2)) (y : E) :
    t₀ / 2 < z.snd ∧ z.snd < 3 * t₀ / 2 ∧
      (‖z.fst - y‖ + z.snd) ^ (-((finrank ℝ E : ℝ) + 1)) ≤
        (1 + (1 + ‖x₀‖ + t₀ / 2) / (t₀ / 2)) ^ ((finrank ℝ E : ℝ) + 1) *
          (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
  rw [mem_ball, dist_eq_norm] at hz
  have hfst : ‖z.fst - x₀‖ < t₀ / 2 :=
    (WithLp.norm_fst_le (p := 2) (x := z - WithLp.toLp 2 (x₀, t₀))).trans_lt hz
  have hsnd : |z.snd - t₀| < t₀ / 2 := by
    simpa [Real.norm_eq_abs] using
      (WithLp.norm_snd_le (p := 2) (x := z - WithLp.toLp 2 (x₀, t₀))).trans_lt hz
  have ht1 : t₀ / 2 < z.snd := by linarith [(abs_lt.mp hsnd).1]
  have ht2 : z.snd < 3 * t₀ / 2 := by linarith [(abs_lt.mp hsnd).2]
  refine ⟨ht1, ht2, ?_⟩
  set K : ℝ := 1 + (1 + ‖x₀‖ + t₀ / 2) / (t₀ / 2)
  have hK : 0 < K := by dsimp [K]; positivity
  have h1y : 1 + ‖y‖ ≤ K * (‖z.fst - y‖ + z.snd) := by
    have htri : ‖y‖ ≤ ‖z.fst - y‖ + ‖z.fst - x₀‖ + ‖x₀‖ := by
      have : y = -(z.fst - y) + (z.fst - x₀) + x₀ := by abel
      calc ‖y‖ = ‖-(z.fst - y) + (z.fst - x₀) + x₀‖ := by rw [← this]
        _ ≤ ‖-(z.fst - y) + (z.fst - x₀)‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖-(z.fst - y)‖ + ‖z.fst - x₀‖ + ‖x₀‖ := by
            linarith [norm_add_le (-(z.fst - y)) (z.fst - x₀)]
        _ = ‖z.fst - y‖ + ‖z.fst - x₀‖ + ‖x₀‖ := by rw [norm_neg]
    have hfrac : 1 + ‖x₀‖ + t₀ / 2 ≤ (1 + ‖x₀‖ + t₀ / 2) / (t₀ / 2) * z.snd := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos ht₀)]
      exact mul_le_mul_of_nonneg_left ht1.le (by positivity)
    have hK1 : 1 ≤ K := by
      dsimp [K]; linarith [show 0 ≤ (1 + ‖x₀‖ + t₀ / 2) / (t₀ / 2) by positivity]
    have hK2 : (1 + ‖x₀‖ + t₀ / 2) / (t₀ / 2) ≤ K := by dsimp [K]; linarith
    have hz0 : 0 ≤ z.snd := by linarith
    nlinarith [norm_nonneg (z.fst - y)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hK).mpr h1y)
    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hK.le,
    ← Real.rpow_neg hK.le, neg_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma local_poissonKernel_bound (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {z : WithLp 2 (E × ℝ)} (hz : z ∈ ball (WithLp.toLp 2 (x₀, t₀)) (t₀ / 2)) (y : E) :
    poissonKernel z.snd (z.fst - y) ≤
      (ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
        (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * (3 * t₀ / 2) *
        (1 + (1 + ‖x₀‖ + t₀ / 2) / (t₀ / 2)) ^ ((finrank ℝ E : ℝ) + 1)) *
        (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
  have hloc := local_tail_domination x₀ ht₀ hz y
  have hz_pos : 0 < z.snd := (half_pos ht₀).trans hloc.1
  have hP := poissonKernel_le_const_mul_add_rpow hz_pos (z.fst - y)
  have hc0 : 0 ≤ ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
      (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) :=
    mul_nonneg (ProbabilityTheory.cauchyPoissonConst_nonneg _) (by positivity)
  have h3t : 0 ≤ 3 * t₀ / 2 := by linarith
  calc poissonKernel z.snd (z.fst - y)
    _ ≤ ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
          (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * (3 * t₀ / 2) *
          (‖z.fst - y‖ + z.snd) ^ (-((finrank ℝ E : ℝ) + 1)) :=
        hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hloc.2.1.le hc0)
          (Real.rpow_nonneg (by positivity) _))
    _ ≤ _ := by
        rw [mul_assoc _ ((1 + _) ^ _)]
        exact mul_le_mul_of_nonneg_left hloc.2.2 (mul_nonneg hc0 h3t)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_one_add_norm_rpow (p : ℝ) :
    Continuous (fun y : E ↦ (1 + ‖y‖) ^ p) :=
  (continuous_const.add continuous_norm).rpow_const fun y ↦
    Or.inl (show (1 : ℝ) + ‖y‖ ≠ 0 by linarith [norm_nonneg y])

/-- Tail integrability implies `y ↦ P_t(x - y) f(y)` is integrable for every `x : E`, `t > 0`. -/
theorem integrable_poissonKernel_mul_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : E ↦ poissonKernel t (x - y) * f y) volume := by
  set C₀ : ℝ := ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
    (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * (3 * t / 2) *
    (1 + (1 + ‖x‖ + t / 2) / (t / 2)) ^ ((finrank ℝ E : ℝ) + 1)
  refine (hf_tail.const_mul C₀).mono'
    (((continuous_poissonKernel ht).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      |>.mul hf_meas) (.of_forall fun y ↦ ?_)
  have hP := local_poissonKernel_bound x ht (mem_ball_self (half_pos ht)) y
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos ht _)]
  exact (mul_le_mul_of_nonneg_right hP (abs_nonneg _)).trans_eq (by dsimp [C₀]; ring)

/-- Adding a constant `c` to `f` shifts `poissonExtension f` by `c`. -/
theorem poissonExtension_add_const {f : E → ℝ} {x : E} {t : ℝ} (ht : 0 < t)
    (hf : Integrable (fun y : E ↦ poissonKernel t (x - y) * f y) volume) (c : ℝ) :
    poissonExtension (fun y ↦ f y + c) x t = poissonExtension f x t + c := by
  simp only [poissonExtension_def, mul_add]
  rw [integral_add hf (((integrable_poissonKernel ht).comp_sub_left x).mul_const c),
    integral_mul_const, integral_sub_left_eq_self (poissonKernel t) volume x,
    integral_poissonKernel ht, one_mul]

/-- Horizontal slices `y ↦ u y δ` of `u ∈ H^{α, 2}` (`α < 1`, `δ > 0`) satisfy the Poisson tail
integrability condition. -/
theorem integrable_tail_slice_of_memHarmonicCarleson {α : ℝ} (hα : α < 1) {u : E → ℝ → ℝ}
    (hu : MemHarmonicCarleson α u) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |u y δ|) volume := by
  set A : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ) + 2 * α + 2) /
      volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)) * (harmonicCarlesonSeminorm α u).toReal
  have hgrad : ∀ (y : E) {s : ℝ}, 0 < s → Real.sqrt (totalGradNormSq u y s) ≤ A * s ^ (α - 1) := by
    intro y s hs
    have h1 := norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm α hu.1 y hs
    rw [← ENNReal.ofReal_toReal hu.2.ne, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans_eq (by dsimp [A]; ring)
  have hP := integrable_poissonKernel_mul_slice_of_grad_bound hα (by positivity)
    (hu.1.contDiffOn.of_le one_le_two) hgrad hδ one_pos (0 : E)
  have hcont_u : Continuous (fun y : E ↦ u y δ) :=
    hu.1.continuousOn.comp_continuous
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)) fun _ ↦ hδ
  have hcP : 0 < ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) :=
    ProbabilityTheory.cauchyPoissonConst_pos _
  refine (hP.norm.const_mul (ProbabilityTheory.cauchyPoissonConst (finrank ℝ E))⁻¹).mono'
    ((continuous_one_add_norm_rpow (-((finrank ℝ E : ℝ) + 1))).mul
      hcont_u.abs).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
    abs_of_pos (Real.rpow_pos_of_pos (show (0 : ℝ) < 1 + ‖y‖ by linarith [norm_nonneg y]) _),
    abs_of_pos (poissonKernel_pos one_pos _)]
  have hlow : (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) ≤
      (ProbabilityTheory.cauchyPoissonConst (finrank ℝ E))⁻¹ * poissonKernel 1 (0 - y) := by
    rw [zero_sub, poissonKernel_neg, poissonKernel_eq_cauchyPoissonHeatKernel one_pos,
      ProbabilityTheory.cauchyPoissonHeatKernel_of_pos one_pos, one_pow,
      ← mul_assoc, inv_mul_cancel₀ hcP.ne', one_mul, one_div, ← Real.rpow_neg (by positivity),
      show (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) =
          ((1 + ‖y‖) ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) by
        rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul (by linarith [norm_nonneg y])]
        congr 1; ring]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg y])
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
  exact (mul_le_mul_of_nonneg_right hlow (abs_nonneg _)).trans_eq (by ring)

/-- Continuity of `poissonExtension f` on the open upper half-space under tail integrability. -/
theorem continuousOn_poissonExtension_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume) :
    ContinuousOn (toUpperHalfSpace (poissonExtension f)) (upperHalfSpaceSet E) := by
  intro z₀ hz₀
  have ht₀ : 0 < z₀.snd := hz₀
  have hz₀_eq : z₀ = WithLp.toLp 2 (z₀.fst, z₀.snd) := withLp_ext_pr rfl rfl
  set C₀ : ℝ := ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
    (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * (3 * z₀.snd / 2) *
    (1 + (1 + ‖z₀.fst‖ + z₀.snd / 2) / (z₀.snd / 2)) ^ ((finrank ℝ E : ℝ) + 1)
  refine (continuousAt_of_dominated
    (bound := fun y ↦ C₀ * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|)) ?_ ?_
    (hf_tail.const_mul C₀) ?_).continuousWithinAt
  · refine eventually_of_mem (Metric.ball_mem_nhds z₀ (half_pos ht₀)) fun z hz ↦ ?_
    rw [hz₀_eq] at hz
    have hloc := local_tail_domination z₀.fst ht₀ hz 0
    exact ((continuous_poissonKernel ((half_pos ht₀).trans hloc.1)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf_meas
  · refine eventually_of_mem (Metric.ball_mem_nhds z₀ (half_pos ht₀)) fun z hz ↦
      .of_forall fun y ↦ ?_
    rw [hz₀_eq] at hz
    have hloc := local_tail_domination z₀.fst ht₀ hz y
    have hP := local_poissonKernel_bound z₀.fst ht₀ hz y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos ((half_pos ht₀).trans hloc.1) _)]
    exact (mul_le_mul_of_nonneg_right hP (abs_nonneg _)).trans_eq (by dsimp [C₀]; ring)
  · refine .of_forall fun y ↦ ?_
    have hcomp : (fun z : WithLp 2 (E × ℝ) ↦ poissonKernel z.snd (z.fst - y)) =
        (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)) ∘
          fun z ↦ z + WithLp.toLp 2 (-y, (0 : ℝ)) := by ext z; simp [sub_eq_add_neg]
    rw [show (fun z : WithLp 2 (E × ℝ) ↦ poissonKernel z.snd (z.fst - y) * f y) =
        fun z ↦ (fun w : WithLp 2 (E × ℝ) ↦ poissonKernel w.snd (w.fst - y)) z * f y from rfl,
      hcomp]
    have hmem : z₀ + WithLp.toLp 2 (-y, (0 : ℝ)) ∈ upperHalfSpaceSet E := by simpa using ht₀
    have h1 : ContinuousAt (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (z₀ + WithLp.toLp 2 (-y, (0 : ℝ))) :=
      contDiffOn_poissonKernel.continuousOn.continuousAt
        ((isOpen_upperHalfSpaceSet E).mem_nhds hmem)
    have htr : ContinuousAt (fun z : WithLp 2 (E × ℝ) ↦ z + WithLp.toLp 2 (-y, (0 : ℝ))) z₀ :=
      continuousAt_id.add continuousAt_const
    have hcomp_c := ContinuousAt.comp
      (g := toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
      (f := fun z : WithLp 2 (E × ℝ) ↦ z + WithLp.toLp 2 (-y, (0 : ℝ))) h1 htr
    exact hcomp_c.mul continuousAt_const

/-- **Harmonicity of `poissonExtension f`** on `E × (0, ∞)` under tail integrability. -/
theorem isHarmonicOnUpperHalfSpace_poissonExtension_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume) :
    IsHarmonicOnUpperHalfSpace (poissonExtension f) := by
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := (volume : Measure (WithLp 2 (E × ℝ))))
    (isOpen_upperHalfSpaceSet E) (continuousOn_poissonExtension_of_tail hf_meas hf_tail)
    fun z₀ hz₀ ↦ ?_
  have ht₀ : 0 < z₀.snd := hz₀
  have hz₀_eq : z₀ = WithLp.toLp 2 (z₀.fst, z₀.snd) := withLp_ext_pr rfl rfl
  refine (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos ht₀)) fun r hr ↦ ?_).frequently
  have hsub : closedBall z₀ r ⊆ ball (WithLp.toLp 2 (z₀.fst, z₀.snd)) (z₀.snd / 2) := by
    rw [← hz₀_eq]; exact closedBall_subset_ball hr.2
  set C₀ : ℝ := ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
    (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2) * (3 * z₀.snd / 2) *
    (1 + (1 + ‖z₀.fst‖ + z₀.snd / 2) / (z₀.snd / 2)) ^ ((finrank ℝ E : ℝ) + 1)
  have : IsFiniteMeasure ((volume : Measure (WithLp 2 (E × ℝ))).restrict (ball z₀ r)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  have hF_int : Integrable (Function.uncurry fun (z : WithLp 2 (E × ℝ)) (y : E) ↦
      poissonKernel z.snd (z.fst - y) * f y)
      (((volume : Measure (WithLp 2 (E × ℝ))).restrict (ball z₀ r)).prod volume) := by
    have hdom : Integrable (fun p : WithLp 2 (E × ℝ) × E ↦
        C₀ * ((1 + ‖p.2‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f p.2|))
        (((volume : Measure (WithLp 2 (E × ℝ))).restrict (ball z₀ r)).prod volume) :=
      ((integrable_const (μ := (volume : Measure (WithLp 2 (E × ℝ))).restrict (ball z₀ r))
        (1 : ℝ)).mul_prod (hf_tail.const_mul C₀)).congr (.of_forall fun _ ↦ by simp)
    have hmeas_P : ContinuousOn (fun p : WithLp 2 (E × ℝ) × E ↦
        poissonKernel p.1.snd (p.1.fst - p.2)) (ball z₀ r ×ˢ Set.univ) := by
      have hcomp : (fun p : WithLp 2 (E × ℝ) × E ↦ poissonKernel p.1.snd (p.1.fst - p.2)) =
          (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)) ∘
            fun p ↦ p.1 + WithLp.toLp 2 (-p.2, (0 : ℝ)) := by ext ⟨z, y⟩; simp [sub_eq_add_neg]
      rw [hcomp]
      refine contDiffOn_poissonKernel.continuousOn.comp (continuous_fst.add
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_snd.neg.prodMk continuous_const))).continuousOn fun p hp ↦ ?_
      have hloc := local_tail_domination z₀.fst ht₀ (hsub (ball_subset_closedBall hp.1)) 0
      simpa using (half_pos ht₀).trans hloc.1
    have hmeas_prod : AEStronglyMeasurable
        (Function.uncurry fun (z : WithLp 2 (E × ℝ)) (y : E) ↦
          poissonKernel z.snd (z.fst - y) * f y)
        (((volume : Measure (WithLp 2 (E × ℝ))).restrict (ball z₀ r)).prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : WithLp 2 (E × ℝ) × E ↦
          poissonKernel p.1.snd (p.1.fst - p.2))
          (((volume : Measure (WithLp 2 (E × ℝ))).restrict (ball z₀ r)).prod volume) := by
        rw [Measure.restrict_prod_eq_prod_univ]
        exact hmeas_P.aestronglyMeasurable (measurableSet_ball.prod MeasurableSet.univ)
      exact h1.mul hf_meas.comp_snd
    refine hdom.mono' hmeas_prod ?_
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ)] with ⟨z, y⟩ hzy
    have hloc := local_tail_domination z₀.fst ht₀ (hsub (ball_subset_closedBall hzy.1)) y
    have hP := local_poissonKernel_bound z₀.fst ht₀ (hsub (ball_subset_closedBall hzy.1)) y
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul,
      abs_of_pos (poissonKernel_pos ((half_pos ht₀).trans hloc.1) _)]
    exact (mul_le_mul_of_nonneg_right hP (abs_nonneg _)).trans_eq (by dsimp [C₀]; ring)
  rw [setAverage_eq, smul_eq_mul]
  change (volume.real (ball z₀ r))⁻¹ *
      ∫ z in ball z₀ r, (∫ y : E, poissonKernel z.snd (z.fst - y) * f y) =
    ∫ y : E, poissonKernel z₀.snd (z₀.fst - y) * f y
  rw [integral_integral_swap hF_int, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [integral_mul_const, ← mul_assoc]; congr 1
  have hharm : HarmonicOnNhd (fun z : WithLp 2 (E × ℝ) ↦ poissonKernel z.snd (z.fst - y))
      (closedBall z₀ r) := by
    have hcomp : (fun z : WithLp 2 (E × ℝ) ↦ poissonKernel z.snd (z.fst - y)) =
        fun z ↦ toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)
          (z + WithLp.toLp 2 (-y, (0 : ℝ))) := by ext z; simp [sub_eq_add_neg]
    have hpre : closedBall z₀ r ⊆
        (fun z : WithLp 2 (E × ℝ) ↦ z + WithLp.toLp 2 (-y, (0 : ℝ))) ⁻¹' upperHalfSpaceSet E := by
      intro z hz
      have hloc := local_tail_domination z₀.fst ht₀ (hsub hz) 0
      simpa using (half_pos ht₀).trans hloc.1
    rw [hcomp]
    exact ((TauCeti.harmonicOnNhd_comp_add_right_iff (WithLp.toLp 2 (-y, (0 : ℝ)))).mpr
      isHarmonicOnUpperHalfSpace_poissonKernel).mono hpre
  simpa [setAverage_eq, smul_eq_mul] using hharm.setAverage_ball_eq hr.1

/-- **Harmonicity of `poissonExtension f`** for `f ∈ ℒ_{2, n + 2α}(E)` (`α < 1`). -/
theorem isHarmonicOnUpperHalfSpace_poissonExtension [Nontrivial E] {α : ℝ} (hα : α < 1)
    {f : E → ℝ} (hf : MemSquareCampanato α f) :
    IsHarmonicOnUpperHalfSpace (poissonExtension f) :=
  isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hf.1.aestronglyMeasurable
    (integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα hf)

/-- **Differentiation under the integral sign for `poissonExtension f`**. -/
theorem hasFDerivAt_poissonExtension_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (toUpperHalfSpace (poissonExtension f))
      (∫ y : E, f y • fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (x - y, t))) (WithLp.toLp 2 (x, t)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_fderiv_poissonKernel_le (E := E)
  set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, t)
  set K : ℝ := (1 + (1 + ‖x‖ + t / 2) / (t / 2)) ^ ((finrank ℝ E : ℝ) + 1)
  have hcont_d : Continuous fun y : E ↦
      fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (x - y, t)) :=
    (contDiffOn_poissonKernel.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
      (by simp)).comp_continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)) fun _ ↦ ht
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun (z : WithLp 2 (E × ℝ)) (y : E) ↦ poissonKernel z.snd (z.fst - y) * f y)
    (F' := fun (z : WithLp 2 (E × ℝ)) (y : E) ↦ f y • fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
      (WithLp.toLp 2 (z.fst - y, z.snd)))
    (bound := fun y ↦ (C * K) * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|))
    (Metric.ball_mem_nhds z₀ (half_pos ht)) ?_
    (integrable_poissonKernel_mul_of_tail hf_meas hf_tail x ht)
    (hf_meas.smul hcont_d.aestronglyMeasurable) ?_ (hf_tail.const_mul (C * K)) ?_
  · refine eventually_of_mem (Metric.ball_mem_nhds z₀ (half_pos ht)) fun z hz ↦ ?_
    have hloc := local_tail_domination x ht hz 0
    exact ((continuous_poissonKernel ((half_pos ht).trans hloc.1)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf_meas
  · refine .of_forall fun y z hz ↦ ?_
    have hloc := local_tail_domination x ht hz y
    rw [norm_smul, Real.norm_eq_abs]
    calc |f y| * ‖fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
            (WithLp.toLp 2 (z.fst - y, z.snd))‖
      _ ≤ |f y| * (C * (K * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left ((hbd (z.fst - y) ((half_pos ht).trans hloc.1)).trans
            (mul_le_mul_of_nonneg_left hloc.2.2 hC.le)) (abs_nonneg _)
      _ = C * K * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) := by ring
  · refine .of_forall fun y z hz ↦ ?_
    have htz := (half_pos ht).trans (local_tail_domination x ht hz 0).1
    have htr : HasFDerivAt (fun w : WithLp 2 (E × ℝ) ↦ w + WithLp.toLp 2 (-y, (0 : ℝ)))
        (ContinuousLinearMap.id ℝ (WithLp 2 (E × ℝ))) z :=
      (hasFDerivAt_id z).add_const (WithLp.toLp 2 (-y, (0 : ℝ)))
    have hdiff := (contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show z + WithLp.toLp 2 (-y, (0 : ℝ)) ∈ upperHalfSpaceSet E by simpa using htz)))
      |>.differentiableAt (by simp)
    have hpt : (fun w : WithLp 2 (E × ℝ) ↦ poissonKernel w.snd (w.fst - y) * f y) =
        fun w ↦ toUpperHalfSpace (fun (u : E) (s : ℝ) ↦ poissonKernel s u)
          (w + WithLp.toLp 2 (-y, (0 : ℝ))) * f y := by ext w; simp [sub_eq_add_neg]
    rw [hpt]
    have heq : z + WithLp.toLp 2 (-y, (0 : ℝ)) = WithLp.toLp 2 (z.fst - y, z.snd) :=
      withLp_ext_pr (by simp [sub_eq_add_neg]) (by simp)
    simpa [heq, ContinuousLinearMap.comp_id, mul_comm] using
      (hdiff.hasFDerivAt.comp z htr).mul_const (f y)

theorem fderiv_poissonExtension_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t)) =
      ∫ y : E, f y • fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (x - y, t)) :=
  (hasFDerivAt_poissonExtension_of_tail hf_meas hf_tail x ht).fderiv

/-- Integrability of the differentiated Poisson extension integrand `y ↦ f y • D P_t(x - y)`. -/
theorem integrable_smul_fderiv_poissonKernel_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : E ↦ f y • fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)) (WithLp.toLp 2 (x - y, t)))
      volume := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_fderiv_poissonKernel_le (E := E)
  set K : ℝ := (1 + (1 + ‖x‖ + t / 2) / (t / 2)) ^ ((finrank ℝ E : ℝ) + 1)
  have hcont : Continuous fun y : E ↦ fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)) (WithLp.toLp 2 (x - y, t)) :=
    (contDiffOn_poissonKernel.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
      (by simp)).comp_continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)) fun _ ↦ ht
  refine (hf_tail.const_mul (C * K)).mono'
    (hf_meas.smul hcont.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  have hloc := local_tail_domination x ht (mem_ball_self (half_pos ht)) y
  rw [norm_smul, Real.norm_eq_abs]
  calc |f y| * ‖fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
          (WithLp.toLp 2 (x - y, t))‖
    _ ≤ |f y| * (C * (K * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left ((hbd (x - y) ht).trans
          (mul_le_mul_of_nonneg_left hloc.2.2 hC.le)) (abs_nonneg _)
    _ = C * K * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) := by ring

/-- Spatial Fréchet derivative of `w ↦ poissonExtension f w t` under tail integrability. -/
theorem hasFDerivAt_poissonExtension_spatial_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fun w : E ↦ poissonExtension f w t)
      (∫ y : E, f y • fderiv ℝ (fun z : E ↦ poissonKernel t z) (x - y)) x := by
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  have hmap (w : E) : HasFDerivAt (fun u : E ↦ WithLp.toLp 2 (u, t)) jx w := by
    have h1 := (jx.hasFDerivAt (x := w)).fun_add (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), t)) w)
    rw [show (fun u : E ↦ jx u + WithLp.toLp 2 ((0 : E), t)) = fun u ↦ WithLp.toLp 2 (u, t) from
      funext fun u ↦ withLp_ext_pr (by simp [jx]) (by simp [jx])] at h1
    simpa using h1
  have hcomp := (hasFDerivAt_poissonExtension_of_tail hf_meas hf_tail x ht).comp x (hmap x)
  have hL := ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx).integral_comp_comm
    (integrable_smul_fderiv_poissonKernel_of_tail hf_meas hf_tail x ht)
  have hEq : (∫ y : E, f y • fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
      (WithLp.toLp 2 (x - y, t))).comp jx =
      ∫ y : E, f y • fderiv ℝ (fun z : E ↦ poissonKernel t z) (x - y) := by
    change ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx)
        (∫ y : E, f y • fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
          (WithLp.toLp 2 (x - y, t))) = _
    rw [← hL]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [map_smul]; congr 1
    have hdiff := (contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (x - y, t) ∈ _ from ht))).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp (x - y) (hmap (x - y))).fderiv.symm
  rw [hEq] at hcomp; exact hcomp

/-- Time derivative of `s ↦ poissonExtension f x s` under tail integrability. -/
theorem hasDerivAt_poissonExtension_time_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ poissonExtension f x s)
      (∫ y : E, deriv (fun s : ℝ ↦ poissonKernel s (x - y)) t * f y) t := by
  let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E ℝ)
  have hmap (w : E) : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (w, s))
      (WithLp.toLp 2 ((0 : E), (1 : ℝ))) t := by
    have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (w, (0 : ℝ))) t).fun_add
      (jt.hasFDerivAt (x := t))).hasDerivAt
    rw [show (fun s : ℝ ↦ WithLp.toLp 2 (w, (0 : ℝ)) + jt s) = fun s ↦ WithLp.toLp 2 (w, s) from
      funext fun s ↦ withLp_ext_pr (by simp [jt]) (by simp [jt])] at h1
    simpa [jt] using h1
  have hcomp := (hasFDerivAt_poissonExtension_of_tail hf_meas hf_tail x ht).comp_hasDerivAt t
    (hmap x)
  rw [ContinuousLinearMap.integral_apply
    (integrable_smul_fderiv_poissonKernel_of_tail hf_meas hf_tail x ht)
    (WithLp.toLp 2 ((0 : E), (1 : ℝ)))] at hcomp
  refine hcomp.congr_deriv (integral_congr_ae (.of_forall fun y ↦ ?_))
  dsimp only; rw [smul_apply, smul_eq_mul, mul_comm]
  congr 1
  have hdiff := (contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
    (show WithLp.toLp 2 (x - y, t) ∈ _ from ht))).differentiableAt (by simp)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t (hmap (x - y))).deriv.symm

/-- Subtracting a constant `c` from `f` leaves `totalGradNormSq (poissonExtension f)` unchanged. -/
theorem totalGradNormSq_poissonExtension_sub_const {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (c : ℝ) (x : E) {t : ℝ} (ht : 0 < t) :
    totalGradNormSq (poissonExtension (fun y ↦ f y - c)) x t =
      totalGradNormSq (poissonExtension f) x t := by
  have hev : toUpperHalfSpace (poissonExtension (fun y ↦ f y - c)) =ᶠ[𝓝 (WithLp.toLp 2 (x, t))]
      fun z ↦ toUpperHalfSpace (poissonExtension f) z - c := by
    filter_upwards [(isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < t from ht)] with z hz
    have h1 := poissonExtension_add_const hz
      (integrable_poissonKernel_mul_of_tail hf_meas hf_tail z.fst hz) (-c)
    simpa [sub_eq_add_neg] using h1
  rw [totalGradNormSq_def, totalGradNormSq_def, hev.fderiv_eq, fderiv_sub_const]

/-- Commutation of spatial directional derivative with `poissonExtension` for `C¹` functions with
bounded derivative. -/
theorem spatialDeriv_poissonExtension_eq {f : E → ℝ} {M : ℝ}
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (hf_diff : Differentiable ℝ f) (hf_cont : Continuous (fderiv ℝ f))
    (hf_bd : ∀ y : E, ‖fderiv ℝ f y‖ ≤ M) (x v : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t))
        (WithLp.toLp 2 (v, (0 : ℝ))) =
      poissonExtension (fun y ↦ fderiv ℝ f y v) x t := by
  have hslice : HasFDerivAt (fun y : E ↦ poissonExtension f y t)
      (∫ z : E, poissonKernel t z • fderiv ℝ f (x - z)) x := by
    have heq : (fun y : E ↦ poissonExtension f y t) =
        fun y ↦ ∫ z : E, poissonKernel t z * f (y - z) := by
      ext y; rw [poissonExtension_def]
      exact (integral_sub_left_eq_self (fun w ↦ poissonKernel t (y - w) * f w) volume y).symm
        |>.trans (by simp)
    rw [heq]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y z ↦ poissonKernel t z * f (y - z))
      (F' := fun y z ↦ poissonKernel t z • fderiv ℝ f (y - z))
      (bound := fun z ↦ M * poissonKernel t z) univ_mem
      (.of_forall fun y ↦ (continuous_poissonKernel ht).aestronglyMeasurable.mul
        (hf_diff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      ((integrable_poissonKernel_mul_of_tail hf_diff.continuous.aestronglyMeasurable hf_tail x ht)
        |>.comp_sub_left x |>.congr (.of_forall fun z ↦ by simp))
      ((continuous_poissonKernel ht).aestronglyMeasurable.smul
        (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (.of_forall fun z y _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (poissonKernel_pos ht z).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_bd (y - z)) (poissonKernel_pos ht z).le)
      ((integrable_poissonKernel ht).const_mul M)
      (.of_forall fun z y _ ↦ by
        have htr : HasFDerivAt (fun w : E ↦ w - z) (ContinuousLinearMap.id ℝ E) y :=
          (hasFDerivAt_id y).sub_const z
        simpa [ContinuousLinearMap.comp_id] using
          ((hf_diff (y - z)).hasFDerivAt.comp y htr).const_mul (poissonKernel t z))
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  have hmap : HasFDerivAt (fun y : E ↦ WithLp.toLp 2 (y, t)) jx x := by
    have h1 := (jx.hasFDerivAt (x := x)).fun_add (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), t)) x)
    rw [show (fun y : E ↦ jx y + WithLp.toLp 2 ((0 : E), t)) = fun y ↦ WithLp.toLp 2 (y, t) from
      funext fun y ↦ withLp_ext_pr (by simp [jx]) (by simp [jx])] at h1
    simpa using h1
  have hchain : HasFDerivAt (fun y : E ↦ poissonExtension f y t)
      ((fderiv ℝ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t))).comp jx) x := by
    have h := (hasFDerivAt_poissonExtension_of_tail hf_diff.continuous.aestronglyMeasurable
      hf_tail x ht).comp x hmap
    rwa [← fderiv_poissonExtension_of_tail hf_diff.continuous.aestronglyMeasurable
      hf_tail x ht] at h
  have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (hchain.unique hslice)
  have hint_z : Integrable (fun z : E ↦ poissonKernel t z • fderiv ℝ f (x - z)) volume :=
    ((integrable_poissonKernel ht).const_mul M).mono'
      ((continuous_poissonKernel ht).aestronglyMeasurable.smul
        (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (.of_forall fun z ↦ by
        rw [norm_smul, Real.norm_of_nonneg (poissonKernel_pos ht z).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_bd (x - z)) (poissonKernel_pos ht z).le)
  have h1 : fderiv ℝ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t))
      (WithLp.toLp 2 (v, (0 : ℝ))) = (∫ z : E, poissonKernel t z • fderiv ℝ f (x - z)) v := by
    simpa [jx] using hv
  rw [h1, ContinuousLinearMap.integral_apply hint_z v]
  simp only [smul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun y ↦ poissonKernel t y * fderiv ℝ f (x - y) v) volume x]
  simp [poissonExtension_def]

/-- **Boundary convergence of `poissonExtension f`**: under tail integrability, if `f` is
continuous at `x₀`, then `poissonExtension f x t → f x₀` as `(x, t) → (x₀, 0)` from `t > 0`. -/
theorem tendsto_poissonExtension_of_continuousAt_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    {x₀ : E} (hc : ContinuousAt f x₀) :
    Tendsto (toUpperHalfSpace (poissonExtension f))
      (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 (f x₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  set C₁ : ℝ := ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
    (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2)
  set K : ℝ := 2 + (1 + ‖x₀‖) * (2 / δ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hwt : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) volume := by
    simpa only [add_comm] using integrable_norm_add_rpow_neg (E := E) one_pos
  have htail_int : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - f x₀|)
      volume := by
    refine (hf_tail.add (hwt.mul_const |f x₀|)).mono'
      ((continuous_one_add_norm_rpow (-((finrank ℝ E : ℝ) + 1))).aestronglyMeasurable.mul
        (hf_meas.sub aestronglyMeasurable_const).norm) (.of_forall fun y ↦ ?_)
    have hw : 0 ≤ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (mul_nonneg hw (abs_nonneg _))]
    have htri : |f y - f x₀| ≤ |f y| + |f x₀| := abs_sub _ _
    exact (mul_le_mul_of_nonneg_left htri hw).trans_eq (by dsimp only [Pi.add_apply]; ring)
  set I_tail : ℝ := ∫ y : E, (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - f x₀|
  have hI_nn : 0 ≤ I_tail := integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
  set M_out : ℝ := C₁ * K ^ ((finrank ℝ E : ℝ) + 1) * I_tail
  have hM_nn : 0 ≤ M_out := mul_nonneg (mul_nonneg
    (mul_nonneg (ProbabilityTheory.cauchyPoissonConst_nonneg _) (by positivity))
    (by positivity)) hI_nn
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (WithLp.toLp 2 (x₀, (0 : ℝ)))
    (lt_min (half_pos hδ) (by positivity : 0 < ε / (2 * (M_out + 1))))),
    self_mem_nhdsWithin] with z hz hzt
  have ht : 0 < z.snd := hzt
  rw [mem_ball, dist_eq_norm] at hz
  have hfst : ‖z.fst - x₀‖ < δ / 2 :=
    (WithLp.norm_fst_le (p := 2) (x := z - WithLp.toLp 2 (x₀, (0 : ℝ)))).trans_lt
      (hz.trans_le (min_le_left _ _))
  have hsnd : z.snd < ε / (2 * (M_out + 1)) := by
    simpa [Real.norm_of_nonneg ht.le] using
      (WithLp.norm_snd_le (p := 2) (x := z - WithLp.toLp 2 (x₀, (0 : ℝ)))).trans_lt
        (hz.trans_le (min_le_right _ _))
  rw [Real.dist_eq, toUpperHalfSpace_apply]
  have hsub_eq : poissonExtension f z.fst z.snd - f x₀ =
      ∫ y : E, poissonKernel z.snd (z.fst - y) * (f y - f x₀) := by
    have h1 := poissonExtension_add_const ht
      (integrable_poissonKernel_mul_of_tail hf_meas hf_tail z.fst ht) (-f x₀)
    simpa [poissonExtension_def, sub_eq_add_neg] using h1.symm
  rw [hsub_eq]
  have hint_diff : Integrable (fun y : E ↦ poissonKernel z.snd (z.fst - y) * |f y - f x₀|) volume :=
    (integrable_poissonKernel_mul_of_tail (hf_meas.sub aestronglyMeasurable_const) htail_int
      z.fst ht).norm.congr (.of_forall fun y ↦ by
        dsimp only [Pi.sub_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos ht _)])
  have hle_abs : |∫ y : E, poissonKernel z.snd (z.fst - y) * (f y - f x₀)| ≤
      ∫ y : E, poissonKernel z.snd (z.fst - y) * |f y - f x₀| := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_))
    dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos ht _)]
  have hpt (y : E) : poissonKernel z.snd (z.fst - y) * |f y - f x₀| ≤
      (ε / 2) * poissonKernel z.snd (z.fst - y) + (z.snd * (C₁ * K ^ ((finrank ℝ E : ℝ) + 1))) *
        ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - f x₀|) := by
    by_cases hy : y ∈ ball x₀ δ
    · have h1 : poissonKernel z.snd (z.fst - y) * |f y - f x₀| ≤
          (ε / 2) * poissonKernel z.snd (z.fst - y) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hδf hy).le (poissonKernel_pos ht _).le
      have h2 : 0 ≤ (z.snd * (C₁ * K ^ ((finrank ℝ E : ℝ) + 1))) *
          ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - f x₀|) :=
        mul_nonneg (mul_nonneg ht.le (mul_nonneg (mul_nonneg
          (ProbabilityTheory.cauchyPoissonConst_nonneg _) (by positivity)) (by positivity)))
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _))
      linarith
    · have hyδ : δ ≤ ‖y - x₀‖ := by rwa [mem_ball, dist_eq_norm, not_lt] at hy
      have hxy : ‖y - x₀‖ / 2 ≤ ‖z.fst - y‖ := by
        have htri : ‖y - x₀‖ ≤ ‖z.fst - y‖ + ‖z.fst - x₀‖ := by
          have : y - x₀ = -(z.fst - y) + (z.fst - x₀) := by abel
          calc ‖y - x₀‖ = ‖-(z.fst - y) + (z.fst - x₀)‖ := by rw [← this]
            _ ≤ ‖-(z.fst - y)‖ + ‖z.fst - x₀‖ := norm_add_le _ _
            _ = ‖z.fst - y‖ + ‖z.fst - x₀‖ := by rw [norm_neg]
        linarith
      have h1y : 1 + ‖y‖ ≤ K * (‖z.fst - y‖ + z.snd) := by
        have hy_le : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
        have hinv : (1 : ℝ) ≤ (2 / δ) * ‖z.fst - y‖ := by
          rw [div_mul_eq_mul_div, one_le_div hδ]; linarith
        have h1_le : 1 + ‖x₀‖ ≤ (1 + ‖x₀‖) * (2 / δ) * ‖z.fst - y‖ := by
          nlinarith [norm_nonneg x₀]
        dsimp [K]; nlinarith [norm_nonneg (z.fst - y), ht.le, norm_nonneg x₀, div_pos two_pos hδ]
      have hrpow : (‖z.fst - y‖ + z.snd) ^ (-((finrank ℝ E : ℝ) + 1)) ≤
          K ^ ((finrank ℝ E : ℝ) + 1) * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hK).mpr h1y)
          (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hK.le,
          ← Real.rpow_neg hK.le, neg_neg]
      have hP2 : poissonKernel z.snd (z.fst - y) ≤
          z.snd * (C₁ * K ^ ((finrank ℝ E : ℝ) + 1)) * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) :=
        ((poissonKernel_le_const_mul_add_rpow ht (z.fst - y)).trans (mul_le_mul_of_nonneg_left hrpow
          (mul_nonneg (mul_nonneg (ProbabilityTheory.cauchyPoissonConst_nonneg _) (by positivity))
            ht.le))).trans_eq (by ring)
      have hnon : 0 ≤ (ε / 2) * poissonKernel z.snd (z.fst - y) :=
        mul_nonneg (half_pos hε).le (poissonKernel_pos ht _).le
      have hmul := mul_le_mul_of_nonneg_right hP2 (abs_nonneg (f y - f x₀))
      linarith [show z.snd * (C₁ * K ^ ((finrank ℝ E : ℝ) + 1)) *
          (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - f x₀| =
        (z.snd * (C₁ * K ^ ((finrank ℝ E : ℝ) + 1))) *
          ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - f x₀|) by ring]
  have h1i := ((integrable_poissonKernel ht).comp_sub_left z.fst).const_mul (ε / 2)
  have h2i := htail_int.const_mul (z.snd * (C₁ * K ^ ((finrank ℝ E : ℝ) + 1)))
  have hsplit : ∫ y : E, poissonKernel z.snd (z.fst - y) * |f y - f x₀| ≤
      ε / 2 + z.snd * M_out := by
    refine (integral_mono hint_diff (h1i.add h2i) hpt).trans_eq ?_
    change ∫ y : E, ((ε / 2) * poissonKernel z.snd (z.fst - y) +
        (z.snd * (C₁ * K ^ ((finrank ℝ E : ℝ) + 1))) *
          ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - f x₀|)) = _
    rw [integral_add h1i h2i, integral_const_mul, integral_const_mul,
      integral_sub_left_eq_self (poissonKernel z.snd) volume z.fst,
      integral_poissonKernel ht, mul_one]; dsimp [M_out, I_tail]; ring
  have hlt := (lt_div_iff₀ (show (0 : ℝ) < 2 * (M_out + 1) by positivity)).mp hsnd
  linarith

/-- **Odd-reflection Liouville uniqueness**: a bounded harmonic function on `E × (0, ∞)`
vanishing continuously at every boundary point `(x₀, 0)` is identically zero. -/
theorem eq_zero_of_isHarmonicOnUpperHalfSpace_bdd_tendsto_zero {v : E → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : IsHarmonicOnUpperHalfSpace v)
    (hbdd : ∀ (x : E) {t : ℝ}, 0 < t → |v x t| ≤ M)
    (hbdry : ∀ x₀ : E, Tendsto (toUpperHalfSpace v)
      (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 0))
    (x : E) {t : ℝ} (ht : 0 < t) : v x t = 0 := by
  let ρ : WithLp 2 (E × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ) :=
    { toFun := fun z ↦ WithLp.toLp 2 (z.fst, -z.snd)
      invFun := fun z ↦ WithLp.toLp 2 (z.fst, -z.snd)
      left_inv := fun z ↦ withLp_ext_pr rfl (neg_neg _)
      right_inv := fun z ↦ withLp_ext_pr rfl (neg_neg _)
      map_add' := fun z w ↦ withLp_ext_pr rfl (neg_add _ _)
      map_smul' := fun c z ↦ withLp_ext_pr rfl (by simp)
      norm_map' := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]; simp }
  let V : WithLp 2 (E × ℝ) → ℝ := fun z ↦
    if 0 < z.snd then v z.fst z.snd else if z.snd < 0 then -v z.fst (-z.snd) else 0
  have hV_odd (z : WithLp 2 (E × ℝ)) : V (ρ z) = -V z := by
    change (if 0 < -z.snd then v z.fst (-z.snd)
        else if -z.snd < 0 then -v z.fst (- -z.snd) else 0) =
      -(if 0 < z.snd then v z.fst z.snd else if z.snd < 0 then -v z.fst (-z.snd) else 0)
    rcases lt_trichotomy z.snd 0 with h | h | h
    · rw [ite_eq_left (neg_pos.mpr h), ite_eq_right (not_lt.mpr h.le), ite_eq_left h, neg_neg]
    · simp [h]
    · rw [ite_eq_right (not_lt.mpr (neg_nonpos.mpr h.le)), ite_eq_left (neg_lt_zero.mpr h),
        ite_eq_left h, neg_neg]
  have hV_bdd (z : WithLp 2 (E × ℝ)) : ‖V z‖ ≤ M := by
    dsimp [V]; split_ifs with h1 h2
    · simpa [Real.norm_eq_abs] using hbdd z.fst h1
    · simpa [Real.norm_eq_abs, abs_neg] using hbdd z.fst (neg_pos.mpr h2)
    · simpa using hM
  have hV_cont : Continuous V := by
    rw [continuous_iff_continuousAt]; intro z₀
    rcases lt_trichotomy z₀.snd 0 with h0 | h0 | h0
    · have hopen : {z : WithLp 2 (E × ℝ) | z.snd < 0} ∈ 𝓝 z₀ :=
        (isOpen_lt (WithLp.sndL 2 ℝ E ℝ).continuous continuous_const).mem_nhds h0
      have hev : V =ᶠ[𝓝 z₀] fun z ↦ -(toUpperHalfSpace v (ρ z)) :=
        Filter.eventually_of_mem hopen fun z hz ↦ by
          have hz' : z.snd < 0 := hz
          dsimp [V, ρ]; rw [ite_eq_right (not_lt.mpr hz'.le), ite_eq_left hz']
      exact ((hv.continuousOn.continuousAt
        ((isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < (ρ z₀).snd from neg_pos.mpr h0))).comp
        ρ.continuous.continuousAt).neg.congr hev.symm
    · rw [Metric.continuousAt_iff]; intro ε hε
      have hV0 : V z₀ = 0 := by dsimp [V]; simp [h0]
      rw [hV0]
      have hz0_eq : z₀ = WithLp.toLp 2 (z₀.fst, (0 : ℝ)) := withLp_ext_pr rfl h0
      obtain ⟨δ, hδ, hδv⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hbdry z₀.fst) ε hε
      refine ⟨δ, hδ, fun z hz ↦ ?_⟩
      rw [hz0_eq] at hz; rw [Real.dist_eq, sub_zero]; dsimp [V]; split_ifs with h1 h2
      · simpa [Real.dist_eq] using hδv h1 hz
      · have hρ0 : ρ (WithLp.toLp 2 (z₀.fst, (0 : ℝ))) = WithLp.toLp 2 (z₀.fst, (0 : ℝ)) :=
          withLp_ext_pr rfl (by change -(0 : ℝ) = 0; simp)
        have hρz : dist (ρ z) (WithLp.toLp 2 (z₀.fst, (0 : ℝ))) < δ := by
          rw [← hρ0, ρ.dist_map]; exact hz
        simpa [Real.dist_eq, ρ] using hδv (show 0 < (ρ z).snd from neg_pos.mpr h2) hρz
      · simpa using hε
    · have hopen : upperHalfSpaceSet E ∈ 𝓝 z₀ := (isOpen_upperHalfSpaceSet E).mem_nhds h0
      have hev : V =ᶠ[𝓝 z₀] toUpperHalfSpace v :=
        Filter.eventually_of_mem hopen fun z hz ↦ by
          have hz' : 0 < z.snd := hz; dsimp [V]; rw [ite_eq_left hz']
      exact (hv.continuousOn.continuousAt hopen).congr hev.symm
  have hV_harm : HarmonicOnNhd V Set.univ := by
    refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := (volume : Measure (WithLp 2 (E × ℝ))))
      isOpen_univ hV_cont.continuousOn fun z₀ _ ↦ ?_
    rcases lt_trichotomy z₀.snd 0 with h0 | h0 | h0
    · refine (Filter.eventually_of_mem (Ioo_mem_nhdsGT (neg_pos.mpr h0)) fun r hr ↦ ?_).frequently
      have hsub : closedBall z₀ r ⊆ {z : WithLp 2 (E × ℝ) | z.snd < 0} := fun z hz ↦ by
        rw [mem_closedBall, dist_eq_norm] at hz
        have := (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans hz
        have hsub_snd : (z - z₀).snd = z.snd - z₀.snd := rfl
        rw [Real.norm_eq_abs, hsub_snd] at this
        exact show z.snd < 0 by linarith [(abs_le.mp this).2, hr.2]
      have hh : HarmonicOnNhd (fun z ↦ -(toUpperHalfSpace v (ρ z))) (closedBall z₀ r) := by
        have h1 : HarmonicOnNhd (toUpperHalfSpace v ∘ ρ) (closedBall z₀ r) := by
          have hpre : closedBall z₀ r ⊆ ρ ⁻¹' upperHalfSpaceSet E := fun z hz ↦
            show 0 < (ρ z).snd from neg_pos.mpr (hsub hz)
          exact ((TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff ρ).mpr hv).mono hpre
        exact h1.neg
      have heq : EqOn V (fun z ↦ -(toUpperHalfSpace v (ρ z))) (closedBall z₀ r) := fun z hz ↦ by
        have hz' : z.snd < 0 := hsub hz
        dsimp [V, ρ]; rw [ite_eq_right (not_lt.mpr hz'.le), ite_eq_left hz']
      have hmv := hh.setAverage_ball_eq (μ := (volume : Measure (WithLp 2 (E × ℝ)))) hr.1
      rw [setAverage_eq] at hmv ⊢
      rw [setIntegral_congr_fun measurableSet_ball fun z hz ↦ heq (ball_subset_closedBall hz),
        hmv, heq (mem_closedBall_self hr.1.le)]
    · refine (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        fun r hr ↦ ?_).frequently
      have hV0 : V z₀ = 0 := by dsimp [V]; simp [h0]
      rw [hV0, setAverage_eq, smul_eq_mul]
      have hρz : ρ z₀ = z₀ := withLp_ext_pr rfl (by change -z₀.snd = z₀.snd; simp [h0])
      have hρball : ρ ⁻¹' ball z₀ r = ball z₀ r := by
        ext z; rw [mem_preimage, mem_ball, mem_ball]; conv_lhs => rw [← hρz, ρ.dist_map]
      have hneg : ∫ z in ball z₀ r, V z = -(∫ z in ball z₀ r, V z) := by
        calc ∫ z in ball z₀ r, V z
          _ = ∫ z in ρ ⁻¹' ball z₀ r, V (ρ z) :=
              (ρ.measurePreserving.setIntegral_preimage_emb ρ.toHomeomorph.measurableEmbedding
                V (ball z₀ r)).symm
          _ = -(∫ z in ball z₀ r, V z) := by
              rw [hρball, setIntegral_congr_fun measurableSet_ball fun z _ ↦ hV_odd z, integral_neg]
      rw [show ∫ z in ball z₀ r, V z = 0 by linarith, mul_zero]
    · refine (Filter.eventually_of_mem (Ioo_mem_nhdsGT h0) fun r hr ↦ ?_).frequently
      have hsub : closedBall z₀ r ⊆ upperHalfSpaceSet E := fun z hz ↦ by
        rw [mem_closedBall, dist_eq_norm] at hz
        have := (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans hz
        have hsub_snd : (z - z₀).snd = z.snd - z₀.snd := rfl
        rw [Real.norm_eq_abs, hsub_snd] at this
        exact show 0 < z.snd by linarith [(abs_le.mp this).1, hr.2]
      have heq : EqOn V (toUpperHalfSpace v) (closedBall z₀ r) := fun z hz ↦ by
        have hz' : 0 < z.snd := hsub hz; dsimp [V]; rw [ite_eq_left hz']
      have hmv := (hv.mono hsub).setAverage_ball_eq
        (μ := (volume : Measure (WithLp 2 (E × ℝ)))) hr.1
      rw [setAverage_eq] at hmv ⊢
      rw [setIntegral_congr_fun measurableSet_ball fun z hz ↦ heq (ball_subset_closedBall hz),
        hmv, heq (mem_closedBall_self hr.1.le)]
  have hfderiv_zero (z : WithLp 2 (E × ℝ)) : fderiv ℝ V z = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    set R : ℝ :=
      (2 ^ (finrank ℝ (WithLp 2 (E × ℝ))) * (finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) * M + 1) / ε
    have hR : 0 < R := by positivity
    have hbd := (hV_harm.mono (subset_univ (ball z (2 * R)))).norm_fderiv_le_of_norm_le
      (fun w _ ↦ hV_bdd w) hR
    have hle : 2 ^ (finrank ℝ (WithLp 2 (E × ℝ))) * (finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) / R * M ≤
        ε := by
      rw [show 2 ^ finrank ℝ (WithLp 2 (E × ℝ)) * (finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) / R * M =
          (2 ^ finrank ℝ (WithLp 2 (E × ℝ)) * (finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) * M) / R by ring,
        div_le_iff₀ hR]; dsimp [R]; rw [mul_div_cancel₀ _ hε.ne']; linarith
    linarith
  have hconst := convex_univ.is_const_of_fderivWithin_eq_zero
    (fun z _ ↦ ((hV_harm z (mem_univ z)).1.differentiableAt (by norm_num)).differentiableWithinAt)
    (fun z _ ↦ by rw [fderivWithin_univ]; exact hfderiv_zero z)
    (mem_univ (WithLp.toLp 2 (x, t))) (mem_univ (0 : WithLp 2 (E × ℝ)))
  have hV_pos : V (WithLp.toLp 2 (x, t)) = v x t := by
    simp only [V, WithLp.toLp_fst, WithLp.toLp_snd, ht, ↓reduceIte]
  have hV_zero : V 0 = 0 := by dsimp [V]; simp
  rw [← hV_pos, hconst, hV_zero]

/-- **Vertical-shift Poisson representation** ( (iii)):
if `α < 1`, `u ∈ H^{α, 2}`, and `δ > 0`, then `u(x, t + δ) = poissonExtension (u · δ) x t`
for all `x: E` and `t > 0`.
-/
theorem harmonicCarleson_shift_eq_poissonExtension {α : ℝ} (hα : α < 1) {u : E → ℝ → ℝ}
    (hu : MemHarmonicCarleson α u) {δ : ℝ} (hδ : 0 < δ) (x : E) {t : ℝ} (ht : 0 < t) :
    u x (t + δ) = poissonExtension (fun y ↦ u y δ) x t := by
  set f : E → ℝ := fun y ↦ u y δ
  have hf_tail := integrable_tail_slice_of_memHarmonicCarleson hα hu hδ
  set A : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ) + 2 * α + 2) /
      volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)) * (harmonicCarlesonSeminorm α u).toReal
  have hA : 0 ≤ A := by positivity
  have hgrad : ∀ (y : E) {s : ℝ}, 0 < s → Real.sqrt (totalGradNormSq u y s) ≤ A * s ^ (α - 1) := by
    intro y s hs
    have h1 := norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm α hu.1 y hs
    rw [← ENNReal.ofReal_toReal hu.2.ne, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans_eq (by dsimp [A]; ring)
  set M : ℝ := A * δ ^ (α - 1)
  have hgrad_shift (y : E) {s : ℝ} (hs : 0 ≤ s) :
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, s + δ))‖ ≤ M := by
    have h1 := hgrad y (show 0 < s + δ by linarith)
    rw [totalGradNormSq_def, Real.sqrt_sq (norm_nonneg _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hδ (by linarith) (by linarith)) hA)
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  have hf_fderiv (y : E) : fderiv ℝ f y =
      (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, δ))).comp jx := by
    have hmap : HasFDerivAt (fun w : E ↦ WithLp.toLp 2 (w, δ)) jx y := by
      have h1 := (jx.hasFDerivAt (x := y)).fun_add
        (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), δ)) y)
      rw [show (fun w : E ↦ jx w + WithLp.toLp 2 ((0 : E), δ)) = fun w ↦ WithLp.toLp 2 (w, δ) from
        funext fun w ↦ withLp_ext_pr (by simp [jx]) (by simp [jx])] at h1
      simpa using h1
    exact (((hu.1 (WithLp.toLp 2 (y, δ)) hδ).1.differentiableAt (by norm_num)).hasFDerivAt.comp y
      hmap).fderiv
  have hf_diff : Differentiable ℝ f := fun y ↦
    show DifferentiableAt ℝ (toUpperHalfSpace u ∘ fun w : E ↦ WithLp.toLp 2 (w, δ)) y from
      ((hu.1 (WithLp.toLp 2 (y, δ)) hδ).1.differentiableAt (by norm_num)).comp y
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.differentiableAt.comp y
          (differentiableAt_id.prodMk (differentiableAt_const δ)))
  have hf_meas : AEStronglyMeasurable f volume := hf_diff.continuous.aestronglyMeasurable
  have hf_cont_d : Continuous (fderiv ℝ f) := by
    rw [show fderiv ℝ f = fun y ↦ (ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx
        (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, δ))) from funext hf_fderiv]
    exact ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx).continuous.comp
      ((hu.1.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
        (by norm_num)).comp_continuous
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
            (continuous_id.prodMk continuous_const)) fun _ ↦ hδ)
  have hf_bd (y : E) : ‖fderiv ℝ f y‖ ≤ M := by
    rw [hf_fderiv]
    have hjx : ‖jx‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      rw [one_mul]; simp [jx]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hjx).trans (by simpa using hgrad_shift y le_rfl))
  -- Step 1: spatial derivatives of `V(y, s) := u(y, s + δ) - poissonExtension f y s` vanish.
  set V : E → ℝ → ℝ := fun y s ↦ u y (s + δ) - poissonExtension f y s
  have hV_harm : IsHarmonicOnUpperHalfSpace V :=
    (isHarmonicOnUpperHalfSpace_shift hu.1 hδ.le).sub
      (isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hf_meas hf_tail)
  have hspatial_zero (e : E) (y : E) {s : ℝ} (hs : 0 < s) :
      fderiv ℝ (toUpperHalfSpace V) (WithLp.toLp 2 (y, s)) (WithLp.toLp 2 (e, (0 : ℝ))) = 0 := by
    set de : E → ℝ := fun w ↦ fderiv ℝ f w e
    have hde_cont : Continuous de := (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp hf_cont_d
    have hde_bd (w : E) : |de w| ≤ M * ‖e‖ :=
      ((fderiv ℝ f w).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hf_bd w) (norm_nonneg e))
    have hde_tail : Integrable (fun w : E ↦ (1 + ‖w‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |de w|)
        volume := by
      have hwt : Integrable (fun w : E ↦ (1 + ‖w‖) ^ (-((finrank ℝ E : ℝ) + 1))) volume := by
        simpa only [add_comm] using integrable_norm_add_rpow_neg (E := E) one_pos
      refine (hwt.const_mul (M * ‖e‖)).mono'
        ((continuous_one_add_norm_rpow (-((finrank ℝ E : ℝ) + 1))).mul
          hde_cont.abs).aestronglyMeasurable
        (.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs,
        abs_of_pos (Real.rpow_pos_of_pos (show (0 : ℝ) < 1 + ‖w‖ by linarith [norm_nonneg w]) _),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hde_bd w) (Real.rpow_nonneg (by positivity) _)
    set W : E → ℝ → ℝ := fun w τ ↦
      fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (w, τ + δ)) (WithLp.toLp 2 (e, (0 : ℝ))) -
        poissonExtension de w τ
    have hW_harm : IsHarmonicOnUpperHalfSpace W := by
      have h1 : HarmonicOnNhd (fun z : WithLp 2 (E × ℝ) ↦ fderiv ℝ (toUpperHalfSpace u)
          (z + WithLp.toLp 2 ((0 : E), δ)) (WithLp.toLp 2 (e, (0 : ℝ)))) (upperHalfSpaceSet E) := by
        have hg := hu.1.fderiv_apply (WithLp.toLp 2 (e, (0 : ℝ)))
        have htr : HarmonicOnNhd (fun z : WithLp 2 (E × ℝ) ↦ fderiv ℝ (toUpperHalfSpace u)
            (z + WithLp.toLp 2 ((0 : E), δ)) (WithLp.toLp 2 (e, (0 : ℝ))))
            ((fun z ↦ z + WithLp.toLp 2 ((0 : E), δ)) ⁻¹' upperHalfSpaceSet E) :=
          (TauCeti.harmonicOnNhd_comp_add_right_iff (WithLp.toLp 2 ((0 : E), δ))).mpr hg
        exact htr.mono fun z hz ↦ show 0 < z.snd + δ by linarith [show 0 < z.snd from hz]
      have h2 : toUpperHalfSpace W = (fun z : WithLp 2 (E × ℝ) ↦ fderiv ℝ (toUpperHalfSpace u)
          (z + WithLp.toLp 2 ((0 : E), δ)) (WithLp.toLp 2 (e, (0 : ℝ)))) -
          toUpperHalfSpace (poissonExtension de) := by
        ext z; simp [W, show z + WithLp.toLp 2 ((0 : E), δ) = WithLp.toLp 2 (z.fst, z.snd + δ) from
          withLp_ext_pr (by simp) (by simp)]
      change HarmonicOnNhd (toUpperHalfSpace W) (upperHalfSpaceSet E)
      rw [h2]
      exact h1.sub (isHarmonicOnUpperHalfSpace_poissonExtension_of_tail
        hde_cont.aestronglyMeasurable hde_tail)
    have hW_bdd (w : E) {τ : ℝ} (hτ : 0 < τ) : |W w τ| ≤ 2 * (M * ‖e‖) := by
      have h1 : |fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (w, τ + δ))
          (WithLp.toLp 2 (e, (0 : ℝ)))| ≤ M * ‖e‖ := by
        have ha := (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (w, τ + δ))).le_opNorm
          (WithLp.toLp 2 (e, (0 : ℝ)))
        rw [show ‖WithLp.toLp 2 (e, (0 : ℝ))‖ = ‖e‖ by simp] at ha
        exact ha.trans (mul_le_mul_of_nonneg_right (hgrad_shift w hτ.le) (norm_nonneg e))
      have h2 : |poissonExtension de w τ| ≤ M * ‖e‖ := by
        rw [poissonExtension_def, ← Real.norm_eq_abs]
        have hint : Integrable (fun y ↦ poissonKernel τ (w - y) * |de y|) volume :=
          (integrable_poissonKernel_mul_of_tail hde_cont.aestronglyMeasurable hde_tail
            w hτ).norm.congr (.of_forall fun y ↦ by
              dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos hτ _)])
        have hle := integral_mono hint
          (((integrable_poissonKernel hτ).comp_sub_left w).mul_const (M * ‖e‖))
          fun y ↦ mul_le_mul_of_nonneg_left (hde_bd y) (poissonKernel_pos hτ _).le
        rw [integral_mul_const, integral_sub_left_eq_self (poissonKernel τ) volume w,
          integral_poissonKernel hτ, one_mul] at hle
        exact (norm_integral_le_integral_norm _).trans ((integral_congr_ae (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos hτ _)])).le.trans hle)
      exact (abs_sub _ _).trans (by linarith)
    have hW_bdry (x₀ : E) : Tendsto (toUpperHalfSpace W)
        (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 0) := by
      have h1 : Tendsto (fun z : WithLp 2 (E × ℝ) ↦ fderiv ℝ (toUpperHalfSpace u)
          (z + WithLp.toLp 2 ((0 : E), δ)) (WithLp.toLp 2 (e, (0 : ℝ))))
          (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 (de x₀)) := by
        have hcont : ContinuousAt (fun z : WithLp 2 (E × ℝ) ↦ fderiv ℝ (toUpperHalfSpace u)
            (z + WithLp.toLp 2 ((0 : E), δ)) (WithLp.toLp 2 (e, (0 : ℝ))))
            (WithLp.toLp 2 (x₀, (0 : ℝ))) :=
          ((ContinuousLinearMap.apply ℝ ℝ (WithLp.toLp 2 (e, (0 : ℝ)))).continuous.continuousAt.comp
            ((hu.1.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
              (by norm_num)).continuousAt ((isOpen_upperHalfSpaceSet E).mem_nhds
                (by simpa using hδ)))).comp (continuousAt_id.add continuousAt_const)
        have hval : fderiv ℝ (toUpperHalfSpace u)
            (WithLp.toLp 2 (x₀, (0 : ℝ)) + WithLp.toLp 2 ((0 : E), δ))
            (WithLp.toLp 2 (e, (0 : ℝ))) = de x₀ := by
          have heq : WithLp.toLp 2 (x₀, (0 : ℝ)) + WithLp.toLp 2 ((0 : E), δ) =
              WithLp.toLp 2 (x₀, δ) := withLp_ext_pr (by simp) (by simp)
          rw [heq, show de x₀ = fderiv ℝ f x₀ e from rfl, hf_fderiv]; rfl
        rw [← hval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hsub := h1.sub (tendsto_poissonExtension_of_continuousAt_of_tail
        hde_cont.aestronglyMeasurable hde_tail hde_cont.continuousAt)
      rw [sub_self] at hsub
      exact hsub.congr fun z ↦ by
        simp [W, show z + WithLp.toLp 2 ((0 : E), δ) = WithLp.toLp 2 (z.fst, z.snd + δ) from
          withLp_ext_pr (by simp) (by simp)]
    have hW0 := eq_zero_of_isHarmonicOnUpperHalfSpace_bdd_tendsto_zero (by positivity) hW_harm
      hW_bdd hW_bdry y hs
    have hVd : HasFDerivAt (toUpperHalfSpace V)
        (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, s + δ)) -
          fderiv ℝ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (y, s)))
        (WithLp.toLp 2 (y, s)) := by
      have heq : WithLp.toLp 2 (y, s) + WithLp.toLp 2 ((0 : E), δ) = WithLp.toLp 2 (y, s + δ) :=
        withLp_ext_pr (by simp) (by simp)
      have h1 := ((hu.1 (WithLp.toLp 2 (y, s) + WithLp.toLp 2 ((0 : E), δ))
        (by rw [heq]; exact add_pos hs hδ)).1.differentiableAt (by norm_num)).hasFDerivAt
      have hadd : HasFDerivAt (fun z : WithLp 2 (E × ℝ) ↦ z + WithLp.toLp 2 ((0 : E), δ))
          (ContinuousLinearMap.id ℝ (WithLp 2 (E × ℝ))) (WithLp.toLp 2 (y, s)) :=
        (hasFDerivAt_id (WithLp.toLp 2 (y, s))).add_const (WithLp.toLp 2 ((0 : E), δ))
      have htr : HasFDerivAt (fun z : WithLp 2 (E × ℝ) ↦ toUpperHalfSpace u
          (z + WithLp.toLp 2 ((0 : E), δ)))
          (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, s + δ))) (WithLp.toLp 2 (y, s)) := by
        have hcomp := h1.comp (WithLp.toLp 2 (y, s)) hadd
        rwa [heq, ContinuousLinearMap.comp_id] at hcomp
      have hpt : toUpperHalfSpace V = (fun z : WithLp 2 (E × ℝ) ↦ toUpperHalfSpace u
          (z + WithLp.toLp 2 ((0 : E), δ))) - toUpperHalfSpace (poissonExtension f) := by
        ext z; simp [V]
      rw [hpt]
      exact htr.sub ((isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hf_meas hf_tail
        (WithLp.toLp 2 (y, s)) hs).1.differentiableAt (by norm_num)).hasFDerivAt
    rw [hVd.fderiv, sub_apply, spatialDeriv_poissonExtension_eq hf_tail hf_diff hf_cont_d hf_bd
      y e hs]
    exact hW0
  -- Step 2: `V(y, s) = V(0, s)` for all `y : E`, `s > 0`.
  have hV_indep (y : E) {s : ℝ} (hs : 0 < s) : V y s = V 0 s := by
    have hdiff_y : Differentiable ℝ (fun w : E ↦ V w s) := fun w ↦
      show DifferentiableAt ℝ (toUpperHalfSpace V ∘ fun z : E ↦ WithLp.toLp 2 (z, s)) w from
        ((hV_harm (WithLp.toLp 2 (w, s)) hs).1.differentiableAt (by norm_num)).comp w
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.differentiableAt.comp w
            (differentiableAt_id.prodMk (differentiableAt_const s)))
    have hfderiv_y (w : E) : fderiv ℝ (fun z : E ↦ V z s) w = 0 := by
      have hmap : HasFDerivAt (fun z : E ↦ WithLp.toLp 2 (z, s)) jx w := by
        have h1 := (jx.hasFDerivAt (x := w)).fun_add
          (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), s)) w)
        rw [show (fun z : E ↦ jx z + WithLp.toLp 2 ((0 : E), s)) = fun z ↦ WithLp.toLp 2 (z, s)
          from funext fun z ↦ withLp_ext_pr (by simp [jx]) (by simp [jx])] at h1
        simpa using h1
      have h1 := (((hV_harm (WithLp.toLp 2 (w, s)) hs).1.differentiableAt (by norm_num)).hasFDerivAt
        |>.comp w hmap).fderiv
      ext e; change fderiv ℝ (toUpperHalfSpace V ∘ fun z : E ↦ WithLp.toLp 2 (z, s)) w e = 0
      rw [h1]; exact hspatial_zero e w hs
    exact convex_univ.is_const_of_fderivWithin_eq_zero hdiff_y.differentiableOn
      (fun w _ ↦ by rw [fderivWithin_univ]; exact hfderiv_y w) (mem_univ y) (mem_univ 0)
  -- Step 3: `g(s) := V(0, s)` satisfies `g'' = 0` on `(0, ∞)`, so `g(s) = a * s + b`.
  set g : ℝ → ℝ := fun s ↦ V 0 s
  have hg_c2 : ContDiffOn ℝ 2 g (Ioi 0) :=
    hV_harm.contDiffOn.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_id)).contDiffOn) fun _ hs ↦ hs
  have hdg_c1 : ContDiffOn ℝ 1 (deriv g) (Ioi 0) := hg_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hddg_zero (s : ℝ) (hs : 0 < s) : deriv (deriv g) s = 0 := by
    have hopen : upperHalfSpaceSet E ∈ 𝓝 (WithLp.toLp 2 ((0 : E), s)) :=
      (isOpen_upperHalfSpaceSet E).mem_nhds hs
    have hlap0 : Δ (toUpperHalfSpace V) (WithLp.toLp 2 ((0 : E), s)) = 0 :=
      (hV_harm (WithLp.toLp 2 ((0 : E), s)) hs).2.self_of_nhds
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (toUpperHalfSpace V))
        (WithLp.toLp 2 ((0 : E), s)) :=
      ((hV_harm.contDiffOn.contDiffAt hopen).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)
    have hfd_eq : fderiv ℝ (toUpperHalfSpace V) =ᶠ[𝓝 (WithLp.toLp 2 ((0 : E), s))]
        fun z ↦ deriv g z.snd • WithLp.sndL 2 ℝ E ℝ := by
      filter_upwards [hopen] with z hz
      have h1 : fderiv ℝ (toUpperHalfSpace V) z = fderiv ℝ (g ∘ WithLp.sndL 2 ℝ E ℝ) z :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
          ((isOpen_upperHalfSpaceSet E).mem_nhds hz) (fun w hw ↦ hV_indep w.fst hw))
      have h2 := ((hg_c2.differentiableOn (by norm_num) z.snd hz).differentiableAt
        (isOpen_Ioi.mem_nhds hz)).hasDerivAt.hasFDerivAt.comp z (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt
      rw [h1, show g ∘ (WithLp.sndL 2 ℝ E ℝ : WithLp 2 (E × ℝ) → ℝ) = g ∘ WithLp.snd from rfl,
        h2.fderiv]
      ext w; simp [smul_eq_mul, mul_comm]
    set b := stdOrthonormalBasis ℝ (WithLp 2 (E × ℝ))
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff_fd] at hlap0
    have hterm (i : _) : fderiv ℝ (fun z ↦ fderiv ℝ (toUpperHalfSpace V) z (b i))
        (WithLp.toLp 2 ((0 : E), s)) (b i) = deriv (deriv g) s * (b i).snd ^ 2 := by
      have hev : (fun z ↦ fderiv ℝ (toUpperHalfSpace V) z (b i)) =ᶠ[𝓝 (WithLp.toLp 2 ((0 : E), s))]
          fun z ↦ deriv g z.snd * (b i).snd :=
        hfd_eq.mono fun z hz ↦ by simp [hz, smul_eq_mul]
      have hdg : DifferentiableAt ℝ (deriv g) s :=
        (hdg_c1.differentiableOn one_ne_zero s hs).differentiableAt (isOpen_Ioi.mem_nhds hs)
      have h2 := (hdg.hasDerivAt.hasFDerivAt.comp (WithLp.toLp 2 ((0 : E), s))
        (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt).mul_const (b i).snd
      rw [hev.fderiv_eq]
      change fderiv ℝ (fun y : WithLp 2 (E × ℝ) ↦ (deriv g ∘ ⇑(WithLp.sndL 2 ℝ E ℝ)) y * (b i).snd)
        (WithLp.toLp 2 ((0 : E), s)) (b i) = _
      rw [h2.fderiv]; simp [sq]; ring
    simp_rw [hterm, ← Finset.mul_sum] at hlap0
    have hsum : ∑ i, (b i).snd ^ 2 = 1 := by
      have hp := b.sum_sq_inner_right (WithLp.toLp 2 ((0 : E), (1 : ℝ)))
      rw [show ‖WithLp.toLp 2 ((0 : E), (1 : ℝ))‖ ^ 2 = 1 by simp] at hp
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hp
      rw [real_inner_comm, show ⟪WithLp.toLp 2 ((0 : E), (1 : ℝ)), b i⟫_ℝ = (b i).snd by
        rw [WithLp.prod_inner_apply]; simp]
    rw [hsum, mul_one] at hlap0; exact hlap0
  set a : ℝ := deriv g 1
  have hdg_const : ∀ s > 0, deriv g s = a := fun s hs ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (hdg_c1.differentiableOn one_ne_zero) (fun τ hτ ↦ hddg_zero τ hτ) hs one_pos
  have hg_aff (s : ℝ) (hs : 0 < s) : g s - a * s = g t - a * t :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      ((hg_c2.differentiableOn (by norm_num)).sub
        ((differentiable_id.const_mul a).differentiableOn))
      (fun τ hτ ↦ by
        have h1 := ((hg_c2.differentiableOn (by norm_num) τ hτ).differentiableAt
          (isOpen_Ioi.mem_nhds hτ)).hasDerivAt
        have h2 : HasDerivAt (fun r : ℝ ↦ a * r) a τ := by
          simpa using (hasDerivAt_id τ).const_mul a
        simpa [Pi.zero_apply] using
          (h1.sub h2).deriv.trans (by rw [hdg_const τ hτ, sub_self])) hs ht
  -- Step 4: `g(s) → 0` as `s → 0⁺`, so `g(s) = a * s`.
  have hg_lim0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ u 0 (s + δ)) (𝓝[>] (0 : ℝ)) (𝓝 (u 0 δ)) := by
      have hc : ContinuousAt (fun s : ℝ ↦ u 0 (s + δ)) 0 :=
        (hu.1.continuousOn.continuousAt ((isOpen_upperHalfSpaceSet E).mem_nhds (by simpa using hδ)))
          |>.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuousAt.comp
            (continuousAt_const.prodMk (continuousAt_id.add continuousAt_const)))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ ↦ poissonExtension f 0 s) (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
      have hf_cont0 : ContinuousAt f 0 :=
        (hu.1.continuousOn.continuousAt ((isOpen_upperHalfSpaceSet E).mem_nhds (by simpa using hδ)))
          |>.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuousAt.comp
            (continuousAt_id.prodMk continuousAt_const))
      have hmap : Tendsto (fun s : ℝ ↦ WithLp.toLp 2 ((0 : E), s))
          (𝓝[>] (0 : ℝ)) (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 ((0 : E), (0 : ℝ))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
            (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds)
          self_mem_nhdsWithin
      exact (tendsto_poissonExtension_of_continuousAt_of_tail hf_meas hf_tail hf_cont0).comp hmap
    simpa [g, V, f] using h1.sub h2
  have hb_zero : g t - a * t = 0 := by
    have hlim1 : Tendsto (fun s : ℝ ↦ g s - a * s) (𝓝[>] (0 : ℝ)) (𝓝 (g t - a * t)) :=
      tendsto_const_nhds.congr'
        (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hg_aff s hs).symm)
    have hlim2 : Tendsto (fun s : ℝ ↦ g s - a * s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hg_lim0.sub ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
    exact tendsto_nhds_unique hlim1 hlim2
  have hg_lin (s : ℝ) (hs : 0 < s) : g s = a * s := sub_eq_zero.mp ((hg_aff s hs).trans hb_zero)
  -- Step 5: `s⁻¹ * g(s) → 0` as `s → ∞` by MVT + Dominated Convergence, forcing `a = 0`.
  have hlim_u : Tendsto (fun s : ℝ ↦ s⁻¹ * (u 0 (s + δ) - u 0 δ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hpow : Tendsto (fun τ : ℝ ↦ A * τ ^ (α - 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).congr
        fun _ ↦ by ring_nf).const_mul A
    obtain ⟨S0, hS0⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (half_pos hε)
    set S : ℝ := max S0 1
    have hS1 : 1 ≤ S := le_max_right _ _
    set B : ℝ := |u 0 (S + δ) - u 0 δ|
    refine ⟨max S (2 * (B + 1) / ε), fun s hs ↦ ?_⟩
    have hsS : S ≤ s := (le_max_left _ _).trans hs
    have hs0 : 0 < s := by linarith
    have hmvt : |u 0 (s + δ) - u 0 (S + δ)| ≤ (ε / 2) * (s - S) := by
      have hdiff_at : ∀ τ ∈ Icc S s, DifferentiableAt ℝ (fun r : ℝ ↦ u 0 (r + δ)) τ := fun τ hτ ↦
        show DifferentiableAt ℝ (toUpperHalfSpace u ∘ fun r : ℝ ↦ WithLp.toLp 2 ((0 : E), r + δ)) τ
          from ((hu.1 (WithLp.toLp 2 ((0 : E), τ + δ))
            (show 0 < τ + δ by linarith [hτ.1, hS1, hδ])).1.differentiableAt
            (by norm_num)).comp τ ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.differentiableAt
            |>.comp τ ((differentiableAt_const _).prodMk
              (differentiableAt_id.add (differentiableAt_const δ))))
      have hbd_seg : ∀ τ ∈ Icc S s, ‖deriv (fun r : ℝ ↦ u 0 (r + δ)) τ‖ ≤ ε / 2 := fun τ hτ ↦ by
        have hτ0 : 0 < τ := by linarith [hτ.1]
        have h1 : ‖deriv (fun r : ℝ ↦ u 0 (r + δ)) τ‖ ≤ A * τ ^ (α - 1) := by
          let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
            (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
              (ContinuousLinearMap.inr ℝ E ℝ)
          have hmap : HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 ((0 : E), r + δ))
              (WithLp.toLp 2 ((0 : E), (1 : ℝ))) τ := by
            have h := ((jt.hasFDerivAt (x := τ)).fun_add
              (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), δ)) τ)).hasDerivAt
            rw [show (fun r : ℝ ↦ jt r + WithLp.toLp 2 ((0 : E), δ)) =
                fun r ↦ WithLp.toLp 2 ((0 : E), r + δ) from
              funext fun r ↦ withLp_ext_pr (by simp [jt]) (by simp [jt])] at h
            simpa [jt] using h
          have hd := (((hu.1 (WithLp.toLp 2 ((0 : E), τ + δ))
            (show 0 < τ + δ by linarith [hτ0, hδ])).1.differentiableAt
            (by norm_num)).hasFDerivAt.comp_hasDerivAt τ hmap).deriv
          rw [show (fun r : ℝ ↦ u 0 (r + δ)) =
              toUpperHalfSpace u ∘ fun r : ℝ ↦ WithLp.toLp 2 ((0 : E), r + δ) from rfl, hd]
          have ha := (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 ((0 : E), τ + δ))).le_opNorm
            (WithLp.toLp 2 ((0 : E), (1 : ℝ)))
          rw [show ‖WithLp.toLp 2 ((0 : E), (1 : ℝ))‖ = 1 by simp, mul_one] at ha
          have hb := hgrad 0 (show 0 < τ + δ by linarith)
          rw [totalGradNormSq_def, Real.sqrt_sq (norm_nonneg _)] at hb
          exact ha.trans (hb.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hτ0 (by linarith) (by linarith)) hA))
        have h2 := hS0 τ ((le_max_left S0 1).trans hτ.1)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
        linarith
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_at hbd_seg (convex_Icc S s)
        (left_mem_Icc.mpr hsS) (right_mem_Icc.mpr hsS)
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsS)] using hmv
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hs0)]
    have htri : |u 0 (s + δ) - u 0 δ| ≤ B + (ε / 2) * (s - S) := by
      have := abs_sub_le (u 0 (s + δ)) (u 0 (S + δ)) (u 0 δ); linarith
    have hs_big : 2 * (B + 1) / ε ≤ s := (le_max_right _ _).trans hs
    have hB : s⁻¹ * B < ε / 2 := by
      rw [inv_mul_lt_iff₀ hs0]; have := (div_le_iff₀ hε).mp hs_big; nlinarith
    have hS_le : s⁻¹ * ((ε / 2) * (s - S)) ≤ ε / 2 := by rw [inv_mul_le_iff₀ hs0]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hs0.le)
    linarith
  have hlim_P : Tendsto (fun s : ℝ ↦ s⁻¹ * (poissonExtension f 0 s - f 0)) atTop (𝓝 0) := by
    have hwt : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) volume := by
      simpa only [add_comm] using integrable_norm_add_rpow_neg (E := E) one_pos
    have hsub_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - f 0|)
        volume := by
      refine (hf_tail.add (hwt.mul_const |f 0|)).mono'
        ((continuous_one_add_norm_rpow (-((finrank ℝ E : ℝ) + 1))).aestronglyMeasurable.mul
          (hf_meas.sub aestronglyMeasurable_const).norm) (.of_forall fun y ↦ ?_)
      have hw : 0 ≤ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := Real.rpow_nonneg (by positivity) _
      rw [Real.norm_of_nonneg (mul_nonneg hw (abs_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (abs_sub _ _) hw).trans_eq
        (by dsimp only [Pi.add_apply]; ring)
    have hev : (fun s : ℝ ↦ s⁻¹ * (poissonExtension f 0 s - f 0)) =ᶠ[atTop]
        fun s : ℝ ↦ ∫ y : E, (s⁻¹ * poissonKernel s (0 - y)) * (f y - f 0) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have hs0 : 0 < s := by linarith
      have h1 := poissonExtension_add_const hs0
        (integrable_poissonKernel_mul_of_tail hf_meas hf_tail 0 hs0) (-f 0)
      rw [show poissonExtension f 0 s - f 0 = ∫ y : E, poissonKernel s (0 - y) * (f y - f 0) by
        simpa [poissonExtension_def, sub_eq_add_neg] using h1.symm, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y ↦ by ring)
    refine Tendsto.congr' hev.symm ?_
    set C₁ : ℝ := ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
      (2 : ℝ) ^ (((finrank ℝ E : ℝ) + 1) / 2)
    have hlim0 : Tendsto (fun s : ℝ ↦ ∫ y : E, (s⁻¹ * poissonKernel s (0 - y)) * (f y - f 0))
        atTop (𝓝 (∫ _ : E, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun y ↦ C₁ * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - f 0|)) ?_ ?_
        (hsub_tail.const_mul C₁) ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        exact (continuous_const.mul ((continuous_poissonKernel (by linarith)).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
            (hf_meas.sub aestronglyMeasurable_const)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        refine .of_forall fun y ↦ ?_
        have hs0 : 0 < s := by linarith
        have hP := poissonKernel_le_const_mul_add_rpow hs0 (0 - y)
        have hnorm0 : ‖(0 : E) - y‖ = ‖y‖ := by rw [zero_sub, norm_neg]
        rw [hnorm0] at hP
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (mul_pos (inv_pos.mpr hs0) (poissonKernel_pos hs0 _))]
        have h1 : s⁻¹ * poissonKernel s (0 - y) ≤ C₁ * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
          calc s⁻¹ * poissonKernel s (0 - y)
            _ ≤ s⁻¹ * (C₁ * s * (‖y‖ + s) ^ (-((finrank ℝ E : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hs0.le)
            _ = C₁ * (‖y‖ + s) ^ (-((finrank ℝ E : ℝ) + 1)) := by field_simp
            _ ≤ C₁ * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg y])
                  (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]))
                  (mul_nonneg (ProbabilityTheory.cauchyPoissonConst_nonneg _) (by positivity))
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (by ring)
      · refine .of_forall fun y ↦ ?_
        have h0 : Tendsto (fun s : ℝ ↦ s⁻¹ * poissonKernel s (0 - y)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun s : ℝ ↦ C₁ * s ^ (-((finrank ℝ E : ℝ) + 1))) ?_ ?_
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
            have hs0 : 0 < s := by linarith
            rw [Real.norm_of_nonneg
              (mul_nonneg (inv_nonneg.mpr hs0.le) (poissonKernel_pos hs0 _).le)]
            have hP := poissonKernel_le_const_mul_add_rpow hs0 (0 - y)
            have hnorm0 : ‖(0 : E) - y‖ = ‖y‖ := by rw [zero_sub, norm_neg]
            rw [hnorm0] at hP
            calc s⁻¹ * poissonKernel s (0 - y)
              _ ≤ s⁻¹ * (C₁ * s * (‖y‖ + s) ^ (-((finrank ℝ E : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hs0.le)
              _ = C₁ * (‖y‖ + s) ^ (-((finrank ℝ E : ℝ) + 1)) := by field_simp
              _ ≤ C₁ * s ^ (-((finrank ℝ E : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs0
                    (by linarith [norm_nonneg y])
                    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]))
                    (mul_nonneg (ProbabilityTheory.cauchyPoissonConst_nonneg _) (by positivity))
          · simpa using (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (finrank ℝ E : ℝ) + 1))
              |>.const_mul C₁
        simpa using h0.mul_const (f y - f 0)
    simpa using hlim0
  have ha0 : a = 0 := by
    have hlim_g : Tendsto (fun s : ℝ ↦ s⁻¹ * g s) atTop (𝓝 0) := by
      have hsub := hlim_u.sub hlim_P
      rw [sub_self] at hsub
      exact hsub.congr fun s ↦ by dsimp [g, V, f]; ring
    have hlim_a : Tendsto (fun s : ℝ ↦ s⁻¹ * g s) atTop (𝓝 a) :=
      tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
        dsimp only; rw [hg_lin s hs]; field_simp)
    exact tendsto_nhds_unique hlim_a hlim_g
  have hVxt : V x t = 0 :=
    (hV_indep x ht).trans (by change g t = 0; rw [hg_lin t ht, ha0, zero_mul])
  exact sub_eq_zero.mp hVxt

end PoissonExtensionTheory

end MeasureTheory
