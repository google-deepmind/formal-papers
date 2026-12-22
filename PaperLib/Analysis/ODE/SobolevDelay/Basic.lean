module

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Translation

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Interval Sobolev History Spaces, Bounded-Derivative Slices, Gluing, and Shift Operators

Reusable $H^1$ history-space infrastructure for delay differential equations on bounded intervals
$(a, b) \subset \mathbb{R}$: scalar and vector Sobolev Hilbert carriers (`ODE.IntervalH1`,
`ODE.IntervalH1Vec`), continuous representative embeddings (`ODE.intervalH1VecRepL`), bounded
weak-derivative slices $V_\alpha$ (`ODE.HasBoundedWeakDeriv`, `ODE.HasBoundedWeakDerivVec`),
adjacent-interval gluing (`ODE.glueIntervalH1`, `ODE.glueIntervalH1Vec`), history window shift
operators (`ODE.historyH1Segment`, `ODE.historyH1VecSegment`), and sharpness witnesses.

## Main declarations

* Carriers & representatives: `ODE.IntervalH1`, `ODE.IntervalH1Vec`, `ODE.norm_sq_intervalH1Vec`,
  `ODE.vecH1NormSq_ofLp`, `ODE.vecH1Norm_ofLp`, `ODE.sobolevIntervalConst_le_sqrt_add_inv_sqrt`,
  `ODE.intervalH1VecRepL`, `ODE.norm_intervalH1VecRepL_le`, `ODE.intervalH1VecConst`,
  `ODE.existsUnique_intervalH1VecRepL_eq`.
* Bounded-derivative slices $V_\alpha$: `ODE.HasBoundedWeakDeriv`, `ODE.HasBoundedWeakDerivVec`,
  `ODE.hasBoundedWeakDeriv_iff_lipschitzWith`, `ODE.isClosed_hasBoundedWeakDeriv`,
  `ODE.convex_hasBoundedWeakDeriv`, `ODE.isClosed_hasBoundedWeakDerivVec`,
  `ODE.convex_hasBoundedWeakDerivVec`, `ODE.eval_lipschitzOn_hasBoundedWeakDeriv`,
  `ODE.evalVec_lipschitzOn_hasBoundedWeakDeriv`.
* Gluing & shifts: `ODE.glueIntervalH1`, `ODE.norm_sq_glueIntervalH1`,
  `ODE.hasBoundedWeakDeriv_glueIntervalH1_iff`, `ODE.glueIntervalH1Vec`,
  `ODE.norm_sq_glueIntervalH1Vec`, `ODE.hasBoundedWeakDerivVec_glueIntervalH1Vec_iff`,
  `ODE.historyH1Segment`, `ODE.continuous_historyH1Segment`,
  `ODE.integral_sq_sub_historyH1Segment_le`, `ODE.historyH1Segment_lipschitz_of_gradient_h1`,
  `ODE.historyH1VecSegment`, `ODE.continuous_historyH1VecSegment`,
  `ODE.sum_integral_sq_sub_historyH1VecSegment_le`,
  `ODE.historyH1VecSegment_lipschitz_of_gradient_h1`.
* Sharpness & non-vacuity witnesses: `ODE.exists_hasBoundedWeakDeriv_and_shift_eq`,
  `ODE.exists_not_hasBoundedWeakDeriv`, `ODE.exists_not_lipschitz_historyH1Segment`.

## References

* Bernhard Aigner, Marcus Waurick, *A simple way to well-posedness in $H^{1}$ of a delay
  differential equation from cell biology*, arXiv:2406.06630 (2024) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Interval NNReal Topology
namespace ODE
/-! ### 1. Interval `H¹` Scalar and Vector Carriers and Continuous Representatives -/
/-- Scalar Sobolev Hilbert space $H^1(a, b) = W^{1, 2}((a, b))$ on an open interval $(a, b)$. -/
abbrev IntervalH1 (a b : ℝ) : Type := TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2

/-- Finite-dimensional vector Sobolev Hilbert space
$H^1(a, b; \mathbb{R}^\iota) = \bigoplus_{i \in \iota}^{\ell^2} H^1(a, b)$. -/
abbrev IntervalH1Vec (ι : Type*) (a b : ℝ) := PiLp 2 (fun _ : ι ↦ IntervalH1 a b)

local instance instSobolevDelayBasicIsFiniteMeasureRestrictIoo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

private lemma integrable_value_sq {a b : ℝ} (u : IntervalH1 a b) :
    Integrable (fun t ↦ TauCeti.W1p.value u t ^ 2) (volume.restrict (Ioo a b)) := by
  simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (TauCeti.W1p.value u)).aestronglyMeasurable).mp
      (Lp.memLp (TauCeti.W1p.value u))

private lemma integrable_gradient_sq {a b : ℝ} (u : IntervalH1 a b) :
    Integrable (fun t ↦ TauCeti.W1p.gradient u t ^ 2) (volume.restrict (Ioo a b)) := by
  have h := Lp.memLp (TauCeti.W1p.gradient u)
  simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

section CarrierNorms

variable {ι : Type*} [Fintype ι] {a b : ℝ}

/-- Squared Hilbert norm on `IntervalH1Vec ι a b` decomposes as the sum of coordinate squared
`IntervalH1` norms. -/
theorem norm_sq_intervalH1Vec (u : IntervalH1Vec ι a b) : ‖u‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ u

/-- `TauCeti.W1p.vecH1NormSq` on `WithLp.ofLp u` coincides with `‖u‖ ^ 2`. -/
theorem vecH1NormSq_ofLp (u : IntervalH1Vec ι a b) :
    TauCeti.W1p.vecH1NormSq (WithLp.ofLp u) = ‖u‖ ^ 2 := by
  rw [TauCeti.W1p.vecH1NormSq_def, norm_sq_intervalH1Vec]

/-- `TauCeti.W1p.vecH1Norm` on `WithLp.ofLp u` coincides with `‖u‖`. -/
theorem vecH1Norm_ofLp (u : IntervalH1Vec ι a b) :
    TauCeti.W1p.vecH1Norm (WithLp.ofLp u) = ‖u‖ := by
  rw [TauCeti.W1p.vecH1Norm_def, vecH1NormSq_ofLp, Real.sqrt_sq (norm_nonneg u)]

end CarrierNorms

/-- For `0 < L`, `sobolevIntervalConst L ≤ √L + (√L)⁻¹`. -/
theorem sobolevIntervalConst_le_sqrt_add_inv_sqrt {L : ℝ} (hL : 0 < L) :
    TauCeti.sobolevIntervalConst L ≤ Real.sqrt L + (Real.sqrt L)⁻¹ := by
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  rw [TauCeti.sobolevIntervalConst_def, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  have hmul : Real.sqrt L * (Real.sqrt L)⁻¹ = 1 := mul_inv_cancel₀ hsL.ne'
  have hinv_sq : ((Real.sqrt L)⁻¹) ^ 2 = 1 / L := by rw [inv_pow, Real.sq_sqrt hL.le, one_div]
  calc 1 + 1 / L ≤ L + 2 + 1 / L := by linarith
    _ = (Real.sqrt L + (Real.sqrt L)⁻¹) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hL.le, mul_assoc, hmul, mul_one, hinv_sq]

section VectorRepresentative

variable {ι : Type*} [Fintype ι] {a b : ℝ}

private def intervalH1VecRepₗ (hab : a < b) :
    IntervalH1Vec ι a b →ₗ[ℝ] C(Icc a b, ι → ℝ) where
  toFun u :=
    ⟨fun t i ↦ TauCeti.W1p.intervalRepresentativeL hab (u i) t,
      continuous_pi fun i ↦ (TauCeti.W1p.intervalRepresentativeL hab (u i)).continuous⟩
  map_add' u v := by ext t i; simp [map_add]
  map_smul' c u := by ext t i; simp [map_smul]

private lemma norm_intervalH1VecRepₗ_le (hab : a < b) (u : IntervalH1Vec ι a b) :
    ‖intervalH1VecRepₗ hab u‖ ≤ TauCeti.sobolevIntervalConst (b - a) * ‖u‖ := by
  refine (ContinuousMap.norm_le _
    (mul_nonneg (TauCeti.sobolevIntervalConst_nonneg _) (norm_nonneg u))).mpr fun t ↦ ?_
  simpa only [intervalH1VecRepₗ, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    vecH1Norm_ofLp] using
    TauCeti.W1p.norm_intervalRepresentativeL_pi_le_sobolevIntervalConst hab (WithLp.ofLp u) t

/-- Continuous linear map sending `u : IntervalH1Vec ι a b` (`a < b`) to its unique continuous
representative in `C(Icc a b, ι → ℝ)`. -/
def intervalH1VecRepL (hab : a < b) : IntervalH1Vec ι a b →L[ℝ] C(Icc a b, ι → ℝ) :=
  (intervalH1VecRepₗ (ι := ι) hab).mkContinuous (TauCeti.sobolevIntervalConst (b - a))
    (norm_intervalH1VecRepₗ_le hab)

/-- Coordinatewise evaluation identity for `ODE.intervalH1VecRepL`. -/
theorem intervalH1VecRepL_def (hab : a < b) (u : IntervalH1Vec ι a b) (t : Icc a b) (i : ι) :
    intervalH1VecRepL hab u t i = TauCeti.W1p.intervalRepresentativeL hab (u i) t := by rfl

@[simp, grind =] theorem intervalH1VecRepL_apply (hab : a < b) (u : IntervalH1Vec ι a b)
    (t : Icc a b) (i : ι) :
    intervalH1VecRepL hab u t i = TauCeti.W1p.intervalRepresentativeL hab (u i) t := by rfl

/-- Each coordinate of `u : IntervalH1Vec ι a b` agrees a.e. on `(a, b)` with `intervalH1VecRepL`.
-/
theorem value_ae_eq_intervalH1VecRepL (hab : a < b) (u : IntervalH1Vec ι a b) (i : ι) :
    TauCeti.W1p.value (u i) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ intervalH1VecRepL hab u (projIcc a b hab.le t) i :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (u i)

/-- `ODE.intervalH1VecRepL` is injective. -/
theorem intervalH1VecRepL_injective (hab : a < b) :
    Function.Injective (intervalH1VecRepL (ι := ι) hab) := fun _ _ h ↦ by
  ext i : 1; exact TauCeti.W1p.intervalRepresentativeL_injective hab
    (ContinuousMap.ext fun t ↦ congrFun (congrArg (fun f : C(Icc a b, ι → ℝ) ↦ f t) h) i)

/-- Supremum-norm Sobolev embedding bound for `ODE.intervalH1VecRepL` (`a < b`). -/
theorem norm_intervalH1VecRepL_le (hab : a < b) (u : IntervalH1Vec ι a b) :
    ‖intervalH1VecRepL hab u‖ ≤ TauCeti.sobolevIntervalConst (b - a) * ‖u‖ :=
  norm_intervalH1VecRepₗ_le hab u

/-- Pointwise `ℓ∞` Sobolev embedding bound for `ODE.intervalH1VecRepL` at `t : Icc a b`. -/
theorem norm_intervalH1VecRepL_apply_le (hab : a < b) (u : IntervalH1Vec ι a b) (t : Icc a b) :
    ‖intervalH1VecRepL hab u t‖ ≤ TauCeti.sobolevIntervalConst (b - a) * ‖u‖ :=
  ((intervalH1VecRepL hab u).norm_coe_le_norm t).trans (norm_intervalH1VecRepL_le hab u)

/-- Pointwise Euclidean `ℓ²` Sobolev embedding bound for `ODE.intervalH1VecRepL` at `t : Icc a b`.
-/
theorem sq_norm_intervalH1VecRepL_apply_le (hab : a < b) (u : IntervalH1Vec ι a b) (t : Icc a b) :
    ∑ i, intervalH1VecRepL hab u t i ^ 2 ≤ TauCeti.sobolevIntervalConst (b - a) ^ 2 * ‖u‖ ^ 2 := by
  simpa only [intervalH1VecRepL_apply, vecH1NormSq_ofLp] using
    TauCeti.W1p.sum_intervalRepresentativeL_sq_le_sobolevIntervalConst_sq hab (WithLp.ofLp u) t

/-- Uniform embedding bound for `ODE.intervalH1VecRepL` with constant `√(b - a) + (√(b - a))⁻¹`. -/
theorem norm_intervalH1VecRepL_le_sqrt_add_inv_sqrt (hab : a < b) (u : IntervalH1Vec ι a b) :
    ‖intervalH1VecRepL hab u‖ ≤ (Real.sqrt (b - a) + (Real.sqrt (b - a))⁻¹) * ‖u‖ :=
  (norm_intervalH1VecRepL_le hab u).trans (mul_le_mul_of_nonneg_right
    (sobolevIntervalConst_le_sqrt_add_inv_sqrt (sub_pos.mpr hab)) (norm_nonneg u))

/-- Every coordinatewise absolutely continuous curve `f : ℝ → ι → ℝ` on `[a, b]` with `L²`
coordinate derivatives on `(a, b)` is represented by a unique `u : IntervalH1Vec ι a b`. -/
theorem existsUnique_intervalH1VecRepL_eq (hab : a < b) {f : ℝ → ι → ℝ}
    (hf : ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ f t i) a b)
    (hdf : ∀ i, MemLp (deriv (fun t ↦ f t i)) 2 (volume.restrict (Ioo a b))) :
    ∃! u : IntervalH1Vec ι a b, ∀ t : Icc a b, intervalH1VecRepL hab u t = f t := by
  choose u_coord hu_coord using fun i ↦
    (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := 2) hab (hf i) (hdf i)).exists
  let u : IntervalH1Vec ι a b := WithLp.toLp 2 u_coord
  refine ⟨u, fun t ↦ funext fun i ↦ hu_coord i t, fun v hv ↦ intervalH1VecRepL_injective hab ?_⟩
  ext t i; exact congrFun (hv t) i |>.trans (hu_coord i t).symm

end VectorRepresentative

/-- Constant vector class in `IntervalH1Vec ι a b` with coordinate values `c i`. -/
@[expose] def intervalH1VecConst {ι : Type*} {a b : ℝ} (c : ι → ℝ) : IntervalH1Vec ι a b :=
  WithLp.toLp 2 (fun i ↦ (TauCeti.W1p.const (c i) : IntervalH1 a b))

/-- Unfolding identity for `ODE.intervalH1VecConst`. -/
theorem intervalH1VecConst_def {ι : Type*} {a b : ℝ} (c : ι → ℝ) :
    intervalH1VecConst (a := a) (b := b) c =
      WithLp.toLp 2 (fun i ↦ (TauCeti.W1p.const (c i) : IntervalH1 a b)) := rfl

@[simp, grind =] theorem intervalH1VecConst_apply {ι : Type*} {a b : ℝ} (c : ι → ℝ) (i : ι) :
    intervalH1VecConst (a := a) (b := b) c i = TauCeti.W1p.const (c i) := rfl

@[simp] theorem intervalH1VecRepL_const {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b)
    (c : ι → ℝ) :
    intervalH1VecRepL hab (intervalH1VecConst c) = ContinuousMap.const (Icc a b) c := by
  ext t i; change TauCeti.W1p.intervalRepresentativeL hab (TauCeti.W1p.const (c i)) t = c i
  rw [TauCeti.W1p.intervalRepresentativeL_const, ContinuousMap.const_apply]

/-! ### 2. Bounded Weak-Derivative Slices `V_α` -/

/-- Bounded weak-derivative slice $V_\alpha(a, b)$: scalar Sobolev classes in `IntervalH1 a b`
whose weak gradient has absolute value at most `α` almost everywhere on `(a, b)`. -/
@[expose] def HasBoundedWeakDeriv {a b : ℝ} (α : ℝ) (u : IntervalH1 a b) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioo a b)), |TauCeti.W1p.gradient u t| ≤ α

/-- Vector bounded weak-derivative slice $V_\alpha(a, b; \mathbb{R}^\iota)$: vector Sobolev
classes in `IntervalH1Vec ι a b` whose coordinates each satisfy `HasBoundedWeakDeriv α`. -/
@[expose] def HasBoundedWeakDerivVec {ι : Type*} {a b : ℝ} (α : ℝ) (u : IntervalH1Vec ι a b) :
    Prop :=
  ∀ i : ι, HasBoundedWeakDeriv α (u i)

/-- Unfolding identity for `ODE.HasBoundedWeakDeriv`. -/
theorem hasBoundedWeakDeriv_def {a b α : ℝ} (u : IntervalH1 a b) :
    HasBoundedWeakDeriv α u =
      (∀ᵐ t ∂(volume.restrict (Ioo a b)), |TauCeti.W1p.gradient u t| ≤ α) := rfl

theorem hasBoundedWeakDeriv_iff {a b α : ℝ} {u : IntervalH1 a b} :
    HasBoundedWeakDeriv α u ↔
      ∀ᵐ t ∂(volume.restrict (Ioo a b)), |TauCeti.W1p.gradient u t| ≤ α := Iff.rfl

/-- Unfolding identity for `ODE.HasBoundedWeakDerivVec`. -/
theorem hasBoundedWeakDerivVec_def {ι : Type*} {a b α : ℝ} (u : IntervalH1Vec ι a b) :
    HasBoundedWeakDerivVec α u = ∀ i : ι, HasBoundedWeakDeriv α (u i) := rfl

theorem hasBoundedWeakDerivVec_iff {ι : Type*} {a b α : ℝ} {u : IntervalH1Vec ι a b} :
    HasBoundedWeakDerivVec α u ↔ ∀ i : ι, HasBoundedWeakDeriv α (u i) := Iff.rfl

section BoundedWeakDerivAlgebra

variable {ι : Type*} {a b : ℝ}

/-- Monotonicity of `ODE.HasBoundedWeakDeriv` in `α`. -/
theorem hasBoundedWeakDeriv_mono {α β : ℝ} (hαβ : α ≤ β) {u : IntervalH1 a b}
    (hu : HasBoundedWeakDeriv α u) : HasBoundedWeakDeriv β u := hu.mono fun _ ht ↦ ht.trans hαβ

@[simp] theorem hasBoundedWeakDeriv_const (c : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    HasBoundedWeakDeriv α (TauCeti.W1p.const c : IntervalH1 a b) := by
  rw [hasBoundedWeakDeriv_iff, TauCeti.W1p.gradient_const]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))]
    with t ht
  simp only [Opens.coe_mk, Pi.zero_apply] at ht; rw [ht, abs_zero]; exact hα

@[simp] theorem hasBoundedWeakDeriv_zero {α : ℝ} (hα : 0 ≤ α) :
    HasBoundedWeakDeriv α (0 : IntervalH1 a b) := by
  have hg0 : TauCeti.W1p.gradient (0 : IntervalH1 a b) = 0 := map_zero _
  rw [hasBoundedWeakDeriv_iff, hg0]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))]
    with t ht
  simp only [Opens.coe_mk, Pi.zero_apply] at ht; rw [ht, abs_zero]; exact hα

/-- Negating `u` preserves `ODE.HasBoundedWeakDeriv α`. -/
theorem hasBoundedWeakDeriv_neg {α : ℝ} {u : IntervalH1 a b}
    (hu : HasBoundedWeakDeriv α u) : HasBoundedWeakDeriv α (-u) := by
  rw [hasBoundedWeakDeriv_iff, map_neg]
  filter_upwards [hu, Lp.coeFn_neg (TauCeti.W1p.gradient u)] with t ht hneg
  simp only [Opens.coe_mk] at hneg; rw [hneg, Pi.neg_apply, abs_neg]; exact ht

@[simp] theorem hasBoundedWeakDeriv_neg_iff {α : ℝ} {u : IntervalH1 a b} :
    HasBoundedWeakDeriv α (-u) ↔ HasBoundedWeakDeriv α u :=
  ⟨fun h ↦ neg_neg u ▸ hasBoundedWeakDeriv_neg h, hasBoundedWeakDeriv_neg⟩

/-- Addition adds weak-derivative bounds: `V_α + V_β ⊆ V_{α + β}`. -/
theorem hasBoundedWeakDeriv_add {α β : ℝ} {u v : IntervalH1 a b}
    (hu : HasBoundedWeakDeriv α u) (hv : HasBoundedWeakDeriv β v) :
    HasBoundedWeakDeriv (α + β) (u + v) := by
  rw [hasBoundedWeakDeriv_iff, map_add]
  filter_upwards [hu, hv, Lp.coeFn_add (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)]
    with t htu htv hadd
  simp only [Opens.coe_mk] at hadd; rw [hadd, Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add htu htv)

/-- Subtraction adds weak-derivative bounds: `V_α - V_β ⊆ V_{α + β}`. -/
theorem hasBoundedWeakDeriv_sub {α β : ℝ} {u v : IntervalH1 a b}
    (hu : HasBoundedWeakDeriv α u) (hv : HasBoundedWeakDeriv β v) :
    HasBoundedWeakDeriv (α + β) (u - v) := by
  simpa only [sub_eq_add_neg] using hasBoundedWeakDeriv_add hu (hasBoundedWeakDeriv_neg hv)

/-- Scalar multiplication scales weak-derivative bounds by `|c|`. -/
theorem hasBoundedWeakDeriv_smul {α : ℝ} (c : ℝ) {u : IntervalH1 a b}
    (hu : HasBoundedWeakDeriv α u) : HasBoundedWeakDeriv (|c| * α) (c • u) := by
  have hsmul : TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := map_smul _ c u
  rw [hasBoundedWeakDeriv_iff, hsmul]
  filter_upwards [hu, Lp.coeFn_smul c (TauCeti.W1p.gradient u)] with t ht hc
  simp only [Opens.coe_mk] at hc; rw [hc, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg c)

/-- Convex combinations of `u ∈ V_{α₀}` and `v ∈ V_α` lie in `V_{max α₀ α}`. -/
theorem hasBoundedWeakDeriv_convex_comb {α₀ α θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {u v : IntervalH1 a b} (hu : HasBoundedWeakDeriv α₀ u) (hv : HasBoundedWeakDeriv α v) :
    HasBoundedWeakDeriv (max α₀ α) ((1 - θ) • u + θ • v) := by
  have h1 := hasBoundedWeakDeriv_smul (1 - θ) (hasBoundedWeakDeriv_mono (le_max_left α₀ α) hu)
  have h2 := hasBoundedWeakDeriv_smul θ (hasBoundedWeakDeriv_mono (le_max_right α₀ α) hv)
  have hcomb : |1 - θ| * max α₀ α + |θ| * max α₀ α = max α₀ α := by
    rw [abs_of_nonneg (sub_nonneg.mpr hθ₁), abs_of_nonneg hθ₀]; ring
  exact hcomb ▸ hasBoundedWeakDeriv_add h1 h2

/-- Monotonicity of `ODE.HasBoundedWeakDerivVec` in `α`. -/
theorem hasBoundedWeakDerivVec_mono {α β : ℝ} (hαβ : α ≤ β) {u : IntervalH1Vec ι a b}
    (hu : HasBoundedWeakDerivVec α u) : HasBoundedWeakDerivVec β u :=
  fun i ↦ hasBoundedWeakDeriv_mono hαβ (hu i)

@[simp] theorem hasBoundedWeakDerivVec_zero {α : ℝ} (hα : 0 ≤ α) :
    HasBoundedWeakDerivVec α (0 : IntervalH1Vec ι a b) := fun _ ↦ hasBoundedWeakDeriv_zero hα

@[simp] theorem hasBoundedWeakDerivVec_const (c : ι → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    HasBoundedWeakDerivVec α (intervalH1VecConst c : IntervalH1Vec ι a b) :=
  fun i ↦ hasBoundedWeakDeriv_const (c i) hα

/-- Negation preserves `ODE.HasBoundedWeakDerivVec α`. -/
theorem hasBoundedWeakDerivVec_neg {α : ℝ} {u : IntervalH1Vec ι a b}
    (hu : HasBoundedWeakDerivVec α u) : HasBoundedWeakDerivVec α (-u) :=
  fun i ↦ hasBoundedWeakDeriv_neg (hu i)

/-- Addition adds vector weak-derivative bounds. -/
theorem hasBoundedWeakDerivVec_add {α β : ℝ} {u v : IntervalH1Vec ι a b}
    (hu : HasBoundedWeakDerivVec α u) (hv : HasBoundedWeakDerivVec β v) :
    HasBoundedWeakDerivVec (α + β) (u + v) := fun i ↦ hasBoundedWeakDeriv_add (hu i) (hv i)

/-- Subtraction adds vector weak-derivative bounds. -/
theorem hasBoundedWeakDerivVec_sub {α β : ℝ} {u v : IntervalH1Vec ι a b}
    (hu : HasBoundedWeakDerivVec α u) (hv : HasBoundedWeakDerivVec β v) :
    HasBoundedWeakDerivVec (α + β) (u - v) := fun i ↦ hasBoundedWeakDeriv_sub (hu i) (hv i)

/-- Scalar multiplication scales vector weak-derivative bounds by `|c|`. -/
theorem hasBoundedWeakDerivVec_smul {α : ℝ} (c : ℝ) {u : IntervalH1Vec ι a b}
    (hu : HasBoundedWeakDerivVec α u) : HasBoundedWeakDerivVec (|c| * α) (c • u) :=
  fun i ↦ hasBoundedWeakDeriv_smul c (hu i)

/-- Convex combinations of `u ∈ V_{α₀}` and `v ∈ V_α` in `IntervalH1Vec` lie in `V_{max α₀ α}`. -/
theorem hasBoundedWeakDerivVec_convex_comb {α₀ α θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {u v : IntervalH1Vec ι a b} (hu : HasBoundedWeakDerivVec α₀ u)
    (hv : HasBoundedWeakDerivVec α v) :
    HasBoundedWeakDerivVec (max α₀ α) ((1 - θ) • u + θ • v) :=
  fun i ↦ hasBoundedWeakDeriv_convex_comb hθ₀ hθ₁ (hu i) (hv i)

end BoundedWeakDerivAlgebra

section BoundedWeakDerivGeometry

/-- **Lipschitz characterization of `V_α`**: for `a < b` and `0 ≤ α`, `u ∈ V_α(a, b)` if and only
if its continuous representative on `[a, b]` is `α`-Lipschitz. -/
theorem hasBoundedWeakDeriv_iff_lipschitzWith {a b α : ℝ} (hab : a < b) (hα : 0 ≤ α)
    (u : IntervalH1 a b) :
    HasBoundedWeakDeriv α u ↔
      LipschitzWith ⟨α, hα⟩ (TauCeti.W1p.intervalRepresentativeL hab u) := by
  constructor
  · intro hu
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    change dist (TauCeti.W1p.intervalRepresentativeL hab u s)
      (TauCeti.W1p.intervalRepresentativeL hab u t) ≤ α * dist s t
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      ← TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u s t, ← Real.norm_eq_abs]
    have hsub_Ioc : uIoc s.val t.val ⊆ Ioc a b := fun _ hτ ↦
      ⟨lt_of_le_of_lt (le_min s.property.1 t.property.1) hτ.1, le_trans hτ.2
          (max_le s.property.2 t.property.2)⟩
    have hg_Ioc : IntegrableOn (TauCeti.W1p.gradient u) (Ioc a b) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (Lp.memLp (TauCeti.W1p.gradient u)).integrable one_le_two
    have hu_Ioc : ∀ᵐ r ∂(volume.restrict (Ioc a b)), ‖TauCeti.W1p.gradient u r‖ ≤ α := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact (hasBoundedWeakDeriv_iff.mp hu).mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h
    have hfin : volume (uIoc s.val t.val) ≠ ⊤ := by
        rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top
    calc
      ‖∫ r in s.val..t.val, TauCeti.W1p.gradient u r‖
          ≤ ∫ r in uIoc s.val t.val, ‖TauCeti.W1p.gradient u r‖ :=
            intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ _ in uIoc s.val t.val, α :=
            integral_mono_ae (hg_Ioc.mono_set hsub_Ioc).norm (integrableOn_const hfin)
              (ae_restrict_of_ae_restrict_of_subset hsub_Ioc hu_Ioc)
      _ = α * |s.val - t.val| := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_uIoc,
              ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm, mul_comm]
  · intro hlip
    have hw_lip : LipschitzWith ⟨α, hα⟩
        (fun t ↦ TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)) :=
      (mul_one (⟨α, hα⟩ : ℝ≥0)) ▸ hlip.comp (LipschitzWith.projIcc hab.le)
    rw [hasBoundedWeakDeriv_iff, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u] with t ht hmem
    have hder := (ht (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hmem)).deriv
    have hbound : ‖deriv (fun s ↦
        TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le s)) t‖ ≤ α :=
      norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := t) hw_lip
    rwa [Real.norm_eq_abs, hder] at hbound

/-- `{u : IntervalH1 a b | HasBoundedWeakDeriv α u}` is convex. -/
theorem convex_hasBoundedWeakDeriv {a b α : ℝ} :
    Convex ℝ {u : IntervalH1 a b | HasBoundedWeakDeriv α u} := by
  intro u hu v hv x y _ hy hxy
  have hx_eq : x = 1 - y := eq_sub_of_add_eq hxy
  change HasBoundedWeakDeriv α (x • u + y • v)
  rw [hx_eq, ← max_self α]
  exact hasBoundedWeakDeriv_convex_comb hy (by linarith) hu hv

/-- `{u : IntervalH1Vec ι a b | HasBoundedWeakDerivVec α u}` is convex. -/
theorem convex_hasBoundedWeakDerivVec {ι : Type*} {a b α : ℝ} :
    Convex ℝ {u : IntervalH1Vec ι a b | HasBoundedWeakDerivVec α u} :=
  fun _ hu _ hv _ _ hx hy hxy i ↦ convex_hasBoundedWeakDeriv (hu i) (hv i) hx hy hxy

/-- `{u : IntervalH1 a b | HasBoundedWeakDeriv α u}` is closed in `IntervalH1 a b`. -/
theorem isClosed_hasBoundedWeakDeriv {a b α : ℝ} :
    IsClosed {u : IntervalH1 a b | HasBoundedWeakDeriv α u} := by
  rcases le_or_gt b a with hba | hab
  · have huniv : {u : IntervalH1 a b | HasBoundedWeakDeriv α u} = univ := by
      ext u; simp [HasBoundedWeakDeriv, Ioo_eq_empty_of_le hba]
    exact huniv ▸ isClosed_univ
  · rcases lt_or_ge α 0 with hα_neg | hα
    · have hempty : {u : IntervalH1 a b | HasBoundedWeakDeriv α u} = ∅ := by
        ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hu
        have hne : (ae (volume.restrict (Ioo a b))).NeBot := by
          rw [ae_restrict_neBot, Real.volume_Ioo]
          exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
        obtain ⟨t, ht⟩ := hu.exists
        linarith [abs_nonneg (TauCeti.W1p.gradient u t)]
      exact hempty ▸ isClosed_empty
    · have heq : {u : IntervalH1 a b | HasBoundedWeakDeriv α u} =
          ⋂ (s : Icc a b) (t : Icc a b),
            {u : IntervalH1 a b | dist (TauCeti.W1p.intervalRepresentativeL hab u s)
              (TauCeti.W1p.intervalRepresentativeL hab u t) ≤ α * dist s t} := by
        ext u; simp only [mem_ofPred_eq, mem_iInter, hasBoundedWeakDeriv_iff_lipschitzWith hab hα u]
        exact lipschitzWith_iff_dist_le_mul
      rw [heq]
      refine isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
      exact (((ContinuousMap.evalCLM ℝ s).comp
        (TauCeti.W1p.intervalRepresentativeL hab)).continuous).dist
          (((ContinuousMap.evalCLM ℝ t).comp
            (TauCeti.W1p.intervalRepresentativeL hab)).continuous)

/-- `{u : IntervalH1Vec ι a b | HasBoundedWeakDerivVec α u}` is closed. -/
theorem isClosed_hasBoundedWeakDerivVec {ι : Type*} {a b α : ℝ} :
    IsClosed {u : IntervalH1Vec ι a b | HasBoundedWeakDerivVec α u} := by
  have heq : {u : IntervalH1Vec ι a b | HasBoundedWeakDerivVec α u} =
      ⋂ i : ι, (fun u : IntervalH1Vec ι a b ↦ u i) ⁻¹'
        {v : IntervalH1 a b | HasBoundedWeakDeriv α v} := by ext u; simp [HasBoundedWeakDerivVec]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_hasBoundedWeakDeriv.preimage (PiLp.continuous_apply 2 _ i)

/-- **Joint evaluation Lipschitz estimate on `V_α` (scalar form)**. -/
theorem eval_lipschitzOn_hasBoundedWeakDeriv {a b α : ℝ} (hab : a < b) (hα : 0 ≤ α)
    {u₁ u₂ : IntervalH1 a b} (hu₁ : HasBoundedWeakDeriv α u₁) (s₁ s₂ : Icc a b) :
    |TauCeti.W1p.intervalRepresentativeL hab u₁ s₁ -
        TauCeti.W1p.intervalRepresentativeL hab u₂ s₂| ≤
      max α (TauCeti.sobolevIntervalConst (b - a)) * (dist s₁ s₂ + ‖u₁ - u₂‖) := by
  have hlip : |TauCeti.W1p.intervalRepresentativeL hab u₁ s₁ -
      TauCeti.W1p.intervalRepresentativeL hab u₁ s₂| ≤ α * dist s₁ s₂ :=
    ((hasBoundedWeakDeriv_iff_lipschitzWith hab hα u₁).mp hu₁).dist_le_mul s₁ s₂
  have hemb := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab (u₁ - u₂) s₂
  rw [map_sub, sub_apply] at hemb
  set M := max α (TauCeti.sobolevIntervalConst (b - a))
  calc
    |TauCeti.W1p.intervalRepresentativeL hab u₁ s₁ -
        TauCeti.W1p.intervalRepresentativeL hab u₂ s₂|
        ≤ |TauCeti.W1p.intervalRepresentativeL hab u₁ s₁ -
            TauCeti.W1p.intervalRepresentativeL hab u₁ s₂| +
          |TauCeti.W1p.intervalRepresentativeL hab u₁ s₂ -
            TauCeti.W1p.intervalRepresentativeL hab u₂ s₂| := abs_sub_le _ _ _
    _ ≤ α * dist s₁ s₂ + TauCeti.sobolevIntervalConst (b - a) * ‖u₁ - u₂‖ := add_le_add hlip hemb
    _ ≤ M * dist s₁ s₂ + M * ‖u₁ - u₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = M * (dist s₁ s₂ + ‖u₁ - u₂‖) := (mul_add M _ _).symm

/-- **Joint evaluation Lipschitz estimate on `V_α` (vector `ℓ∞` form)**. -/
theorem evalVec_lipschitzOn_hasBoundedWeakDeriv {ι : Type*} [Fintype ι] {a b α : ℝ}
    (hab : a < b) (hα : 0 ≤ α) {u₁ u₂ : IntervalH1Vec ι a b}
    (hu₁ : HasBoundedWeakDerivVec α u₁) (s₁ s₂ : Icc a b) :
    ‖intervalH1VecRepL hab u₁ s₁ - intervalH1VecRepL hab u₂ s₂‖ ≤
      max α (TauCeti.sobolevIntervalConst (b - a)) * (dist s₁ s₂ + ‖u₁ - u₂‖) := by
  have hM_nn : 0 ≤ max α (TauCeti.sobolevIntervalConst (b - a)) := hα.trans (le_max_left _ _)
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg hM_nn (add_nonneg dist_nonneg (norm_nonneg _)))).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, intervalH1VecRepL_apply, intervalH1VecRepL_apply]
  exact (eval_lipschitzOn_hasBoundedWeakDeriv hab hα (hu₁ i) s₁ s₂).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (PiLp.norm_apply_le (u₁ - u₂) i) _) hM_nn)

end BoundedWeakDerivGeometry

/-! ### 3. Adjacent-Interval Gluing in `H¹` -/

section Gluing

private lemma restrict_Ioo_eq_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    volume.restrict (Ioo a c) = volume.restrict (Ioo a b) + volume.restrict (Ioo b c) := by
  rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc (a := a) (b := b),
    restrict_Ioo_eq_restrict_Ioc (a := b) (b := c), ← Ioc_union_Ioc_eq_Ioc hab hbc,
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

private def glueCurve {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : IntervalH1 a b) (u₂ : IntervalH1 b c) (t : ℝ) : ℝ :=
  if t ≤ b then TauCeti.W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le t)
  else TauCeti.W1p.intervalRepresentativeL hbc u₂ (projIcc b c hbc.le t)

private lemma glueCurve_eq_left {a b c : ℝ} (hab : a < b) (hbc : b < c) (u₁ : IntervalH1 a b)
    (u₂ : IntervalH1 b c) {t : ℝ} (ht : t ≤ b) : glueCurve hab hbc u₁ u₂ t =
      TauCeti.W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le t) := by simp [glueCurve, ht]

private lemma glueCurve_eq_right {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : IntervalH1 a b) (u₂ : IntervalH1 b c)
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) {t : ℝ} (ht : b ≤ t) :
    glueCurve hab hbc u₁ u₂ t =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ (projIcc b c hbc.le t) := by
  dsimp only [glueCurve]; split_ifs with htb
  · obtain rfl : t = b := le_antisymm htb ht
    simpa only [projIcc_of_mem hab.le (right_mem_Icc.2 hab.le),
      projIcc_of_mem hbc.le (left_mem_Icc.2 hbc.le)] using hmatch
  · rfl

private lemma absolutelyContinuousOnInterval_glueCurve {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : IntervalH1 a b) (u₂ : IntervalH1 b c)
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    AbsolutelyContinuousOnInterval (glueCurve hab hbc u₁ u₂) a c :=
  ((TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u₁).congr
    fun _ ht ↦ (glueCurve_eq_left hab hbc u₁ u₂ ((mem_Icc.mp (uIcc_of_le hab.le ▸ ht)).2)).symm
    ).trans ((TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hbc u₂).congr
    fun _ ht ↦ (glueCurve_eq_right hab hbc u₁ u₂ hmatch
      ((mem_Icc.mp (uIcc_of_le hbc.le ▸ ht)).1)).symm)

private lemma memLp_deriv_glueCurve {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : IntervalH1 a b) (u₂ : IntervalH1 b c) :
    MemLp (deriv (glueCurve hab hbc u₁ u₂)) 2 (volume.restrict (Ioo a c)) := by
  rw [restrict_Ioo_eq_add hab.le hbc.le]; refine MemLp.add_measure ?_ ?_
  · refine (Lp.memLp (TauCeti.W1p.gradient u₁)).ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr ?_)
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u₁] with t ht hmem
    have hev : glueCurve hab hbc u₁ u₂ =ᶠ[𝓝 t]
        fun s ↦ TauCeti.W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le s) := by
      filter_upwards [Iio_mem_nhds (mem_Ioo.mp hmem).2] with s hs
      exact glueCurve_eq_left hab hbc u₁ u₂ hs.le
    exact ((ht (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hmem)).congr_of_eventuallyEq hev).deriv.symm
  · refine (Lp.memLp (TauCeti.W1p.gradient u₂)).ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr ?_)
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hbc u₂] with t ht hmem
    have hev : glueCurve hab hbc u₁ u₂ =ᶠ[𝓝 t]
        fun s ↦ TauCeti.W1p.intervalRepresentativeL hbc u₂ (projIcc b c hbc.le s) := by
      filter_upwards [Ioi_mem_nhds (mem_Ioo.mp hmem).1] with s hs
      exact ite_eq_right (not_le_of_gt hs)
    exact ((ht (uIoc_of_le hbc.le ▸ Ioo_subset_Ioc_self hmem)).congr_of_eventuallyEq hev).deriv.symm

section ScalarGluing

variable {a b c : ℝ} (hab : a < b) (hbc : b < c) (u₁ : IntervalH1 a b) (u₂ : IntervalH1 b c)

/-- **Adjacent-interval gluing in `H¹`**: given `a < b < c`, `u₁ : IntervalH1 a b`, and
`u₂ : IntervalH1 b c` matching at `b`, produces the unique glued Sobolev class in `IntervalH1 a c`.
-/
def glueIntervalH1
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) : IntervalH1 a c :=
  (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := 2) (hab.trans hbc)
    (absolutelyContinuousOnInterval_glueCurve hab hbc u₁ u₂ hmatch)
    (memLp_deriv_glueCurve hab hbc u₁ u₂)).choose

@[simp↓] theorem intervalRepresentativeL_glueIntervalH1_of_le (hac : a < c)
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩)
    {t : Icc a c} (ht : t.val ≤ b) :
    TauCeti.W1p.intervalRepresentativeL hac (glueIntervalH1 hab hbc u₁ u₂ hmatch) t =
      TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨t.val, mem_Icc.mpr ⟨(mem_Icc.mp t.property).1,
          ht⟩⟩ := by
  have hpr : TauCeti.W1p.intervalRepresentativeL hac (glueIntervalH1 hab hbc u₁ u₂ hmatch) t =
      glueCurve hab hbc u₁ u₂ t.val :=
    (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := 2) (hab.trans hbc)
      (absolutelyContinuousOnInterval_glueCurve hab hbc u₁ u₂ hmatch)
      (memLp_deriv_glueCurve hab hbc u₁ u₂)).choose_spec.1 t
  rw [hpr, glueCurve_eq_left hab hbc u₁ u₂ ht]
  congr 1; exact projIcc_of_mem hab.le (mem_Icc.mpr ⟨(mem_Icc.mp t.property).1, ht⟩)

@[simp↓] theorem intervalRepresentativeL_glueIntervalH1_of_ge (hac : a < c)
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩)
    {t : Icc a c} (ht : b ≤ t.val) :
    TauCeti.W1p.intervalRepresentativeL hac (glueIntervalH1 hab hbc u₁ u₂ hmatch) t =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨t.val, mem_Icc.mpr ⟨ht,
          (mem_Icc.mp t.property).2⟩⟩ := by
  have hpr : TauCeti.W1p.intervalRepresentativeL hac (glueIntervalH1 hab hbc u₁ u₂ hmatch) t =
      glueCurve hab hbc u₁ u₂ t.val :=
    (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := 2) (hab.trans hbc)
      (absolutelyContinuousOnInterval_glueCurve hab hbc u₁ u₂ hmatch)
      (memLp_deriv_glueCurve hab hbc u₁ u₂)).choose_spec.1 t
  rw [hpr, glueCurve_eq_right hab hbc u₁ u₂ hmatch ht]
  congr 1; exact projIcc_of_mem hbc.le (mem_Icc.mpr ⟨ht, (mem_Icc.mp t.property).2⟩)

/-- Value of `ODE.glueIntervalH1` agrees a.e. on `(a, b)` with `u₁`. -/
theorem value_glueIntervalH1_ae_left
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    TauCeti.W1p.value (glueIntervalH1 hab hbc u₁ u₂ hmatch) =ᵐ[volume.restrict (Ioo a b)]
      TauCeti.W1p.value u₁ := by
  have hac : a < c := hab.trans hbc
  have hsub : Ioo a b ⊆ Ioo a c := Ioo_subset_Ioo_right hbc.le
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hac (glueIntervalH1 hab hbc u₁ u₂ hmatch)),
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u₁,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
  rw [h1, h2, projIcc_of_mem hac.le (Ioo_subset_Icc_self (hsub ht)),
    projIcc_of_mem hab.le (Ioo_subset_Icc_self ht),
    intervalRepresentativeL_glueIntervalH1_of_le hab hbc u₁ u₂ hac hmatch (mem_Ioo.mp ht).2.le]

/-- Value of `ODE.glueIntervalH1` agrees a.e. on `(b, c)` with `u₂`. -/
theorem value_glueIntervalH1_ae_right
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    TauCeti.W1p.value (glueIntervalH1 hab hbc u₁ u₂ hmatch) =ᵐ[volume.restrict (Ioo b c)]
      TauCeti.W1p.value u₂ := by
  have hac : a < c := hab.trans hbc
  have hsub : Ioo b c ⊆ Ioo a c := Ioo_subset_Ioo_left hab.le
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hac (glueIntervalH1 hab hbc u₁ u₂ hmatch)),
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hbc u₂,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
  rw [h1, h2, projIcc_of_mem hac.le (Ioo_subset_Icc_self (hsub ht)),
    projIcc_of_mem hbc.le (Ioo_subset_Icc_self ht),
    intervalRepresentativeL_glueIntervalH1_of_ge hab hbc u₁ u₂ hac hmatch (mem_Ioo.mp ht).1.le]

@[simp↓] theorem restrictL_glueIntervalH1_left
    (hsub : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a c, isOpen_Ioo⟩)
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    TauCeti.W1p.restrictL hsub (glueIntervalH1 hab hbc u₁ u₂ hmatch) = u₁ :=
  TauCeti.W1p.restrictL_eq_of_value_ae_eq hsub (value_glueIntervalH1_ae_left hab hbc u₁ u₂ hmatch)

@[simp↓] theorem restrictL_glueIntervalH1_right
    (hsub : (⟨Ioo b c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a c, isOpen_Ioo⟩)
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    TauCeti.W1p.restrictL hsub (glueIntervalH1 hab hbc u₁ u₂ hmatch) = u₂ :=
  TauCeti.W1p.restrictL_eq_of_value_ae_eq hsub (value_glueIntervalH1_ae_right hab hbc u₁ u₂ hmatch)

/-- Weak gradient of `ODE.glueIntervalH1` agrees a.e. on `(a, b)` with `gradient u₁`. -/
theorem gradient_glueIntervalH1_ae_left
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    TauCeti.W1p.gradient (glueIntervalH1 hab hbc u₁ u₂ hmatch) =ᵐ[volume.restrict (Ioo a b)]
      TauCeti.W1p.gradient u₁ := by
  have hsub : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a c, isOpen_Ioo⟩ :=
    SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hbc.le)
  have hgr := (TauCeti.W1p.gradient_restrictL_ae hsub (glueIntervalH1 hab hbc u₁ u₂ hmatch)).symm
  simpa only [Opens.coe_mk, restrictL_glueIntervalH1_left hab hbc u₁ u₂ hsub hmatch] using hgr

/-- Weak gradient of `ODE.glueIntervalH1` agrees a.e. on `(b, c)` with `gradient u₂`. -/
theorem gradient_glueIntervalH1_ae_right
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    TauCeti.W1p.gradient (glueIntervalH1 hab hbc u₁ u₂ hmatch) =ᵐ[volume.restrict (Ioo b c)]
      TauCeti.W1p.gradient u₂ := by
  have hsub : (⟨Ioo b c, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a c, isOpen_Ioo⟩ :=
    SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_left hab.le)
  have hgr := (TauCeti.W1p.gradient_restrictL_ae hsub (glueIntervalH1 hab hbc u₁ u₂ hmatch)).symm
  simpa only [Opens.coe_mk, restrictL_glueIntervalH1_right hab hbc u₁ u₂ hsub hmatch] using hgr

/-- **Pythagorean norm identity for `ODE.glueIntervalH1`**. -/
theorem norm_sq_glueIntervalH1
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    ‖glueIntervalH1 hab hbc u₁ u₂ hmatch‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
  set g := glueIntervalH1 hab hbc u₁ u₂ hmatch
  have hf_int : Integrable (fun t ↦ TauCeti.W1p.value g t ^ 2 + TauCeti.W1p.gradient g t ^ 2)
      (volume.restrict (Ioo a c)) := (integrable_value_sq g).add (integrable_gradient_sq g)
  rw [restrict_Ioo_eq_add hab.le hbc.le] at hf_int
  rw [TauCeti.W1p.norm_sq_eq_setIntegral_Ioo g, TauCeti.W1p.norm_sq_eq_setIntegral_Ioo u₁,
    TauCeti.W1p.norm_sq_eq_setIntegral_Ioo u₂, restrict_Ioo_eq_add hab.le hbc.le,
    integral_add_measure hf_int.left_of_add_measure hf_int.right_of_add_measure]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [value_glueIntervalH1_ae_left hab hbc u₁ u₂ hmatch,
      gradient_glueIntervalH1_ae_left hab hbc u₁ u₂ hmatch] with _ hv hg; rw [hv, hg]
  · refine integral_congr_ae ?_
    filter_upwards [value_glueIntervalH1_ae_right hab hbc u₁ u₂ hmatch,
      gradient_glueIntervalH1_ae_right hab hbc u₁ u₂ hmatch] with _ hv hg; rw [hv, hg]

@[simp] theorem hasBoundedWeakDeriv_glueIntervalH1_iff {α : ℝ}
    (hmatch : TauCeti.W1p.intervalRepresentativeL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    HasBoundedWeakDeriv α (glueIntervalH1 hab hbc u₁ u₂ hmatch) ↔
      HasBoundedWeakDeriv α u₁ ∧ HasBoundedWeakDeriv α u₂ := by
  rw [hasBoundedWeakDeriv_iff, hasBoundedWeakDeriv_iff, hasBoundedWeakDeriv_iff,
    restrict_Ioo_eq_add hab.le hbc.le, ae_add_measure_iff]
  exact and_congr
    (eventually_congr ((gradient_glueIntervalH1_ae_left hab hbc u₁ u₂ hmatch).mono
      fun _ ht ↦ by rw [ht]))
    (eventually_congr ((gradient_glueIntervalH1_ae_right hab hbc u₁ u₂ hmatch).mono
      fun _ ht ↦ by rw [ht]))

end ScalarGluing

section VectorGluing

variable {ι : Type*} [Fintype ι] {a b c : ℝ} (hab : a < b) (hbc : b < c)
  (u₁ : IntervalH1Vec ι a b) (u₂ : IntervalH1Vec ι b c)

/-- **Componentwise adjacent-interval gluing in `IntervalH1Vec`**. -/
def glueIntervalH1Vec
    (hmatch : intervalH1VecRepL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      intervalH1VecRepL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) : IntervalH1Vec ι a c :=
  WithLp.toLp 2 fun i ↦ glueIntervalH1 hab hbc (u₁ i) (u₂ i)
    (by simpa only [intervalH1VecRepL_apply] using congrFun hmatch i)

/-- Unfolding identity for `ODE.glueIntervalH1Vec`. -/
theorem glueIntervalH1Vec_def
    (hmatch : intervalH1VecRepL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      intervalH1VecRepL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    glueIntervalH1Vec hab hbc u₁ u₂ hmatch =
      WithLp.toLp 2 fun i ↦ glueIntervalH1 hab hbc (u₁ i) (u₂ i)
        (by simpa only [intervalH1VecRepL_apply] using congrFun hmatch i) := by rfl

@[simp, grind =] theorem glueIntervalH1Vec_apply
    (hmatch : intervalH1VecRepL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      intervalH1VecRepL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) (i : ι) :
    glueIntervalH1Vec hab hbc u₁ u₂ hmatch i = glueIntervalH1 hab hbc (u₁ i) (u₂ i)
      (by simpa only [intervalH1VecRepL_apply] using congrFun hmatch i) := by rfl

@[simp] theorem intervalH1VecRepL_glueIntervalH1Vec_of_le (hac : a < c)
    (hmatch : intervalH1VecRepL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      intervalH1VecRepL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) {t : Icc a c} (ht : t.val ≤ b) :
    intervalH1VecRepL hac (glueIntervalH1Vec hab hbc u₁ u₂ hmatch) t =
      intervalH1VecRepL hab u₁ ⟨t.val, mem_Icc.mpr ⟨(mem_Icc.mp t.property).1, ht⟩⟩ := by
  ext i
  rw [intervalH1VecRepL_apply, glueIntervalH1Vec_apply,
    intervalRepresentativeL_glueIntervalH1_of_le hab hbc (u₁ i) (u₂ i) hac _ ht,
    intervalH1VecRepL_apply]

@[simp] theorem intervalH1VecRepL_glueIntervalH1Vec_of_ge (hac : a < c)
    (hmatch : intervalH1VecRepL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      intervalH1VecRepL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) {t : Icc a c} (ht : b ≤ t.val) :
    intervalH1VecRepL hac (glueIntervalH1Vec hab hbc u₁ u₂ hmatch) t =
      intervalH1VecRepL hbc u₂ ⟨t.val, mem_Icc.mpr ⟨ht, (mem_Icc.mp t.property).2⟩⟩ := by
  ext i
  rw [intervalH1VecRepL_apply, glueIntervalH1Vec_apply,
    intervalRepresentativeL_glueIntervalH1_of_ge hab hbc (u₁ i) (u₂ i) hac _ ht,
    intervalH1VecRepL_apply]

/-- **Pythagorean norm identity for `ODE.glueIntervalH1Vec`**. -/
theorem norm_sq_glueIntervalH1Vec
    (hmatch : intervalH1VecRepL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      intervalH1VecRepL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    ‖glueIntervalH1Vec hab hbc u₁ u₂ hmatch‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
  simp only [norm_sq_intervalH1Vec, glueIntervalH1Vec_apply, norm_sq_glueIntervalH1,
    Finset.sum_add_distrib]

@[simp] theorem hasBoundedWeakDerivVec_glueIntervalH1Vec_iff {α : ℝ}
    (hmatch : intervalH1VecRepL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      intervalH1VecRepL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    HasBoundedWeakDerivVec α (glueIntervalH1Vec hab hbc u₁ u₂ hmatch) ↔
      HasBoundedWeakDerivVec α u₁ ∧ HasBoundedWeakDerivVec α u₂ := by
  simp only [hasBoundedWeakDerivVec_iff, glueIntervalH1Vec_apply,
    hasBoundedWeakDeriv_glueIntervalH1_iff, forall_and]

end VectorGluing

end Gluing

/-! ### 4. History Window Shift Operators `historyH1Segment` and `historyH1VecSegment` -/

section HistoryShift

/-- Shifting `(-h, 0)` right by `t ∈ [0, T]` lands inside `(-h, T)`. -/
theorem mapsTo_Ioo_shift {h T t : ℝ} (ht : t ∈ Icc 0 T) :
    MapsTo (· + t) (Ioo (-h) 0) (Ioo (-h) T) :=
  fun _ hs ↦ mem_Ioo.mpr ⟨by linarith [(mem_Ioo.mp hs).1, (mem_Icc.mp ht).1],
    by linarith [(mem_Ioo.mp hs).2, (mem_Icc.mp ht).2]⟩

private lemma ae_comp_shift_of_mapsTo {a b c d t : ℝ} (hmap : MapsTo (· + t) (Ioo a b) (Ioo c d))
    {P : ℝ → Prop} (hp : ∀ᵐ x ∂(volume.restrict (Ioo c d)), P x) :
    ∀ᵐ s ∂(volume.restrict (Ioo a b)), P (s + t) := by
  have hp' : ∀ᵐ x ∂volume, x ∈ Ioo c d → P x := (ae_restrict_iff' measurableSet_Ioo).mp hp
  have htr : ∀ᵐ s ∂volume, s + t ∈ Ioo c d → P (s + t) :=
    (measurePreserving_add_right volume t).quasiMeasurePreserving.tendsto_ae.eventually hp'
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (htr.mono fun _ hs hs_mem ↦ hs (hmap hs_mem))

private lemma ae_comp_shift_of_ae {h T t : ℝ} (ht : t ∈ Icc 0 T) {P : ℝ → Prop}
    (hp : ∀ᵐ x ∂(volume.restrict (Ioo (-h) T)), P x) :
    ∀ᵐ s ∂(volume.restrict (Ioo (-h) 0)), P (s + t) :=
  ae_comp_shift_of_mapsTo (mapsTo_Ioo_shift ht) hp

/-- **History window shift operator in `H¹`**: for `u : IntervalH1 (-h) T` and `t ∈ Icc 0 T`,
`historyH1Segment u ht : IntervalH1 (-h) 0` is the translated class `s ↦ u(s + t)`. -/
@[expose] def historyH1Segment {h T : ℝ} (u : IntervalH1 (-h) T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalH1 (-h) 0 :=
  TauCeti.W1p.translate (Omega := ⟨Ioo (-h) T, isOpen_Ioo⟩)
    (V := ⟨Ioo (-h) 0, isOpen_Ioo⟩) (h := t) (mapsTo_Ioo_shift ht) u

/-- Unfolding identity for `ODE.historyH1Segment`. -/
theorem historyH1Segment_def {h T : ℝ} (u : IntervalH1 (-h) T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    historyH1Segment u ht =
      TauCeti.W1p.translate (Omega := ⟨Ioo (-h) T, isOpen_Ioo⟩)
        (V := ⟨Ioo (-h) 0, isOpen_Ioo⟩) (h := t) (mapsTo_Ioo_shift ht) u := rfl

/-- Almost-everywhere value representation of `ODE.historyH1Segment`. -/
theorem value_historyH1Segment_ae {h T : ℝ} (u : IntervalH1 (-h) T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    TauCeti.W1p.value (historyH1Segment u ht) =ᵐ[volume.restrict (Ioo (-h) 0)]
      fun s ↦ TauCeti.W1p.value u (s + t) :=
  TauCeti.W1p.value_translate_ae (mapsTo_Ioo_shift ht) u

/-- Almost-everywhere weak-gradient representation of `ODE.historyH1Segment`. -/
theorem gradient_historyH1Segment_ae {h T : ℝ} (u : IntervalH1 (-h) T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    TauCeti.W1p.gradient (historyH1Segment u ht) =ᵐ[volume.restrict (Ioo (-h) 0)]
      fun s ↦ TauCeti.W1p.gradient u (s + t) :=
  TauCeti.W1p.gradient_translate_ae (mapsTo_Ioo_shift ht) u

@[simp, grind =] theorem historyH1Segment_smul {h T t : ℝ} (c : ℝ) (u : IntervalH1 (-h) T)
    (ht : t ∈ Icc 0 T) : historyH1Segment (c • u) ht = c • historyH1Segment u ht := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have hsmT := TauCeti.W1p.value_smul_ae c u
  have hsm0 := TauCeti.W1p.value_smul_ae c (historyH1Segment u ht)
  simp only [Opens.coe_mk] at hsmT hsm0
  filter_upwards [value_historyH1Segment_ae (c • u) ht, ae_comp_shift_of_ae ht hsmT, hsm0,
    value_historyH1Segment_ae u ht] with s hcu hsmul hsmul0 hu
  rw [hcu, hsmul, hsmul0, Pi.smul_apply, Pi.smul_apply, hu]

@[simp, grind =] theorem historyH1Segment_zero {h T t : ℝ} (ht : t ∈ Icc 0 T) :
    historyH1Segment (0 : IntervalH1 (-h) T) ht = 0 := by
  simpa only [zero_smul] using historyH1Segment_smul (0 : ℝ) (0 : IntervalH1 (-h) T) ht

@[simp, grind =] theorem historyH1Segment_add {h T t : ℝ} (u v : IntervalH1 (-h) T)
    (ht : t ∈ Icc 0 T) :
    historyH1Segment (u + v) ht = historyH1Segment u ht + historyH1Segment v ht := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have hadT := TauCeti.W1p.value_add_ae u v
  have had0 := TauCeti.W1p.value_add_ae (historyH1Segment u ht) (historyH1Segment v ht)
  simp only [Opens.coe_mk] at hadT had0
  filter_upwards [value_historyH1Segment_ae (u + v) ht, ae_comp_shift_of_ae ht hadT, had0,
    value_historyH1Segment_ae u ht, value_historyH1Segment_ae v ht] with s huv hadd hadd0 hu hv
  rw [huv, hadd, hadd0, Pi.add_apply, Pi.add_apply, hu, hv]

@[simp, grind =] theorem historyH1Segment_neg {h T t : ℝ} (u : IntervalH1 (-h) T)
    (ht : t ∈ Icc 0 T) : historyH1Segment (-u) ht = -historyH1Segment u ht := by
  simpa only [neg_one_smul] using historyH1Segment_smul (-1 : ℝ) u ht

@[simp, grind =] theorem historyH1Segment_sub {h T t : ℝ} (u v : IntervalH1 (-h) T)
    (ht : t ∈ Icc 0 T) :
    historyH1Segment (u - v) ht = historyH1Segment u ht - historyH1Segment v ht := by
  simp only [sub_eq_add_neg, historyH1Segment_add, historyH1Segment_neg]

@[simp] theorem historyH1Segment_const {h T t : ℝ} (c : ℝ) (ht : t ∈ Icc 0 T) :
    historyH1Segment (TauCeti.W1p.const c : IntervalH1 (-h) T) ht = TauCeti.W1p.const c := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have hcT := Lp.coeFn_const 2
    (volume.restrict ((⟨Ioo (-h) T, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) c
  have hc0 := Lp.coeFn_const 2
    (volume.restrict ((⟨Ioo (-h) 0, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) c
  simp only [Opens.coe_mk] at hcT hc0
  filter_upwards [value_historyH1Segment_ae (TauCeti.W1p.const c : IntervalH1 (-h) T) ht,
    ae_comp_shift_of_ae ht hcT, hc0] with s h1 h2 h3
  rw [TauCeti.W1p.value_const] at h1 ⊢; exact h1.trans (h2.trans h3.symm)

/-- At `t = 0`, `ODE.historyH1Segment` restricts `u` from `(-h, T)` to `(-h, 0)`. -/
theorem historyH1Segment_at_zero {h T : ℝ} (u : IntervalH1 (-h) T) (ht : (0 : ℝ) ∈ Icc 0 T) :
    historyH1Segment u ht =
      TauCeti.W1p.restrictL (U := ⟨Ioo (-h) 0, isOpen_Ioo⟩) (Omega := ⟨Ioo (-h) T, isOpen_Ioo⟩)
        (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right (mem_Icc.mp ht).2)) u := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have hres := TauCeti.W1p.value_restrictL_ae (U := ⟨Ioo (-h) 0, isOpen_Ioo⟩)
    (Omega := ⟨Ioo (-h) T, isOpen_Ioo⟩)
    (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right (mem_Icc.mp ht).2)) u
  simp only [Opens.coe_mk] at hres
  filter_upwards [value_historyH1Segment_ae u ht, hres] with s h1 h2
  simpa only [add_zero, h2] using h1

@[simp] theorem historyH1Segment_glue_zero {h T : ℝ} (hneg : -h < 0) (hT : 0 < T)
    (φ : IntervalH1 (-h) 0) (y : IntervalH1 0 T)
    (hmatch : TauCeti.W1p.intervalRepresentativeL hneg φ ⟨0, right_mem_Icc.2 hneg.le⟩ =
      TauCeti.W1p.intervalRepresentativeL hT y ⟨0, left_mem_Icc.2 hT.le⟩)
    (ht : (0 : ℝ) ∈ Icc 0 T) :
    historyH1Segment (glueIntervalH1 hneg hT φ y hmatch) ht = φ := by
  rw [historyH1Segment_at_zero, restrictL_glueIntervalH1_left]

@[simp↓] theorem intervalRepresentativeL_historyH1Segment {h T : ℝ} (hneg : -h < 0)
    (u : IntervalH1 (-h) T) {t : ℝ} (ht : t ∈ Icc 0 T) (s : Icc (-h) 0) :
    TauCeti.W1p.intervalRepresentativeL hneg (historyH1Segment u ht) s =
      TauCeti.W1p.intervalRepresentativeL
        (hneg.trans_le ((mem_Icc.mp ht).1.trans (mem_Icc.mp ht).2)) u
        ⟨s.val + t, mem_Icc.mpr ⟨by linarith [(mem_Icc.mp s.property).1, (mem_Icc.mp ht).1],
          by linarith [(mem_Icc.mp s.property).2, (mem_Icc.mp ht).2]⟩⟩ := by
  set hT' : -h < T := hneg.trans_le ((mem_Icc.mp ht).1.trans (mem_Icc.mp ht).2)
  let w : C(Icc (-h) 0, ℝ) := ⟨fun r ↦ TauCeti.W1p.intervalRepresentativeL hT' u
      ⟨r.val + t, mem_Icc.mpr ⟨by linarith [(mem_Icc.mp r.property).1, (mem_Icc.mp ht).1],
        by linarith [(mem_Icc.mp r.property).2, (mem_Icc.mp ht).2]⟩⟩,
    (TauCeti.W1p.intervalRepresentativeL hT' u).continuous.comp
      ((continuous_subtypeVal.add continuous_const).subtype_mk _)⟩
  have heq : TauCeti.W1p.intervalRepresentativeL hneg (historyH1Segment u ht) = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [value_historyH1Segment_ae u ht,
      ae_comp_shift_of_ae ht (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT' u),
      ae_restrict_mem measurableSet_Ioo] with r hr1 hr2 hr_mem
    rw [hr1, hr2]
    simp only [w, ContinuousMap.coe_mk, projIcc_of_mem hneg.le (Ioo_subset_Icc_self hr_mem),
      projIcc_of_mem hT'.le (Ioo_subset_Icc_self (mapsTo_Ioo_shift ht hr_mem))]
  exact congrArg (fun f : C(Icc (-h) 0, ℝ) ↦ f s) heq

/-- History window shift is nonexpansive from `IntervalH1 (-h) T` to `IntervalH1 (-h) 0`. -/
theorem norm_historyH1Segment_le {h T : ℝ} (u : IntervalH1 (-h) T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖historyH1Segment u ht‖ ≤ ‖u‖ := by
  have hsq : ‖historyH1Segment u ht‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    let f : ℝ → ℝ := fun r ↦ TauCeti.W1p.value u r ^ 2 + TauCeti.W1p.gradient u r ^ 2
    have hf_int : IntegrableOn f (Ioo (-h) T) volume :=
      (integrable_value_sq u).add (integrable_gradient_sq u)
    have hae : ∫ s in Ioo (-h) 0, (TauCeti.W1p.value (historyH1Segment u ht) s ^ 2 +
          TauCeti.W1p.gradient (historyH1Segment u ht) s ^ 2) = ∫ s in Ioo (-h) 0, f (s + t) := by
      refine integral_congr_ae ?_
      filter_upwards [value_historyH1Segment_ae u ht, gradient_historyH1Segment_ae u ht]
        with s hv hg; dsimp only [f]; rw [hv, hg]
    have himg : (· + t) '' Ioo (-h) 0 = Ioo (-h + t) t := by
      ext r; simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨s, hs, _⟩ ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        fun hr ↦ ⟨r - t, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by ring⟩⟩
    have hshift : ∫ s in Ioo (-h) 0, f (s + t) = ∫ r in Ioo (-h + t) t, f r := by
      rw [← himg, (measurePreserving_add_right volume t).setIntegral_image_emb
        (measurableEmbedding_addRight t)]
    have hsub : Ioo (-h + t) t ⊆ Ioo (-h) T := fun r hr ↦ mem_Ioo.mpr
      ⟨by linarith [(mem_Ioo.mp hr).1, (mem_Icc.mp ht).1],
        by linarith [(mem_Ioo.mp hr).2, (mem_Icc.mp ht).2]⟩
    rw [TauCeti.W1p.norm_sq_eq_setIntegral_Ioo, TauCeti.W1p.norm_sq_eq_setIntegral_Ioo, hae, hshift]
    exact setIntegral_mono_set hf_int
      (Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Eventually.of_forall hsub)
  nlinarith [norm_nonneg (historyH1Segment u ht), norm_nonneg u]

/-- History window shift preserves bounded weak-derivative slices `V_α`. -/
theorem hasBoundedWeakDeriv_historyH1Segment {h T α : ℝ} {u : IntervalH1 (-h) T}
    (hu : HasBoundedWeakDeriv α u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasBoundedWeakDeriv α (historyH1Segment u ht) := by
  rw [hasBoundedWeakDeriv_iff]
  filter_upwards [gradient_historyH1Segment_ae u ht, ae_comp_shift_of_ae ht hu] with _ hg hs
  exact hg.symm ▸ hs

private lemma tendsto_lp_shift_Ioo {h T : ℝ} (f : Lp ℝ 2 (volume.restrict (Ioo (-h) T)))
    (F : Icc (0 : ℝ) T → Lp ℝ 2 (volume.restrict (Ioo (-h) 0)))
    (hF : ∀ t : Icc (0 : ℝ) T, F t =ᵐ[volume.restrict (Ioo (-h) 0)] fun s ↦ f (s + t.val))
    (t₀ : Icc (0 : ℝ) T) : Tendsto F (𝓝 t₀) (𝓝 (F t₀)) := by
  let g : ℝ → ℝ := (Ioo (-h) T).indicator f
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (Lp.memLp f)
  let g₀ : ℝ → ℝ := fun s ↦ g (s + t₀.val)
  have hg₀ : MemLp g₀ 2 volume :=
    hg.comp_measurePreserving (measurePreserving_add_right volume t₀.val)
  have htend_e := hg₀.tendsto_eLpNorm_comp_add_sub ENNReal.ofNat_ne_top
  have hcont_sub : Tendsto (fun t : Icc (0 : ℝ) T ↦ t.val - t₀.val) (𝓝 t₀) (𝓝 0) := by
    have hc : Continuous (fun t : Icc (0 : ℝ) T ↦ t.val - t₀.val) :=
      continuous_subtypeVal.sub continuous_const
    simpa only [sub_self] using hc.continuousAt (x := t₀) |>.tendsto
  have htend_real : Tendsto (fun t : Icc (0 : ℝ) T ↦
      (eLpNorm (fun s ↦ g₀ (s + (t.val - t₀.val)) - g₀ s) 2 volume).toReal) (𝓝 t₀) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (htend_e.comp hcont_sub)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) htend_real
  have hae : ⇑(F t - F t₀) =ᵐ[volume.restrict (Ioo (-h) 0)]
      fun s ↦ g₀ (s + (t.val - t₀.val)) - g₀ s := by
    filter_upwards [Lp.coeFn_sub (F t) (F t₀), hF t, hF t₀, ae_restrict_mem measurableSet_Ioo]
      with s hsub ht_ae ht0_ae hs_mem
    rw [hsub, Pi.sub_apply, ht_ae, ht0_ae]
    have hadd : s + (t.val - t₀.val) + t₀.val = s + t.val := by ring
    simp only [g₀, g, hadd, indicator_of_mem (mapsTo_Ioo_shift t.property hs_mem),
      indicator_of_mem (mapsTo_Ioo_shift t₀.property hs_mem)]
  rw [Lp.norm_def, eLpNorm_congr_ae hae]
  have hfin : eLpNorm (fun s ↦ g₀ (s + (t.val - t₀.val)) - g₀ s) 2 volume ≠ ⊤ :=
    ((eLpNorm_comp_add_sub_le_two_mul hg₀.aestronglyMeasurable one_le_two (t.val - t₀.val)).trans_lt
      (ENNReal.mul_lt_top (by simp) hg₀.eLpNorm_lt_top)).ne
  exact ENNReal.toReal_mono hfin (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- **Strong continuity of the history shift**: `t ↦ historyH1Segment u t.2` is continuous from
`Icc 0 T` to `IntervalH1 (-h) 0`. -/
theorem continuous_historyH1Segment {h T : ℝ} (u : IntervalH1 (-h) T) :
    Continuous (fun t : Icc 0 T ↦ historyH1Segment u t.property) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, TauCeti.W1p.tendsto_iff_value_gradient]
  exact ⟨tendsto_lp_shift_Ioo (TauCeti.W1p.value u)
      (fun t ↦ TauCeti.W1p.value (historyH1Segment u t.property))
      (fun t ↦ value_historyH1Segment_ae u t.property) t₀,
    tendsto_lp_shift_Ioo (TauCeti.W1p.gradient u)
      (fun t ↦ TauCeti.W1p.gradient (historyH1Segment u t.property))
      (fun t ↦ gradient_historyH1Segment_ae u t.property) t₀⟩

private lemma sq_setIntegral_Ioc_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b) volume) (hf2 : IntegrableOn (fun x ↦ f x ^ 2) (Ioc a b) volume) :
    (∫ x in Ioc a b, f x) ^ 2 ≤ (b - a) * ∫ x in Ioc a b, f x ^ 2 := by
  set L := b - a; have hL : 0 < L := sub_pos.mpr hab
  set I := ∫ x in Ioc a b, f x; set c := I / L
  have hfin : volume (Ioc a b) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hsub_eq : (fun x ↦ (f x - c) ^ 2) = fun x ↦ f x ^ 2 - 2 * c * f x + c ^ 2 :=
    funext fun _ ↦ by ring
  have h1 : IntegrableOn (fun x ↦ f x ^ 2 - 2 * c * f x) (Ioc a b) volume :=
    hf2.sub (hf.const_mul (2 * c))
  have hnn : 0 ≤ ∫ x in Ioc a b, (f x - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  rw [hsub_eq, integral_add h1 (integrableOn_const hfin), integral_sub hf2 (hf.const_mul (2 * c)),
    integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal hL.le] at hnn
  have hmul : 0 ≤ L * ((∫ x in Ioc a b, f x ^ 2) - 2 * c * I + L * c ^ 2) := mul_nonneg hL.le hnn
  have hid : L * ((∫ x in Ioc a b, f x ^ 2) - 2 * c * I + L * c ^ 2) =
      L * (∫ x in Ioc a b, f x ^ 2) - I ^ 2 := by
    dsimp only [c]; have hL0 : L ≠ 0 := hL.ne'; field_simp; ring
  linarith

/-- **$L^2$-Lipschitz estimate for `ODE.historyH1Segment`**. -/
theorem integral_sq_sub_historyH1Segment_le {h T t₁ t₂ : ℝ} (u : IntervalH1 (-h) T)
    (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ∫ s in Ioo (-h) 0,
        (TauCeti.W1p.value (historyH1Segment u ht₁) s -
          TauCeti.W1p.value (historyH1Segment u ht₂) s) ^ 2 ≤
      (t₁ - t₂) ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  rcases le_or_gt h 0 with hh0 | hh
  · have h0m : volume.restrict (Ioo (-h) 0) = 0 := by simp [Ioo_eq_empty (by linarith : ¬ -h < 0)]
    rw [h0m, integral_zero_measure]; positivity
  wlog ht_le : t₂ ≤ t₁ generalizing t₁ t₂
  · simpa only [show ∀ s,
        (TauCeti.W1p.value (historyH1Segment u ht₁) s -
          TauCeti.W1p.value (historyH1Segment u ht₂) s) ^ 2 =
        (TauCeti.W1p.value (historyH1Segment u ht₂) s -
          TauCeti.W1p.value (historyH1Segment u ht₁) s) ^ 2 from fun _ ↦ by ring,
      show (t₁ - t₂) ^ 2 = (t₂ - t₁) ^ 2 by ring] using this ht₂ ht₁ (le_of_not_ge ht_le)
  rcases ht_le.eq_or_lt with rfl | ht_lt
  · simp
  have hT' : -h < T := (neg_lt_zero.mpr hh).trans_le ((mem_Icc.mp ht₁).1.trans (mem_Icc.mp ht₁).2)
  have hgm : AEMeasurable (TauCeti.W1p.gradient u) (volume.restrict (Ioo (-h) T)) :=
    (Lp.memLp (TauCeti.W1p.gradient u)).aestronglyMeasurable.aemeasurable
  let G : ℝ → ℝ := hgm.mk (TauCeti.W1p.gradient u)
  have hG_ae : TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo (-h) T)] G := hgm.ae_eq_mk
  have hG_sq_int : IntegrableOn (fun y ↦ G y ^ 2) (Ioo (-h) T) volume :=
    (integrable_gradient_sq u).congr (hG_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hG_int : IntegrableOn G (Ioo (-h) T) volume :=
    ((Lp.memLp (TauCeti.W1p.gradient u)).integrable one_le_two).congr hG_ae
  let g : ℝ → ℝ≥0∞ := (Ioo (-h) T).indicator fun y ↦ ENNReal.ofReal (G y ^ 2)
  have hg_meas : Measurable g :=
    (ENNReal.measurable_ofReal.comp (hgm.measurable_mk.pow_const 2)).indicator measurableSet_Ioo
  let w : ℝ → ℝ := fun r ↦ TauCeti.W1p.intervalRepresentativeL hT' u (projIcc (-h) T hT'.le r)
  have hpt : ∀ s ∈ Ioo (-h) 0, ENNReal.ofReal ((w (s + t₁) - w (s + t₂)) ^ 2) ≤
      ENNReal.ofReal (t₁ - t₂) * ∫⁻ τ in Ioc t₂ t₁, g (s + τ) := by
    intro s hs
    have hs1 : s + t₁ ∈ Icc (-h) T := Ioo_subset_Icc_self (mapsTo_Ioo_shift ht₁ hs)
    have hs2 : s + t₂ ∈ Icc (-h) T := Ioo_subset_Icc_self (mapsTo_Ioo_shift ht₂ hs)
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hT' u
      ⟨s + t₂, hs2⟩ ⟨s + t₁, hs1⟩
    simp only [w, projIcc_of_mem hT'.le hs1, projIcc_of_mem hT'.le hs2]
    rw [← hftc, intervalIntegral.integral_of_le (add_le_add_right ht_lt.le s)]
    have himg_s : (s + ·) '' Ioc t₂ t₁ = Ioc (s + t₂) (s + t₁) := by
      ext r; simp only [mem_image, mem_Ioc]
      exact ⟨fun ⟨τ, hτ, hsr⟩ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
        fun hr ↦ ⟨r - s, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by ring⟩⟩
    have hmap_s : MapsTo (s + ·) (Ioc t₂ t₁) (Ioo (-h) T) := fun τ hτ ↦ mem_Ioo.mpr
      ⟨by linarith [(mem_Ioc.mp hτ).1, (mem_Ioo.mp hs).1, (mem_Icc.mp ht₂).1],
        by linarith [(mem_Ioc.mp hτ).2, (mem_Ioo.mp hs).2, (mem_Icc.mp ht₁).2]⟩
    have hsub_s : Ioc (s + t₂) (s + t₁) ⊆ Ioo (-h) T := himg_s ▸ hmap_s.image_subset
    have hmap_r : MapsTo (· + s) (Ioc t₂ t₁) (Ioo (-h) T) :=
      fun τ hτ ↦ by simpa only [add_comm] using hmap_s hτ
    have hGs_int : IntegrableOn (fun τ ↦ G (s + τ)) (Ioc t₂ t₁) volume := by
      have hi : IntegrableOn (fun τ ↦ G (τ + s)) (Ioc t₂ t₁) volume := memLp_one_iff_integrable.mp
        (MemLp.comp_add_right_restrict_of_mapsTo (memLp_one_iff_integrable.mpr hG_int) hmap_r)
      exact hi.congr_fun (fun τ _ ↦ by rw [add_comm]) measurableSet_Ioc
    have hGs2_int : IntegrableOn (fun τ ↦ G (s + τ) ^ 2) (Ioc t₂ t₁) volume := by
      have hi : IntegrableOn (fun τ ↦ G (τ + s) ^ 2) (Ioc t₂ t₁) volume :=
        memLp_one_iff_integrable.mp
          (MemLp.comp_add_right_restrict_of_mapsTo (memLp_one_iff_integrable.mpr hG_sq_int) hmap_r)
      exact hi.congr_fun (fun τ _ ↦ by rw [add_comm]) measurableSet_Ioc
    have hshift_G : ∫ r in Ioc (s + t₂) (s + t₁), G r = ∫ τ in Ioc t₂ t₁, G (s + τ) := by
      rw [← himg_s]
      exact ((measurePreserving_add_left volume s).setIntegral_image_emb
        (measurableEmbedding_addLeft s) G (Ioc t₂ t₁))
    rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub_s hG_ae), hshift_G]
    refine (ENNReal.ofReal_le_ofReal (sq_setIntegral_Ioc_le ht_lt hGs_int hGs2_int)).trans ?_
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr ht_lt.le),
      ofReal_integral_eq_lintegral_ofReal hGs2_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
      setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_]
    exact (indicator_of_mem (hmap_s hτ) fun y ↦ ENNReal.ofReal (G y ^ 2)).symm
  have hjoint : Measurable fun p : ℝ × ℝ ↦ g (p.1 + p.2) := hg_meas.comp measurable_add
  have htonelli : ∫⁻ s in Ioo (-h) 0, ENNReal.ofReal ((w (s + t₁) - w (s + t₂)) ^ 2) ≤
      ENNReal.ofReal ((t₁ - t₂) ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2) := by
    calc
      ∫⁻ s in Ioo (-h) 0, ENNReal.ofReal ((w (s + t₁) - w (s + t₂)) ^ 2)
          ≤ ∫⁻ s in Ioo (-h) 0, (ENNReal.ofReal (t₁ - t₂) * ∫⁻ τ in Ioc t₂ t₁, g (s + τ)) :=
            setLIntegral_mono (hjoint.lintegral_prod_right'.const_mul _) hpt
      _ = ENNReal.ofReal (t₁ - t₂) * ∫⁻ s in Ioo (-h) 0, ∫⁻ τ in Ioc t₂ t₁, g (s + τ) :=
            lintegral_const_mul _ hjoint.lintegral_prod_right'
      _ ≤ ENNReal.ofReal (t₁ - t₂) * ∫⁻ s, ∫⁻ τ in Ioc t₂ t₁, g (s + τ) :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) (by simp)
      _ = ENNReal.ofReal (t₁ - t₂) * ∫⁻ τ in Ioc t₂ t₁, ∫⁻ s, g (s + τ) := by
            rw [lintegral_lintegral_swap hjoint.aemeasurable]
      _ = ENNReal.ofReal (t₁ - t₂) * (ENNReal.ofReal (t₁ - t₂) * ∫⁻ y, g y) := by
            rw [setLIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ lintegral_add_right_eq_self g τ,
              lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, mul_comm (∫⁻ y, g y)]
      _ = ENNReal.ofReal ((t₁ - t₂) ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2) := by
            have hg_lint : ∫⁻ y, g y = ENNReal.ofReal (‖TauCeti.W1p.gradient u‖ ^ 2) := by
              rw [lintegral_indicator measurableSet_Ioo,
                ← ofReal_integral_eq_lintegral_ofReal hG_sq_int
                  (Eventually.of_forall fun _ ↦ sq_nonneg _),
                ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
              congr 1; refine integral_congr_ae (hG_ae.mono fun y hy ↦ ?_)
              simp [Opens.coe_mk, Real.norm_eq_abs, sq_abs, hy]
            rw [hg_lint, ← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr ht_lt.le), ← sq,
              ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hsub_v := TauCeti.W1p.value_sub_ae (historyH1Segment u ht₁) (historyH1Segment u ht₂)
  simp only [Opens.coe_mk] at hsub_v
  have hdiff_int : IntegrableOn
      (fun s ↦ (TauCeti.W1p.value (historyH1Segment u ht₁) s -
        TauCeti.W1p.value (historyH1Segment u ht₂) s) ^ 2) (Ioo (-h) 0) volume :=
    (integrable_value_sq (historyH1Segment u ht₁ - historyH1Segment u ht₂)).congr
      (hsub_v.mono fun s hs ↦ by simp only [hs, Pi.sub_apply])
  have hae_w : (fun s ↦ ENNReal.ofReal ((TauCeti.W1p.value (historyH1Segment u ht₁) s -
      TauCeti.W1p.value (historyH1Segment u ht₂) s) ^ 2)) =ᵐ[volume.restrict (Ioo (-h) 0)]
      fun s ↦ ENNReal.ofReal ((w (s + t₁) - w (s + t₂)) ^ 2) := by
    filter_upwards [value_historyH1Segment_ae u ht₁, value_historyH1Segment_ae u ht₂,
      ae_comp_shift_of_ae ht₁ (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT' u),
      ae_comp_shift_of_ae ht₂ (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT' u)]
      with s hv1 hv2 hw1 hw2
    simp only [hv1, hv2, hw1, hw2, w]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
    lintegral_congr_ae hae_w]
  exact htonelli

/-- **$H^2$-regularity shift Lipschitz estimate**: if `TauCeti.W1p.gradient u =ᵐ value du` on
`(-h, T)`, then `t ↦ historyH1Segment u ht` is Lipschitz into `IntervalH1 (-h) 0`. -/
theorem historyH1Segment_lipschitz_of_gradient_h1 {h T t₁ t₂ : ℝ} (u du : IntervalH1 (-h) T)
    (hdu : TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo (-h) T)] TauCeti.W1p.value du)
    (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ‖historyH1Segment u ht₁ - historyH1Segment u ht₂‖ ≤
      |t₁ - t₂| * Real.sqrt (‖TauCeti.W1p.gradient u‖ ^ 2 + ‖TauCeti.W1p.gradient du‖ ^ 2) := by
  set d := historyH1Segment u ht₁ - historyH1Segment u ht₂
  have hv_eq : ∫ s in Ioo (-h) 0, TauCeti.W1p.value d s ^ 2 =
      ∫ s in Ioo (-h) 0, (TauCeti.W1p.value (historyH1Segment u ht₁) s -
        TauCeti.W1p.value (historyH1Segment u ht₂) s) ^ 2 := by
    have hsub := TauCeti.W1p.value_sub_ae (historyH1Segment u ht₁) (historyH1Segment u ht₂)
    simp only [Opens.coe_mk] at hsub
    exact integral_congr_ae (hsub.mono fun s hs ↦ by
      change TauCeti.W1p.value d s ^ 2 = _; rw [hs, Pi.sub_apply])
  have hg_eq : ∫ s in Ioo (-h) 0, TauCeti.W1p.gradient d s ^ 2 =
      ∫ s in Ioo (-h) 0, (TauCeti.W1p.value (historyH1Segment du ht₁) s -
        TauCeti.W1p.value (historyH1Segment du ht₂) s) ^ 2 := by
    have hgsub : TauCeti.W1p.gradient d =
        TauCeti.W1p.gradient (historyH1Segment u ht₁) -
          TauCeti.W1p.gradient (historyH1Segment u ht₂) := map_sub _ _ _
    have hcoe := Lp.coeFn_sub (TauCeti.W1p.gradient (historyH1Segment u ht₁))
      (TauCeti.W1p.gradient (historyH1Segment u ht₂))
    simp only [Opens.coe_mk] at hcoe
    refine integral_congr_ae ?_
    filter_upwards [hcoe, gradient_historyH1Segment_ae u ht₁, gradient_historyH1Segment_ae u ht₂,
      ae_comp_shift_of_ae ht₁ hdu, ae_comp_shift_of_ae ht₂ hdu,
      value_historyH1Segment_ae du ht₁, value_historyH1Segment_ae du ht₂]
      with s hs hg1 hg2 hd1 hd2 hv1 hv2
    simp only [hgsub, hs, Pi.sub_apply, hg1, hg2, hd1, hd2, hv1, hv2]
  have hsq : ‖d‖ ^ 2 ≤ (|t₁ - t₂| *
      Real.sqrt (‖TauCeti.W1p.gradient u‖ ^ 2 + ‖TauCeti.W1p.gradient du‖ ^ 2)) ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_setIntegral_Ioo d,
      integral_add (integrable_value_sq d) (integrable_gradient_sq d), hv_eq, hg_eq,
      mul_pow, sq_abs, Real.sq_sqrt (by positivity), mul_add]
    exact add_le_add (integral_sq_sub_historyH1Segment_le u ht₁ ht₂)
      (integral_sq_sub_historyH1Segment_le du ht₁ ht₂)
  nlinarith [norm_nonneg d, mul_nonneg (abs_nonneg (t₁ - t₂))
    (Real.sqrt_nonneg (‖TauCeti.W1p.gradient u‖ ^ 2 + ‖TauCeti.W1p.gradient du‖ ^ 2))]

/-- **Vector history window shift operator in `IntervalH1Vec`**. -/
@[expose] def historyH1VecSegment {ι : Type*} {h T : ℝ} (u : IntervalH1Vec ι (-h) T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : IntervalH1Vec ι (-h) 0 :=
  WithLp.toLp 2 (fun i ↦ historyH1Segment (u i) ht)

/-- Unfolding identity for `ODE.historyH1VecSegment`. -/
theorem historyH1VecSegment_def {ι : Type*} {h T : ℝ} (u : IntervalH1Vec ι (-h) T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    historyH1VecSegment u ht = WithLp.toLp 2 (fun i ↦ historyH1Segment (u i) ht) := rfl

@[simp, grind =] theorem historyH1VecSegment_apply {ι : Type*} {h T : ℝ}
    (u : IntervalH1Vec ι (-h) T) {t : ℝ} (ht : t ∈ Icc 0 T) (i : ι) :
    historyH1VecSegment u ht i = historyH1Segment (u i) ht := rfl

@[simp, grind =] theorem historyH1VecSegment_zero {ι : Type*} {h T t : ℝ} (ht : t ∈ Icc 0 T) :
    historyH1VecSegment (0 : IntervalH1Vec ι (-h) T) ht = 0 := by ext i : 1; simp

@[simp, grind =] theorem historyH1VecSegment_add {ι : Type*} {h T t : ℝ}
    (u v : IntervalH1Vec ι (-h) T) (ht : t ∈ Icc 0 T) :
    historyH1VecSegment (u + v) ht = historyH1VecSegment u ht + historyH1VecSegment v ht := by
  ext i : 1; simp

@[simp, grind =] theorem historyH1VecSegment_smul {ι : Type*} {h T t : ℝ} (c : ℝ)
    (u : IntervalH1Vec ι (-h) T) (ht : t ∈ Icc 0 T) :
    historyH1VecSegment (c • u) ht = c • historyH1VecSegment u ht := by ext i : 1; simp

@[simp, grind =] theorem historyH1VecSegment_neg {ι : Type*} {h T t : ℝ}
    (u : IntervalH1Vec ι (-h) T) (ht : t ∈ Icc 0 T) :
    historyH1VecSegment (-u) ht = -historyH1VecSegment u ht := by ext i : 1; simp

@[simp, grind =] theorem historyH1VecSegment_sub {ι : Type*} {h T t : ℝ}
    (u v : IntervalH1Vec ι (-h) T) (ht : t ∈ Icc 0 T) :
    historyH1VecSegment (u - v) ht = historyH1VecSegment u ht - historyH1VecSegment v ht := by
  ext i : 1; simp

@[simp] theorem historyH1VecSegment_const {ι : Type*} {h T t : ℝ} (c : ι → ℝ) (ht : t ∈ Icc 0 T) :
    historyH1VecSegment (intervalH1VecConst c : IntervalH1Vec ι (-h) T) ht =
      intervalH1VecConst c := by ext i : 1; simp

@[simp] theorem historyH1VecSegment_glue_zero {ι : Type*} [Fintype ι] {h T : ℝ}
    (hneg : -h < 0) (hT : 0 < T) (φ : IntervalH1Vec ι (-h) 0) (y : IntervalH1Vec ι 0 T)
    (hmatch : intervalH1VecRepL hneg φ ⟨0, right_mem_Icc.2 hneg.le⟩ =
      intervalH1VecRepL hT y ⟨0, left_mem_Icc.2 hT.le⟩) (ht : (0 : ℝ) ∈ Icc 0 T) :
    historyH1VecSegment (glueIntervalH1Vec hneg hT φ y hmatch) ht = φ := by ext i : 1; simp

@[simp] theorem intervalH1VecRepL_historyH1VecSegment {ι : Type*} [Fintype ι] {h T : ℝ}
    (hneg : -h < 0) (u : IntervalH1Vec ι (-h) T) {t : ℝ} (ht : t ∈ Icc 0 T) (s : Icc (-h) 0) :
    intervalH1VecRepL hneg (historyH1VecSegment u ht) s =
      intervalH1VecRepL (hneg.trans_le ((mem_Icc.mp ht).1.trans (mem_Icc.mp ht).2)) u
        ⟨s.val + t, mem_Icc.mpr ⟨by linarith [(mem_Icc.mp s.property).1, (mem_Icc.mp ht).1],
          by linarith [(mem_Icc.mp s.property).2, (mem_Icc.mp ht).2]⟩⟩ := by
  ext i; rw [intervalH1VecRepL_apply, historyH1VecSegment_apply,
    intervalRepresentativeL_historyH1Segment, intervalH1VecRepL_apply]

/-- Vector history window shift is nonexpansive. -/
theorem norm_historyH1VecSegment_le {ι : Type*} [Fintype ι] {h T : ℝ}
    (u : IntervalH1Vec ι (-h) T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖historyH1VecSegment u ht‖ ≤ ‖u‖ := by
  have hsq : ‖historyH1VecSegment u ht‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_intervalH1Vec, norm_sq_intervalH1Vec]
    exact Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_historyH1Segment_le (u i) ht) 2
  nlinarith [norm_nonneg (historyH1VecSegment u ht), norm_nonneg u]

/-- Vector history window shift preserves `ODE.HasBoundedWeakDerivVec α`. -/
theorem hasBoundedWeakDerivVec_historyH1VecSegment {ι : Type*} {h T α : ℝ}
    {u : IntervalH1Vec ι (-h) T} (hu : HasBoundedWeakDerivVec α u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasBoundedWeakDerivVec α (historyH1VecSegment u ht) :=
  fun i ↦ hasBoundedWeakDeriv_historyH1Segment (hu i) ht

/-- **Strong continuity of the vector history shift**. -/
theorem continuous_historyH1VecSegment {ι : Type*} {h T : ℝ} (u : IntervalH1Vec ι (-h) T) :
    Continuous (fun t : Icc 0 T ↦ historyH1VecSegment u t.property) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_historyH1Segment (u i))

/-- **Vector $L^2$-Lipschitz estimate for `ODE.historyH1VecSegment`**. -/
theorem sum_integral_sq_sub_historyH1VecSegment_le {ι : Type*} [Fintype ι] {h T t₁ t₂ : ℝ}
    (u : IntervalH1Vec ι (-h) T) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ∑ i, ∫ s in Ioo (-h) 0,
        (TauCeti.W1p.value (historyH1VecSegment u ht₁ i) s -
          TauCeti.W1p.value (historyH1VecSegment u ht₂ i) s) ^ 2 ≤
      (t₁ - t₂) ^ 2 * ∑ i, ‖TauCeti.W1p.gradient (u i)‖ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ integral_sq_sub_historyH1Segment_le (u i) ht₁ ht₂

/-- **Vector $H^2$-regularity shift Lipschitz estimate**. -/
theorem historyH1VecSegment_lipschitz_of_gradient_h1 {ι : Type*} [Fintype ι] {h T t₁ t₂ : ℝ}
    (u du : IntervalH1Vec ι (-h) T)
    (hdu : ∀ i, TauCeti.W1p.gradient (u i) =ᵐ[volume.restrict (Ioo (-h) T)]
      TauCeti.W1p.value (du i))
    (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ‖historyH1VecSegment u ht₁ - historyH1VecSegment u ht₂‖ ≤
      |t₁ - t₂| * Real.sqrt
        (∑ i, (‖TauCeti.W1p.gradient (u i)‖ ^ 2 + ‖TauCeti.W1p.gradient (du i)‖ ^ 2)) := by
  set S := ∑ i, (‖TauCeti.W1p.gradient (u i)‖ ^ 2 + ‖TauCeti.W1p.gradient (du i)‖ ^ 2)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq : ‖historyH1VecSegment u ht₁ - historyH1VecSegment u ht₂‖ ^ 2 ≤
      (|t₁ - t₂| * Real.sqrt S) ^ 2 := by
    rw [norm_sq_intervalH1Vec, mul_pow, sq_abs, Real.sq_sqrt hS_nn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_sq := pow_le_pow_left₀ (norm_nonneg _)
      (historyH1Segment_lipschitz_of_gradient_h1 (u i) (du i) (hdu i) ht₁ ht₂) 2
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)] at hi_sq
    simpa only [PiLp.sub_apply, historyH1VecSegment_apply] using hi_sq
  nlinarith [norm_nonneg (historyH1VecSegment u ht₁ - historyH1VecSegment u ht₂),
    mul_nonneg (abs_nonneg (t₁ - t₂)) (Real.sqrt_nonneg S)]

end HistoryShift
/-! ### 5. Non-Vacuity and Sharpness Witnesses -/
section Witnesses
/-- **Positive non-vacuity witness**: every constant class `TauCeti.W1p.const c` on `(-1, 1)`
belongs to `V_0(-1, 1)` and is invariant under `ODE.historyH1Segment` across `[0, 1]`. -/
theorem exists_hasBoundedWeakDeriv_and_shift_eq (c : ℝ) :
    ∃ u : IntervalH1 (-1) 1, ‖u‖ = |c| * Real.sqrt 2 ∧ HasBoundedWeakDeriv 0 u ∧
      ∀ (t : ℝ) (ht : t ∈ Icc 0 1), historyH1Segment u ht = TauCeti.W1p.const c := by
  refine ⟨TauCeti.W1p.const c, ?_, hasBoundedWeakDeriv_const c le_rfl,
    fun _ ht ↦ historyH1Segment_const c ht⟩
  rw [TauCeti.W1p.norm_const_Ioo (by norm_num : (-1 : ℝ) ≤ 1) c]; norm_num

/-- **Negative slice witness (`t ↦ t ^ (3 / 4)`)**: there exists `u : IntervalH1 0 1` agreeing
almost everywhere with `t ↦ t ^ (3 / 4)` on `(0, 1)` that fails `HasBoundedWeakDeriv α u` for
every `α : ℝ`. -/
theorem exists_not_hasBoundedWeakDeriv :
    ∃ u : IntervalH1 0 1,
      (TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo 0 1)] fun t : ℝ ↦ t ^ ((3 : ℝ) / 4)) ∧
      ∀ α : ℝ, ¬ HasBoundedWeakDeriv α u := by
  let f : ℝ → ℝ := fun t ↦ t ^ ((3 : ℝ) / 4)
  let df : ℝ → ℝ := fun t ↦ ((3 : ℝ) / 4) * t ^ (-((1 : ℝ) / 4))
  have hf_cd : ContDiffOn ℝ 1 f (Ioo 0 1) := fun t ht ↦
    (Real.contDiffAt_rpow_const_of_ne (mem_Ioo.mp ht).1.ne').contDiffWithinAt
  have hf_mem : MemLp f 2 (volume.restrict (Ioo 0 1)) := by
    refine MemLp.of_bound ((continuousOn_id.rpow_const fun _ _ ↦
      Or.inr (by positivity)).aestronglyMeasurable measurableSet_Ioo) 1
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_))
    have ht_nn : 0 ≤ t := (mem_Ioo.mp ht).1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht_nn _)]
    exact Real.rpow_le_one ht_nn (mem_Ioo.mp ht).2.le (by positivity)
  have hgrad_eq : ∀ t ∈ Ioo (0 : ℝ) 1, ∇ f t = df t := fun t ht ↦ by
    rw [gradient_eq_deriv']
    have hd := Real.hasDerivAt_rpow_const (x := t) (p := (3 : ℝ) / 4) (Or.inl (mem_Ioo.mp ht).1.ne')
    norm_num at hd; exact hd.deriv
  have hdf_sq : IntegrableOn (fun t ↦ ‖df t‖ ^ 2) (Ioo 0 1) volume := by
    have hr : IntegrableOn (fun t : ℝ ↦ ((3 : ℝ) / 4) ^ 2 * t ^ (-((1 : ℝ) / 2)))
        (Ioo 0 1) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -((1 : ℝ) / 2))
        (a := 0) (b := 1)).1.mono_set Ioo_subset_Ioc_self).const_mul (((3 : ℝ) / 4) ^ 2)
    refine hr.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only [df]; rw [Real.norm_eq_abs, sq_abs, mul_pow,
      ← Real.rpow_natCast (t ^ (-((1 : ℝ) / 4))) 2, ← Real.rpow_mul (mem_Ioo.mp ht).1.le]; norm_num
  have hdf_meas : AEStronglyMeasurable df (volume.restrict (Ioo 0 1)) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦
      Or.inl (mem_Ioo.mp ht).1.ne')).aestronglyMeasurable measurableSet_Ioo
  have hgrad_mem : MemLp (∇ f) 2 (volume.restrict (Ioo 0 1)) :=
    ((memLp_two_iff_integrable_sq_norm hdf_meas).mpr hdf_sq).ae_eq
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht ↦ (hgrad_eq t ht).symm))
  obtain ⟨u, hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn (Omega := ⟨Ioo 0 1, isOpen_Ioo⟩)
      (p := 2) hf_cd hf_mem hgrad_mem
  simp only [Opens.coe_mk] at hu_val hu_grad
  have hu_df : TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo 0 1)] df :=
    hu_grad.trans ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hgrad_eq))
  refine ⟨u, hu_val, fun α hα ↦ ?_⟩
  let M : ℝ := max α 0 + 1
  have h2M_pos : 0 < 2 * M := by dsimp only [M]; linarith [le_max_right α 0]
  let δ : ℝ := min (1 / 2) (((2 * M) ^ 4)⁻¹)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_sub : Ioo 0 δ ⊆ Ioo 0 1 := Ioo_subset_Ioo_right ((min_le_left _ _).trans (by norm_num))
  have hmono := hasBoundedWeakDeriv_iff.mp (hasBoundedWeakDeriv_mono (le_max_left α 0) hα)
  have hae_δ : ∀ᵐ t ∂(volume.restrict (Ioo 0 δ)), t ∈ Ioo 0 δ ∧ |df t| ≤ max α 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hδ_sub hu_df,
      ae_restrict_of_ae_restrict_of_subset hδ_sub hmono] with t ht hdf_t hbd_t
    exact ⟨ht, hdf_t ▸ hbd_t⟩
  have hne : (ae (volume.restrict (Ioo 0 δ))).NeBot := by
    rw [ae_restrict_neBot, Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨t, ht_mem, ht_le⟩ := hae_δ.exists
  have ht_pos : 0 < t := (mem_Ioo.mp ht_mem).1
  have ht_lt : t < ((2 * M) ^ 4)⁻¹ := lt_of_lt_of_le (mem_Ioo.mp ht_mem).2 (min_le_right _ _)
  let s : ℝ := t ^ ((1 : ℝ) / 4)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos ht_pos _
  have hs_pow : s ^ 4 = t := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
  have hlt_M : ((3 : ℝ) / 4) * s⁻¹ < M := by
    have hdf_s : df t = ((3 : ℝ) / 4) * s⁻¹ := by dsimp only [df, s]; rw [Real.rpow_neg ht_pos.le]
    have habs : ((3 : ℝ) / 4) * s⁻¹ ≤ |df t| := hdf_s ▸ le_abs_self _; dsimp only [M]; linarith
  have hMs_gt : (3 : ℝ) / 4 < M * s := by
    have hmul := mul_lt_mul_of_pos_right hlt_M hs_pos
    rwa [mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one] at hmul
  have h2Ms_pow_lt : (2 * M * s) ^ 4 < 1 := by
    calc (2 * M * s) ^ 4 = (2 * M) ^ 4 * t := by rw [mul_pow, hs_pow]
      _ < (2 * M) ^ 4 * ((2 * M) ^ 4)⁻¹ := mul_lt_mul_of_pos_left ht_lt (pow_pos h2M_pos 4)
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 4 h2M_pos.ne')
  have h2Ms_pow_gt : ((3 : ℝ) / 2) ^ 4 < (2 * M * s) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  norm_num at h2Ms_pow_gt; linarith

/-- **Shift non-Lipschitzness sharpness counterexample**: gluing `0` on `(-1, 0)` with `id` on
`(0, 1)` produces `u : IntervalH1 (-1) 1` in `V_1(-1, 1)` such that
`t ≤ ‖historyH1Segment u ht - historyH1Segment u h0‖ ^ 2` for all `t ∈ Icc 0 1`, ruling out any
finite Lipschitz constant into `IntervalH1 (-1) 0` at `t = 0`. -/
theorem exists_not_lipschitz_historyH1Segment :
    ∃ u : IntervalH1 (-1) 1, HasBoundedWeakDeriv 1 u ∧
      (∀ (t : ℝ) (ht : t ∈ Icc 0 1), t ≤ ‖historyH1Segment u ht -
        historyH1Segment u (left_mem_Icc.2 (zero_le_one' ℝ))‖ ^ 2) ∧
      ¬ ∃ C : ℝ, ∀ (t : ℝ) (ht : t ∈ Icc 0 1), ‖historyH1Segment u ht -
        historyH1Segment u (left_mem_Icc.2 (zero_le_one' ℝ))‖ ≤ C * |t - 0| := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have h01_le : (0 : ℝ) ≤ 1 := zero_le_one' ℝ
  have hid_ac := LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := 1)
  have hid_mem : MemLp (deriv (fun s : ℝ ↦ s)) 2 (volume.restrict (Ioo 0 1)) := by
    rw [deriv_id'']; exact memLp_const (1 : ℝ)
  let hex := TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := 2) zero_lt_one hid_ac hid_mem
  let u₂ : IntervalH1 0 1 := hex.choose
  have hu₂_rep : ∀ s : Icc (0 : ℝ) 1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u₂ s = s.val := hex.choose_spec.1
  have hu₂_bd : HasBoundedWeakDeriv 1 u₂ :=
    (hasBoundedWeakDeriv_iff_lipschitzWith zero_lt_one h01_le u₂).mpr
      (LipschitzWith.of_dist_le_mul fun s t ↦ by
        change dist (TauCeti.W1p.intervalRepresentativeL zero_lt_one u₂ s)
          (TauCeti.W1p.intervalRepresentativeL zero_lt_one u₂ t) ≤ 1 * dist s t
        rw [hu₂_rep s, hu₂_rep t, one_mul, Subtype.dist_eq])
  have hu₂_grad : TauCeti.W1p.gradient u₂ =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ (1 : ℝ) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one u₂] with r hr hm
    have hev : (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u₂
        (projIcc 0 1 h01_le t)) =ᶠ[𝓝 r] id := by
      filter_upwards [Ioo_mem_nhds (mem_Ioo.mp hm).1 (mem_Ioo.mp hm).2] with s hs
      rw [projIcc_of_mem h01_le (Ioo_subset_Icc_self hs), hu₂_rep, id_eq]
    exact ((hr (uIoc_of_le h01_le ▸ Ioo_subset_Ioc_self hm)).congr_of_eventuallyEq
      hev.symm).unique (hasDerivAt_id r)
  have hmatch : TauCeti.W1p.intervalRepresentativeL hneg (0 : IntervalH1 (-1) 0)
      ⟨0, right_mem_Icc.2 hneg.le⟩ =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u₂ ⟨0, left_mem_Icc.2 h01_le⟩ := by
    rw [map_zero, zero_apply, hu₂_rep]
  let u : IntervalH1 (-1) 1 := glueIntervalH1 hneg zero_lt_one 0 u₂ hmatch
  have hu_bd : HasBoundedWeakDeriv 1 u :=
    (hasBoundedWeakDeriv_glueIntervalH1_iff hneg zero_lt_one 0 u₂ hmatch).mpr
      ⟨hasBoundedWeakDeriv_zero h01_le, hu₂_bd⟩
  have hu_grad_right : TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ (1 : ℝ) :=
    (gradient_glueIntervalH1_ae_right hneg zero_lt_one 0 u₂ hmatch).trans hu₂_grad
  let h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.2 h01_le
  have hseg0 : historyH1Segment u h0 = 0 :=
    historyH1Segment_glue_zero hneg zero_lt_one 0 u₂ hmatch h0
  have hlower : ∀ (t : ℝ) (ht : t ∈ Icc 0 1),
      t ≤ ‖historyH1Segment u ht - historyH1Segment u h0‖ ^ 2 := fun t ht ↦ by
    rw [hseg0, sub_zero]; rcases (mem_Icc.mp ht).1.eq_or_lt with rfl | ht_pos
    · exact sq_nonneg _
    · have hsub_Ioo : Ioo (-t) 0 ⊆ Ioo (-1) 0 := Ioo_subset_Ioo_left (neg_le_neg (mem_Icc.mp ht).2)
      have hshift_1 := ae_comp_shift_of_mapsTo (a := -t) (b := 0) (fun _ hs ↦ mem_Ioo.mpr
        ⟨by linarith [(mem_Ioo.mp hs).1], by linarith [(mem_Ioo.mp hs).2, (mem_Icc.mp ht).2]⟩)
        hu_grad_right
      have hg_on_t : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Ioo (-t) 0)]
          fun s ↦ TauCeti.W1p.gradient (historyH1Segment u ht) s ^ 2 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo
          (gradient_historyH1Segment_ae u ht), hshift_1] with s hs1 hs2
        simp only [hs1, hs2, one_pow]
      have ht_int : ∫ _ in Ioo (-t) 0, (1 : ℝ) = t := by
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo, zero_sub,
          neg_neg, ENNReal.toReal_ofReal ht_pos.le]
      calc t = ∫ s in Ioo (-t) 0, TauCeti.W1p.gradient (historyH1Segment u ht) s ^ 2 :=
              ht_int.symm.trans (integral_congr_ae hg_on_t)
        _ ≤ ∫ s in Ioo (-1) 0, TauCeti.W1p.gradient (historyH1Segment u ht) s ^ 2 :=
              setIntegral_mono_set (integrable_gradient_sq (historyH1Segment u ht))
                (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_Ioo)
        _ = ‖TauCeti.W1p.gradient (historyH1Segment u ht)‖ ^ 2 := by
              simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
                TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (historyH1Segment u ht)
        _ ≤ ‖historyH1Segment u ht‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
              (TauCeti.W1p.norm_gradient_le (historyH1Segment u ht)) 2
  refine ⟨u, hu_bd, hlower, fun ⟨C, hC⟩ ↦ ?_⟩
  have h1_le := hlower 1 (right_mem_Icc.2 h01_le)
  have h1_ub := hC 1 (right_mem_Icc.2 h01_le); rw [sub_zero, abs_one, mul_one] at h1_ub
  have hC_pos : 0 < C := (by nlinarith [norm_nonneg (historyH1Segment u
    (right_mem_Icc.2 h01_le) - historyH1Segment u h0)] :
    0 < ‖historyH1Segment u (right_mem_Icc.2 h01_le) - historyH1Segment u h0‖).trans_le h1_ub
  let t : ℝ := min (1 / 2) (((2 * C) ^ 2)⁻¹)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_mem : t ∈ Icc 0 1 := mem_Icc.mpr ⟨ht_pos.le, (min_le_left _ _).trans (by norm_num)⟩
  have ht_ub := hC t ht_mem; rw [sub_zero, abs_of_pos ht_pos] at ht_ub
  have ht_sq : t ≤ (C * t) ^ 2 := (hlower t ht_mem).trans (pow_le_pow_left₀ (norm_nonneg _) ht_ub 2)
  have hCt_le : C ^ 2 * t ≤ 1 / 4 := (mul_le_mul_of_nonneg_left
    (min_le_right (1 / 2) (((2 * C) ^ 2)⁻¹)) (sq_nonneg C)).trans_eq
    (by have hC0 := hC_pos.ne'; field_simp; ring)
  nlinarith
end Witnesses
end ODE
