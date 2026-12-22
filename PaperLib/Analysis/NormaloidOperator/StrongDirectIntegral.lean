module

public import PaperLib.Analysis.NormaloidOperator.Basic
public import PaperLib.Analysis.NormaloidOperator.DirectIntegral
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# Strongly Measurable Direct Integrals of Bounded Operators

Strongly-operator-measurable essentially bounded operator fields on separable complex Hilbert
spaces, their direct-integral operator calculus, Cho's essential-supremum numerical-radius
theorem, fiberwise normaloidness of completely normaloid strongly decomposable operators, and a
strict separation witness from operator-norm measurable fields on `ℓ²(ℕ)`.

## Main declarations

- Strongly measurable fields: `ContinuousLinearMap.IsStronglyMeasurableOpField`,
  `ContinuousLinearMap.isStronglyMeasurableOpField_iff`,
  `ContinuousLinearMap.IsStronglyMeasurableOpField.of_memLp_top`,
  `ContinuousLinearMap.IsStronglyMeasurableOpField.aestronglyMeasurable_apply`,
  `ContinuousLinearMap.IsStronglyMeasurableOpField.mul`,
  `ContinuousLinearMap.IsStronglyMeasurableOpField.adjoint`,
  `ContinuousLinearMap.IsStronglyMeasurableOpField.aemeasurable_norm`,
  `ContinuousLinearMap.IsStronglyMeasurableOpField.memLp_top_norm`,
  `ContinuousLinearMap.IsStronglyMeasurableOpField.aemeasurable_numericalRadius`,
  `ContinuousLinearMap.IsStronglyMeasurableOpField.memLp_top_numericalRadius`.
- Strongly measurable decomposable operators & Cho's theorem:
  `ContinuousLinearMap.strongDecomposableOp`, `ContinuousLinearMap.IsStrongDecomposableOperator`,
  `ContinuousLinearMap.isStrongDecomposableOperator_iff`,
  `ContinuousLinearMap.IsDecomposableOperator.isStrongDecomposableOperator`,
  `ContinuousLinearMap.strongDecomposableOp_add`, `ContinuousLinearMap.strongDecomposableOp_smul`,
  `ContinuousLinearMap.strongDecomposableOp_sub`, `ContinuousLinearMap.strongDecomposableOp_mul`,
  `ContinuousLinearMap.strongDecomposableOp_pow`,
  `ContinuousLinearMap.strongDecomposableOp_diagonal_eq_diagonalisableOp`,
  `ContinuousLinearMap.norm_strongDecomposableOp_le`,
  `ContinuousLinearMap.norm_strongDecomposableOp`,
  `ContinuousLinearMap.strongDecomposableOp_eq_iff`,
  `ContinuousLinearMap.adjoint_strongDecomposableOp`,
  `ContinuousLinearMap.isStarNormal_strongDecomposableOp_iff`,
  `ContinuousLinearMap.numericalRadius_strongDecomposableOp`,
  `ContinuousLinearMap.commute_decomposableIndicatorProj_strongDecomposableOp`,
  `ContinuousLinearMap.isReducing_decomposableSubspace_strongDecomposableOp`,
  `ContinuousLinearMap.strongDecomposableOpRestrict`,
  `ContinuousLinearMap.strongDecomposableOpRestrict_def`,
  `ContinuousLinearMap.coe_strongDecomposableOpRestrict_apply`,
  `ContinuousLinearMap.norm_strongDecomposableOpRestrict`,
  `ContinuousLinearMap.numericalRadius_strongDecomposableOpRestrict`,
  `ContinuousLinearMap.IsCompletelyNormaloid.ae_isNormaloid_strongDecomposableOp`.
- Separation witness: `ContinuousLinearMap.phaseShiftField`,
  `ContinuousLinearMap.phaseShiftField_apply_coord`,
  `ContinuousLinearMap.isStronglyMeasurableOpField_phaseShiftField`,
  `ContinuousLinearMap.not_memLp_top_phaseShiftField`,
  `ContinuousLinearMap.exists_isStrongDecomposableOperator_not_isDecomposableOperator`.
-/

@[expose] public section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal NNReal

namespace ContinuousLinearMap

/-! ### Private Measure-Theoretic and Metric Helpers -/

section PrivateHelpers
private lemma ae_norm_le_toReal_eLpNorm_aux {Λ E : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
    [NormedAddCommGroup E] {f : Λ → E} (hf : MemLp f ⊤ μ) :
    ∀ᵐ ω ∂μ, ‖f ω‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with ω hω
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hω
  simpa [eNorm_eq_nnNorm] using ENNReal.toReal_mono hf.eLpNorm_ne_top hω

private lemma toReal_eLpNorm_le_of_ae_norm_le_aux {Λ E : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
    [NormedAddCommGroup E] {f : Λ → E} (hf : AEStronglyMeasurable f μ) {c : ℝ} (hc : 0 ≤ c)
    (hae : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ c) : (eLpNorm f ⊤ μ).toReal ≤ c := by
  have he : eLpNorm f ⊤ μ ≤ ENNReal.ofReal c := by
    rw [eLpNorm_exponent_top hf]; exact eLpNormEssSup_le_of_ae_bound hae
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hc)

private lemma countable_of_pairwise_dist_ge {ι X : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] {f : ι → X} {r : ℝ} (hr : 0 < r)
    (hsep : Pairwise fun i j ↦ r ≤ dist (f i) (f j)) : Countable ι := by
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ Metric.ball (f i) (r / 2)) := by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    have htri := dist_triangle (f i) x (f j); rw [dist_comm x (f j)] at htri
    have h1 : dist (f i) x < r / 2 := by simpa [dist_comm] using Metric.mem_ball.mp hxi
    have h2 : dist (f j) x < r / 2 := by simpa [dist_comm] using Metric.mem_ball.mp hxj
    linarith [hsep hij]
  exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨f i, Metric.mem_ball_self (by positivity)⟩)

private lemma exists_countable_dense_of_nonempty {X : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] {s : Set X} (hs : s.Nonempty) :
    ∃ D : Set X, D.Countable ∧ D ⊆ s ∧ s ⊆ closure D ∧ D.Nonempty := by
  obtain ⟨D, hDc, hDs, hDd⟩ := TopologicalSpace.exists_countable_dense_subset s
  refine ⟨D, hDc, hDs, hDd, ?_⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨x, hx⟩ := hs; have := hDd hx; simp [hemp] at this

private lemma exists_countable_dense_closedBall (H : Type*) [NormedAddCommGroup H]
    [TopologicalSpace.SeparableSpace H] :
    ∃ D : Set H, D.Countable ∧ D ⊆ Metric.closedBall (0 : H) 1 ∧
      Metric.closedBall (0 : H) 1 ⊆ closure D ∧ D.Nonempty :=
  exists_countable_dense_of_nonempty ⟨0, by simp⟩

private lemma exists_countable_dense_sphere (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] [Nontrivial H] :
    ∃ D : Set H, D.Countable ∧ D ⊆ Metric.sphere (0 : H) 1 ∧
      Metric.sphere (0 : H) 1 ⊆ closure D ∧ D.Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact exists_countable_dense_of_nonempty ⟨((‖x‖ : ℂ)⁻¹ • x), by
    simp [norm_smul, norm_inv, Complex.norm_real, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private lemma opNorm_eq_ciSup_of_dense_closedBall {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {D : Set H} (hDs : D ⊆ Metric.closedBall (0 : H) 1)
    (hDd : Metric.closedBall (0 : H) 1 ⊆ closure D) (hDn : D.Nonempty) (A : H →L[ℂ] H) :
    ‖A‖ = ⨆ d : D, ‖A d.val‖ := by
  have : Nonempty D := hDn.to_subtype
  have hle : ∀ d : D, ‖A d.val‖ ≤ ‖A‖ := fun d ↦
    (A.le_opNorm d.val).trans (mul_le_of_le_one_right (norm_nonneg A)
        (by simpa using hDs d.property))
  have hbdd : BddAbove (Set.range fun d : D ↦ ‖A d.val‖) := ⟨‖A‖, by rintro _ ⟨d, rfl⟩; exact hle d⟩
  refine le_antisymm ?_ (ciSup_le hle); set M : ℝ := ⨆ d : D, ‖A d.val‖
  refine opNorm_le_bound A (le_trans (norm_nonneg _) (le_ciSup hbdd (Classical.arbitrary D)))
    fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · set u : H := ((‖x‖ : ℂ)⁻¹) • x
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, norm_inv, Complex.norm_real, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hAu : ‖A u‖ ≤ M := (isClosed_Iic.preimage
      (continuous_norm.comp A.continuous)).closure_subset_iff.mpr
      (fun y hy ↦ le_ciSup hbdd ⟨y, hy⟩) (hDd (by simp [hu]))
    have hxu : (‖x‖ : ℂ) • u = x := by
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)),
        one_smul]
    have hAx : ‖A x‖ = ‖A u‖ * ‖x‖ := by
      conv_lhs => rw [← hxu]
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x), mul_comm]
    rw [hAx]; exact mul_le_mul_of_nonneg_right hAu (norm_nonneg x)

private lemma numericalRadius_eq_ciSup_of_dense_sphere {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Set H} (hDs : D ⊆ Metric.sphere (0 : H) 1)
    (hDd : Metric.sphere (0 : H) 1 ⊆ closure D) (hDn : D.Nonempty) (A : H →L[ℂ] H) :
    A.numericalRadius = ⨆ d : D, ‖⟪d.val, A d.val⟫_ℂ‖ := by
  have : Nonempty D := hDn.to_subtype
  have hle : ∀ d : D, ‖⟪d.val, A d.val⟫_ℂ‖ ≤ A.numericalRadius := fun d ↦ by
    have hd : ‖d.val‖ = 1 := by simpa using hDs d.property
    simpa [hd] using A.norm_inner_apply_self_le_numericalRadius d.val
  have hbdd : BddAbove (Set.range fun d : D ↦ ‖⟪d.val, A d.val⟫_ℂ‖) :=
    ⟨A.numericalRadius, by rintro _ ⟨d, rfl⟩; exact hle d⟩
  refine le_antisymm ?_ (ciSup_le hle)
  rw [numericalRadius_le_iff (le_trans (norm_nonneg _) (le_ciSup hbdd (Classical.arbitrary D)))]
  intro x hx
  have hcont : Continuous (fun y : H ↦ ‖⟪y, A y⟫_ℂ‖) :=
    continuous_norm.comp (continuous_id.inner (𝕜 := ℂ) A.continuous)
  exact (isClosed_Iic.preimage hcont).closure_subset_iff.mpr
    (fun y hy ↦ le_ciSup hbdd ⟨y, hy⟩) (hDd (by simpa using hx))

/-- Conjugation by a linear isometry equivalence preserves the operator norm. -/
theorem norm_linearIsometryEquiv_conj {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F] (U : E ≃ₗᵢ[ℂ] F)
    (B : F →L[ℂ] F) : ‖(U.symm : F →L[ℂ] E) ∘L B ∘L (U : E →L[ℂ] F)‖ = ‖B‖ := by
  set C := (U.symm : F →L[ℂ] E) ∘L B ∘L (U : E →L[ℂ] F)
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg B) fun f ↦ by
    change ‖U.symm (B (U f))‖ ≤ ‖B‖ * ‖f‖; rw [U.symm.norm_map]
    simpa [U.norm_map] using le_opNorm B (U f)) (opNorm_le_bound _ (norm_nonneg C) fun g ↦ ?_)
  have h1 := le_opNorm C (U.symm g); have hC : C (U.symm g) = U.symm (B g) := by simp [C]
  rwa [hC, U.symm.norm_map, U.symm.norm_map] at h1
end PrivateHelpers

/-! ### Part 1: Strongly Measurable Essentially Bounded Operator Fields -/

section StrongFieldBasic
variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (μ) in
/-- A field of bounded operators `T : Λ → H →L[ℂ] H` is *strongly measurable and essentially
bounded* if `ω ↦ T ω x` is `AEStronglyMeasurable` for every `x : H` and `‖T ω‖` is essentially
bounded by a real constant. -/
def IsStronglyMeasurableOpField (T : Λ → H →L[ℂ] H) : Prop :=
  (∀ x : H, AEStronglyMeasurable (fun ω ↦ T ω x) μ) ∧ ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖T ω‖ ≤ C

/-- Definitional characterization of `IsStronglyMeasurableOpField`. -/
@[simp, grind =] theorem isStronglyMeasurableOpField_iff (T : Λ → H →L[ℂ] H) :
    IsStronglyMeasurableOpField μ T ↔
      (∀ x : H, AEStronglyMeasurable (fun ω ↦ T ω x) μ) ∧ ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖T ω‖ ≤ C := Iff.rfl

/-- Every operator-norm essentially bounded field `MemLp T ⊤ μ` is strongly measurable. -/
theorem IsStronglyMeasurableOpField.of_memLp_top {T : Λ → H →L[ℂ] H} (hT : MemLp T ⊤ μ) :
    IsStronglyMeasurableOpField μ T :=
  ⟨fun x ↦ (ContinuousLinearMap.apply ℂ H x).continuous.comp_aestronglyMeasurable
      hT.aestronglyMeasurable, ⟨(eLpNorm T ⊤ μ).toReal, ae_norm_le_toReal_eLpNorm_aux hT⟩⟩

/-- Restricting the base measure preserves strong measurability and essential boundedness. -/
theorem IsStronglyMeasurableOpField.restrict {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) (E : Set Λ) :
    IsStronglyMeasurableOpField (μ.restrict E) T :=
  ⟨fun x ↦ (hT.1 x).restrict, let ⟨C, hC⟩ := hT.2; ⟨C, ae_restrict_of_ae hC⟩⟩

/-- Strong measurability and essential boundedness are invariant under a.e. equality of fields. -/
theorem IsStronglyMeasurableOpField.congr_ae {S T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) (h : T =ᵐ[μ] S) : IsStronglyMeasurableOpField μ S :=
  ⟨fun x ↦ (hT.1 x).congr (h.mono fun _ hω ↦ show T _ x = S _ x by rw [hω]),
    let ⟨C, hC⟩ := hT.2; ⟨C, by filter_upwards [h, hC] with ω h1 h2; rwa [← h1]⟩⟩

/-- Pointwise evaluation of a strongly measurable field on an `AEStronglyMeasurable` section. -/
theorem IsStronglyMeasurableOpField.aestronglyMeasurable_apply {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) {f : Λ → H} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun ω ↦ T ω (f ω)) μ := by
  set f' := hf.mk f; have hf'_sm : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have happrox : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦ T ω (hf'_sm.approx n ω)) μ := fun n ↦ by
    set s : SimpleFunc Λ H := hf'_sm.approx n
    rw [show (fun ω ↦ T ω (s ω)) = ∑ v ∈ s.range, (s ⁻¹' {v}).indicator (fun ω ↦ T ω v) by
      ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (s ω)]
      · simp
      · intro v _ hv; exact Set.indicator_of_notMem (by simpa [Set.mem_preimage] using hv.symm) _
      · intro hnot; exact absurd (s.mem_range_self ω) hnot]
    exact Finset.aestronglyMeasurable_sum s.range fun v _ ↦
      (hT.1 v).indicator (s.measurableSet_fiber v)
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox ?_
  filter_upwards [hf.ae_eq_mk] with ω hω
  rw [hω]; exact ((T ω).continuous.tendsto (f' ω)).comp (hf'_sm.tendsto_approx ω)

/-- The zero operator field is strongly measurable and essentially bounded. -/
theorem isStronglyMeasurableOpField_zero : IsStronglyMeasurableOpField μ (0 : Λ → H →L[ℂ] H) :=
  ⟨fun _ ↦ aestronglyMeasurable_const, ⟨0, .of_forall fun _ ↦ by simp⟩⟩

/-- The constant identity operator field is strongly measurable and essentially bounded. -/
theorem isStronglyMeasurableOpField_one :
    IsStronglyMeasurableOpField μ (fun _ : Λ ↦ (1 : H →L[ℂ] H)) :=
  ⟨fun _ ↦ aestronglyMeasurable_const, ⟨‖(1 : H →L[ℂ] H)‖, .of_forall fun _ ↦ le_rfl⟩⟩

/-- Pointwise sum of strongly measurable operator fields is strongly measurable. -/
theorem IsStronglyMeasurableOpField.add {S T : Λ → H →L[ℂ] H}
    (hS : IsStronglyMeasurableOpField μ S) (hT : IsStronglyMeasurableOpField μ T) :
    IsStronglyMeasurableOpField μ (fun ω ↦ S ω + T ω) :=
  let ⟨C₁, hC₁⟩ := hS.2; let ⟨C₂, hC₂⟩ := hT.2
  ⟨fun x ↦ (hS.1 x).add (hT.1 x), C₁ + C₂, by
    filter_upwards [hC₁, hC₂] with _ h1 h2; exact (norm_add_le _ _).trans (add_le_add h1 h2)⟩

/-- Pointwise difference of strongly measurable operator fields is strongly measurable. -/
theorem IsStronglyMeasurableOpField.sub {S T : Λ → H →L[ℂ] H}
    (hS : IsStronglyMeasurableOpField μ S) (hT : IsStronglyMeasurableOpField μ T) :
    IsStronglyMeasurableOpField μ (fun ω ↦ S ω - T ω) :=
  let ⟨C₁, hC₁⟩ := hS.2; let ⟨C₂, hC₂⟩ := hT.2
  ⟨fun x ↦ (hS.1 x).sub (hT.1 x), C₁ + C₂, by
    filter_upwards [hC₁, hC₂] with _ h1 h2; exact (norm_sub_le _ _).trans (add_le_add h1 h2)⟩

/-- Constant scalar multiplication preserves strong measurability of operator fields. -/
theorem IsStronglyMeasurableOpField.smul (c : ℂ) {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) : IsStronglyMeasurableOpField μ (fun ω ↦ c • T ω) :=
  let ⟨C, hC⟩ := hT.2
  ⟨fun x ↦ (hT.1 x).const_smul c, ‖c‖ * max C 0, hC.mono fun _ hω ↦ by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hω.trans (le_max_left C 0)) (norm_nonneg c)⟩

/-- Pointwise multiplication by an essentially bounded measurable scalar function preserves strong
measurability of operator fields. -/
theorem IsStronglyMeasurableOpField.smul_fun {φ : Λ → ℂ} (hφ : MemLp φ ⊤ μ) {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) : IsStronglyMeasurableOpField μ (fun ω ↦ φ ω • T ω) :=
  let ⟨C, hC⟩ := hT.2
  ⟨fun x ↦ hφ.aestronglyMeasurable.smul (hT.1 x), (eLpNorm φ ⊤ μ).toReal * max C 0, by
    filter_upwards [ae_norm_le_toReal_eLpNorm_aux hφ, hC] with _ h1 h2
    rw [norm_smul]
    exact mul_le_mul h1 (h2.trans (le_max_left C 0)) (norm_nonneg _) ENNReal.toReal_nonneg⟩

/-- Any essentially bounded measurable scalar function induces a strongly measurable diagonal
operator field. -/
theorem isStronglyMeasurableOpField_diagonal {φ : Λ → ℂ} (hφ : MemLp φ ⊤ μ) :
    IsStronglyMeasurableOpField μ (fun ω ↦ φ ω • (1 : H →L[ℂ] H)) :=
  isStronglyMeasurableOpField_one.smul_fun hφ

/-- Pointwise composition of strongly measurable operator fields is strongly measurable. -/
theorem IsStronglyMeasurableOpField.mul {T S : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) (hS : IsStronglyMeasurableOpField μ S) :
    IsStronglyMeasurableOpField μ (fun ω ↦ T ω * S ω) :=
  let ⟨C₁, hC₁⟩ := hT.2; let ⟨C₂, hC₂⟩ := hS.2
  ⟨fun x ↦ hT.aestronglyMeasurable_apply (hS.1 x), max C₁ 0 * max C₂ 0, by
    filter_upwards [hC₁, hC₂] with _ h1 h2
    exact (norm_mul_le _ _).trans (mul_le_mul (h1.trans (le_max_left C₁ 0))
      (h2.trans (le_max_left C₂ 0)) (norm_nonneg _) (le_max_right C₁ 0))⟩

/-- Pointwise natural-number powers of a strongly measurable operator field are strongly
measurable. -/
theorem IsStronglyMeasurableOpField.pow {T : Λ → H →L[ℂ] H} (hT : IsStronglyMeasurableOpField μ T) :
    ∀ n : ℕ, IsStronglyMeasurableOpField μ (fun ω ↦ (T ω) ^ n)
  | 0 => by simpa using isStronglyMeasurableOpField_one
  | n + 1 => by simpa [pow_succ] using (hT.pow n).mul hT
end StrongFieldBasic

section StrongFieldSeparable
variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}

/-- Pointwise adjoint of a strongly measurable operator field on a separable Hilbert space. -/
theorem IsStronglyMeasurableOpField.adjoint [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) :
    IsStronglyMeasurableOpField μ (fun ω ↦ (T ω).adjoint) := by
  refine ⟨fun x ↦ ?_, let ⟨C, hC⟩ := hT.2; ⟨C, by simpa using hC⟩⟩
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have hcount : Countable w :=
    countable_of_pairwise_dist_ge (f := fun i : w ↦ b i) (r := 1) zero_lt_one fun i j hij ↦ by
      have horth : ⟪b i, -b j⟫_ℂ = 0 := by rw [inner_neg_right, b.orthonormal.2 hij, neg_zero]
      have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (b i) (-b j) horth
      rw [← sub_eq_add_neg, norm_neg, b.orthonormal.1 i, b.orthonormal.1 j] at hsum
      change 1 ≤ dist (b i) (b j); rw [dist_eq_norm]; nlinarith [norm_nonneg (b i - b j)]
  rcases isEmpty_or_nonempty w with hemp | hne
  · simp_rw [show ∀ ω, (T ω).adjoint x = 0 from fun ω ↦
      (b.hasSum_repr ((T ω).adjoint x)).unique hasSum_empty]
    exact aestronglyMeasurable_const
  · obtain ⟨e, he⟩ := exists_surjective_nat w; classical
    let F : ℕ → Λ → H := fun N ω ↦ ∑ i ∈ (Finset.range N).image e, ⟪T ω (b i), x⟫_ℂ • b i
    have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N) μ := fun N ↦ by
      rw [show F N = ∑ i ∈ (Finset.range N).image e, fun ω ↦ ⟪T ω (b i), x⟫_ℂ • b i from
        funext fun ω ↦ by simp [F]]
      exact Finset.aestronglyMeasurable_sum _ fun i _ ↦
        ((continuous_id.inner continuous_const).comp_aestronglyMeasurable (hT.1 (b i))).smul
          aestronglyMeasurable_const
    refine aestronglyMeasurable_of_tendsto_ae atTop hF_meas (.of_forall fun ω ↦ ?_)
    have hrepr : HasSum (fun i : w ↦ ⟪T ω (b i), x⟫_ℂ • b i) ((T ω).adjoint x) := by
      convert b.hasSum_repr ((T ω).adjoint x) using 1
      ext i; rw [b.repr_apply_apply, adjoint_inner_right]
    have hcov : Tendsto (fun N : ℕ ↦ (Finset.range N).image e) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro s; choose idx hidx using he
      refine ⟨s.sup (fun i ↦ idx i + 1), fun N hN i hi ↦ Finset.mem_image.mpr
        ⟨idx i, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self _)
          ((Finset.le_sup (f := fun j ↦ idx j + 1) hi).trans hN)), hidx i⟩⟩
    exact hrepr.comp hcov

/-- On a separable normed space, the pointwise operator norm of a strongly measurable field is
`AEMeasurable`. -/
theorem IsStronglyMeasurableOpField.aemeasurable_norm [NormedAddCommGroup H] [NormedSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) : AEMeasurable (fun ω ↦ ‖T ω‖) μ := by
  obtain ⟨D, hDc, hDs, hDd, hDn⟩ := exists_countable_dense_closedBall H
  have : Countable D := hDc.to_subtype
  rw [show (fun ω ↦ ‖T ω‖) = fun ω ↦ ⨆ d : D, ‖T ω d.val‖ from
    funext fun ω ↦ opNorm_eq_ciSup_of_dense_closedBall hDs hDd hDn (T ω)]
  exact AEMeasurable.iSup fun d ↦ (hT.1 d.val).norm.aemeasurable

/-- On a separable normed space, the pointwise operator norm of a strongly measurable field lies in
`L^∞(μ)`. -/
theorem IsStronglyMeasurableOpField.memLp_top_norm [NormedAddCommGroup H] [NormedSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) : MemLp (fun ω ↦ ‖T ω‖) ⊤ μ :=
  let ⟨C, hC⟩ := hT.2
  memLp_top_of_bound (aestronglyMeasurable_iff_aemeasurable.mpr hT.aemeasurable_norm) (max C 0)
    (hC.mono fun _ hω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hω.trans (le_max_left C 0))

/-- On a separable inner product space, the pointwise numerical radius of a strongly measurable
field is `AEMeasurable`. -/
theorem IsStronglyMeasurableOpField.aemeasurable_numericalRadius [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) : AEMeasurable (fun ω ↦ (T ω).numericalRadius) μ := by
  by_cases hsub : Subsingleton H
  · rw [show (fun ω ↦ (T ω).numericalRadius) = fun _ ↦ (0 : ℝ) from
      funext fun ω ↦ (T ω).numericalRadius_eq_zero_of_subsingleton]
    exact aemeasurable_const
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨D, hDc, hDs, hDd, hDn⟩ := exists_countable_dense_sphere H
    have : Countable D := hDc.to_subtype
    rw [show (fun ω ↦ (T ω).numericalRadius) = fun ω ↦ ⨆ d : D, ‖⟪d.val, T ω d.val⟫_ℂ‖ from
      funext fun ω ↦ numericalRadius_eq_ciSup_of_dense_sphere hDs hDd hDn (T ω)]
    exact AEMeasurable.iSup fun d ↦
      ((continuous_const.inner continuous_id).comp_aestronglyMeasurable
        (hT.1 d.val)).norm.aemeasurable

/-- On a separable inner product space, the pointwise numerical radius of a strongly measurable
field lies in `L^∞(μ)`. -/
theorem IsStronglyMeasurableOpField.memLp_top_numericalRadius [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) : MemLp (fun ω ↦ (T ω).numericalRadius) ⊤ μ :=
  let ⟨C, hC⟩ := hT.2
  memLp_top_of_bound (aestronglyMeasurable_iff_aemeasurable.mpr hT.aemeasurable_numericalRadius)
    (max C 0) (hC.mono fun _ hω ↦ by
      rw [Real.norm_of_nonneg (T _).numericalRadius_nonneg]
      exact ((T _).numericalRadius_le_opNorm.trans hω).trans (le_max_left C 0))
end StrongFieldSeparable

/-! ### Part 2: Strongly Measurable Decomposable Operators and Cho's Theorem -/

section StrongDecomposableDef
variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
/-- Pointwise evaluation of a strongly measurable essentially bounded field on an `L²` section
remains in `L²`. -/
lemma IsStronglyMeasurableOpField.memLp_apply {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) (f : DirectIntegral μ H) :
    MemLp (fun ω ↦ T ω (f ω)) 2 μ :=
  let ⟨C, hC⟩ := hT.2
  (Lp.memLp f).of_le_mul (c := max C 0) (hT.aestronglyMeasurable_apply (Lp.aestronglyMeasurable f))
    (hC.mono fun _ hω ↦ (le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hω.trans (le_max_left C 0)) (norm_nonneg _)))

/-- Pointwise norm bound on the `L²` image of a section under an operator field. -/
lemma norm_toLp_apply_le_of_ae_norm_le {T : Λ → H →L[ℂ] H} {f : DirectIntegral μ H}
    (hfT : MemLp (fun ω ↦ T ω (f ω)) 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ ω ∂μ, ‖T ω‖ ≤ M) : ‖hfT.toLp (fun ω ↦ T ω (f ω))‖ ≤ M * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have h1 : eLpNorm (fun ω ↦ T ω (f ω)) 2 μ ≤ eLpNorm (fun ω ↦ M • f ω) 2 μ :=
    eLpNorm_mono_ae hfT.aestronglyMeasurable (hbound.mono fun _ hω ↦ by
      rw [norm_smul, Real.norm_of_nonneg hM]
      exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _)))
  have h2 : eLpNorm (fun ω ↦ T ω (f ω)) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ :=
    h1.trans (by simpa [Pi.smul_def, Real.eNorm_eq_ofReal hM] using
      (eLpNorm_const_smul M (f : Λ → H) 2 μ).le)
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.eLpNorm_ne_top f)) h2).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM])

variable (μ) in
/-- The decomposable bounded linear operator $\int_\Lambda^\oplus T(\omega) \, d\mu$ on
`DirectIntegral μ H` induced by a strongly measurable essentially bounded operator field `T`. -/
noncomputable def strongDecomposableOp (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T) :
    DirectIntegral μ H →L[ℂ] DirectIntegral μ H :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hT.memLp_apply f).toLp (fun ω ↦ T ω (f ω))
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(hT.memLp_apply (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hT.memLp_apply f).toLp _) ((hT.memLp_apply g).toLp _),
          (hT.memLp_apply f).coeFn_toLp, (hT.memLp_apply g).coeFn_toLp, Lp.coeFn_add f g]
          with ω hfg hadd hf hg hfg'
        change ((hT.memLp_apply (f + g)).toLp (fun ω ↦ T ω ((f + g) ω))) ω =
          (((hT.memLp_apply f).toLp _) + ((hT.memLp_apply g).toLp _)) ω
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg', Pi.add_apply, map_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(hT.memLp_apply (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((hT.memLp_apply f).toLp _),
          (hT.memLp_apply f).coeFn_toLp, Lp.coeFn_smul c f] with ω hcf hsm hf hcf'
        change ((hT.memLp_apply (c • f)).toLp (fun ω ↦ T ω ((c • f) ω))) ω =
          (c • ((hT.memLp_apply f).toLp _)) ω
        rw [hcf, hsm, Pi.smul_apply, hf, hcf', Pi.smul_apply, map_smul] }
    (max (Classical.choose hT.2) 0) fun f ↦ norm_toLp_apply_le_of_ae_norm_le (hT.memLp_apply f)
      (le_max_right _ _) ((Classical.choose_spec hT.2).mono fun _ hω ↦ hω.trans (le_max_left _ _))

/-- Almost-everywhere fiberwise evaluation of `strongDecomposableOp`. -/
lemma strongDecomposableOp_apply_ae (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T)
    (f : DirectIntegral μ H) : ∀ᵐ ω ∂μ, (strongDecomposableOp μ T hT f) ω = T ω (f ω) :=
  (hT.memLp_apply f).coeFn_toLp

/-- Almost-everywhere equal strongly measurable operator fields induce the same decomposable
operator. -/
lemma strongDecomposableOp_congr_ae {S T : Λ → H →L[ℂ] H}
    (hS : IsStronglyMeasurableOpField μ S) (hT : IsStronglyMeasurableOpField μ T)
    (hST : S =ᵐ[μ] T) : strongDecomposableOp μ S hS = strongDecomposableOp μ T hT :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [strongDecomposableOp_apply_ae S hS f, strongDecomposableOp_apply_ae T hT f, hST]
      with ω h1 h2 h3; rw [h1, h2, h3]

/-- `strongDecomposableOp` agrees with `decomposableOp` on every `MemLp T ⊤ μ` field. -/
theorem strongDecomposableOp_eq_decomposableOp (T : Λ → H →L[ℂ] H) (hT : MemLp T ⊤ μ) :
    strongDecomposableOp μ T (.of_memLp_top hT) = decomposableOp μ T hT :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [strongDecomposableOp_apply_ae T (.of_memLp_top hT) f,
      decomposableOp_apply_ae T hT f] with ω h1 h2; rw [h1, h2]

variable (μ) in
/-- Predicate asserting that `A` is a strongly measurable decomposable operator. -/
def IsStrongDecomposableOperator (A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H) : Prop :=
  ∃ (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T), A = strongDecomposableOp μ T hT

/-- Definitional characterization of `IsStrongDecomposableOperator`. -/
@[simp, grind =] theorem isStrongDecomposableOperator_iff
    {A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H} : IsStrongDecomposableOperator μ A ↔
      ∃ (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T),
        A = strongDecomposableOp μ T hT := Iff.rfl

/-- Every `strongDecomposableOp` satisfies `IsStrongDecomposableOperator`. -/
lemma isStrongDecomposableOperator_strongDecomposableOp (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) :
    IsStrongDecomposableOperator μ (strongDecomposableOp μ T hT) := ⟨T, hT, rfl⟩

/-- Every operator-norm decomposable operator is strongly measurably decomposable. -/
theorem IsDecomposableOperator.isStrongDecomposableOperator
    {A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H} (hA : IsDecomposableOperator μ A) :
    IsStrongDecomposableOperator μ A :=
  let ⟨T, hT, hEq⟩ := hA
  ⟨T, .of_memLp_top hT, hEq.trans (strongDecomposableOp_eq_decomposableOp T hT).symm⟩

/-- The decomposable operator of the zero field is `0`. -/
@[simp] theorem strongDecomposableOp_zero :
    strongDecomposableOp μ (0 : Λ → H →L[ℂ] H) isStronglyMeasurableOpField_zero = 0 :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [strongDecomposableOp_apply_ae (0 : Λ → H →L[ℂ] H)
      isStronglyMeasurableOpField_zero f, Lp.coeFn_zero H 2 μ] with _ h1 h0
    simpa [h1] using h0.symm

/-- The decomposable operator of the constant identity field is `1`. -/
@[simp] theorem strongDecomposableOp_one :
    strongDecomposableOp μ (fun _ : Λ ↦ (1 : H →L[ℂ] H)) isStronglyMeasurableOpField_one = 1 :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [strongDecomposableOp_apply_ae (fun _ : Λ ↦ (1 : H →L[ℂ] H))
      isStronglyMeasurableOpField_one f] with _ h1; simpa using h1

/-- Addition of strongly measurable decomposable operators corresponds to pointwise field
addition. -/
theorem strongDecomposableOp_add {S T : Λ → H →L[ℂ] H}
    (hS : IsStronglyMeasurableOpField μ S) (hT : IsStronglyMeasurableOpField μ T) :
    strongDecomposableOp μ S hS + strongDecomposableOp μ T hT =
      strongDecomposableOp μ (fun ω ↦ S ω + T ω) (hS.add hT) :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [Lp.coeFn_add (strongDecomposableOp μ S hS f) (strongDecomposableOp μ T hT f),
      strongDecomposableOp_apply_ae S hS f, strongDecomposableOp_apply_ae T hT f,
      strongDecomposableOp_apply_ae (fun ω ↦ S ω + T ω) (hS.add hT) f] with _ h1 h2 h3 h4
    rw [add_apply, h1, Pi.add_apply, h2, h3, h4, add_apply]

/-- Scalar multiplication of a strongly measurable decomposable operator corresponds to pointwise
scalar multiplication of the field. -/
theorem strongDecomposableOp_smul (c : ℂ) {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) :
    c • strongDecomposableOp μ T hT = strongDecomposableOp μ (fun ω ↦ c • T ω) (hT.smul c) :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [Lp.coeFn_smul c (strongDecomposableOp μ T hT f),
      strongDecomposableOp_apply_ae T hT f,
      strongDecomposableOp_apply_ae (fun ω ↦ c • T ω) (hT.smul c) f] with _ h1 h2 h3
    rw [smul_apply, h1, Pi.smul_apply, h2, h3, smul_apply]

/-- Subtraction of strongly measurable decomposable operators corresponds to pointwise field
subtraction. -/
theorem strongDecomposableOp_sub {S T : Λ → H →L[ℂ] H}
    (hS : IsStronglyMeasurableOpField μ S) (hT : IsStronglyMeasurableOpField μ T) :
    strongDecomposableOp μ S hS - strongDecomposableOp μ T hT =
      strongDecomposableOp μ (fun ω ↦ S ω - T ω) (hS.sub hT) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (strongDecomposableOp μ T hT), strongDecomposableOp_smul,
    strongDecomposableOp_add]
  exact strongDecomposableOp_congr_ae _ _ (.of_forall fun _ ↦ by simp [sub_eq_add_neg])

/-- Multiplication of strongly measurable decomposable operators corresponds to pointwise field
composition. -/
theorem strongDecomposableOp_mul {T S : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) (hS : IsStronglyMeasurableOpField μ S) :
    strongDecomposableOp μ T hT * strongDecomposableOp μ S hS =
      strongDecomposableOp μ (fun ω ↦ T ω * S ω) (hT.mul hS) :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [strongDecomposableOp_apply_ae T hT (strongDecomposableOp μ S hS f),
      strongDecomposableOp_apply_ae S hS f,
      strongDecomposableOp_apply_ae (fun ω ↦ T ω * S ω) (hT.mul hS) f] with _ h1 h2 h3
    rw [mul_apply_eq_comp, h1, h2, h3, mul_apply_eq_comp]

/-- Natural-number powers of a strongly measurable decomposable operator correspond to pointwise
powers of the field. -/
theorem strongDecomposableOp_pow {T : Λ → H →L[ℂ] H} (hT : IsStronglyMeasurableOpField μ T)
    (n : ℕ) : (strongDecomposableOp μ T hT) ^ n =
      strongDecomposableOp μ (fun ω ↦ (T ω) ^ n) (hT.pow n) := by
  induction n with
  | zero =>
    rw [pow_zero]; exact (strongDecomposableOp_one (μ := μ) (H := H)).symm.trans
      (strongDecomposableOp_congr_ae _ _ (.of_forall fun _ ↦ by simp))
  | succ n ih =>
    rw [pow_succ, ih, strongDecomposableOp_mul]
    exact strongDecomposableOp_congr_ae _ _ (.of_forall fun _ ↦ (pow_succ _ _).symm)

/-- The strongly measurable decomposable operator of a scalar diagonal field equals
`diagonalisableOp`. -/
theorem strongDecomposableOp_diagonal_eq_diagonalisableOp {φ : Λ → ℂ} (hφ : MemLp φ ⊤ μ) :
    strongDecomposableOp μ (fun ω ↦ φ ω • (1 : H →L[ℂ] H))
      (isStronglyMeasurableOpField_diagonal hφ) = diagonalisableOp μ φ hφ := by
  rw [diagonalisableOp_def, ← strongDecomposableOp_eq_decomposableOp _ (memLp_top_smul_one hφ)]

/-- Almost-everywhere commuting strongly measurable operator fields induce commuting decomposable
operators. -/
lemma strongDecomposableOp_comm_of_ae {S T : Λ → H →L[ℂ] H}
    (hS : IsStronglyMeasurableOpField μ S) (hT : IsStronglyMeasurableOpField μ T)
    (hcomm : ∀ᵐ ω ∂μ, S ω * T ω = T ω * S ω) :
    strongDecomposableOp μ S hS * strongDecomposableOp μ T hT =
      strongDecomposableOp μ T hT * strongDecomposableOp μ S hS := by
  rw [strongDecomposableOp_mul, strongDecomposableOp_mul]
  exact strongDecomposableOp_congr_ae _ _ hcomm

/-- Upper bound for the operator norm of a strongly measurable decomposable operator by the
essential supremum of its fiber norms. -/
theorem norm_strongDecomposableOp_le [TopologicalSpace.SeparableSpace H] (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) :
    ‖strongDecomposableOp μ T hT‖ ≤ (eLpNorm (fun ω ↦ ‖T ω‖) ⊤ μ).toReal :=
  opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦
    norm_toLp_apply_le_of_ae_norm_le (hT.memLp_apply f) ENNReal.toReal_nonneg <|
      (ae_norm_le_toReal_eLpNorm_aux hT.memLp_top_norm).mono fun _ hω ↦ by
        rwa [Real.norm_of_nonneg (norm_nonneg _)] at hω

/-- **Operator-norm formula for strongly measurable decomposable operators**. -/
theorem norm_strongDecomposableOp [TopologicalSpace.SeparableSpace H] [SigmaFinite μ]
    (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T) :
    ‖strongDecomposableOp μ T hT‖ = (eLpNorm (fun ω ↦ ‖T ω‖) ⊤ μ).toReal := by
  refine le_antisymm (norm_strongDecomposableOp_le T hT)
    (toReal_eLpNorm_le_of_ae_norm_le_aux hT.memLp_top_norm.aestronglyMeasurable (norm_nonneg _) ?_)
  set M : ℝ := ‖strongDecomposableOp μ T hT‖
  obtain ⟨D, hDc, hDs, hDd, hDn⟩ := exists_countable_dense_closedBall H
  have : Countable D := hDc.to_subtype; have : Nonempty D := hDn.to_subtype
  have hpt : ∀ d : D, ∀ᵐ ω ∂μ, ‖T ω d.val‖ ≤ M := fun d ↦ by
    by_cases hd0 : d.val = 0
    · exact .of_forall fun _ ↦ by simp [hd0, M]
    · have hd_le : ‖d.val‖ ≤ 1 := by simpa using hDs d.property
      set g := ((hT.1 d.val).norm.aemeasurable).mk (fun ω ↦ ‖T ω d.val‖)
      have hgg : (fun ω ↦ ‖T ω d.val‖) =ᵐ[μ] g := ((hT.1 d.val).norm.aemeasurable).ae_eq_mk
      suffices h' : ∀ᵐ ω ∂μ, g ω ≤ M by filter_upwards [hgg, h'] with ω h1 h2; rwa [h1]
      rw [ae_iff]
      have hsub : {ω | ¬ g ω ≤ M} ⊆ ⋃ m : ℕ, {ω | M + (1 : ℝ) / ((m : ℝ) + 1) < g ω} :=
        fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, not_le] at hω
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
          exact Set.mem_iUnion.mpr ⟨m, show M + (1 : ℝ) / ((m : ℝ) + 1) < g ω by linarith⟩
      refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
      set ε : ℝ := (1 : ℝ) / ((m : ℝ) + 1); have hε : 0 < ε := by positivity
      have hE_m : MeasurableSet {ω | M + ε < g ω} :=
        measurableSet_lt measurable_const ((hT.1 d.val).norm.aemeasurable).measurable_mk
      by_contra hE_ne
      obtain ⟨F, hFm, hFE, hFp, hFlt⟩ :=
        Measure.exists_subset_measure_lt_top (μ := μ) hE_m (r := 0) (pos_iff_ne_zero.mpr hE_ne)
      set f : DirectIntegral μ H := indicatorConstLp 2 hFm hFlt.ne d.val
      have hf_pos : 0 < ‖f‖ := by
        rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
        exact mul_pos (norm_pos_iff.mpr hd0)
          (Real.rpow_pos_of_pos (ENNReal.toReal_pos hFp.ne' hFlt.ne) _)
      have hMε : 0 ≤ M + ε := by positivity
      have hle_ae : ∀ᵐ ω ∂μ, ‖(M + ε) • f ω‖ ≤ ‖(strongDecomposableOp μ T hT f) ω‖ := by
        filter_upwards [strongDecomposableOp_apply_ae T hT f,
          indicatorConstLp_coeFn (p := 2) (hs := hFm) (hμs := hFlt.ne) (c := d.val), hgg]
          with ω hTf hfω hgω
        rw [hTf, hfω]; by_cases hm : ω ∈ F
        · simp only [Set.indicator_of_mem hm, norm_smul, Real.norm_of_nonneg hMε]
          exact (mul_le_of_le_one_right hMε hd_le).trans (by rw [hgω]; exact (hFE hm).le)
        · simp [Set.indicator_of_notMem hm]
      have hnorm_ge : (M + ε) * ‖f‖ ≤ ‖strongDecomposableOp μ T hT f‖ := by
        have h1 := eLpNorm_mono_ae (p := 2) ((Lp.aestronglyMeasurable f).const_smul (M + ε)) hle_ae
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hMε] at h1
        have h3 := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMε] at h3; simpa [Lp.norm_def] using h3
      nlinarith [le_opNorm (strongDecomposableOp μ T hT) f]
  filter_upwards [ae_all_iff.mpr hpt] with ω hω
  rw [Real.norm_of_nonneg (norm_nonneg _), opNorm_eq_ciSup_of_dense_closedBall hDs hDd hDn (T ω)]
  exact ciSup_le hω

/-- Two strongly measurable operator fields induce the same decomposable operator if and only if
they agree almost everywhere. -/
theorem strongDecomposableOp_eq_iff [TopologicalSpace.SeparableSpace H] [SigmaFinite μ]
    {S T : Λ → H →L[ℂ] H} (hS : IsStronglyMeasurableOpField μ S)
    (hT : IsStronglyMeasurableOpField μ T) :
    strongDecomposableOp μ S hS = strongDecomposableOp μ T hT ↔ S =ᵐ[μ] T := by
  refine ⟨fun h ↦ ?_, strongDecomposableOp_congr_ae hS hT⟩
  have hsub : strongDecomposableOp μ (fun ω ↦ S ω - T ω) (hS.sub hT) = 0 := by
    rw [← strongDecomposableOp_sub hS hT, h, sub_self]
  have hnorm0 : (eLpNorm (fun ω ↦ ‖S ω - T ω‖) ⊤ μ).toReal = 0 := by
    rw [← norm_strongDecomposableOp (fun ω ↦ S ω - T ω) (hS.sub hT), hsub, norm_zero]
  have he0 : eLpNorm (fun ω ↦ ‖S ω - T ω‖) ⊤ μ = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hnorm0 |>.resolve_right
      (hS.sub hT).memLp_top_norm.eLpNorm_ne_top
  exact ((eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp he0).mono fun _ hω ↦
    sub_eq_zero.mp (norm_eq_zero.mp hω)
end StrongDecomposableDef

section StrongAdjointCho
variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The adjoint of a strongly measurable decomposable operator is the decomposable operator of the
pointwise adjoint field. -/
theorem adjoint_strongDecomposableOp [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {T : Λ → H →L[ℂ] H} (hT : IsStronglyMeasurableOpField μ T) :
    (strongDecomposableOp μ T hT).adjoint =
      strongDecomposableOp μ (fun ω ↦ (T ω).adjoint) hT.adjoint := by
  symm; rw [eq_adjoint_iff]; intro f g; rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [strongDecomposableOp_apply_ae (fun ω ↦ (T ω).adjoint) hT.adjoint f,
    strongDecomposableOp_apply_ae T hT g] with ω h1 h2; rw [h1, h2, adjoint_inner_left]

/-- A strongly measurable decomposable operator is normal if and only if its fibers are normal
almost everywhere. -/
theorem isStarNormal_strongDecomposableOp_iff [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [SigmaFinite μ] {T : Λ → H →L[ℂ] H} (hT : IsStronglyMeasurableOpField μ T) :
    IsStarNormal (strongDecomposableOp μ T hT) ↔ ∀ᵐ ω ∂μ, IsStarNormal (T ω) := by
  have hiff : IsStarNormal (strongDecomposableOp μ T hT) ↔
      (strongDecomposableOp μ T hT).adjoint * strongDecomposableOp μ T hT =
        strongDecomposableOp μ T hT * (strongDecomposableOp μ T hT).adjoint :=
    ⟨fun h ↦ h.star_comm_self, fun h ↦ ⟨h⟩⟩
  rw [hiff, adjoint_strongDecomposableOp, strongDecomposableOp_mul, strongDecomposableOp_mul,
    strongDecomposableOp_eq_iff]
  exact ⟨fun h ↦ h.mono fun _ hω ↦ ⟨hω⟩, fun h ↦ h.mono fun _ hω ↦ hω.star_comm_self⟩

/-- **Cho's numerical radius theorem for strongly measurable operator fields**. -/
theorem numericalRadius_strongDecomposableOp [TopologicalSpace.SeparableSpace H] [SigmaFinite μ]
    (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T) :
    (strongDecomposableOp μ T hT).numericalRadius =
      (eLpNorm (fun ω ↦ (T ω).numericalRadius) ⊤ μ).toReal := by
  set w : ℝ := (eLpNorm (fun ω ↦ (T ω).numericalRadius) ⊤ μ).toReal
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff ENNReal.toReal_nonneg]; intro f hf; rw [L2.inner_def]
    have hle : ∀ᵐ ω ∂μ, ‖⟪f ω, (strongDecomposableOp μ T hT f) ω⟫_ℂ‖ ≤ w * ‖f ω‖ ^ 2 := by
      filter_upwards [strongDecomposableOp_apply_ae T hT f,
        ae_norm_le_toReal_eLpNorm_aux hT.memLp_top_numericalRadius] with ω hTf hwω
      rw [hTf]; rw [Real.norm_of_nonneg (T ω).numericalRadius_nonneg] at hwω
      exact ((T ω).norm_inner_apply_self_le_numericalRadius (f ω)).trans
        (mul_le_mul_of_nonneg_right hwω (sq_nonneg _))
    have hnorm_int : ∫ ω, ‖f ω‖ ^ 2 ∂μ = 1 := by
      have hre : RCLike.re ⟪f, f⟫_ℂ = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
        rw [L2.inner_def, ← integral_re (L2.integrable_inner f f)]
        exact integral_congr_ae (.of_forall fun ω ↦ by
          change RCLike.re ⟪f ω, f ω⟫_ℂ = ‖f ω‖ ^ 2; rw [inner_self_eq_norm_sq])
      rw [← hre, inner_self_eq_norm_sq, hf, one_pow]
    calc ‖∫ ω, ⟪f ω, (strongDecomposableOp μ T hT f) ω⟫_ℂ ∂μ‖
        ≤ ∫ ω, ‖⟪f ω, (strongDecomposableOp μ T hT f) ω⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, w * ‖f ω‖ ^ 2 ∂μ := integral_mono_ae
          (L2.integrable_inner f (strongDecomposableOp μ T hT f)).norm
          (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp
            (Lp.memLp f)).const_mul w) hle
      _ = w := by rw [integral_const_mul, hnorm_int, mul_one]
  · set W : ℝ := (strongDecomposableOp μ T hT).numericalRadius
    refine toReal_eLpNorm_le_of_ae_norm_le_aux hT.memLp_top_numericalRadius.aestronglyMeasurable
      (strongDecomposableOp μ T hT).numericalRadius_nonneg ?_
    by_cases hsub : Subsingleton H
    · exact .of_forall fun ω ↦ by
        rw [(T ω).numericalRadius_eq_zero_of_subsingleton, norm_zero]
        exact (strongDecomposableOp μ T hT).numericalRadius_nonneg
    · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨D, hDc, hDs, hDd, hDn⟩ := exists_countable_dense_sphere H
      have : Countable D := hDc.to_subtype; have : Nonempty D := hDn.to_subtype
      obtain ⟨Q, hQ_count, hQ_dense⟩ := TopologicalSpace.exists_countable_dense ℂ
      have hpt : ∀ d : D, ∀ᵐ ω ∂μ, ‖⟪d.val, T ω d.val⟫_ℂ‖ ≤ W := fun d ↦ by
        have hd_norm : ‖d.val‖ = 1 := by simpa using hDs d.property
        have hφ_m : AEStronglyMeasurable (fun ω ↦ ⟪d.val, T ω d.val⟫_ℂ) μ :=
          (continuous_const.inner continuous_id).comp_aestronglyMeasurable (hT.1 d.val)
        set φ' := hφ_m.mk (fun ω ↦ ⟪d.val, T ω d.val⟫_ℂ)
        have hφφ' : (fun ω ↦ ⟪d.val, T ω d.val⟫_ℂ) =ᵐ[μ] φ' := hφ_m.ae_eq_mk
        suffices h' : ∀ᵐ ω ∂μ, ‖φ' ω‖ ≤ W by filter_upwards [hφφ', h'] with ω h1 h2; rwa [h1]
        rw [ae_iff]
        have hsub' : {ω | ¬ ‖φ' ω‖ ≤ W} ⊆ ⋃ q ∈ Q, ⋃ m : ℕ,
            if W + 2 * ((1 : ℝ) / ((m : ℝ) + 1)) < ‖q‖ then
              {ω | ‖φ' ω - q‖ < (1 : ℝ) / ((m : ℝ) + 1)} else ∅ := fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, not_le] at hω
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < (‖φ' ω‖ - W) / 3 by linarith)
          set ε : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
          obtain ⟨q, hqQ, hdist⟩ := Metric.mem_closure_iff.mp (hQ_dense (φ' ω)) ε (by positivity)
          rw [dist_eq_norm] at hdist
          have hq_lb : W + 2 * ε < ‖q‖ := by linarith [norm_sub_norm_le (φ' ω) q]
          simp only [Set.mem_iUnion, exists_prop]
          exact ⟨q, hqQ, m, by rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_lb h]; exact hdist⟩
        refine measure_mono_null hsub' ((measure_biUnion_null_iff hQ_count).mpr fun q _ ↦
          measure_iUnion_null fun m ↦ ?_)
        set ε : ℝ := (1 : ℝ) / ((m : ℝ) + 1); have hε : 0 < ε := by positivity
        by_cases hq_lb : W + 2 * ε < ‖q‖
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_lb h]
          have hE_m : MeasurableSet {ω | ‖φ' ω - q‖ < ε} :=
            ((continuous_norm.comp (continuous_id.sub continuous_const)).comp_stronglyMeasurable
              hφ_m.stronglyMeasurable_mk).measurable measurableSet_Iio
          by_contra hE_ne
          obtain ⟨F, hFm, hFE, hFp, hFlt⟩ :=
            Measure.exists_subset_measure_lt_top (μ := μ) hE_m (r := 0) (pos_iff_ne_zero.mpr hE_ne)
          set f : DirectIntegral μ H := indicatorConstLp 2 hFm hFlt.ne d.val
          have hf_sq : ‖f‖ ^ 2 = μ.real F := by
            rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
            simp [hd_norm, Measure.real, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
          have hμFp : 0 < μ.real F := ENNReal.toReal_pos hFp.ne' hFlt.ne
          have hae_F : (fun ω ↦ ⟪d.val, (strongDecomposableOp μ T hT f) ω⟫_ℂ) =ᵐ[μ.restrict F]
              fun ω ↦ ⟪d.val, T ω d.val⟫_ℂ := by
            filter_upwards [ae_restrict_of_ae (strongDecomposableOp_apply_ae T hT f),
              ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (hs := hFm)
                (hμs := hFlt.ne) (c := d.val)), ae_restrict_mem hFm] with ω hTf hfω hmem
            rw [hTf, hfω, Set.indicator_of_mem hmem]
          have hinner_eq : ⟪f, strongDecomposableOp μ T hT f⟫_ℂ =
              ∫ ω in F, ⟪d.val, T ω d.val⟫_ℂ ∂μ := by
            rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]; exact integral_congr_ae hae_F
          have hint_T : IntegrableOn (fun ω ↦ ⟪d.val, T ω d.val⟫_ℂ) F μ :=
            ((integrableOn_Lp_of_measure_ne_top (strongDecomposableOp μ T hT f)
              fact_one_le_two_ennreal.elim hFlt.ne).const_inner (𝕜 := ℂ) d.val).congr hae_F
          have hball_ae : ∀ᵐ ω ∂(μ.restrict F), ‖⟪d.val, T ω d.val⟫_ℂ - q‖ < ε := by
            filter_upwards [ae_restrict_of_ae hφφ', ae_restrict_mem hFm] with ω h1 h2
            rw [h1]; exact hFE h2
          have hdiff : ‖(∫ ω in F, ⟪d.val, T ω d.val⟫_ℂ ∂μ) - μ.real F • q‖ ≤ μ.real F * ε := by
            rw [← setIntegral_const q, ← integral_sub hint_T (integrableOn_const (hs := hFlt.ne))]
            exact (norm_integral_le_integral_norm _).trans <|
              (integral_mono_ae (hint_T.sub (integrableOn_const (hs := hFlt.ne))).norm
                (integrableOn_const (hs := hFlt.ne))
                (hball_ae.mono fun _ hω ↦ hω.le)).trans_eq (by rw [setIntegral_const, smul_eq_mul])
          have htri := norm_sub_norm_le (μ.real F • q) (∫ ω in F, ⟪d.val, T ω d.val⟫_ℂ ∂μ)
          rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hμFp.le] at htri
          have hupper : ‖⟪f, strongDecomposableOp μ T hT f⟫_ℂ‖ ≤ W * μ.real F := by
            simpa [hf_sq] using
              (strongDecomposableOp μ T hT).norm_inner_apply_self_le_numericalRadius f
          rw [hinner_eq] at hupper; nlinarith
        · simp [hq_lb]
      filter_upwards [ae_all_iff.mpr hpt] with ω hω
      rw [Real.norm_of_nonneg (T ω).numericalRadius_nonneg,
        numericalRadius_eq_ciSup_of_dense_sphere hDs hDd hDn (T ω)]
      exact ciSup_le hω
end StrongAdjointCho

section StrongReducingFiberwise
variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}

/-- Every measurable-subset indicator projection commutes with every strongly measurable
decomposable operator. -/
theorem commute_decomposableIndicatorProj_strongDecomposableOp [NormedAddCommGroup H]
    [NormedSpace ℂ H] {E : Set Λ} (hE : MeasurableSet E) (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) :
    Commute (decomposableIndicatorProj μ hE) (strongDecomposableOp μ T hT) := by
  rw [Commute, SemiconjBy, decomposableIndicatorProj_def,
    ← strongDecomposableOp_diagonal_eq_diagonalisableOp (memLp_top_indicator_one hE)]
  exact strongDecomposableOp_comm_of_ae _ hT (.of_forall fun _ ↦ by simp)

/-- `decomposableSubspace μ hE` is invariant under every strongly measurable decomposable
operator. -/
lemma strongDecomposableOp_mem_decomposableSubspace [NormedAddCommGroup H] [NormedSpace ℂ H]
    {E : Set Λ} (hE : MeasurableSet E) (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) {f : DirectIntegral μ H}
    (hf : f ∈ decomposableSubspace μ hE) :
    strongDecomposableOp μ T hT f ∈ decomposableSubspace μ hE := by
  rw [mem_decomposableSubspace_iff] at hf ⊢
  simpa [mul_apply, hf] using congrArg (fun A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H ↦ A f)
    (commute_decomposableIndicatorProj_strongDecomposableOp hE T hT).eq

/-- `decomposableSubspace μ hE` reduces every strongly measurable decomposable operator. -/
theorem isReducing_decomposableSubspace_strongDecomposableOp [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {E : Set Λ} (hE : MeasurableSet E) (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) :
    (decomposableSubspace μ hE).IsReducing
      (strongDecomposableOp μ T hT : Module.End ℂ (DirectIntegral μ H)) := by
  rw [Submodule.isReducing_iff, orthogonal_decomposableSubspace_eq_ker hE]
  refine ⟨(Module.End.mem_invtSubmodule _).mpr fun _ hf ↦
    strongDecomposableOp_mem_decomposableSubspace hE T hT hf,
    (Module.End.mem_invtSubmodule _).mpr fun g hg ↦ ?_⟩
  simp only [Submodule.mem_comap, LinearMap.mem_ker, coe_coe] at hg ⊢
  simpa [mul_apply, hg] using congrArg (fun A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H ↦ A g)
    (commute_decomposableIndicatorProj_strongDecomposableOp hE T hT).eq

variable (μ) in
/-- Restriction of `strongDecomposableOp μ T hT` to `decomposableSubspace μ hE`. -/
noncomputable def strongDecomposableOpRestrict [NormedAddCommGroup H] [NormedSpace ℂ H]
    {E : Set Λ} (hE : MeasurableSet E) (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) :
    decomposableSubspace μ (H := H) hE →L[ℂ] decomposableSubspace μ (H := H) hE :=
  (strongDecomposableOp μ T hT).restrict
    (fun _ hf ↦ strongDecomposableOp_mem_decomposableSubspace hE T hT hf)

/-- Definitional unfolding of `strongDecomposableOpRestrict` as a subspace restriction of
`strongDecomposableOp`. -/
theorem strongDecomposableOpRestrict_def [NormedAddCommGroup H] [NormedSpace ℂ H]
    {E : Set Λ} (hE : MeasurableSet E) (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) :
    strongDecomposableOpRestrict μ hE T hT =
      (strongDecomposableOp μ T hT).restrict
        (fun _ hf ↦ strongDecomposableOp_mem_decomposableSubspace hE T hT hf) := rfl

/-- Evaluating `strongDecomposableOpRestrict` agrees with `strongDecomposableOp` in the ambient
direct integral. -/
@[simp] theorem coe_strongDecomposableOpRestrict_apply [NormedAddCommGroup H] [NormedSpace ℂ H]
    {E : Set Λ} (hE : MeasurableSet E) (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) (f : decomposableSubspace μ (H := H) hE) :
    (strongDecomposableOpRestrict μ hE T hT f : DirectIntegral μ H) =
      strongDecomposableOp μ T hT f := rfl

/-- `strongDecomposableOpRestrict` is unitarily equivalent via `decomposableSubspaceEquiv` to the
strongly measurable decomposable operator over the restricted measure `μ.restrict E`. -/
lemma strongDecomposableOpRestrict_eq_conj [NormedAddCommGroup H] [NormedSpace ℂ H]
    {E : Set Λ} (hE : MeasurableSet E) (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) :
    strongDecomposableOpRestrict μ hE T hT =
      ((decomposableSubspaceEquiv μ (H := H) hE).symm :
        DirectIntegral (μ.restrict E) H →L[ℂ] decomposableSubspace μ (H := H) hE) ∘L
        strongDecomposableOp (μ.restrict E) T (hT.restrict E) ∘L
        (decomposableSubspaceEquiv μ (H := H) hE :
          decomposableSubspace μ (H := H) hE →L[ℂ] DirectIntegral (μ.restrict E) H) :=
  ContinuousLinearMap.ext fun f ↦ (decomposableSubspaceEquiv μ hE).injective <| by
    simp only [comp_apply, LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.apply_symm_apply]
    refine Lp.ext ?_
    filter_upwards [decomposableSubspaceEquiv_apply_ae hE
        (strongDecomposableOpRestrict μ hE T hT f),
      ae_restrict_of_ae (strongDecomposableOp_apply_ae T hT f.val),
      strongDecomposableOp_apply_ae T (hT.restrict E) (decomposableSubspaceEquiv μ hE f),
      decomposableSubspaceEquiv_apply_ae hE f] with ω h1 h2 h3 h4
    rw [h1]; change (strongDecomposableOp μ T hT f.val) ω = _; rw [h2, h3, h4]

/-- The operator norm of `strongDecomposableOpRestrict` equals the essential supremum of fiber
norms over `E`. -/
theorem norm_strongDecomposableOpRestrict [NormedAddCommGroup H] [NormedSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] [SigmaFinite μ] {E : Set Λ} (hE : MeasurableSet E)
    (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T) :
    ‖strongDecomposableOpRestrict μ hE T hT‖ =
      (eLpNorm (fun ω ↦ ‖T ω‖) ⊤ (μ.restrict E)).toReal := by
  rw [strongDecomposableOpRestrict_eq_conj hE T hT, norm_linearIsometryEquiv_conj,
    norm_strongDecomposableOp T (hT.restrict E)]

/-- The numerical radius of `strongDecomposableOpRestrict` equals the essential supremum of fiber
numerical radii over `E`. -/
theorem numericalRadius_strongDecomposableOpRestrict [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] [SigmaFinite μ]
    {E : Set Λ} (hE : MeasurableSet E) (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) :
    (strongDecomposableOpRestrict μ hE T hT).numericalRadius =
      (eLpNorm (fun ω ↦ (T ω).numericalRadius) ⊤ (μ.restrict E)).toReal := by
  rw [strongDecomposableOpRestrict_eq_conj hE T hT, numericalRadius_linearIsometryEquiv_conj,
    numericalRadius_strongDecomposableOp T (hT.restrict E)]

/-- If the essential suprema of fiber numerical radius and fiber norm agree on every measurable
subset `E`, then `(T ω).numericalRadius = ‖T ω‖` holds almost everywhere. -/
theorem ae_numericalRadius_eq_norm_of_restrict_essSup_eq [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H]
    {T : Λ → H →L[ℂ] H} (hT : IsStronglyMeasurableOpField μ T)
    (h : ∀ (E : Set Λ), MeasurableSet E →
      (eLpNorm (fun ω ↦ (T ω).numericalRadius) ⊤ (μ.restrict E)).toReal =
        (eLpNorm (fun ω ↦ ‖T ω‖) ⊤ (μ.restrict E)).toReal) :
    ∀ᵐ ω ∂μ, (T ω).numericalRadius = ‖T ω‖ := by
  set n' := hT.aemeasurable_norm.mk (fun ω ↦ ‖T ω‖)
  set w' := hT.aemeasurable_numericalRadius.mk (fun ω ↦ (T ω).numericalRadius)
  have hnn' : (fun ω ↦ ‖T ω‖) =ᵐ[μ] n' := hT.aemeasurable_norm.ae_eq_mk
  have hww' : (fun ω ↦ (T ω).numericalRadius) =ᵐ[μ] w' := hT.aemeasurable_numericalRadius.ae_eq_mk
  suffices hnull : μ {ω | w' ω < n' ω} = 0 by
    have hae' : ∀ᵐ ω ∂μ, ¬ w' ω < n' ω := by rw [ae_iff]; simpa using hnull
    filter_upwards [hnn', hww', hae'] with ω h1 h2 h3
    rw [← h1, ← h2] at h3; exact le_antisymm (T ω).numericalRadius_le_opNorm (not_lt.mp h3)
  have hsub : {ω | w' ω < n' ω} ⊆ ⋃ k : ℕ, {ω | w' ω + (1 : ℝ) / ((k : ℝ) + 1) < n' ω} :=
    fun ω hω ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
      Set.mem_iUnion.mpr ⟨k, show w' ω + (1 : ℝ) / ((k : ℝ) + 1) < n' ω by linarith⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  set δ : ℝ := (1 : ℝ) / ((k : ℝ) + 1); set E : Set Λ := {ω | w' ω + δ < n' ω}
  have hE_m : MeasurableSet E := measurableSet_lt
    (hT.aemeasurable_numericalRadius.measurable_mk.add measurable_const)
    hT.aemeasurable_norm.measurable_mk
  by_contra hE_ne; have hEq := h E hE_m
  set N : ℝ := (eLpNorm (fun ω ↦ ‖T ω‖) ⊤ (μ.restrict E)).toReal
  have hae_lt : ∀ᵐ ω ∂(μ.restrict E), (T ω).numericalRadius + δ < N := by
    filter_upwards [ae_restrict_mem hE_m, ae_restrict_of_ae hnn', ae_restrict_of_ae hww',
      ae_norm_le_toReal_eLpNorm_aux (hT.restrict E).memLp_top_norm] with ω hmem h1 h2 hN
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hN; rw [h2]; exact lt_of_lt_of_le hmem (h1 ▸ hN)
  have : (ae (μ.restrict E)).NeBot := ae_neBot.mpr (by simpa using hE_ne)
  obtain ⟨ω₀, hω₀⟩ := hae_lt.exists
  have hle : (eLpNorm (fun ω ↦ (T ω).numericalRadius) ⊤ (μ.restrict E)).toReal ≤ N - δ :=
    toReal_eLpNorm_le_of_ae_norm_le_aux
      (hT.restrict E).memLp_top_numericalRadius.aestronglyMeasurable
      (by linarith [(T ω₀).numericalRadius_nonneg])
      (hae_lt.mono fun _ hω ↦ by rw [Real.norm_of_nonneg (T _).numericalRadius_nonneg]; linarith)
  have hδ : 0 < δ := by positivity
  linarith

/-- If `strongDecomposableOp μ T hT` is completely normaloid, its fibers are normaloid a.e. -/
theorem IsCompletelyNormaloid.ae_isNormaloid_strongDecomposableOp [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [SigmaFinite μ]
    {T : Λ → H →L[ℂ] H} {hT : IsStronglyMeasurableOpField μ T}
    (hCN : (strongDecomposableOp μ T hT).IsCompletelyNormaloid) :
    ∀ᵐ ω ∂μ, (T ω).IsNormaloid :=
  (ae_numericalRadius_eq_norm_of_restrict_essSup_eq hT fun E hE ↦ by
    rw [← numericalRadius_strongDecomposableOpRestrict hE T hT,
      ← norm_strongDecomposableOpRestrict hE T hT]
    exact (isNormaloid_iff_numericalRadius_eq_norm _).mp <|
      hCN (decomposableSubspace μ hE) (isClosed_decomposableSubspace hE)
        (isReducing_decomposableSubspace_strongDecomposableOp hE T hT)).mono fun _ hω ↦
    (isNormaloid_iff_numericalRadius_eq_norm _).mpr hω
end StrongReducingFiberwise

/-! ### Part 3: Separation Witness (`IsDecomposableOperator ⊂ IsStrongDecomposableOperator`) -/

section SeparationWitness
private lemma norm_exp_I_nat_mul_real (n : ℕ) (t : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (n : ℂ) * (t : ℂ) = (((n : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The unitary diagonal phase-shift field on `ℓ²(ℕ)` sending `(x_n)_n` to `(e^{i n t} x_n)_n`. -/
noncomputable def phaseShiftField (t : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * x n,
        memℓp_gen <| ((lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
          fun n ↦ by rw [norm_mul, norm_exp_I_nat_mul_real, one_mul]⟩
      map_add' := fun x y ↦ by
        ext n; change Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * (x n + y n) =
          Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * x n +
            Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * y n
        rw [mul_add]
      map_smul' := fun c x ↦ by
        ext n; change Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * (c * x n) =
          c * (Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * x n)
        rw [mul_left_comm] }
    1 fun x ↦ by
      rw [one_mul]; have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      change ‖(⟨fun n ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * x n, _⟩ :
        lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ ‖x‖
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      refine le_of_eq (congrArg (fun r : ℝ ↦ r ^ (1 / (2 : ℝ≥0∞).toReal)) (tsum_congr fun n ↦ ?_))
      change ‖Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * x n‖ ^ (2 : ℝ≥0∞).toReal = _
      rw [norm_mul, norm_exp_I_nat_mul_real, one_mul]

/-- Coordinate-wise evaluation of `phaseShiftField t` on `ℓ²(ℕ)`. -/
@[simp, grind =] theorem phaseShiftField_apply_coord (t : ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (phaseShiftField t x) n = Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * x n := rfl

/-- Action of `phaseShiftField t` on the `n`-th standard basis vector of `ℓ²(ℕ)`. -/
lemma phaseShiftField_single (t : ℝ) (n : ℕ) (c : ℂ) :
    phaseShiftField t (lp.single 2 n c) =
      Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) • lp.single 2 n c := by
  ext m
  change Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n c m =
    Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n c m
  by_cases h : m = n
  · subst h; rfl
  · simp [lp.single_apply, Pi.single_eq_of_ne h]

/-- `phaseShiftField` is strongly operator-measurable and essentially bounded on `[0, 1]`. -/
theorem isStronglyMeasurableOpField_phaseShiftField :
    IsStronglyMeasurableOpField (volume.restrict (Set.Icc (0 : ℝ) 1)) phaseShiftField := by
  refine ⟨fun x ↦ ?_, ⟨1, .of_forall fun t ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _⟩⟩
  let g : ℕ → ℝ → lp (fun _ : ℕ ↦ ℂ) 2 := fun N t ↦
    ∑ n ∈ Finset.range N, Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) • lp.single 2 n (x n)
  have hg_meas : ∀ N : ℕ, AEStronglyMeasurable (g N) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun N ↦ by
      rw [show g N = ∑ n ∈ Finset.range N,
          fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) • lp.single 2 n (x n) from
        funext fun t ↦ by simp [g]]
      exact Finset.aestronglyMeasurable_sum _ fun n _ ↦
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
          continuous_const).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas (.of_forall fun t ↦ ?_)
  exact (((phaseShiftField t).continuous.tendsto x).comp
    (lp.hasSum_single (p := 2) (by simp) x).tendsto_sum_nat).congr fun N ↦ by
      simp only [Function.comp_def, g, map_sum, phaseShiftField_single]

private lemma exists_nat_one_le_norm_exp_sub {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) (hne : t₁ ≠ t₂) :
    ∃ n : ℕ, 1 ≤ ‖Complex.exp (Complex.I * (n : ℂ) * (t₁ : ℂ)) -
      Complex.exp (Complex.I * (n : ℂ) * (t₂ : ℂ))‖ := by
  set θ : ℝ := |t₁ - t₂|; have hθ_pos : 0 < θ := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hθ_le : θ ≤ 1 := abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
  set n : ℕ := ⌊Real.pi / θ⌋₊
  have hn_ub : (n : ℝ) * θ ≤ Real.pi :=
    (le_div_iff₀ hθ_pos).mp (Nat.floor_le (div_nonneg Real.pi_pos.le hθ_pos.le))
  have hn_lb : Real.pi / 2 ≤ (n : ℝ) * θ := by
    have h2 : Real.pi < ((n : ℝ) + 1) * θ := (div_lt_iff₀ hθ_pos).mp (Nat.lt_floor_add_one _)
    linarith [Real.pi_gt_three]
  have hcos : Real.cos ((n : ℝ) * (t₁ - t₂)) ≤ 0 := by
    rw [show Real.cos ((n : ℝ) * (t₁ - t₂)) = Real.cos ((n : ℝ) * θ) by
      rw [show (n : ℝ) * θ = |(n : ℝ) * (t₁ - t₂)| by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)], Real.cos_abs]]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hn_lb (by linarith [Real.pi_pos])
  refine ⟨n, ?_⟩
  have hfact : Complex.exp (Complex.I * (n : ℂ) * (t₁ : ℂ)) -
      Complex.exp (Complex.I * (n : ℂ) * (t₂ : ℂ)) =
      Complex.exp (Complex.I * (n : ℂ) * (t₂ : ℂ)) *
        (Complex.exp ((((n : ℝ) * (t₁ - t₂) : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfact, norm_mul, norm_exp_I_nat_mul_real, one_mul]
  have habs := Complex.abs_re_le_norm
    (Complex.exp ((((n : ℝ) * (t₁ - t₂) : ℝ) : ℂ) * Complex.I) - 1)
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re] at habs
  linarith [neg_le_abs (Real.cos ((n : ℝ) * (t₁ - t₂)) - 1)]

/-- `phaseShiftField` fails to be operator-norm measurable (`MemLp · ⊤`) on `[0, 1]`. -/
theorem not_memLp_top_phaseShiftField :
    ¬ MemLp phaseShiftField ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  intro hmem
  obtain ⟨S, hS_sep, hS_ae⟩ := hmem.aestronglyMeasurable.isSeparable_ae_range
  let A : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | phaseShiftField t ∈ S}
  have hA_uncount : ¬ A.Countable := fun hcount ↦ by
    have hdiff_zero : volume (Set.Icc (0 : ℝ) 1 \ A) = 0 := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hS_ae
      rwa [show Set.Icc (0 : ℝ) 1 \ A = {t | phaseShiftField t ∉ S} ∩ Set.Icc (0 : ℝ) 1 by
        ext t; simp [A]; tauto]
    have hIcc_le : volume (Set.Icc (0 : ℝ) 1) ≤ volume A + volume (Set.Icc (0 : ℝ) 1 \ A) :=
      (measure_mono fun t ht ↦ by by_cases h : t ∈ A; exacts [Or.inl h, Or.inr ⟨ht, h⟩]).trans
        (measure_union_le _ _)
    rw [hcount.measure_zero volume, hdiff_zero, add_zero, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one] at hIcc_le
    exact not_le_of_gt zero_lt_one hIcc_le
  have : TopologicalSpace.SeparableSpace S := hS_sep.separableSpace
  have hA_count : Countable A :=
    countable_of_pairwise_dist_ge (f := fun t : A ↦ (⟨phaseShiftField t.val, t.property.2⟩ : S))
      (r := 1) zero_lt_one fun t₁ t₂ hne ↦ by
        obtain ⟨n, hn⟩ :=
            exists_nat_one_le_norm_exp_sub t₁.property.1 t₂.property.1 (fun h ↦ hne (Subtype.ext h))
        change 1 ≤ dist (phaseShiftField t₁.val) (phaseShiftField t₂.val); rw [dist_eq_norm]
        have hle := (phaseShiftField t₁.val -
            phaseShiftField t₂.val).le_opNorm (lp.single 2 n (1 : ℂ))
        have hsn : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)‖ = 1 := by
          rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
        rw [hsn, mul_one, sub_apply, phaseShiftField_single, phaseShiftField_single, ← sub_smul,
          norm_smul, hsn, mul_one] at hle
        exact hn.trans hle
  exact hA_uncount (Set.countable_coe_iff.mp hA_count)

private lemma separableSpace_lp_nat_complex :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := by
  let S : Set (lp (fun _ : ℕ ↦ ℂ) 2) := Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)
  have hcl_sep : TopologicalSpace.IsSeparable
      ((Submodule.span ℂ S).topologicalClosure : Set (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    ((Set.countable_range _).isSeparable.span).closure
  have htop : (Submodule.span ℂ S).topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro x _
    refine mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by simp) x).tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Submodule.sum_mem _ fun n _ ↦ ?_)
    have heq : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (x n) = x n • lp.single 2 n (1 : ℂ) := by
      ext m; change lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (x n) m =
        x n * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) m
      by_cases h : m = n
      · subst h; simp [lp.single_apply]
      · simp [lp.single_apply, Pi.single_eq_of_ne h]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  rw [htop] at hcl_sep; obtain ⟨D, hDc, hDd⟩ := hcl_sep
  exact ⟨⟨D, hDc, dense_iff_closure_eq.mpr (Set.univ_subset_iff.mp hDd)⟩⟩

/-- Strict inclusion witness: `IsDecomposableOperator ⊂ IsStrongDecomposableOperator`. -/
theorem exists_isStrongDecomposableOperator_not_isDecomposableOperator :
    ∃ A : DirectIntegral (volume.restrict (Set.Icc (0 : ℝ) 1)) (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
        DirectIntegral (volume.restrict (Set.Icc (0 : ℝ) 1)) (lp (fun _ : ℕ ↦ ℂ) 2),
      IsStrongDecomposableOperator (volume.restrict (Set.Icc (0 : ℝ) 1)) A ∧
        ¬ IsDecomposableOperator (volume.restrict (Set.Icc (0 : ℝ) 1)) A := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := separableSpace_lp_nat_complex
  refine ⟨strongDecomposableOp (volume.restrict (Set.Icc (0 : ℝ) 1)) phaseShiftField
      isStronglyMeasurableOpField_phaseShiftField,
    isStrongDecomposableOperator_strongDecomposableOp _ _, ?_⟩
  rintro ⟨T, hT, hEq⟩
  rw [← strongDecomposableOp_eq_decomposableOp T hT, strongDecomposableOp_eq_iff] at hEq
  exact not_memLp_top_phaseShiftField (hT.ae_eq hEq.symm)
end SeparationWitness

end ContinuousLinearMap

end
