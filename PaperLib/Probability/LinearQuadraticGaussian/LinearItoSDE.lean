module

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Vector Multi-Brownian Itô Processes, Linear SDEs, and $L^2$ Grönwall Uniqueness

This module develops vector-valued (`EuclideanSpace ℝ n`) $L^2$ multi-Brownian Itô processes and
the stability and uniqueness theory of time-inhomogeneous affine-linear stochastic differential
equations driven by a finite family of filtered Brownian motions `(W k)_{k : ι}` on an arbitrary
filtered probability space `(Ω, mΩ, ℱ, P)`:
$$dX_t = \bigl(A(t)\,X_t + b_t\bigr)\,dt
  + \sum_{k \in \iota} \bigl(C_k(t)\,X_t + \sigma_{k,t}\bigr)\,dW^{(k)}_t, \qquad X_0 = \xi_0.$$

1. **Vector regularity bridges and `IsVectorMultiItoProcess`**:
   Equivalences between vector-valued (`EuclideanSpace ℝ n`) and coordinatewise strong
   measurability, strong predictability, almost-sure path continuity, $L^2$ integrability, and
   `BrownianIntegrable` integrands; the general vector $L^2$ multi-Brownian Itô process predicate
   `ProbabilityTheory.IsVectorMultiItoProcess`, projections, and linear superposition (`add`,
   `smul`, `sub`).
2. **Affine-linear SDE solutions (`IsLinearItoSDESolution`) and superposition**:
   Strong $L^2$ solution predicate `ProbabilityTheory.IsLinearItoSDESolution`, its equivalence with
   `IsVectorMultiItoProcess`, regularity projections, and linear superposition (`add`, `smul`,
   `sub`).
3. **Vector $L^2$ Grönwall stability, Doob maximal bounds, and pathwise uniqueness**:
   Pointwise second-moment Grönwall bound (`IsLinearItoSDESolution.integral_norm_sq_le_exp`),
   running-supremum $L^2$ bound (`IsLinearItoSDESolution.integral_sq_sSup_norm_le`), two-solution
   $L^2$ stability (`IsLinearItoSDESolution.integral_norm_sq_sub_le`,
   `IsLinearItoSDESolution.integral_sq_sSup_norm_sub_le`), and pathwise uniqueness up to
   indistinguishability (`IsLinearItoSDESolution.indist`) for locally bounded `(A, C)` without
   requiring cross-orthogonality of the driving Brownian channels.

Global strong existence via Picard iteration (`linearItoSDE`) is established in
`PaperLib.Probability.LinearQuadraticGaussian.Picard`, and cross-moment, $C^1$-quadratic, and
Lyapunov–Itô second-moment equations are proved in
`PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment`.

## Main declarations

- `ProbabilityTheory.stronglyMeasurable_euclidean_iff`,
  `ProbabilityTheory.isStronglyPredictable_euclidean_iff`,
  `ProbabilityTheory.ae_continuous_euclidean_iff`,
  `ProbabilityTheory.memLp_two_euclidean_iff`,
  `ProbabilityTheory.integral_norm_sq_euclidean_eq`,
  `ProbabilityTheory.forall_brownianIntegrable_ofLp_iff`
- `ProbabilityTheory.IsVectorMultiItoProcess`,
  `ProbabilityTheory.isVectorMultiItoProcess_def`,
  `ProbabilityTheory.isVectorMultiItoProcess_iff`,
  `ProbabilityTheory.IsVectorMultiItoProcess.add`,
  `ProbabilityTheory.IsVectorMultiItoProcess.smul`,
  `ProbabilityTheory.IsVectorMultiItoProcess.sub`
- `ProbabilityTheory.IsLinearItoSDESolution`,
  `ProbabilityTheory.isLinearItoSDESolution_def`,
  `ProbabilityTheory.isLinearItoSDESolution_iff`,
  `ProbabilityTheory.isLinearItoSDESolution_iff_isVectorMultiItoProcess`,
  `ProbabilityTheory.IsLinearItoSDESolution.add`,
  `ProbabilityTheory.IsLinearItoSDESolution.smul`,
  `ProbabilityTheory.IsLinearItoSDESolution.sub`
- `ProbabilityTheory.IsLinearItoSDESolution.integral_norm_sq_le_exp`,
  `ProbabilityTheory.IsLinearItoSDESolution.memLp_sSup_norm_Icc`,
  `ProbabilityTheory.IsLinearItoSDESolution.integral_sq_sSup_norm_le`,
  `ProbabilityTheory.IsLinearItoSDESolution.integral_norm_sq_sub_le`,
  `ProbabilityTheory.IsLinearItoSDESolution.integral_sq_sSup_norm_sub_le`,
  `ProbabilityTheory.IsLinearItoSDESolution.indist`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ### 1. Coordinate–Vector Regularity Bridges and the `IsLinearItoSDESolution` Carrier -/

section VectorProcessFoundations

variable {α Ω n : Type*}

/-- Strong measurability of a map into `EuclideanSpace ℝ n` is equivalent to coordinatewise strong
measurability. -/
theorem stronglyMeasurable_euclidean_iff [Finite n] {mα : MeasurableSpace α}
    {f : α → EuclideanSpace ℝ n} :
    StronglyMeasurable[mα] f ↔ ∀ i : n, StronglyMeasurable[mα] (fun x ↦ (f x).ofLp i) := by
  constructor
  · intro hf i
    exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : n ↦ ℝ)).comp_stronglyMeasurable
      hf
  · intro hf
    let _ : MeasurableSpace α := mα
    have hpi : StronglyMeasurable[mα] (fun x i ↦ (f x).ofLp i) :=
      (Measurable.of_eval fun i ↦ (hf i).measurable).stronglyMeasurable
    simpa only [WithLp.toLp_ofLp] using
      (PiLp.continuous_toLp 2 fun _ : n ↦ ℝ).comp_stronglyMeasurable hpi

/-- Strong predictability of an `EuclideanSpace ℝ n`-valued process is equivalent to coordinatewise
strong predictability. -/
theorem isStronglyPredictable_euclidean_iff [Finite n] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    IsStronglyPredictable ℱ X ↔
      ∀ i : n, IsStronglyPredictable ℱ (fun t ω ↦ (X t ω).ofLp i) :=
  stronglyMeasurable_euclidean_iff (mα := ℱ.predictable) (f := Function.uncurry X)

/-- Almost-sure path continuity of an `EuclideanSpace ℝ n`-valued process is equivalent to
coordinatewise almost-sure path continuity. -/
theorem ae_continuous_euclidean_iff [Countable n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ↔
      ∀ i : n, ∀ᵐ ω ∂P, Continuous (fun t ↦ (X t ω).ofLp i) := by
  rw [← ae_all_iff]
  refine eventually_congr (.of_forall fun ω ↦ ⟨fun hc i ↦ ?_, fun hc ↦ ?_⟩)
  · exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : n ↦ ℝ)).comp hc
  · have hpi : Continuous (fun t i ↦ (X t ω).ofLp i) := continuous_pi hc
    have hcomp := (PiLp.continuous_toLp 2 fun _ : n ↦ ℝ).comp hpi
    simpa only [Function.comp_def, WithLp.toLp_ofLp] using hcomp

/-- Membership in `L²(μ; EuclideanSpace ℝ n)` is equivalent to coordinatewise `L²(μ; ℝ)`
membership. -/
theorem memLp_two_euclidean_iff [Fintype n] {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → EuclideanSpace ℝ n} :
    MemLp f 2 μ ↔ ∀ i : n, MemLp (fun x ↦ (f x).ofLp i) 2 μ := by
  constructor
  · intro hf i
    have hm : AEStronglyMeasurable (fun x ↦ (f x).ofLp i) μ :=
      (((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 fun _ : n ↦ ℝ)).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    refine hf.norm.mono hm (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hsq : ((f x).ofLp i) ^ 2 ≤ ‖f x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun j : n ↦ ((f x).ofLp j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using
      Real.sqrt_le_sqrt hsq
  · intro hf
    have haesm : AEStronglyMeasurable f μ := by
      have hm : AEMeasurable (fun x i ↦ (f x).ofLp i) μ :=
        AEMeasurable.of_eval fun i ↦ (hf i).aestronglyMeasurable.aemeasurable
      have hcomp :=
        (PiLp.continuous_toLp 2 fun _ : n ↦ ℝ).comp_aestronglyMeasurable hm.aestronglyMeasurable
      simpa only [Function.comp_def, WithLp.toLp_ofLp] using hcomp
    refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
    have hrew : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ∑ i : n, ((f x).ofLp i) ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).integrable_sq

/-- Integral of the squared Euclidean norm equals the sum of coordinate second moments. -/
theorem integral_norm_sq_euclidean_eq [Fintype n] {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → EuclideanSpace ℝ n} (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ∑ i : n, ∫ x, ((f x).ofLp i) ^ 2 ∂μ := by
  have hc := memLp_two_euclidean_iff.mp hf
  have hrew : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ∑ i : n, ((f x).ofLp i) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦ (hc i).integrable_sq]

/-- Coordinatewise `BrownianIntegrable` for an `EuclideanSpace ℝ n`-valued process is equivalent to
vector strong predictability together with `L²((timeMeasure T).prod P)` integrability on every
finite horizon `T : ℝ≥0`. -/
theorem forall_brownianIntegrable_ofLp_iff [Fintype n] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (H t ω).ofLp i)) ↔
      IsStronglyPredictable ℱ H ∧
        ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
  rw [isStronglyPredictable_euclidean_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ (h i).isStronglyPredictable, fun T ↦ memLp_two_euclidean_iff.mpr fun i ↦ ?_⟩
    exact (h i).memLp_timeMeasure T
  · rintro ⟨hpred, hlp⟩ i
    refine ⟨hpred i, fun T ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    exact (memLp_two_euclidean_iff.mp (hlp T)) i

end VectorProcessFoundations

section VectorMultiItoProcess

variable {Ω n ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- `IsVectorMultiItoProcess ℱ W P hW X X₀ a b` states that the `EuclideanSpace ℝ n`-valued
process `X : ℝ≥0 → Ω → EuclideanSpace ℝ n` is an $L^2$ multi-Brownian Itô process with initial
value `X₀`, drift `a`, and channel-`k` diffusion `b k`:
$$dX_t = a_t\,dt + \sum_{k \in \iota} b_{k,t}\,dW^{(k)}_t, \qquad X_0 = X_0,$$
meaning that every coordinate `i : n` is a scalar `IsMultiItoProcess`. -/
def IsVectorMultiItoProcess (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (X₀ : Ω → EuclideanSpace ℝ n)
    (a : ℝ≥0 → Ω → EuclideanSpace ℝ n) (b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n) : Prop :=
  ∀ i : n, IsMultiItoProcess ℱ W P hW
    (fun t ω ↦ (X t ω).ofLp i)
    (fun ω ↦ (X₀ ω).ofLp i)
    (fun s ω ↦ (a s ω).ofLp i)
    (fun k s ω ↦ (b k s ω).ofLp i)

/-- Definitional unfolding of `IsVectorMultiItoProcess`. -/
theorem isVectorMultiItoProcess_def {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    IsVectorMultiItoProcess ℱ W P hW X X₀ a b =
      ∀ i : n, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ (X t ω).ofLp i)
        (fun ω ↦ (X₀ ω).ofLp i)
        (fun s ω ↦ (a s ω).ofLp i)
        (fun k s ω ↦ (b k s ω).ofLp i) := rfl

/-- Coordinatewise `IsMultiItoProcess` characterization of `IsVectorMultiItoProcess`. -/
@[simp, grind =]
theorem isVectorMultiItoProcess_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    IsVectorMultiItoProcess ℱ W P hW X X₀ a b ↔
      ∀ i : n, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ (X t ω).ofLp i)
        (fun ω ↦ (X₀ ω).ofLp i)
        (fun s ω ↦ (a s ω).ofLp i)
        (fun k s ω ↦ (b k s ω).ofLp i) := Iff.rfl

section VectorMultiItoProjections

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
  {X X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ X₀₁ X₀₂ : Ω → EuclideanSpace ℝ n}
  {a a₁ a₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b b₁ b₂ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}

/-- Coordinate `IsMultiItoProcess` projection of `IsVectorMultiItoProcess`. -/
theorem IsVectorMultiItoProcess.coord (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) (i : n) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ (X t ω).ofLp i)
      (fun ω ↦ (X₀ ω).ofLp i)
      (fun s ω ↦ (a s ω).ofLp i)
      (fun k s ω ↦ (b k s ω).ofLp i) :=
  hX i

/-- Initial condition `X₀` of a vector multi-Brownian Itô process is `ℱ 0`-strongly measurable. -/
theorem IsVectorMultiItoProcess.stronglyMeasurable_init [Finite n]
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) :
    StronglyMeasurable[ℱ 0] X₀ :=
  stronglyMeasurable_euclidean_iff.mpr fun i ↦ (hX i).stronglyMeasurable_init

/-- Initial condition `X₀` of a vector multi-Brownian Itô process belongs to `L²(P)`. -/
theorem IsVectorMultiItoProcess.memLp_init [Fintype n]
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) :
    MemLp X₀ 2 P :=
  memLp_two_euclidean_iff.mpr fun i ↦ (hX i).memLp_init

/-- Process `X` of a vector multi-Brownian Itô process is strongly predictable. -/
theorem IsVectorMultiItoProcess.isStronglyPredictable [Finite n]
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) :
    IsStronglyPredictable ℱ X :=
  isStronglyPredictable_euclidean_iff.mpr fun i ↦ (hX i).isStronglyPredictable_X

/-- Almost every sample path `t ↦ X t ω` is continuous in `EuclideanSpace ℝ n`. -/
theorem IsVectorMultiItoProcess.ae_continuous [Countable n]
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
  ae_continuous_euclidean_iff.mpr fun i ↦ (hX i).ae_continuous_X

/-- At every time `t : ℝ≥0`, `X t` belongs to `L²(P; EuclideanSpace ℝ n)`. -/
theorem IsVectorMultiItoProcess.memLp [Fintype n]
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) (t : ℝ≥0) :
    MemLp (X t) 2 P :=
  memLp_two_euclidean_iff.mpr fun i ↦ (hX i).memLp_X t

/-- At `t = 0`, `X 0 =ᵐ[P] X₀` in `EuclideanSpace ℝ n`. -/
theorem IsVectorMultiItoProcess.zero_ae_eq [Countable n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) :
    X 0 =ᵐ[P] X₀ := by
  filter_upwards [ae_all_iff.mpr fun i : n ↦ (hX i).zero_ae_eq hW_cont] with ω hω
  exact WithLp.ofLp_injective 2 (funext hω)

/-- On every compact horizon `T : ℝ≥0`, `Function.uncurry X` belongs to
`L²((timeMeasure T).prod P; EuclideanSpace ℝ n)`. -/
theorem IsVectorMultiItoProcess.memLp_timeMeasure [Fintype n] [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) :=
  memLp_two_euclidean_iff.mpr fun i ↦ (hX i).memLp_timeMeasure hW_cont T

/-- Every coordinate of a vector multi-Brownian Itô process is `BrownianIntegrable ℱ P`. -/
theorem IsVectorMultiItoProcess.brownianIntegrable_coord [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) (i : n) :
    BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i) :=
  (hX i).brownianIntegrable hW_cont

private lemma isMultiItoProcess_linearComb [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Y Z : ℝ≥0 → Ω → ℝ} {Y₀ Z₀ : Ω → ℝ} {aY aZ : ℝ≥0 → Ω → ℝ} {dY dZ : ι → ℝ≥0 → Ω → ℝ}
    (hY : IsMultiItoProcess ℱ W P hW Y Y₀ aY dY)
    (hZ : IsMultiItoProcess ℱ W P hW Z Z₀ aZ dZ) (α β : ℝ) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ α * Y t ω + β * Z t ω)
      (fun ω ↦ α * Y₀ ω + β * Z₀ ω)
      (fun s ω ↦ α * aY s ω + β * aZ s ω)
      (fun k s ω ↦ α * dY k s ω + β * dZ k s ω) := by
  rw [isMultiItoProcess_iff]
  refine ⟨(hY.stronglyMeasurable_init.const_mul α).add (hZ.stronglyMeasurable_init.const_mul β),
    (hY.memLp_init.const_mul α).add (hZ.memLp_init.const_mul β),
    (hY.isStronglyPredictable_X.const_mul α).add (hZ.isStronglyPredictable_X.const_mul β),
    ?_, fun t ↦ ((hY.memLp_X t).const_mul α).add ((hZ.memLp_X t).const_mul β),
    (hY.brownianIntegrable_drift.const_mul α).add (hZ.brownianIntegrable_drift.const_mul β),
    fun k ↦ ((hY.brownianIntegrable_diff k).const_mul α).add
      ((hZ.brownianIntegrable_diff k).const_mul β),
    fun t ↦ ?_⟩
  · filter_upwards [hY.ae_continuous_X, hZ.ae_continuous_X] with ω hcY hcZ
    exact (continuous_const.mul hcY).add (continuous_const.mul hcZ)
  · have haY_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ aY s ω) (Set.Ioc 0 t) nnvolume := by
      filter_upwards [((hY.brownianIntegrable_drift.memLp_timeMeasure t).integrable
        one_le_two).prod_left_ae] with ω hω
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
        Function.uncurry_apply_pair] using hω
    have haZ_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ aZ s ω) (Set.Ioc 0 t) nnvolume := by
      filter_upwards [((hZ.brownianIntegrable_drift.memLp_timeMeasure t).integrable
        one_le_two).prod_left_ae] with ω hω
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
        Function.uncurry_apply_pair] using hω
    have hito_lin (k : ι) :
        (hW k).itoIntegral (fun s ω ↦ α * dY k s ω + β * dZ k s ω) t =ᵐ[P]
          fun ω ↦ α * (hW k).itoIntegral (dY k) t ω + β * (hW k).itoIntegral (dZ k) t ω := by
      have hadd := ((hW k).itoIntegral_add_indist (hW_cont k)
        ((hY.brownianIntegrable_diff k).const_mul α)
        ((hZ.brownianIntegrable_diff k).const_mul β)).ae_eq_eval t
      have hmY := ((hW k).itoIntegral_const_mul_indist (hW_cont k)
        (hY.brownianIntegrable_diff k) α).ae_eq_eval t
      have hmZ := ((hW k).itoIntegral_const_mul_indist (hW_cont k)
        (hZ.brownianIntegrable_diff k) β).ae_eq_eval t
      filter_upwards [hadd, hmY, hmZ] with ω h1 h2 h3
      exact h1.trans (by simp only [Pi.add_apply, h2, h3])
    filter_upwards [hY.ae_eq t, hZ.ae_eq t, haY_int, haZ_int,
      ae_all_iff.mpr hito_lin] with ω hYt hZt hiY hiZ hito
    have hInt : ∫ s in Set.Ioc 0 t, (α * aY s ω + β * aZ s ω) ∂nnvolume =
        α * (∫ s in Set.Ioc 0 t, aY s ω ∂nnvolume) +
          β * (∫ s in Set.Ioc 0 t, aZ s ω ∂nnvolume) := by
      rw [integral_add (hiY.const_mul α) (hiZ.const_mul β),
        integral_const_mul, integral_const_mul]
    have hSum : (∑ k : ι, (hW k).itoIntegral (fun s ω' ↦ α * dY k s ω' + β * dZ k s ω') t ω) =
        α * (∑ k : ι, (hW k).itoIntegral (dY k) t ω) +
          β * (∑ k : ι, (hW k).itoIntegral (dZ k) t ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hito k
    rw [hYt, hZt, hInt, hSum]
    ring

/-- **Linear superposition (addition)** of vector multi-Brownian Itô processes. -/
theorem IsVectorMultiItoProcess.add [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (h₁ : IsVectorMultiItoProcess ℱ W P hW X₁ X₀₁ a₁ b₁)
    (h₂ : IsVectorMultiItoProcess ℱ W P hW X₂ X₀₂ a₂ b₂) :
    IsVectorMultiItoProcess ℱ W P hW (X₁ + X₂) (X₀₁ + X₀₂) (a₁ + a₂) (b₁ + b₂) := fun i ↦ by
  simpa only [one_mul, Pi.add_apply, WithLp.ofLp_add] using
    isMultiItoProcess_linearComb hW_cont (h₁ i) (h₂ i) 1 1

/-- **Linear superposition (scalar multiplication)** of a vector multi-Brownian Itô process. -/
theorem IsVectorMultiItoProcess.smul [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (h : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) (c : ℝ) :
    IsVectorMultiItoProcess ℱ W P hW (c • X) (c • X₀) (c • a) (fun k ↦ c • b k) := fun i ↦ by
  simpa only [zero_mul, add_zero, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul] using
    isMultiItoProcess_linearComb hW_cont (h i) (h i) c 0

/-- **Linear superposition (subtraction)** of vector multi-Brownian Itô processes. -/
theorem IsVectorMultiItoProcess.sub [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (h₁ : IsVectorMultiItoProcess ℱ W P hW X₁ X₀₁ a₁ b₁)
    (h₂ : IsVectorMultiItoProcess ℱ W P hW X₂ X₀₂ a₂ b₂) :
    IsVectorMultiItoProcess ℱ W P hW (X₁ - X₂) (X₀₁ - X₀₂) (a₁ - a₂) (b₁ - b₂) := fun i ↦ by
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, Pi.sub_apply, WithLp.ofLp_sub] using
    isMultiItoProcess_linearComb hW_cont (h₁ i) (h₂ i) 1 (-1)

end VectorMultiItoProjections

end VectorMultiItoProcess

section LinearSDEDefinition

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- `IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X` states that the `EuclideanSpace ℝ n`-valued
process `X : ℝ≥0 → Ω → EuclideanSpace ℝ n` is a strong $L^2$ solution of the time-inhomogeneous
linear (affine) multi-Brownian Itô stochastic differential equation
$$dX_t = \bigl(A(t)\,X_t + b_t\bigr)\,dt
  + \sum_{k \in \iota} \bigl(C_k(t)\,X_t + \sigma_{k,t}\bigr)\,dW^{(k)}_t, \qquad X_0 = X_0,$$
meaning that every coordinate $i \in n$ is an `IsMultiItoProcess` with initial value
$(X_0)_i$, drift $(A(s) X_s)_i + (b_s)_i$, and channel-$k$ diffusion
$(C_k(s) X_s)_i + (\sigma_{k,s})_i$. -/
def IsLinearItoSDESolution (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (A : ℝ≥0 → Matrix n n ℝ) (b : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (C : ι → ℝ≥0 → Matrix n n ℝ) (σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (X₀ : Ω → EuclideanSpace ℝ n) (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) : Prop :=
  ∀ i : n, IsMultiItoProcess ℱ W P hW
    (fun t ω ↦ (X t ω).ofLp i)
    (fun ω ↦ (X₀ ω).ofLp i)
    (fun s ω ↦ (A s *ᵥ (X s ω).ofLp) i + (b s ω).ofLp i)
    (fun k s ω ↦ (C k s *ᵥ (X s ω).ofLp) i + (σ k s ω).ofLp i)

/-- Definitional unfolding of `IsLinearItoSDESolution`. -/
theorem isLinearItoSDESolution_def {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {A : ℝ≥0 → Matrix n n ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X =
      ∀ i : n, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ (X t ω).ofLp i)
        (fun ω ↦ (X₀ ω).ofLp i)
        (fun s ω ↦ (A s *ᵥ (X s ω).ofLp) i + (b s ω).ofLp i)
        (fun k s ω ↦ (C k s *ᵥ (X s ω).ofLp) i + (σ k s ω).ofLp i) := rfl

/-- Coordinatewise `IsMultiItoProcess` characterization of `IsLinearItoSDESolution`. -/
@[simp, grind =]
theorem isLinearItoSDESolution_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {A : ℝ≥0 → Matrix n n ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X ↔
      ∀ i : n, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ (X t ω).ofLp i)
        (fun ω ↦ (X₀ ω).ofLp i)
        (fun s ω ↦ (A s *ᵥ (X s ω).ofLp) i + (b s ω).ofLp i)
        (fun k s ω ↦ (C k s *ᵥ (X s ω).ofLp) i + (σ k s ω).ofLp i) := Iff.rfl

/-- `IsLinearItoSDESolution` is equivalent to `IsVectorMultiItoProcess` with affine drift
`s, ω ↦ A(s) X_s(ω) + b_s(ω)` and channel-`k` diffusion `s, ω ↦ C_k(s) X_s(ω) + σ_{k,s}(ω)`. -/
theorem isLinearItoSDESolution_iff_isVectorMultiItoProcess
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {A : ℝ≥0 → Matrix n n ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X ↔
      IsVectorMultiItoProcess ℱ W P hW X X₀
        (fun s ω ↦ WithLp.toLp 2 (A s *ᵥ (X s ω).ofLp) + b s ω)
        (fun k s ω ↦ WithLp.toLp 2 (C k s *ᵥ (X s ω).ofLp) + σ k s ω) := Iff.rfl

section ProjectionsAndSuperposition

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
  {A : ℝ≥0 → Matrix n n ℝ} {b b₁ b₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
  {C : ι → ℝ≥0 → Matrix n n ℝ} {σ σ₁ σ₂ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
  {X₀ X₀₁ X₀₂ : Ω → EuclideanSpace ℝ n} {X X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}

/-- Every `IsLinearItoSDESolution` is an `IsVectorMultiItoProcess` with affine drift and
diffusion. -/
theorem IsLinearItoSDESolution.isVectorMultiItoProcess
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) :
    IsVectorMultiItoProcess ℱ W P hW X X₀
      (fun s ω ↦ WithLp.toLp 2 (A s *ᵥ (X s ω).ofLp) + b s ω)
      (fun k s ω ↦ WithLp.toLp 2 (C k s *ᵥ (X s ω).ofLp) + σ k s ω) :=
  hX

/-- Coordinate `IsMultiItoProcess` projection of `IsLinearItoSDESolution`. -/
theorem IsLinearItoSDESolution.coord (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X)
    (i : n) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ (X t ω).ofLp i)
      (fun ω ↦ (X₀ ω).ofLp i)
      (fun s ω ↦ (A s *ᵥ (X s ω).ofLp) i + (b s ω).ofLp i)
      (fun k s ω ↦ (C k s *ᵥ (X s ω).ofLp) i + (σ k s ω).ofLp i) :=
  hX i

/-- Initial condition `X₀` of a linear Itô SDE solution is `ℱ 0`-strongly measurable. -/
theorem IsLinearItoSDESolution.stronglyMeasurable_init
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) :
    StronglyMeasurable[ℱ 0] X₀ :=
  hX.isVectorMultiItoProcess.stronglyMeasurable_init

/-- Initial condition `X₀` of a linear Itô SDE solution belongs to `L²(P; EuclideanSpace ℝ n)`. -/
theorem IsLinearItoSDESolution.memLp_init
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) :
    MemLp X₀ 2 P :=
  hX.isVectorMultiItoProcess.memLp_init

/-- Solution process `X` is strongly predictable in `EuclideanSpace ℝ n`. -/
theorem IsLinearItoSDESolution.isStronglyPredictable
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) :
    IsStronglyPredictable ℱ X :=
  hX.isVectorMultiItoProcess.isStronglyPredictable

/-- Almost every sample path `t ↦ X t ω` is continuous in `EuclideanSpace ℝ n`. -/
theorem IsLinearItoSDESolution.ae_continuous
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
  hX.isVectorMultiItoProcess.ae_continuous

/-- At every time `t : ℝ≥0`, `X t` belongs to `L²(P; EuclideanSpace ℝ n)`. -/
theorem IsLinearItoSDESolution.memLp
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) (t : ℝ≥0) :
    MemLp (X t) 2 P :=
  hX.isVectorMultiItoProcess.memLp t

/-- At `t = 0`, `X 0 =ᵐ[P] X₀` in `EuclideanSpace ℝ n`. -/
theorem IsLinearItoSDESolution.zero_ae_eq
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) :
    X 0 =ᵐ[P] X₀ :=
  hX.isVectorMultiItoProcess.zero_ae_eq hW_cont

/-- On every compact horizon `T : ℝ≥0`, `Function.uncurry X` belongs to
`L²((timeMeasure T).prod P; EuclideanSpace ℝ n)`. -/
theorem IsLinearItoSDESolution.memLp_timeMeasure [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) :=
  hX.isVectorMultiItoProcess.memLp_timeMeasure hW_cont T

/-- Every coordinate of a linear Itô SDE solution is `BrownianIntegrable ℱ P`. -/
theorem IsLinearItoSDESolution.brownianIntegrable_coord [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) (i : n) :
    BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i) :=
  hX.isVectorMultiItoProcess.brownianIntegrable_coord hW_cont i

/-- **Superposition (addition)** of linear Itô SDE solutions. -/
theorem IsLinearItoSDESolution.add [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (h₁ : IsLinearItoSDESolution ℱ W P hW A b₁ C σ₁ X₀₁ X₁)
    (h₂ : IsLinearItoSDESolution ℱ W P hW A b₂ C σ₂ X₀₂ X₂) :
    IsLinearItoSDESolution ℱ W P hW A (b₁ + b₂) C (σ₁ + σ₂) (X₀₁ + X₀₂) (X₁ + X₂) := by
  rw [isLinearItoSDESolution_iff_isVectorMultiItoProcess]
  convert h₁.isVectorMultiItoProcess.add hW_cont h₂.isVectorMultiItoProcess using 1 <;>
    (ext; simp only [Pi.add_apply, WithLp.ofLp_add, Matrix.mulVec_add]; ring)

/-- **Superposition (scalar multiplication)** of a linear Itô SDE solution. -/
theorem IsLinearItoSDESolution.smul [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (h : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) (c : ℝ) :
    IsLinearItoSDESolution ℱ W P hW A (c • b) C (fun k ↦ c • σ k) (c • X₀) (c • X) := by
  rw [isLinearItoSDESolution_iff_isVectorMultiItoProcess]
  convert h.isVectorMultiItoProcess.smul hW_cont c using 1 <;>
    (ext; simp only [Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Matrix.mulVec_smul, smul_eq_mul, mul_add])

/-- **Superposition (subtraction)** of linear Itô SDE solutions: the difference `X₁ - X₂` solves
the linear SDE driven by `(b₁ - b₂, σ₁ - σ₂)` from `X₀₁ - X₀₂`. -/
theorem IsLinearItoSDESolution.sub [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (h₁ : IsLinearItoSDESolution ℱ W P hW A b₁ C σ₁ X₀₁ X₁)
    (h₂ : IsLinearItoSDESolution ℱ W P hW A b₂ C σ₂ X₀₂ X₂) :
    IsLinearItoSDESolution ℱ W P hW A (b₁ - b₂) C (σ₁ - σ₂) (X₀₁ - X₀₂) (X₁ - X₂) := by
  rw [isLinearItoSDESolution_iff_isVectorMultiItoProcess]
  convert h₁.isVectorMultiItoProcess.sub hW_cont h₂.isVectorMultiItoProcess using 1 <;>
    (ext; simp only [Pi.add_apply, Pi.sub_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
      Matrix.mulVec_sub]; ring)

end ProjectionsAndSuperposition

end LinearSDEDefinition

/-! ### 2. Vector $L^2$ Grönwall Stability, Maximal Bounds, and Pathwise Uniqueness -/

section GronwallAndUniqueness

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

private def frobSq (M : Matrix n n ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, (M i j) ^ 2

private lemma frobSq_nonneg (M : Matrix n n ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_sq_mulVec_le_frobSq (M : Matrix n n ℝ) (v : n → ℝ) :
    ∑ i : n, ((M *ᵥ v) i) ^ 2 ≤ frobSq M * ∑ j : n, (v j) ^ 2 := by
  calc ∑ i : n, ((M *ᵥ v) i) ^ 2
      = ∑ i : n, (∑ j : n, M i j * v j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : n, ((∑ j : n, (M i j) ^ 2) * ∑ j : n, (v j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v
    _ = frobSq M * ∑ j : n, (v j) ^ 2 := by rw [← Finset.sum_mul, frobSq]

private lemma sum_sq_affine_mulVec_le (M : Matrix n n ℝ) (v w : EuclideanSpace ℝ n) :
    ∑ i : n, ((M *ᵥ v.ofLp) i + w.ofLp i) ^ 2 ≤
      2 * frobSq M * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h1 : ∑ i : n, ((M *ᵥ v.ofLp) i + w.ofLp i) ^ 2 ≤
      2 * (∑ i : n, ((M *ᵥ v.ofLp) i) ^ 2) + 2 * ∑ i : n, (w.ofLp i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg ((M *ᵥ v.ofLp) i - w.ofLp i)]
  have hv : ∑ j : n, (v.ofLp j) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hw : ∑ i : n, (w.ofLp i) ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hm := sum_sq_mulVec_le_frobSq M v.ofLp
  rw [hv] at hm
  rw [hw] at h1
  nlinarith

private lemma exists_frobSq_bound_of_bddAbove {M : ℝ≥0 → Matrix n n ℝ} {T : ℝ≥0}
    (hbdd : ∀ i j : n, BddAbove ((fun s ↦ |M s i j|) '' Set.Icc 0 T)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ≤ T, frobSq (M s) ≤ K := by
  let B (i j : n) : ℝ := max 0 (sSup ((fun s ↦ |M s i j|) '' Set.Icc 0 T))
  refine ⟨∑ i : n, ∑ j : n, (B i j) ^ 2,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun s hs ↦ ?_⟩
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hle : |M s i j| ≤ B i j :=
    (le_csSup (hbdd i j) ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans (le_max_right _ _)
  rw [← sq_abs (M s i j)]
  exact pow_le_pow_left₀ (abs_nonneg _) hle 2

private lemma integral_timeMeasure_eq_intervalIntegral_nnreal {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s, f s ∂(timeMeasure T) = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← map_coe_timeMeasure T,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

private lemma continuousOn_integral_norm_sq_Icc
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) (T : ℝ≥0) :
    ContinuousOn (fun r : ℝ ↦ ∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P) (Set.Icc 0 (T : ℝ)) := by
  have hrew : (fun r : ℝ ↦ ∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P) =
      fun r : ℝ ↦ ∑ i : n, ∫ ω, ((X r.toNNReal ω).ofLp i) ^ 2 ∂P :=
    funext fun r ↦ integral_norm_sq_euclidean_eq (hX.memLp r.toNNReal)
  rw [hrew]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  let S (ω : Ω) : ℝ := sSup ((fun s ↦ |(X s ω).ofLp i|) '' Set.Icc 0 T)
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated
    (bound := fun ω ↦ (S ω) ^ 2)
    (fun r ↦ ((hX i).memLp_X r.val.toNNReal).integrable_sq.aestronglyMeasurable)
    (fun r ↦ ?_) ((hX i).memLp_sSup_abs_Icc hW_cont T).integrable_sq ?_
  · filter_upwards [(hX i).ae_continuous_X] with ω hω
    have hr_le : r.val.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.property.1]; exact r.property.2
    have hle : |(X r.val.toNNReal ω).ofLp i| ≤ S ω :=
      le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨r.val.toNNReal, ⟨zero_le, hr_le⟩, rfl⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs ((X r.val.toNNReal ω).ofLp i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  · filter_upwards [(hX i).ae_continuous_X] with ω hω
    exact (hω.comp (continuous_real_toNNReal.comp continuous_subtypeVal)).pow 2

private lemma affine_drift_diff_sq_bounds
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X)
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {T : ℝ≥0} {M_A M_C : ℝ}
    (hA_le : ∀ s ≤ T, ∑ i : n, ∑ j : n, (A s i j) ^ 2 ≤ M_A)
    (hC_le : ∀ s ≤ T, ∑ k : ι, ∑ i : n, ∑ j : n, (C k s i j) ^ 2 ≤ M_C)
    {s : ℝ≥0} (hsT : s ≤ T) :
    (∑ i : n, ∫ p, ((A p.1 *ᵥ (X p.1 p.2).ofLp) i + (b p.1 p.2).ofLp i) ^ 2
        ∂((timeMeasure s).prod P) ≤
      2 * M_A * (∫ p, ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) +
        2 * (∫ p, ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P))) ∧
    (∑ i : n, ∑ k : ι, ∫ p, ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2
        ∂((timeMeasure s).prod P) ≤
      2 * M_C * (∫ p, ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) +
        2 * ∑ k : ι, ∫ p, ‖σ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) := by
  have hb_lp := (forall_brownianIntegrable_ofLp_iff.mp hb).2
  have hσ_lp (k : ι) := (forall_brownianIntegrable_ofLp_iff.mp (hσ k)).2
  have hX_tm_s : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X p.1 p.2‖ ^ 2) ((timeMeasure s).prod P) :=
    (memLp_two_iff_integrable_sq_norm
      (hX.memLp_timeMeasure hW_cont s).aestronglyMeasurable).mp
        (hX.memLp_timeMeasure hW_cont s)
  have hb_tm_s : Integrable (fun p : ℝ≥0 × Ω ↦ ‖b p.1 p.2‖ ^ 2) ((timeMeasure s).prod P) :=
    (memLp_two_iff_integrable_sq_norm (hb_lp s).aestronglyMeasurable).mp (hb_lp s)
  have hb_tm_T : Integrable (fun p : ℝ≥0 × Ω ↦ ‖b p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) :=
    (memLp_two_iff_integrable_sq_norm (hb_lp T).aestronglyMeasurable).mp (hb_lp T)
  have hσ_tm_s (k : ι) :
      Integrable (fun p : ℝ≥0 × Ω ↦ ‖σ k p.1 p.2‖ ^ 2) ((timeMeasure s).prod P) :=
    (memLp_two_iff_integrable_sq_norm (hσ_lp k s).aestronglyMeasurable).mp (hσ_lp k s)
  have hσ_tm_T (k : ι) :
      Integrable (fun p : ℝ≥0 × Ω ↦ ‖σ k p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) :=
    (memLp_two_iff_integrable_sq_norm (hσ_lp k T).aestronglyMeasurable).mp (hσ_lp k T)
  have hle_ms : (timeMeasure s).prod P ≤ (timeMeasure T).prod P :=
    Measure.prod_mono (by
      rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
      exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl) le_rfl
  have hfst_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure s).prod P), p.1 ≤ T := by
    have hs_ae : ∀ᵐ u ∂(timeMeasure s), u ≤ T := by
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hu.2.trans hsT
    exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae
  refine ⟨?_, ?_⟩
  · have hsum_eq :
        ∑ i : n, ∫ p, ((A p.1 *ᵥ (X p.1 p.2).ofLp) i + (b p.1 p.2).ofLp i) ^ 2
            ∂((timeMeasure s).prod P) =
          ∫ p, ∑ i : n, ((A p.1 *ᵥ (X p.1 p.2).ofLp) i + (b p.1 p.2).ofLp i) ^ 2
            ∂((timeMeasure s).prod P) :=
      (integral_finsetSum Finset.univ fun i _ ↦
        ((hX i).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq).symm
    rw [hsum_eq]
    have hdom : Integrable (fun p : ℝ≥0 × Ω ↦
        2 * M_A * ‖X p.1 p.2‖ ^ 2 + 2 * ‖b p.1 p.2‖ ^ 2) ((timeMeasure s).prod P) :=
      (hX_tm_s.const_mul (2 * M_A)).add (hb_tm_s.const_mul 2)
    have hae : ∀ᵐ p ∂((timeMeasure s).prod P),
        ∑ i : n, ((A p.1 *ᵥ (X p.1 p.2).ofLp) i + (b p.1 p.2).ofLp i) ^ 2 ≤
          2 * M_A * ‖X p.1 p.2‖ ^ 2 + 2 * ‖b p.1 p.2‖ ^ 2 := by
      filter_upwards [hfst_ae] with p hp
      refine (sum_sq_affine_mulVec_le (A p.1) (X p.1 p.2) (b p.1 p.2)).trans ?_
      have hAu : frobSq (A p.1) ≤ M_A := hA_le p.1 hp
      nlinarith [sq_nonneg ‖X p.1 p.2‖]
    calc ∫ p, (∑ i : n, ((A p.1 *ᵥ (X p.1 p.2).ofLp) i + (b p.1 p.2).ofLp i) ^ 2)
            ∂((timeMeasure s).prod P)
        ≤ ∫ p, (2 * M_A * ‖X p.1 p.2‖ ^ 2 + 2 * ‖b p.1 p.2‖ ^ 2) ∂((timeMeasure s).prod P) :=
          integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦
            ((hX i).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq) hdom hae
      _ = 2 * M_A * (∫ p, ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) +
            2 * (∫ p, ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) := by
          rw [integral_add (hX_tm_s.const_mul _) (hb_tm_s.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * M_A * (∫ p, ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) +
            2 * (∫ p, ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) := by
          have hb_mono := integral_mono_measure hle_ms (.of_forall fun _ ↦ sq_nonneg _) hb_tm_T
          linarith
  · rw [Finset.sum_comm]
    have hk_eq (k : ι) :
        ∑ i : n, ∫ p, ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2
            ∂((timeMeasure s).prod P) =
          ∫ p, ∑ i : n, ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2
            ∂((timeMeasure s).prod P) :=
      (integral_finsetSum Finset.univ fun i _ ↦
        (((hX i).brownianIntegrable_diff k).memLp_timeMeasure s).integrable_sq).symm
    simp_rw [hk_eq]
    have hinner_eq :
        (∑ k : ι, ∫ p, ∑ i : n, ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2
          ∂((timeMeasure s).prod P)) =
        ∫ p, (∑ k : ι, ∑ i : n, ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2)
          ∂((timeMeasure s).prod P) :=
      (integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
        (((hX i).brownianIntegrable_diff k).memLp_timeMeasure s).integrable_sq).symm
    rw [hinner_eq]
    have hdom : Integrable (fun p : ℝ≥0 × Ω ↦
        2 * M_C * ‖X p.1 p.2‖ ^ 2 + 2 * ∑ k : ι, ‖σ k p.1 p.2‖ ^ 2)
        ((timeMeasure s).prod P) :=
      (hX_tm_s.const_mul (2 * M_C)).add
        ((integrable_finsetSum Finset.univ fun k _ ↦ hσ_tm_s k).const_mul 2)
    have hae : ∀ᵐ p ∂((timeMeasure s).prod P),
        (∑ k : ι, ∑ i : n, ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2) ≤
          2 * M_C * ‖X p.1 p.2‖ ^ 2 + 2 * ∑ k : ι, ‖σ k p.1 p.2‖ ^ 2 := by
      filter_upwards [hfst_ae] with p hp
      calc ∑ k : ι, ∑ i : n, ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2
          ≤ ∑ k : ι, (2 * frobSq (C k p.1) * ‖X p.1 p.2‖ ^ 2 + 2 * ‖σ k p.1 p.2‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦
              sum_sq_affine_mulVec_le (C k p.1) (X p.1 p.2) (σ k p.1 p.2)
        _ = 2 * (∑ k : ι, frobSq (C k p.1)) * ‖X p.1 p.2‖ ^ 2 +
              2 * ∑ k : ι, ‖σ k p.1 p.2‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1; simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ 2 * M_C * ‖X p.1 p.2‖ ^ 2 + 2 * ∑ k : ι, ‖σ k p.1 p.2‖ ^ 2 := by
            have hCu : ∑ k : ι, frobSq (C k p.1) ≤ M_C := hC_le p.1 hp
            nlinarith [sq_nonneg ‖X p.1 p.2‖]
    calc ∫ p, (∑ k : ι, ∑ i : n,
            ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2)
            ∂((timeMeasure s).prod P)
        ≤ ∫ p, (2 * M_C * ‖X p.1 p.2‖ ^ 2 + 2 * ∑ k : ι, ‖σ k p.1 p.2‖ ^ 2)
            ∂((timeMeasure s).prod P) :=
          integral_mono_ae (integrable_finsetSum Finset.univ fun k _ ↦
            integrable_finsetSum Finset.univ fun i _ ↦
              (((hX i).brownianIntegrable_diff k).memLp_timeMeasure s).integrable_sq) hdom hae
      _ = 2 * M_C * (∫ p, ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) +
            2 * ∑ k : ι, ∫ p, ‖σ k p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
          rw [integral_add (hX_tm_s.const_mul _)
              ((integrable_finsetSum Finset.univ fun k _ ↦ hσ_tm_s k).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_finsetSum Finset.univ fun k _ ↦ hσ_tm_s k]
      _ ≤ 2 * M_C * (∫ p, ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) +
            2 * ∑ k : ι, ∫ p, ‖σ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦
              integral_mono_measure hle_ms (.of_forall fun _ ↦ sq_nonneg _) (hσ_tm_T k))
            zero_le_two) _

/-- **Pointwise $L^2$ Grönwall stability bound** for a linear multi-Brownian Itô SDE solution:
if $\sum_{i,j} A_{ij}(s)^2 \le M_A$ and $\sum_{k \in \iota} \sum_{i,j} C_{k,ij}(s)^2 \le M_C$ on
$[0, T]$, then for every $t \le T$,
$$\mathbb{E}[\|X_t\|^2] \le \left(3\,\mathbb{E}[\|X_0\|^2]
  + 6 T \int_{(0, T] \times \Omega} \|b_s\|^2
  + 6 |\iota| \sum_{k \in \iota} \int_{(0, T] \times \Omega} \|\sigma_{k,s}\|^2\right)
  e^{(6 T M_A + 6 |\iota| M_C) t}.$$ -/
theorem IsLinearItoSDESolution.integral_norm_sq_le_exp
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X)
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {T : ℝ≥0} {M_A M_C : ℝ} (hMA : 0 ≤ M_A) (hMC : 0 ≤ M_C)
    (hA_le : ∀ s ≤ T, ∑ i : n, ∑ j : n, (A s i j) ^ 2 ≤ M_A)
    (hC_le : ∀ s ≤ T, ∑ k : ι, ∑ i : n, ∑ j : n, (C k s i j) ^ 2 ≤ M_C)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
      (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
        6 * (T : ℝ) * (∫ p, ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
        6 * (Fintype.card ι : ℝ) *
          ∑ k : ι, ∫ p, ‖σ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) *
        Real.exp ((6 * (T : ℝ) * M_A + 6 * (Fintype.card ι : ℝ) * M_C) * (t : ℝ)) := by
  let K : ℝ := 6 * (T : ℝ) * M_A + 6 * (Fintype.card ι : ℝ) * M_C
  have hK_nn : 0 ≤ K := by positivity
  let φ (r : ℝ) : ℝ := ∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P
  let c₀ : ℝ := 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
    6 * (T : ℝ) * (∫ p, ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
    6 * (Fintype.card ι : ℝ) * ∑ k : ι, ∫ p, ‖σ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (T : ℝ)) :=
    continuousOn_integral_norm_sq_Icc hW_cont hX T
  have hφ_ineq : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ c₀ + K * ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr
    let s : ℝ≥0 := r.toNNReal
    have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1
    have hsT : s ≤ T := by rw [← NNReal.coe_le_coe, hs_coe]; exact hr.2
    have hX_tm_s : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X p.1 p.2‖ ^ 2) ((timeMeasure s).prod P) :=
      (memLp_two_iff_integrable_sq_norm
        (hX.memLp_timeMeasure hW_cont s).aestronglyMeasurable).mp
          (hX.memLp_timeMeasure hW_cont s)
    obtain ⟨hdr_bound, hdiff_bound⟩ :=
      affine_drift_diff_sq_bounds hW_cont hX hb hσ hA_le hC_le hsT
    have hsum_coord :
        φ r ≤ 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
          3 * (T : ℝ) * (∑ i : n, ∫ p,
            ((A p.1 *ᵥ (X p.1 p.2).ofLp) i + (b p.1 p.2).ofLp i) ^ 2
              ∂((timeMeasure s).prod P)) +
          3 * (Fintype.card ι : ℝ) * (∑ i : n, ∑ k : ι, ∫ p,
            ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2
              ∂((timeMeasure s).prod P)) := by
      change ∫ ω, ‖X s ω‖ ^ 2 ∂P ≤ _
      rw [integral_norm_sq_euclidean_eq (hX.memLp s),
        integral_norm_sq_euclidean_eq hX.memLp_init]
      calc ∑ i : n, ∫ ω, ((X s ω).ofLp i) ^ 2 ∂P
          ≤ ∑ i : n, (3 * (∫ ω, ((X₀ ω).ofLp i) ^ 2 ∂P) +
              3 * (s : ℝ) * (∫ p, ((A p.1 *ᵥ (X p.1 p.2).ofLp) i + (b p.1 p.2).ofLp i) ^ 2
                ∂((timeMeasure s).prod P)) +
              3 * (Fintype.card ι : ℝ) * ∑ k : ι, ∫ p,
                ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2
                  ∂((timeMeasure s).prod P)) :=
            Finset.sum_le_sum fun i _ ↦ (hX i).integral_sq_le_of_le hW_cont le_rfl
        _ = 3 * (∑ i : n, ∫ ω, ((X₀ ω).ofLp i) ^ 2 ∂P) +
              3 * (s : ℝ) * (∑ i : n, ∫ p,
                ((A p.1 *ᵥ (X p.1 p.2).ofLp) i + (b p.1 p.2).ofLp i) ^ 2
                  ∂((timeMeasure s).prod P)) +
              3 * (Fintype.card ι : ℝ) * (∑ i : n, ∑ k : ι, ∫ p,
                ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2
                  ∂((timeMeasure s).prod P)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ _ := by
            have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
            have hnn : 0 ≤ ∑ i : n, ∫ p,
                ((A p.1 *ᵥ (X p.1 p.2).ofLp) i + (b p.1 p.2).ofLp i) ^ 2
                  ∂((timeMeasure s).prod P) :=
              Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
            nlinarith
    have hX_fub : ∫ p, ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) = ∫ u in (0 : ℝ)..r, φ u := by
      rw [integral_prod _ hX_tm_s, integral_timeMeasure_eq_intervalIntegral_nnreal s, hs_coe]
    rw [hX_fub] at hdr_bound hdiff_bound
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    dsimp only [c₀, K]
    nlinarith [T.coe_nonneg]
  have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simpa only [φ, Real.toNNReal_coe, sub_zero, c₀, K] using
    TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc hK_nn
      ((ae_restrict_mem measurableSet_Icc).mono hφ_ineq) ht_mem (hφ_ineq (t : ℝ) ht_mem)

/-- Running compact-horizon supremum `ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)` of a vector
multi-Brownian Itô process belongs to `L²(P)`. -/
theorem IsVectorMultiItoProcess.memLp_sSup_norm_Icc
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)) 2 P := by
  let S_vec (ω : Ω) : ℝ := sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)
  let S_coord (i : n) (ω : Ω) : ℝ := sSup ((fun s ↦ |(X s ω).ofLp i|) '' Set.Icc 0 T)
  have hdom_lp : MemLp (fun ω ↦ ∑ i : n, S_coord i ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hX i).memLp_sSup_abs_Icc hW_cont T
  have haesm : AEStronglyMeasurable S_vec P := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
    let _ : Countable D := hDc.to_subtype
    have hX_meas (s : ℝ≥0) : Measurable (fun ω ↦ ‖X s ω‖) :=
      ((hX.isStronglyPredictable.stronglyAdapted s).mono (ℱ.le s)).norm.measurable
    have hsup_meas : Measurable (fun ω ↦ ⨆ d : D, ENNReal.ofReal ‖X d.val.val ω‖) :=
      Measurable.iSup fun d : D ↦ (hX_meas d.val.val).ennreal_ofReal
    refine (hsup_meas.ennreal_toReal.aestronglyMeasurable).congr ?_
    filter_upwards [hX.ae_continuous] with ω hω
    have hcont : Continuous (fun s : Set.Icc (0 : ℝ≥0) T ↦ ‖X s.val ω‖) :=
      hω.norm.comp continuous_subtypeVal
    have hbdd : BddAbove ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hω.norm).bddAbove
    have hS_nn : 0 ≤ S_vec ω :=
      (norm_nonneg (X 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    have hfin : (⨆ d : D, ENNReal.ofReal ‖X d.val.val ω‖) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (iSup_le fun d ↦
        ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨d.val.val, d.val.property, rfl⟩))
        ENNReal.ofReal_lt_top)
    have heq_enn : ENNReal.ofReal (S_vec ω) = ⨆ d : D, ENNReal.ofReal ‖X d.val.val ω‖ := by
      refine le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_)
        (iSup_le fun d ↦
          ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨d.val.val, d.val.property, rfl⟩))
      refine csSup_le ⟨‖X 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
        (hcont.continuousAt (x := ⟨t, ht⟩)) ε hε
      obtain ⟨d, hdist, hdD⟩ := Metric.dense_iff.mp hDd ⟨t, ht⟩ δ hδ
      have hlt : dist ‖X d.val ω‖ ‖X t ω‖ < ε := hclose (Metric.mem_ball.mp hdist)
      rw [Real.dist_eq] at hlt
      have hle_sup : ‖X d.val ω‖ ≤ (⨆ x : D, ENNReal.ofReal ‖X x.val.val ω‖).toReal := by
        rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
        exact le_iSup (fun x : D ↦ ENNReal.ofReal ‖X x.val.val ω‖) ⟨d, hdD⟩
      linarith [(abs_lt.mp hlt).1]
    rw [← heq_enn, ENNReal.toReal_ofReal hS_nn]
  refine hdom_lp.mono haesm ?_
  filter_upwards [hX.ae_continuous, ae_all_iff.mpr fun i : n ↦ (hX i).ae_continuous_X]
    with ω hω hωi
  have hnn_vec : 0 ≤ S_vec ω :=
    (norm_nonneg (X 0 ω)).trans
      (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hnn_sum : 0 ≤ ∑ i : n, S_coord i ω :=
    Finset.sum_nonneg fun i _ ↦ (abs_nonneg ((X 0 ω).ofLp i)).trans
      (le_csSup (isCompact_Icc.image (hωi i).abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  rw [Real.norm_of_nonneg hnn_vec, Real.norm_of_nonneg hnn_sum]
  refine csSup_le ⟨‖X 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  have hnorm_le_l1 : ‖X s ω‖ ≤ ∑ i : n, |(X s ω).ofLp i| := by
    have hsq : ‖X s ω‖ ^ 2 ≤ (∑ i : n, |(X s ω).ofLp i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : n, ‖(X s ω).ofLp i‖ ^ 2
          = ∑ i : n, |(X s ω).ofLp i| ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs]
        _ ≤ (∑ i : n, |(X s ω).ofLp i|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    simpa only [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] using Real.sqrt_le_sqrt hsq
  exact hnorm_le_l1.trans (Finset.sum_le_sum fun i _ ↦
    le_csSup (isCompact_Icc.image (hωi i).abs).bddAbove ⟨s, hs, rfl⟩)

/-- Running compact-horizon supremum `ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)` of a linear
Itô SDE solution belongs to `L²(P)`. -/
theorem IsLinearItoSDESolution.memLp_sSup_norm_Icc
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)) 2 P :=
  hX.isVectorMultiItoProcess.memLp_sSup_norm_Icc hW_cont T

/-- **Maximal $L^2$ Grönwall stability bound** for a linear multi-Brownian Itô SDE solution on
`[0, T]`: bounds $\mathbb{E}[\sup_{s \in [0, T]} \|X_s\|^2]$ in terms of
$\mathbb{E}[\|X_0\|^2]$ and the $L^2((0, T] \times \Omega)$ norms of $b$ and $\sigma$. -/
theorem IsLinearItoSDESolution.integral_sq_sSup_norm_le
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X)
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {T : ℝ≥0} {M_A M_C : ℝ} (hMA : 0 ≤ M_A) (hMC : 0 ≤ M_C)
    (hA_le : ∀ s ≤ T, ∑ i : n, ∑ j : n, (A s i j) ^ 2 ≤ M_A)
    (hC_le : ∀ s ≤ T, ∑ k : ι, ∑ i : n, ∑ j : n, (C k s i j) ^ 2 ≤ M_C) :
    let K : ℝ := 6 * (T : ℝ) * M_A + 6 * (Fintype.card ι : ℝ) * M_C
    let M : ℝ := 6 * (T : ℝ) * M_A + 24 * (Fintype.card ι : ℝ) * M_C
    ∫ ω, (sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
        6 * (T : ℝ) * (∫ p, ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
        24 * (Fintype.card ι : ℝ) *
          ∑ k : ι, ∫ p, ‖σ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) *
        (1 + M * (T : ℝ) * Real.exp (K * (T : ℝ))) := by
  intro K M
  let S_vec (ω : Ω) : ℝ := sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)
  let S_coord (i : n) (ω : Ω) : ℝ := sSup ((fun s ↦ |(X s ω).ofLp i|) '' Set.Icc 0 T)
  have hpw_le : ∀ᵐ ω ∂P, (S_vec ω) ^ 2 ≤ ∑ i : n, (S_coord i ω) ^ 2 := by
    filter_upwards [hX.ae_continuous, ae_all_iff.mpr fun i : n ↦ (hX i).ae_continuous_X]
      with ω hω hωi
    have hnn : 0 ≤ ∑ i : n, (S_coord i ω) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsup_le : S_vec ω ≤ Real.sqrt (∑ i : n, (S_coord i ω) ^ 2) := by
      refine csSup_le ⟨‖X 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      change ‖X s ω‖ ≤ _
      rw [← Real.sqrt_sq (norm_nonneg (X s ω)), EuclideanSpace.norm_sq_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (le_csSup (isCompact_Icc.image (hωi i).abs).bddAbove ⟨s, hs, rfl⟩) 2
    have hnn_vec : 0 ≤ S_vec ω :=
      (norm_nonneg (X 0 ω)).trans
        (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    exact (pow_le_pow_left₀ hnn_vec hsup_le 2).trans_eq (Real.sq_sqrt hnn)
  have h1 : ∫ ω, (S_vec ω) ^ 2 ∂P ≤ ∑ i : n, ∫ ω, (S_coord i ω) ^ 2 ∂P := by
    calc ∫ ω, (S_vec ω) ^ 2 ∂P
        ≤ ∫ ω, (∑ i : n, (S_coord i ω) ^ 2) ∂P :=
          integral_mono_ae (hX.memLp_sSup_norm_Icc hW_cont T).integrable_sq
            (integrable_finsetSum Finset.univ fun i _ ↦
              ((hX i).memLp_sSup_abs_Icc hW_cont T).integrable_sq) hpw_le
      _ = ∑ i : n, ∫ ω, (S_coord i ω) ^ 2 ∂P :=
          integral_finsetSum Finset.univ fun i _ ↦
            ((hX i).memLp_sSup_abs_Icc hW_cont T).integrable_sq
  have h2 : ∑ i : n, ∫ ω, (S_coord i ω) ^ 2 ∂P ≤
      3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
        3 * (T : ℝ) * (∑ i : n, ∫ p,
          ((A p.1 *ᵥ (X p.1 p.2).ofLp) i + (b p.1 p.2).ofLp i) ^ 2
            ∂((timeMeasure T).prod P)) +
        12 * (Fintype.card ι : ℝ) * (∑ i : n, ∑ k : ι, ∫ p,
          ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2
            ∂((timeMeasure T).prod P)) := by
    rw [integral_norm_sq_euclidean_eq hX.memLp_init]
    calc ∑ i : n, ∫ ω, (S_coord i ω) ^ 2 ∂P
        ≤ ∑ i : n, (3 * (∫ ω, ((X₀ ω).ofLp i) ^ 2 ∂P) +
            3 * (T : ℝ) * (∫ p, ((A p.1 *ᵥ (X p.1 p.2).ofLp) i + (b p.1 p.2).ofLp i) ^ 2
              ∂((timeMeasure T).prod P)) +
            12 * (Fintype.card ι : ℝ) * ∑ k : ι, ∫ p,
              ((C k p.1 *ᵥ (X p.1 p.2).ofLp) i + (σ k p.1 p.2).ofLp i) ^ 2
                ∂((timeMeasure T).prod P)) :=
          Finset.sum_le_sum fun i _ ↦ (hX i).integral_sq_sSup_abs_le hW_cont T
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hX_tm : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) :=
    (memLp_two_iff_integrable_sq_norm
      (hX.memLp_timeMeasure hW_cont T).aestronglyMeasurable).mp
        (hX.memLp_timeMeasure hW_cont T)
  obtain ⟨hdr_le, hdiff_le⟩ :=
    affine_drift_diff_sq_bounds hW_cont hX hb hσ hA_le hC_le le_rfl
  set E_sup : ℝ := 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
    6 * (T : ℝ) * (∫ p, ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
    24 * (Fintype.card ι : ℝ) * ∑ k : ι, ∫ p, ‖σ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)
  have hEsup_nn : 0 ≤ E_sup := by
    have h0 : 0 ≤ ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hb0 : 0 ≤ ∫ p, ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hσ0 : 0 ≤ ∑ k : ι, ∫ p, ‖σ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  have hK_nn : 0 ≤ K := by positivity
  have hM_nn : 0 ≤ M := by positivity
  have hX_prod_le :
      ∫ p, ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
        E_sup * Real.exp (K * (T : ℝ)) * (T : ℝ) := by
    rw [integral_prod _ hX_tm]
    calc ∫ s, (∫ ω, ‖X s ω‖ ^ 2 ∂P) ∂(timeMeasure T)
        ≤ ∫ _s, E_sup * Real.exp (K * (T : ℝ)) ∂(timeMeasure T) := by
          refine integral_mono_ae hX_tm.integral_prod_left (integrable_const _) ?_
          rw [timeMeasure_eq_nnvolume_restrict]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hgr := hX.integral_norm_sq_le_exp hW_cont hb hσ hMA hMC hA_le hC_le hs.2
          have hexp : Real.exp (K * (s : ℝ)) ≤ Real.exp (K * (T : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hK_nn)
          have hσ0 : 0 ≤ ∑ k : ι, ∫ p, ‖σ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) :=
            Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
          have hc_le : 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
              6 * (T : ℝ) * (∫ p, ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
              6 * (Fintype.card ι : ℝ) *
                ∑ k : ι, ∫ p, ‖σ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤ E_sup := by
            dsimp only [E_sup]; have : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
            nlinarith
          exact hgr.trans (mul_le_mul hc_le hexp (Real.exp_pos _).le hEsup_nn)
      _ = E_sup * Real.exp (K * (T : ℝ)) * (T : ℝ) := by
          rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ,
            ENNReal.coe_toReal, mul_comm]
  have hmul1 := mul_le_mul_of_nonneg_left hdr_le (by positivity : (0 : ℝ) ≤ 3 * (T : ℝ))
  have hmul2 := mul_le_mul_of_nonneg_left hdiff_le
    (by positivity : (0 : ℝ) ≤ 12 * (Fintype.card ι : ℝ))
  have hmul3 := mul_le_mul_of_nonneg_left hX_prod_le hM_nn
  dsimp only [E_sup, M] at hmul3 ⊢
  nlinarith

/-- **Two-solution pointwise $L^2$ Grönwall stability** for linear multi-Brownian Itô SDEs. -/
theorem IsLinearItoSDESolution.integral_norm_sq_sub_le
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} {b₁ b₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ₁ σ₂ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀₁ X₀₂ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (h₁ : IsLinearItoSDESolution ℱ W P hW A b₁ C σ₁ X₀₁ X₁)
    (h₂ : IsLinearItoSDESolution ℱ W P hW A b₂ C σ₂ X₀₂ X₂)
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ ((b₁ - b₂) s ω).ofLp i))
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ ((σ₁ - σ₂) k s ω).ofLp i))
    {T : ℝ≥0} {M_A M_C : ℝ} (hMA : 0 ≤ M_A) (hMC : 0 ≤ M_C)
    (hA_le : ∀ s ≤ T, ∑ i : n, ∑ j : n, (A s i j) ^ 2 ≤ M_A)
    (hC_le : ∀ s ≤ T, ∑ k : ι, ∑ i : n, ∑ j : n, (C k s i j) ^ 2 ≤ M_C)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂P ≤
      (3 * (∫ ω, ‖X₀₁ ω - X₀₂ ω‖ ^ 2 ∂P) +
        6 * (T : ℝ) * (∫ p, ‖b₁ p.1 p.2 - b₂ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
        6 * (Fintype.card ι : ℝ) *
          ∑ k : ι, ∫ p, ‖σ₁ k p.1 p.2 - σ₂ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) *
        Real.exp ((6 * (T : ℝ) * M_A + 6 * (Fintype.card ι : ℝ) * M_C) * (t : ℝ)) :=
  (h₁.sub hW_cont h₂).integral_norm_sq_le_exp hW_cont hb hσ hMA hMC hA_le hC_le ht

/-- **Two-solution maximal $L^2$ Grönwall stability** on `[0, T]` for linear multi-Brownian Itô
SDEs. -/
theorem IsLinearItoSDESolution.integral_sq_sSup_norm_sub_le
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} {b₁ b₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ₁ σ₂ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀₁ X₀₂ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (h₁ : IsLinearItoSDESolution ℱ W P hW A b₁ C σ₁ X₀₁ X₁)
    (h₂ : IsLinearItoSDESolution ℱ W P hW A b₂ C σ₂ X₀₂ X₂)
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ ((b₁ - b₂) s ω).ofLp i))
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ ((σ₁ - σ₂) k s ω).ofLp i))
    {T : ℝ≥0} {M_A M_C : ℝ} (hMA : 0 ≤ M_A) (hMC : 0 ≤ M_C)
    (hA_le : ∀ s ≤ T, ∑ i : n, ∑ j : n, (A s i j) ^ 2 ≤ M_A)
    (hC_le : ∀ s ≤ T, ∑ k : ι, ∑ i : n, ∑ j : n, (C k s i j) ^ 2 ≤ M_C) :
    let K : ℝ := 6 * (T : ℝ) * M_A + 6 * (Fintype.card ι : ℝ) * M_C
    let M : ℝ := 6 * (T : ℝ) * M_A + 24 * (Fintype.card ι : ℝ) * M_C
    ∫ ω, (sSup ((fun s ↦ ‖X₁ s ω - X₂ s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      (3 * (∫ ω, ‖X₀₁ ω - X₀₂ ω‖ ^ 2 ∂P) +
        6 * (T : ℝ) * (∫ p, ‖b₁ p.1 p.2 - b₂ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
        24 * (Fintype.card ι : ℝ) *
          ∑ k : ι, ∫ p, ‖σ₁ k p.1 p.2 - σ₂ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) *
        (1 + M * (T : ℝ) * Real.exp (K * (T : ℝ))) :=
  (h₁.sub hW_cont h₂).integral_sq_sSup_norm_le hW_cont hb hσ hMA hMC hA_le hC_le

/-- **Pathwise uniqueness up to indistinguishability** for linear multi-Brownian Itô SDEs:
if `(A, C)` are locally bounded on compact horizons and `X₀₁ =ᵐ[P] X₀₂`, any two strong $L^2$
solutions `X₁` and `X₂` satisfy `X₁ ≡ᵐ[P] X₂` (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, X₁ t ω = X₂ t ω`). -/
theorem IsLinearItoSDESolution.indist
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀₁ X₀₂ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    (hX₀ : X₀₁ =ᵐ[P] X₀₂)
    (h₁ : IsLinearItoSDESolution ℱ W P hW A b C σ X₀₁ X₁)
    (h₂ : IsLinearItoSDESolution ℱ W P hW A b C σ X₀₂ X₂) :
    X₁ ≡ᵐ[P] X₂ := by
  refine (indist_iff_forall_ae_eq h₁.ae_continuous h₂.ae_continuous).mpr fun t ↦ ?_
  obtain ⟨M_A, hMA_nn, hMA_le⟩ := exists_frobSq_bound_of_bddAbove (hA_bdd t)
  choose M_Ck hMCk_nn hMCk_le using fun k : ι ↦ exists_frobSq_bound_of_bddAbove (hC_bdd t k)
  let M_C : ℝ := ∑ k : ι, M_Ck k
  have hMC_nn : 0 ≤ M_C := Finset.sum_nonneg fun k _ ↦ hMCk_nn k
  have hMC_le : ∀ s ≤ t, ∑ k : ι, ∑ i : n, ∑ j : n, (C k s i j) ^ 2 ≤ M_C :=
    fun s hs ↦ Finset.sum_le_sum fun k _ ↦ hMCk_le k s hs
  have hb0 : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ ((b - b) s ω).ofLp i) := fun _ ↦ by
    simpa only [sub_self, Pi.zero_apply, WithLp.ofLp_zero] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hσ0 : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ ((σ - σ) k s ω).ofLp i) :=
    fun _ _ ↦ by
      simpa only [sub_self, Pi.zero_apply, WithLp.ofLp_zero] using
        (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hbound := h₁.integral_norm_sq_sub_le hW_cont h₂ hb0 hσ0 hMA_nn hMC_nn hMA_le hMC_le le_rfl
  have hinit0 : ∫ ω, ‖X₀₁ ω - X₀₂ ω‖ ^ 2 ∂P = 0 := by
    have hz : (fun ω ↦ ‖X₀₁ ω - X₀₂ ω‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hX₀.mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hz, integral_zero]
  simp only [hinit0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, mul_zero, add_zero, Finset.sum_const_zero, zero_mul] at hbound
  have hsq_int : Integrable (fun ω ↦ ‖X₁ t ω - X₂ t ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      ((h₁.memLp t).sub (h₂.memLp t)).aestronglyMeasurable).mp ((h₁.memLp t).sub (h₂.memLp t))
  have hsq0 : ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂P = 0 :=
    le_antisymm hbound (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp hsq0]
    with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

end GronwallAndUniqueness

end ProbabilityTheory

end
end
