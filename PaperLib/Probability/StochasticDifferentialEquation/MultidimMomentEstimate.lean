module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiIto
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Multidimensional Itô SDE Solutions, Mao Moment Estimates, and Parabolic Cauchy Solutions

$L^2$ analytical theory of multidimensional autonomous Itô SDEs on `EuclideanSpace ℝ (Fin d)`
driven by $(B^{(k)})_{k \in \kappa}$, following X. Mao, *Stochastic Differential Equations and
Applications* (2nd ed., Horwood, 2008, Ch. 2, Theorems 4.1 and 4.3), I. Karatzas and S. E. Shreve,
*Brownian Motion and Stochastic Calculus* (2nd ed., 1991, Ch. 5), and M. Freidlin (1985).

## Main declarations
* `ProbabilityTheory.IsMultiItoSDESolution`, `ProbabilityTheory.IsMultiItoSDESolution.of_coord`,
  `ProbabilityTheory.IsMultiItoSDESolution.indist_of_lipschitz`,
  `ProbabilityTheory.IsMultiItoSDESolution.one_add_integral_norm_sq_le_exp`,
  `ProbabilityTheory.IsMultiItoSDESolution.integrable_norm_sub_sq`,
  `ProbabilityTheory.IsMultiItoSDESolution.integral_norm_sub_sq_le`,
  `ProbabilityTheory.IsMultiItoSDESolution.integral_norm_sub_sq_le_const`
* `ProbabilityTheory.eucCoordPartial`, `ProbabilityTheory.parabolicGenerator`,
  `ProbabilityTheory.IsClassicalParabolicCauchySolution`,
  `ProbabilityTheory.isClassicalParabolicCauchySolution_exp_const`,
  `ProbabilityTheory.isMultiItoSDESolution_smul_multiWienerCoord`,
  `ProbabilityTheory.exists_isMultiItoSDESolution_not_bound_without_growth_factor`

## References

* Alberto Lanconelli, Ramiro Scorolli, *A small time approximation for the solution to the Zakai
  Equation*, arXiv:2105.12416 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory
local notation "Euc(" n ")" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Private Euclidean and Measure-Theoretic Helpers -/

private lemma isFiniteMeasure_timeMeasure (s : ℝ≥0) : IsFiniteMeasure (timeMeasure s) :=
  ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩

private lemma disjoint_Ioc_Ioc (a b c : ℝ≥0) : Disjoint (Set.Ioc a b) (Set.Ioc b c) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1

private lemma nnvolume_Ioc_toReal {r s : ℝ≥0} (hrs : r ≤ s) :
    (nnvolume (Set.Ioc r s)).toReal = (s : ℝ) - (r : ℝ) := by
  rw [nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hrs]

private lemma sq_setIntegral_Ioc_le {r s : ℝ≥0} (hrs : r ≤ s) {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Set.Ioc r s) nnvolume)
    (hf2 : IntegrableOn (fun u ↦ (f u) ^ 2) (Set.Ioc r s) nnvolume) :
    (∫ u in Set.Ioc r s, f u ∂nnvolume) ^ 2 ≤
      ((s : ℝ) - (r : ℝ)) * ∫ u in Set.Ioc r s, (f u) ^ 2 ∂nnvolume := by
  rcases eq_or_lt_of_le hrs with rfl | hlt; · simp
  set L : ℝ := (s : ℝ) - (r : ℝ); set I : ℝ := ∫ u in Set.Ioc r s, f u ∂nnvolume
  have hL : 0 < L := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt); set c : ℝ := I / L
  have hc : IntegrableOn (fun _ : ℝ≥0 ↦ c ^ 2) (Set.Ioc r s) nnvolume :=
    integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have hcf : IntegrableOn (fun u ↦ 2 * c * f u) (Set.Ioc r s) nnvolume := hf.const_mul (2 * c)
  have hsub : IntegrableOn (fun u ↦ (f u) ^ 2 - 2 * c * f u) (Set.Ioc r s) nnvolume := hf2.sub hcf
  have hnn : 0 ≤ ∫ u in Set.Ioc r s, (f u - c) ^ 2 ∂nnvolume :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun u : ℝ≥0 ↦ (f u - c) ^ 2) = fun u ↦ ((f u) ^ 2 - 2 * c * f u) + c ^ 2 by ext; ring,
    integral_add hsub hc, integral_sub hf2 hcf] at hnn
  simp only [integral_const_mul, integral_const, smul_eq_mul, Measure.real,
    Measure.restrict_apply_univ, nnvolume_Ioc_toReal hrs] at hnn
  nlinarith [mul_le_mul_of_nonneg_left hnn hL.le, div_mul_cancel₀ I hL.ne']

private lemma fun_eq_sum_single {α : Type*} {d : ℕ} (f : α → Euc(d)) :
    f = fun x ↦ ∑ i : Fin d, (f x).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext x j; simp [EuclideanSpace.single, Pi.single_apply]

private lemma memLp_smul_single {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    (i : Fin d) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ f ω • EuclideanSpace.single i (1 : ℝ)) 2 P :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))).comp_memLp' hf

private lemma norm_sq_eq_sum_sq {d : ℕ} (v : Euc(d)) : ‖v‖ ^ 2 = ∑ i : Fin d, (v.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]

private lemma integrable_norm_sq_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {f : α → Euc(d)} (hf : MemLp f 2 μ) : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integral_norm_sq_eq_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {f : α → Euc(d)} (hf : ∀ i : Fin d, MemLp (fun x ↦ (f x).ofLp i) 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ∑ i : Fin d, ∫ x, ((f x).ofLp i) ^ 2 ∂μ := by
  simp_rw [norm_sq_eq_sum_sq]; exact integral_finsetSum Finset.univ fun i _ ↦ (hf i).integrable_sq

private lemma sum_integral_le_mul {α ι : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    {f : ι → α → ℝ} {w : α → ℝ} {C : ℝ} (hf : ∀ i, Integrable (f i) μ) (hw : Integrable w μ)
    (hle : ∀ x, ∑ i : ι, f i x ≤ C * w x) : ∑ i : ι, ∫ x, f i x ∂μ ≤ C * ∫ x, w x ∂μ := by
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hf i, ← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hf i) (hw.const_mul C)
    (.of_forall hle)

private lemma sum_sum_integral_le_mul {α ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace α] {μ : Measure α} {f : ι₁ → ι₂ → α → ℝ} {w : α → ℝ} {C : ℝ}
    (hf : ∀ i k, Integrable (f i k) μ) (hw : Integrable w μ)
    (hle : ∀ x, (∑ i : ι₁, ∑ k : ι₂, f i k x) ≤ C * w x) :
    (∑ i : ι₁, ∑ k : ι₂, ∫ x, f i k x ∂μ) ≤ C * ∫ x, w x ∂μ := by
  rw [← Fintype.sum_prod_type']; exact sum_integral_le_mul (fun p : ι₁ × ι₂ ↦ hf p.1 p.2) hw
    fun x ↦ by simpa only [Fintype.sum_prod_type' (fun i k ↦ f i k x)] using hle x

private lemma two_sum_mul_le_sqrt_growth {d : ℕ} {M : ℝ} (hM : 0 ≤ M) {x y : Euc(d)}
    (hy : ‖y‖ ^ 2 ≤ M * (1 + ‖x‖ ^ 2)) :
    2 * (∑ i : Fin d, x.ofLp i * y.ofLp i) ≤ 2 * Real.sqrt M * (1 + ‖x‖ ^ 2) := by
  set S : ℝ := ∑ i : Fin d, x.ofLp i * y.ofLp i; set B : ℝ := Real.sqrt M * (1 + ‖x‖ ^ 2)
  have hcs : S ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq x, norm_sq_eq_sum_sq y]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ x.ofLp i) (fun i ↦ y.ofLp i)
  have hS_sq : S ^ 2 ≤ B ^ 2 := by
    rw [show B ^ 2 = M * (1 + ‖x‖ ^ 2) ^ 2 by dsimp only [B]; rw [mul_pow, Real.sq_sqrt hM]]
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg ‖x‖),
      mul_nonneg hM (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)]
  linarith [(abs_le_of_sq_le_sq' hS_sq (mul_nonneg (Real.sqrt_nonneg M) (by positivity))).2]

private lemma integral_timeMeasure_eq_intervalIntegral {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s, f s ∂(timeMeasure T) = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [timeMeasure_eq_nnvolume_restrict, intervalIntegral.integral_of_le T.coe_nonneg]
  have hmap : ∫ r in Set.Ioc (0 : ℝ) (T : ℝ), f r.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) =
      ∫ s in ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ), f s ∂nnvolume := by
    simpa only [Real.toNNReal_coe] using NNReal.isClosedEmbedding_coe.measurableEmbedding
      |>.setIntegral_map (fun r : ℝ ↦ f r.toNNReal) (Set.Ioc (0 : ℝ) (T : ℝ))
  rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le] at hmap
  rw [hmap, show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T by ext; simp]

/-! ### 2. Multidimensional Itô SDE Carrier -/

/-- Canonical $L^2$ multidimensional autonomous Itô SDE solution predicate on `ℝ^d`
(`EuclideanSpace ℝ (Fin d)`) driven by $(B^{(k)})_{k \in \kappa}$: $\xi_0 \in L^2(\mathcal{F}_0)$,
$\xi$ is strongly predictable with $P$-a.s. continuous paths and $\xi_t \in L^2(P)$, and each
coordinate solves $\xi^{(i)}_t = \xi^{(i)}_0 + \int_0^t b_i(\xi_s)\,ds
  + \sum_k \int_0^t \sigma_{i,k}(\xi_s)\,dB^{(k)}_s$. -/
def IsMultiItoSDESolution {κ : Type*} [Fintype κ] {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : κ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P)
    (b : Euc(d) → Euc(d)) (σ : Euc(d) → Matrix (Fin d) κ ℝ)
    (ξ₀ : Ω → Euc(d)) (ξ : ℝ≥0 → Ω → Euc(d)) : Prop :=
  StronglyMeasurable[ℱ 0] ξ₀ ∧ MemLp ξ₀ 2 P ∧ IsStronglyPredictable ℱ ξ ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ ξ t ω)) ∧ (∀ t : ℝ≥0, MemLp (ξ t) 2 P) ∧
    ∀ i : Fin d, IsMultiItoProcess ℱ B P hB (fun t ω ↦ (ξ t ω).ofLp i) (fun ω ↦ (ξ₀ ω).ofLp i)
      (fun t ω ↦ (b (ξ t ω)).ofLp i) (fun k t ω ↦ σ (ξ t ω) i k)

section SDEProjections
variable {κ : Type*} [Fintype κ] {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P}
  {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) κ ℝ} {ξ₀ : Ω → Euc(d)} {ξ : ℝ≥0 → Ω → Euc(d)}

theorem isMultiItoSDESolution_def (ℱ : Filtration ℝ≥0 mΩ) (B : κ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P) (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) κ ℝ) (ξ₀ : Ω → Euc(d)) (ξ : ℝ≥0 → Ω → Euc(d)) :
    IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ =
      (StronglyMeasurable[ℱ 0] ξ₀ ∧ MemLp ξ₀ 2 P ∧ IsStronglyPredictable ℱ ξ ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ ξ t ω)) ∧ (∀ t : ℝ≥0, MemLp (ξ t) 2 P) ∧
        ∀ i : Fin d, IsMultiItoProcess ℱ B P hB (fun t ω ↦ (ξ t ω).ofLp i) (fun ω ↦ (ξ₀ ω).ofLp i)
          (fun t ω ↦ (b (ξ t ω)).ofLp i) (fun k t ω ↦ σ (ξ t ω) i k)) := by rfl

@[simp, grind =] theorem isMultiItoSDESolution_iff : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ ↔
    StronglyMeasurable[ℱ 0] ξ₀ ∧ MemLp ξ₀ 2 P ∧ IsStronglyPredictable ℱ ξ ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ ξ t ω)) ∧ (∀ t : ℝ≥0, MemLp (ξ t) 2 P) ∧
      ∀ i : Fin d, IsMultiItoProcess ℱ B P hB (fun t ω ↦ (ξ t ω).ofLp i) (fun ω ↦ (ξ₀ ω).ofLp i)
        (fun t ω ↦ (b (ξ t ω)).ofLp i) (fun k t ω ↦ σ (ξ t ω) i k) := by rfl

theorem IsMultiItoSDESolution.stronglyMeasurable_init
    (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ) : StronglyMeasurable[ℱ 0] ξ₀ := hξ.1

theorem IsMultiItoSDESolution.memLp_init
    (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ) : MemLp ξ₀ 2 P := hξ.2.1

theorem IsMultiItoSDESolution.isStronglyPredictable
    (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ) : IsStronglyPredictable ℱ ξ := hξ.2.2.1

theorem IsMultiItoSDESolution.ae_continuous (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ ξ t ω) := hξ.2.2.2.1

theorem IsMultiItoSDESolution.memLp (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ) (t : ℝ≥0) :
    MemLp (ξ t) 2 P := hξ.2.2.2.2.1 t

theorem IsMultiItoSDESolution.coord (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ) (i : Fin d) :
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ (ξ t ω).ofLp i) (fun ω ↦ (ξ₀ ω).ofLp i)
      (fun t ω ↦ (b (ξ t ω)).ofLp i) (fun k t ω ↦ σ (ξ t ω) i k) := hξ.2.2.2.2.2 i

/-- Constructor building `IsMultiItoSDESolution` purely from coordinatewise `IsMultiItoProcess`
hypotheses for any `d : ℕ` via the orthonormal basis expansion of `EuclideanSpace ℝ (Fin d)`. -/
theorem IsMultiItoSDESolution.of_coord
    (hcoord : ∀ i : Fin d, IsMultiItoProcess ℱ B P hB (fun t ω ↦ (ξ t ω).ofLp i)
      (fun ω ↦ (ξ₀ ω).ofLp i) (fun t ω ↦ (b (ξ t ω)).ofLp i) (fun k t ω ↦ σ (ξ t ω) i k)) :
    IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ := by
  refine ⟨?_, ?_, ?_, ?_, fun t ↦ ?_, hcoord⟩
  · let _ : MeasurableSpace Ω := ℱ 0; rw [fun_eq_sum_single ξ₀]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hcoord i).stronglyMeasurable_init.smul_const (EuclideanSpace.single i 1)
  · rw [fun_eq_sum_single ξ₀]
    exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_smul_single i (hcoord i).memLp_init
  · change StronglyMeasurable[ℱ.predictable] (Function.uncurry ξ)
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [fun_eq_sum_single (Function.uncurry ξ)]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((hcoord i).isStronglyPredictable_X).smul_const (EuclideanSpace.single i 1)
  · filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ (hcoord i).ae_continuous_X] with ω hω
    rw [fun_eq_sum_single (fun t ↦ ξ t ω)]
    exact continuous_finsetSum Finset.univ fun i _ ↦ (hω i).smul continuous_const
  · rw [fun_eq_sum_single (ξ t)]
    exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_smul_single i ((hcoord i).memLp_X t)

/-- At time `0`, an `IsMultiItoSDESolution` agrees `P`-almost everywhere with `ξ₀`. -/
theorem IsMultiItoSDESolution.zero_ae_eq (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ) : ξ 0 =ᵐ[P] ξ₀ := by
  filter_upwards [ae_all_iff.mpr fun i ↦ (hξ.coord i).zero_ae_eq hB_cont] with ω h
  ext i; exact h i

/-- Coordinatewise almost-sure integral decomposition of an `IsMultiItoSDESolution`. -/
theorem IsMultiItoSDESolution.ae_eq_coord
    (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ) (i : Fin d) (t : ℝ≥0) :
    (fun ω ↦ (ξ t ω).ofLp i) =ᵐ[P] fun ω ↦
      (ξ₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, (b (ξ s ω)).ofLp i ∂nnvolume) +
        ∑ k : κ, (hB k).itoIntegral (fun s ω' ↦ σ (ξ s ω') i k) t ω := (hξ.coord i).ae_eq t

/-- Integrability of the squared Euclidean increment `ω ↦ ‖ξ s ω - ξ r ω‖ ^ 2` for any `s, r`. -/
theorem IsMultiItoSDESolution.integrable_norm_sub_sq
    (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ) (s r : ℝ≥0) :
    Integrable (fun ω ↦ ‖ξ s ω - ξ r ω‖ ^ 2) P :=
  integrable_norm_sq_of_memLp ((hξ.memLp s).sub (hξ.memLp r))
end SDEProjections

/-! ### 3. Pathwise $L^2$ Uniqueness and Mao's Second-Moment & Increment Bounds -/

section MomentAndUniqueness
variable {κ : Type*} [Fintype κ] {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hB : ∀ k : κ, IsFilteredPreBrownianReal ℱ (B k) P}
  {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) κ ℝ}

private lemma integrable_const_add_norm_sq_prod {ζ : ℝ≥0 → Ω → Euc(d)} {ζ₀ : Fin d → Ω → ℝ}
    {a : Fin d → ℝ≥0 → Ω → ℝ} {g : Fin d → κ → ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hZ : ∀ i : Fin d, IsMultiItoProcess ℱ B P hB (fun t ω ↦ (ζ t ω).ofLp i) (ζ₀ i) (a i) (g i))
    (c : ℝ) (s : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦ c + ‖ζ p.1 p.2‖ ^ 2) ((timeMeasure s).prod P) := by
  have _ := isFiniteMeasure_timeMeasure s
  exact (integrable_const c).add <| (integrable_finsetSum univ fun i _ ↦
    ((hZ i).memLp_timeMeasure hB_cont s).integrable_sq).congr
    (.of_forall fun p ↦ (norm_sq_eq_sum_sq (ζ p.1 p.2)).symm)

private lemma norm_sq_gronwall {ζ : ℝ≥0 → Ω → Euc(d)} {ζ₀ : Fin d → Ω → ℝ}
    {a : Fin d → ℝ≥0 → Ω → ℝ} {g : Fin d → κ → ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (hζ_lp : ∀ u, MemLp (ζ u) 2 P)
    (hZ : ∀ i : Fin d, IsMultiItoProcess ℱ B P hB (fun t ω ↦ (ζ t ω).ofLp i) (ζ₀ i) (a i) (g i))
    {c A K : ℝ} (hK : 0 ≤ K) (T : ℝ≥0) (hle : ∀ s ≤ T, c + ∫ ω, ‖ζ s ω‖ ^ 2 ∂P ≤
      A + K * ∫ p, (c + ‖ζ p.1 p.2‖ ^ 2) ∂((timeMeasure s).prod P)) :
    c + ∫ ω, ‖ζ T ω‖ ^ 2 ∂P ≤ A * Real.exp (K * (T : ℝ)) := by
  let φ (r : ℝ) : ℝ := c + ∫ ω, ‖ζ r.toNNReal ω‖ ^ 2 ∂P
  have hcont_i (i : Fin d) :
      ContinuousOn (fun r : ℝ ↦ ∫ ω, ((ζ r.toNNReal ω).ofLp i) ^ 2 ∂P) (Icc 0 (T : ℝ)) := by
    let S (ω : Ω) : ℝ := sSup ((fun s ↦ |(ζ s ω).ofLp i|) '' Icc 0 T)
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (bound := fun ω ↦ (S ω) ^ 2)
      (fun r ↦ ((hZ i).memLp_X r.val.toNNReal).integrable_sq.aestronglyMeasurable)
      (fun r ↦ ?_) ((hZ i).memLp_sSup_abs_Icc hB_cont T).integrable_sq ?_
    · filter_upwards [(hZ i).ae_continuous_X] with ω hω
      have hr : r.val.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.property.1]; exact r.property.2
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        (le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨r.val.toNNReal, ⟨zero_le, hr⟩, rfl⟩) 2
    · filter_upwards [(hZ i).ae_continuous_X] with ω hω
      exact (hω.comp (continuous_real_toNNReal.comp continuous_subtypeVal)).pow 2
  have hφ_cont : ContinuousOn φ (Icc 0 (T : ℝ)) := by
    rw [show φ = fun r : ℝ ↦ c + ∑ i : Fin d, ∫ ω, ((ζ r.toNNReal ω).ofLp i) ^ 2 ∂P from
      funext fun r ↦ congrArg (c + ·) (integral_norm_sq_eq_sum fun i ↦ (hZ i).memLp_X _)]
    exact continuousOn_const.add (continuousOn_finsetSum univ fun i _ ↦ hcont_i i)
  have hφ_ineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), φ r ≤ A + K * ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr; let s : ℝ≥0 := r.toNNReal; have _ := isFiniteMeasure_timeMeasure s
    have hsT : s ≤ T := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]; exact hr.2
    refine (hle s hsT).trans_eq <| congrArg (A + K * ·) ?_
    rw [integral_prod _ (integrable_const_add_norm_sq_prod hB_cont hZ c s),
      integral_timeMeasure_eq_intervalIntegral s, Real.coe_toNNReal r hr.1]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [integral_add (integrable_const c) (integrable_norm_sq_of_memLp (hζ_lp _)),
        integral_const, probReal_univ, one_smul]
  have hT_mem : (T : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨T.coe_nonneg, le_rfl⟩
  simpa only [φ, Real.toNNReal_coe, sub_zero] using
    TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc hK
      ((ae_restrict_mem measurableSet_Icc).mono hφ_ineq) hT_mem (hφ_ineq (T : ℝ) hT_mem)

private lemma isMultiItoProcess_sub {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ}
    {a₁ a₂ : ℝ≥0 → Ω → ℝ} {b₁ b₂ : κ → ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hX : IsMultiItoProcess ℱ B P hB X X₀ a₁ b₁) (hY : IsMultiItoProcess ℱ B P hB Y Y₀ a₂ b₂) :
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ X t ω - Y t ω) (fun ω ↦ X₀ ω - Y₀ ω)
      (fun t ω ↦ a₁ t ω - a₂ t ω) (fun k t ω ↦ b₁ k t ω - b₂ k t ω) := by
  refine isMultiItoProcess_iff.mpr
    ⟨hX.stronglyMeasurable_init.sub hY.stronglyMeasurable_init, hX.memLp_init.sub hY.memLp_init,
      hX.isStronglyPredictable_X.sub hY.isStronglyPredictable_X,
      by filter_upwards [hX.ae_continuous_X, hY.ae_continuous_X] with ω hx hy; exact hx.sub hy,
      fun t ↦ (hX.memLp_X t).sub (hY.memLp_X t),
      hX.brownianIntegrable_drift.sub hY.brownianIntegrable_drift,
      fun k ↦ (hX.brownianIntegrable_diff k).sub (hY.brownianIntegrable_diff k), fun t ↦ ?_⟩
  filter_upwards [hX.ae_eq t, hY.ae_eq t,
    ((hX.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two).prod_left_ae,
    ((hY.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two).prod_left_ae,
    ae_all_iff.mpr fun k ↦ ((hB k).itoIntegral_sub_indist (hB_cont k)
      (hX.brownianIntegrable_diff k) (hY.brownianIntegrable_diff k)).ae_eq_eval t]
    with ω hx hy hi₁ hi₂ hib
  have hi₁' : IntegrableOn (fun s ↦ a₁ s ω) (Set.Ioc 0 t) nnvolume := by
    rwa [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
  have hi₂' : IntegrableOn (fun s ↦ a₂ s ω) (Set.Ioc 0 t) nnvolume := by
    rwa [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
  have hsum : ∑ k : κ, (hB k).itoIntegral (fun s ω' ↦ b₁ k s ω' - b₂ k s ω') t ω =
      (∑ k : κ, (hB k).itoIntegral (b₁ k) t ω) - ∑ k : κ, (hB k).itoIntegral (b₂ k) t ω := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hib k
  rw [hx, hy, integral_sub hi₁' hi₂', hsum]; ring

/-- **Pathwise $L^2$ uniqueness under globally Lipschitz coefficients**: any two solutions
`ξ₁, ξ₂` of `IsMultiItoSDESolution ℱ B P hB b σ` with almost-surely equal initial data are
`P`-indistinguishable. -/
theorem IsMultiItoSDESolution.indist_of_lipschitz {ξ₀₁ ξ₀₂ : Ω → Euc(d)}
    {ξ₁ ξ₂ : ℝ≥0 → Ω → Euc(d)} (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hlip : ∃ L ≥ 0, ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖ ∧ ∀ i k, |σ x i k - σ y i k| ≤ L * ‖x - y‖)
    (hξ₁ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀₁ ξ₁)
    (hξ₂ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀₂ ξ₂) (hinit : ξ₀₁ =ᵐ[P] ξ₀₂) : ξ₁ ≡ᵐ[P] ξ₂ := by
  obtain ⟨L, hL_nn, hlip_le⟩ := hlip; let ζ (t : ℝ≥0) (ω : Ω) : Euc(d) := ξ₁ t ω - ξ₂ t ω
  let Z₀ (i : Fin d) (ω : Ω) : ℝ := (ξ₀₁ ω).ofLp i - (ξ₀₂ ω).ofLp i
  let da (i : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ := (b (ξ₁ t ω)).ofLp i - (b (ξ₂ t ω)).ofLp i
  let dg (i : Fin d) (k : κ) (t : ℝ≥0) (ω : Ω) : ℝ := σ (ξ₁ t ω) i k - σ (ξ₂ t ω) i k
  have hZ (i : Fin d) :
      IsMultiItoProcess ℱ B P hB (fun t ω ↦ (ζ t ω).ofLp i) (Z₀ i) (da i) (dg i) :=
    isMultiItoProcess_sub hB_cont (hξ₁.coord i) (hξ₂.coord i)
  have hZ₀_sq (i : Fin d) : ∫ ω, (Z₀ i ω) ^ 2 ∂P = 0 := by
    have hz : (fun ω ↦ (Z₀ i ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hinit.mono fun ω hω ↦ by dsimp only [Z₀]; rw [hω, sub_self, zero_pow two_ne_zero]
    rw [integral_congr_ae hz, integral_zero]
  refine (indist_iff_forall_ae_eq hξ₁.ae_continuous hξ₂.ae_continuous).mpr fun T ↦ ?_
  let K : ℝ := 3 * L ^ 2 * ((T : ℝ) + (d : ℝ) * (Fintype.card κ : ℝ) ^ 2)
  have hgr := norm_sq_gronwall (ζ := ζ) (c := 0) (A := 0) (K := K) hB_cont
    (fun u ↦ (hξ₁.memLp u).sub (hξ₂.memLp u)) hZ (by positivity) T fun s hsT ↦ by
      let μ := (timeMeasure s).prod P
      have hnorm : Integrable (fun p : ℝ≥0 × Ω ↦ ‖ζ p.1 p.2‖ ^ 2) μ := by
        simpa only [zero_add] using integrable_const_add_norm_sq_prod (ζ := ζ) hB_cont hZ 0 s
      have hcoord_le (i : Fin d) := (hZ i).integral_sq_le_of_le hB_cont (le_rfl : s ≤ s)
      simp only [hZ₀_sq, mul_zero, zero_add] at hcoord_le
      have hda := sum_integral_le_mul (μ := μ) (f := fun i p ↦ (da i p.1 p.2) ^ 2) (C := L ^ 2)
        (fun i ↦ ((hZ i).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq) hnorm
        fun p ↦ by
          rw [show ∑ i : Fin d, (da i p.1 p.2) ^ 2 = ‖b (ξ₁ p.1 p.2) - b (ξ₂ p.1 p.2)‖ ^ 2 by
            rw [norm_sq_eq_sum_sq]; rfl, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hlip_le _ _).1 2
      have hdg := sum_sum_integral_le_mul (μ := μ) (f := fun i k p ↦ (dg i k p.1 p.2) ^ 2)
        (C := (d : ℝ) * (Fintype.card κ : ℝ) * L ^ 2)
        (fun i k ↦ (((hZ i).brownianIntegrable_diff k).memLp_timeMeasure s).integrable_sq) hnorm
        fun p ↦ (Finset.sum_le_sum (s := univ) fun (i : Fin d) _ ↦
          Finset.sum_le_sum (s := univ) (g := fun _ ↦ L ^ 2 * ‖ζ p.1 p.2‖ ^ 2) fun k _ ↦ by
            rw [← sq_abs (dg i k p.1 p.2), ← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hlip_le _ _).2 i k) 2).trans_eq
          (by simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      have htot := Finset.sum_le_sum (s := univ) fun (i : Fin d) _ ↦ hcoord_le i
      have hda_nn : 0 ≤ ∑ i : Fin d, ∫ p, (da i p.1 p.2) ^ 2 ∂μ :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htot; simp only [zero_add]
      rw [integral_norm_sq_eq_sum fun i ↦ (hZ i).memLp_X s]; dsimp only [K, μ] at hda hdg ⊢
      nlinarith [mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hsT) hda_nn, T.coe_nonneg,
        (Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ Fintype.card κ)]
  simp only [zero_add, zero_mul] at hgr
  have hsq0 := le_antisymm hgr (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (integrable_norm_sq_of_memLp ((hξ₁.memLp T).sub (hξ₂.memLp T)))).mp hsq0] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

/-- **Mao's exponential second-moment estimate ($p = 2$)** for a multidimensional Itô SDE solution
driven by pairwise cross-orthogonal Brownian motions under linear-growth coefficients:
`1 + E[‖ξ_t‖²] ≤ (1 + E[‖ξ₀‖²]) * exp(2 * (√M + M / 2) * t)`. -/
theorem IsMultiItoSDESolution.one_add_integral_norm_sq_le_exp {ξ₀ : Ω → Euc(d)}
    {ξ : ℝ≥0 → Ω → Euc(d)} (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hB_orth : IsCrossOrthogonalBrownian ℱ B P hB) (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖b x‖ ^ 2 ≤ M * (1 + ‖x‖ ^ 2))
    (hσ : ∀ x, (∑ i : Fin d, ∑ k : κ, σ x i k ^ 2) ≤ M * (1 + ‖x‖ ^ 2)) (t : ℝ≥0) :
    1 + ∫ ω, ‖ξ t ω‖ ^ 2 ∂P ≤
      (1 + ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P) * Real.exp (2 * (Real.sqrt M + M / 2) * (t : ℝ)) := by
  let K : ℝ := 2 * (Real.sqrt M + M / 2)
  refine norm_sq_gronwall hB_cont hξ.memLp hξ.coord (K := K) (by positivity) t fun s _ ↦ ?_
  have hdiff : (∫ ω, ‖ξ s ω‖ ^ 2 ∂P) - (∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P) ≤
      K * ∫ p, (1 + ‖ξ p.1 p.2‖ ^ 2) ∂((timeMeasure s).prod P) := by
    rw [integral_norm_sq_eq_sum fun i ↦ (hξ.coord i).memLp_X s,
      integral_norm_sq_eq_sum fun i ↦ (hξ.coord i).memLp_init, ← Finset.sum_sub_distrib]
    conv_lhs =>
      simp only [sq]
      enter [2, i]; rw [(hξ.coord i).integral_mul_sub_eq hB_cont hB_orth (hξ.coord i) s]
    refine sum_integral_le_mul
      (fun i ↦ (hξ.coord i).integrable_ibp_integrand hB_cont (hξ.coord i) s)
      (integrable_const_add_norm_sq_prod hB_cont hξ.coord 1 s) fun p ↦ ?_
    dsimp only [K]; simp only [Finset.sum_add_distrib, ← two_mul, ← Finset.mul_sum, ← sq]
    linarith [two_sum_mul_le_sqrt_growth hM (hb (ξ p.1 p.2)), hσ (ξ p.1 p.2)]
  linarith

private lemma integral_norm_sub_sq_le_of_le {ξ₀ : Ω → Euc(d)} {ξ : ℝ≥0 → Ω → Euc(d)}
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hB_orth : IsCrossOrthogonalBrownian ℱ B P hB) (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖b x‖ ^ 2 ≤ M * (1 + ‖x‖ ^ 2))
    (hσ : ∀ x, (∑ i : Fin d, ∑ k : κ, σ x i k ^ 2) ≤ M * (1 + ‖x‖ ^ 2))
    {T s r : ℝ≥0} (hrs : r ≤ s) (hs : s ≤ T) :
    ∫ ω, ‖ξ s ω - ξ r ω‖ ^ 2 ∂P ≤ 2 * M * (1 + ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P) * (1 + (T : ℝ)) *
      Real.exp (2 * (Real.sqrt M + M / 2) * (T : ℝ)) * ((s : ℝ) - (r : ℝ)) := by
  let ν : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc r s)
  have _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hprod_le : ν.prod P ≤ (timeMeasure s).prod P := Measure.prod_mono
    (by rw [timeMeasure_eq_nnvolume_restrict]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left zero_le) le_rfl) le_rfl
  let a (i : Fin d) (u : ℝ≥0) (ω : Ω) : ℝ := (b (ξ u ω)).ofLp i
  let g (i : Fin d) (k : κ) (u : ℝ≥0) (ω : Ω) : ℝ := σ (ξ u ω) i k
  let H (i : Fin d) (k : κ) : ℝ≥0 → Ω → ℝ := g i k - fun u ω ↦ if u ≤ r then g i k u ω else 0
  let hd_bi (i : Fin d) := (hξ.coord i).brownianIntegrable_drift
  let hg_bi (i : Fin d) (k : κ) := (hξ.coord i).brownianIntegrable_diff k
  have hH_bi (i : Fin d) (k : κ) : BrownianIntegrable ℱ P (H i k) :=
    (hg_bi i k).sub ((hg_bi i k).ite_le_const r)
  let D (i : Fin d) (ω : Ω) : ℝ := ∫ u in Set.Ioc r s, a i u ω ∂nnvolume
  let N (i : Fin d) (ω : Ω) : ℝ := ∑ k : κ, (hB k).itoIntegral (H i k) s ω
  have ha_ν (i : Fin d) : Integrable (Function.uncurry (a i)) (ν.prod P) :=
    (((hd_bi i).memLp_timeMeasure s).integrable one_le_two).mono_measure hprod_le
  have ha2_ν (i : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦ (a i p.1 p.2) ^ 2) (ν.prod P) :=
    ((hd_bi i).memLp_timeMeasure s).integrable_sq.mono_measure hprod_le
  have hg2_ν (i : Fin d) (k : κ) :
      Integrable (fun p : ℝ≥0 × Ω ↦ (g i k p.1 p.2) ^ 2) (ν.prod P) :=
    ((hg_bi i k).memLp_timeMeasure s).integrable_sq.mono_measure hprod_le
  have hD_sq (i : Fin d) : Integrable (fun ω ↦ (D i ω) ^ 2) P ∧
      ∫ ω, (D i ω) ^ 2 ∂P ≤ ((s : ℝ) - (r : ℝ)) * ∫ p, (a i p.1 p.2) ^ 2 ∂(ν.prod P) := by
    have hcs : ∀ᵐ ω ∂P,
        (D i ω) ^ 2 ≤ ((s : ℝ) - (r : ℝ)) * ∫ u in Set.Ioc r s, (a i u ω) ^ 2 ∂nnvolume := by
      filter_upwards [(ha_ν i).prod_left_ae, (ha2_ν i).prod_left_ae] with ω h1 h2
      exact sq_setIntegral_Ioc_le hrs h1 h2
    have hrhs := (ha2_ν i).integral_prod_right.const_mul ((s : ℝ) - (r : ℝ))
    have hD2 : Integrable (fun ω ↦ (D i ω) ^ 2) P :=
      hrhs.mono' ((ha_ν i).integral_prod_right.aestronglyMeasurable.pow 2)
        (hcs.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
    exact ⟨hD2, (integral_mono_ae hD2 hrhs hcs).trans_eq
      (by rw [integral_const_mul, integral_prod_symm _ (ha2_ν i)])⟩
  have hN_lp (i : Fin d) : MemLp (N i) 2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦ (hB k).memLp_itoIntegral (hB_cont k) (hH_bi i k) s
  have hN_sq (i : Fin d) :
      ∫ ω, (N i ω) ^ 2 ∂P = ∑ k : κ, ∫ p, (g i k p.1 p.2) ^ 2 ∂(ν.prod P) := by
    let I (k : κ) := (hB k).itoIntegral (H i k) s
    have hsq : (fun ω ↦ (N i ω) ^ 2) = fun ω ↦ ∑ p : κ × κ, I p.1 ω * I p.2 ω := by
      ext ω; rw [sq, Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    have hp_int (p : κ × κ) : Integrable (fun ω ↦ I p.1 ω * I p.2 ω) P :=
      ((hB p.1).memLp_itoIntegral (hB_cont p.1) (hH_bi i p.1) s).integrable_mul
        ((hB p.2).memLp_itoIntegral (hB_cont p.2) (hH_bi i p.2) s)
    rw [hsq, integral_finsetSum Finset.univ fun p _ ↦ hp_int p, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun k' _ hne ↦ isCrossOrthogonalBrownian_iff.mp hB_orth k k'
      hne.symm _ _ (hH_bi i k) (hH_bi i k') s) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp_rw [← sq]
    rw [(hB k).integral_sq_itoIntegral (hB_cont k) (hH_bi i k) s,
      show (fun p : ℝ≥0 × Ω ↦ (H i k p.1 p.2) ^ 2) =
        (Set.Ioi r ×ˢ Set.univ).indicator (fun p : ℝ≥0 × Ω ↦ (g i k p.1 p.2) ^ 2) by
          ext ⟨u, ω⟩; by_cases hur : u ≤ r <;> simp [H, hur, not_le.mp],
      integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ), ← Measure.prod_restrict,
      Measure.restrict_univ, timeMeasure_eq_nnvolume_restrict,
      Measure.restrict_restrict measurableSet_Ioi]
    congr 3; ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, zero_le.trans_lt h1, h2⟩⟩
  have hcoord_sq (i : Fin d) : ∫ ω, ((ξ s ω).ofLp i - (ξ r ω).ofLp i) ^ 2 ∂P ≤
      2 * (∫ ω, (D i ω) ^ 2 ∂P) + 2 * ∫ ω, (N i ω) ^ 2 ∂P := by
    have hsub_ito (k : κ) :
        (fun ω ↦ (hB k).itoIntegral (g i k) s ω - (hB k).itoIntegral (g i k) r ω) =ᵐ[P]
          (hB k).itoIntegral (H i k) s := by
      filter_upwards [((hB k).itoIntegral_sub_indist (hB_cont k) (hg_bi i k)
          ((hg_bi i k).ite_le_const r)).ae_eq_eval s,
        ((hB k).itoIntegral_indicator_Iic_indist (hB_cont k) (hg_bi i k) r).ae_eq_eval s]
        with ω h1 h2
      simp only [Pi.sub_apply] at h1; rw [h1, h2, min_eq_right hrs]
    have hdecomp : ∀ᵐ ω ∂P, (ξ s ω).ofLp i - (ξ r ω).ofLp i = D i ω + N i ω := by
      filter_upwards [(hξ.coord i).ae_eq s, (hξ.coord i).ae_eq r,
        (((hd_bi i).memLp_timeMeasure s).integrable one_le_two).prod_left_ae,
        ae_all_iff.mpr hsub_ito] with ω hxs hxr hai hbi
      have hai_on : IntegrableOn (fun u ↦ a i u ω) (Set.Ioc 0 s) nnvolume := by
        rwa [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le hrs, setIntegral_union (disjoint_Ioc_Ioc 0 r s)
        measurableSet_Ioc (hai_on.mono_set (Set.Ioc_subset_Ioc_right hrs))
        (hai_on.mono_set (Set.Ioc_subset_Ioc_left zero_le))] at hxs
      have hito : (∑ k : κ, (hB k).itoIntegral (g i k) s ω) -
          (∑ k : κ, (hB k).itoIntegral (g i k) r ω) = N i ω := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hbi k
      rw [hxs, hxr]; dsimp only [D]; linarith
    refine (integral_mono_ae (((hξ.coord i).memLp_X s).sub ((hξ.coord i).memLp_X r)).integrable_sq
      (((hD_sq i).1.const_mul 2).add ((hN_lp i).integrable_sq.const_mul 2))
      (hdecomp.mono fun ω hω ↦ ?_)).trans_eq ?_
    · simp only [Pi.sub_apply, Pi.add_apply]; rw [hω]; nlinarith [sq_nonneg (D i ω - N i ω)]
    · change ∫ ω, (2 * (D i ω) ^ 2 + 2 * (N i ω) ^ 2) ∂P = _
      rw [integral_add ((hD_sq i).1.const_mul 2) ((hN_lp i).integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
  have hnorm_ν : Integrable (fun p : ℝ≥0 × Ω ↦ 1 + ‖ξ p.1 p.2‖ ^ 2) (ν.prod P) :=
    (integrable_const_add_norm_sq_prod hB_cont hξ.coord 1 s).mono_measure hprod_le
  have hsum_a := sum_integral_le_mul ha2_ν hnorm_ν (C := M) fun p ↦ by
    rw [show ∑ i : Fin d, (a i p.1 p.2) ^ 2 = ‖b (ξ p.1 p.2)‖ ^ 2 from
      (norm_sq_eq_sum_sq (b (ξ p.1 p.2))).symm]; exact hb (ξ p.1 p.2)
  have hsum_g := sum_sum_integral_le_mul hg2_ν hnorm_ν (C := M) fun p ↦ hσ (ξ p.1 p.2)
  set E₀ : ℝ := (1 + ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P) * Real.exp (2 * (Real.sqrt M + M / 2) * (T : ℝ))
  set J : ℝ := ∫ p, (1 + ‖ξ p.1 p.2‖ ^ 2) ∂(ν.prod P)
  have hν_bound : J ≤ E₀ * ((s : ℝ) - (r : ℝ)) := by
    dsimp only [J]; rw [integral_prod _ hnorm_ν]
    refine (integral_mono_ae hnorm_ν.integral_prod_left (integrable_const E₀) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [integral_add (integrable_const (1 : ℝ)) (integrable_norm_sq_of_memLp (hξ.memLp u)),
        integral_const, probReal_univ, one_smul]
      exact (hξ.one_add_integral_norm_sq_le_exp hB_cont hB_orth hM hb hσ u).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr (hu.2.trans hs)) (by positivity)))
          (add_nonneg zero_le_one (integral_nonneg fun _ ↦ sq_nonneg _)))
    · rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
        nnvolume_Ioc_toReal hrs, mul_comm]
  have hsum_coord := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin d) _ ↦ hcoord_sq i
  have hsum_D := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin d) _ ↦ (hD_sq i).2
  have hsum_N : ∑ i : Fin d, ∫ ω, (N i ω) ^ 2 ∂P =
      ∑ i : Fin d, ∑ k : κ, ∫ p, (g i k p.1 p.2) ^ 2 ∂(ν.prod P) :=
    Finset.sum_congr rfl fun i _ ↦ hN_sq i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_coord hsum_D
  have hsr_nn : 0 ≤ (s : ℝ) - (r : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrs)
  have hsr_T : (s : ℝ) - (r : ℝ) ≤ (T : ℝ) := by linarith [NNReal.coe_le_coe.mpr hs, r.coe_nonneg]
  have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  rw [integral_norm_sq_eq_sum (f := fun ω ↦ ξ s ω - ξ r ω) fun i ↦
    ((hξ.coord i).memLp_X s).sub ((hξ.coord i).memLp_X r)]; simp only [PiLp.sub_apply]
  have hD_le := hsum_D.trans (mul_le_mul_of_nonneg_left hsum_a hsr_nn)
  refine (?_ : _ ≤ 2 * M * (1 + (T : ℝ)) * J).trans
    ((mul_le_mul_of_nonneg_left hν_bound (by positivity)).trans_eq (by dsimp only [E₀]; ring))
  nlinarith [hsum_coord, mul_le_mul_of_nonneg_right hsr_T (mul_nonneg hM hJ_nn),
    mul_le_mul_of_nonneg_left hD_le zero_le_two,
    mul_le_mul_of_nonneg_left (hsum_N.trans_le hsum_g) zero_le_two]

/-- **Mao's mean-square increment bound ($p = 2$)** on `[0, T]`: for all `s, r ≤ T`,
`E[‖ξ_s - ξ_r‖²] ≤ 2 * M * (1 + E[‖ξ₀‖²]) * (1 + T) * exp(2 * (√M + M / 2) * T) * |s - r|`. -/
theorem IsMultiItoSDESolution.integral_norm_sub_sq_le {ξ₀ : Ω → Euc(d)} {ξ : ℝ≥0 → Ω → Euc(d)}
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hB_orth : IsCrossOrthogonalBrownian ℱ B P hB) (hξ : IsMultiItoSDESolution ℱ B P hB b σ ξ₀ ξ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖b x‖ ^ 2 ≤ M * (1 + ‖x‖ ^ 2))
    (hσ : ∀ x, (∑ i : Fin d, ∑ k : κ, σ x i k ^ 2) ≤ M * (1 + ‖x‖ ^ 2))
    {T s r : ℝ≥0} (hs : s ≤ T) (hr : r ≤ T) :
    ∫ ω, ‖ξ s ω - ξ r ω‖ ^ 2 ∂P ≤ 2 * M * (1 + ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P) * (1 + (T : ℝ)) *
      Real.exp (2 * (Real.sqrt M + M / 2) * (T : ℝ)) * |(s : ℝ) - (r : ℝ)| := by
  rcases le_total r s with hrs | hsr
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrs))]
    exact integral_norm_sub_sq_le_of_le hB_cont hB_orth hξ hM hb hσ hrs hs
  · rw [show (fun ω ↦ ‖ξ s ω - ξ r ω‖ ^ 2) = fun ω ↦ ‖ξ r ω - ξ s ω‖ ^ 2 from
        funext fun _ ↦ by rw [norm_sub_rev],
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsr))]
    exact integral_norm_sub_sq_le_of_le hB_cont hB_orth hξ hM hb hσ hsr hr

/-- Specialization of `IsMultiItoSDESolution.integral_norm_sub_sq_le` to `ξ₀ = fun _ ↦ x`. -/
theorem IsMultiItoSDESolution.integral_norm_sub_sq_le_const {x : Euc(d)} {ξ : ℝ≥0 → Ω → Euc(d)}
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hB_orth : IsCrossOrthogonalBrownian ℱ B P hB)
    (hξ : IsMultiItoSDESolution ℱ B P hB b σ (fun _ ↦ x) ξ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, ‖b y‖ ^ 2 ≤ M * (1 + ‖y‖ ^ 2))
    (hσ : ∀ y, (∑ i : Fin d, ∑ k : κ, σ y i k ^ 2) ≤ M * (1 + ‖y‖ ^ 2))
    {T s r : ℝ≥0} (hs : s ≤ T) (hr : r ≤ T) :
    ∫ ω, ‖ξ s ω - ξ r ω‖ ^ 2 ∂P ≤ 2 * M * (1 + ‖x‖ ^ 2) * (1 + (T : ℝ)) *
      Real.exp (2 * (Real.sqrt M + M / 2) * (T : ℝ)) * |(s : ℝ) - (r : ℝ)| := by
  simpa only [integral_const, probReal_univ, one_smul] using
    hξ.integral_norm_sub_sq_le hB_cont hB_orth hM hb hσ hs hr
end MomentAndUniqueness

/-! ### 4. Second-Order Parabolic Differential Generator and Classical Cauchy Solutions -/

/-- `i`-th Euclidean coordinate partial derivative `(∂_i φ)(z) = Dφ(z)(e_i)` on `ℝ^N`. -/
def eucCoordPartial {N : ℕ} (i : Fin N) (φ : Euc(N) → ℝ) (z : Euc(N)) : ℝ :=
  fderiv ℝ φ z (EuclideanSpace.single i 1)

theorem eucCoordPartial_def {N : ℕ} (i : Fin N) (φ : Euc(N) → ℝ) :
    eucCoordPartial i φ = fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1) := by rfl

@[simp, grind =] theorem eucCoordPartial_apply {N : ℕ} (i : Fin N) (φ : Euc(N) → ℝ) (z : Euc(N)) :
    eucCoordPartial i φ z = fderiv ℝ φ z (EuclideanSpace.single i 1) := by rfl

section ParabolicCauchy
variable {κ : Type*} [Fintype κ] {N : ℕ}

/-- Second-order parabolic differential generator
`(ℒ_{b,σ,c} φ)(z) = (1/2) ∑_{i,j} (σ(z) σ(z)ᵀ)_{i,j} ∂_i ∂_j φ(z) + ∑_i b_i(z) ∂_i φ(z)
  + c(z) φ(z)` on `EuclideanSpace ℝ (Fin N)`. -/
def parabolicGenerator (b : Euc(N) → Euc(N)) (σ : Euc(N) → Matrix (Fin N) κ ℝ)
    (c φ : Euc(N) → ℝ) (z : Euc(N)) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N,
      (σ z * (σ z)ᵀ) i j * eucCoordPartial i (eucCoordPartial j φ) z) +
    (∑ i : Fin N, (b z).ofLp i * eucCoordPartial i φ z) + c z * φ z

theorem parabolicGenerator_def (b : Euc(N) → Euc(N)) (σ : Euc(N) → Matrix (Fin N) κ ℝ)
    (c φ : Euc(N) → ℝ) : parabolicGenerator b σ c φ = fun z ↦
      (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N,
          (σ z * (σ z)ᵀ) i j * eucCoordPartial i (eucCoordPartial j φ) z) +
        (∑ i : Fin N, (b z).ofLp i * eucCoordPartial i φ z) + c z * φ z := by rfl

@[simp, grind =] theorem parabolicGenerator_apply (b : Euc(N) → Euc(N))
    (σ : Euc(N) → Matrix (Fin N) κ ℝ) (c φ : Euc(N) → ℝ) (z : Euc(N)) :
    parabolicGenerator b σ c φ z = (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N,
        (σ z * (σ z)ᵀ) i j * eucCoordPartial i (eucCoordPartial j φ) z) +
      (∑ i : Fin N, (b z).ofLp i * eucCoordPartial i φ z) + c z * φ z := by rfl

/-- Classical solution predicate for `∂_t u = ℒ_{b,σ,c} u` on `(0, T] × ℝ^N` with `u(0, ·) = g`,
joint continuity on `[0, T] × ℝ^N`, joint continuity of `∂_t u`, `∂_i u`, `∂_i ∂_j u` on
`(0, T] × ℝ^N`, and quadratic spatial growth `|u(t, z)| ≤ C_u * (1 + ‖z‖ ^ 2)`. -/
def IsClassicalParabolicCauchySolution (b : Euc(N) → Euc(N)) (σ : Euc(N) → Matrix (Fin N) κ ℝ)
    (c g : Euc(N) → ℝ) (T : ℝ) (u : ℝ → Euc(N) → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × Euc(N) ↦ u p.1 p.2) (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (u t)) ∧
    (∀ t ∈ Set.Ioc 0 T, ∀ z : Euc(N), DifferentiableAt ℝ (fun s ↦ u s z) t) ∧
    (ContinuousOn (fun p : ℝ × Euc(N) ↦ deriv (fun s ↦ u s p.2) p.1) (Ioc 0 T ×ˢ univ) ∧
      (∀ i, ContinuousOn (fun p : ℝ × Euc(N) ↦ eucCoordPartial i (u p.1) p.2) (Ioc 0 T ×ˢ univ)) ∧
      (∀ i j, ContinuousOn (fun p : ℝ × Euc(N) ↦
        eucCoordPartial i (eucCoordPartial j (u p.1)) p.2) (Ioc 0 T ×ˢ univ))) ∧
    (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ∈ Icc 0 T, ∀ z : Euc(N), |u t z| ≤ C_u * (1 + ‖z‖ ^ 2)) ∧
    (∀ t ∈ Set.Ioc 0 T, ∀ z, deriv (fun s ↦ u s z) t = parabolicGenerator b σ c (u t) z) ∧
    (∀ z : Euc(N), u 0 z = g z)

theorem isClassicalParabolicCauchySolution_def (b : Euc(N) → Euc(N))
    (σ : Euc(N) → Matrix (Fin N) κ ℝ) (c g : Euc(N) → ℝ) (T : ℝ) (u : ℝ → Euc(N) → ℝ) :
    IsClassicalParabolicCauchySolution b σ c g T u =
      (ContinuousOn (fun p : ℝ × Euc(N) ↦ u p.1 p.2) (Icc 0 T ×ˢ univ) ∧
        (∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (u t)) ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ z : Euc(N), DifferentiableAt ℝ (fun s ↦ u s z) t) ∧
        (ContinuousOn (fun p : ℝ × Euc(N) ↦ deriv (fun s ↦ u s p.2) p.1) (Ioc 0 T ×ˢ univ) ∧
          (∀ i, ContinuousOn (fun p : ℝ × Euc(N) ↦ eucCoordPartial i (u p.1) p.2)
            (Ioc 0 T ×ˢ univ)) ∧
          (∀ i j, ContinuousOn (fun p : ℝ × Euc(N) ↦
            eucCoordPartial i (eucCoordPartial j (u p.1)) p.2) (Ioc 0 T ×ˢ univ))) ∧
        (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ∈ Icc 0 T, ∀ z : Euc(N), |u t z| ≤ C_u * (1 + ‖z‖ ^ 2)) ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ z, deriv (fun s ↦ u s z) t = parabolicGenerator b σ c (u t) z) ∧
        (∀ z : Euc(N), u 0 z = g z)) := by rfl

@[simp, grind =] theorem isClassicalParabolicCauchySolution_iff {b : Euc(N) → Euc(N)}
    {σ : Euc(N) → Matrix (Fin N) κ ℝ} {c g : Euc(N) → ℝ} {T : ℝ} {u : ℝ → Euc(N) → ℝ} :
    IsClassicalParabolicCauchySolution b σ c g T u ↔
      ContinuousOn (fun p : ℝ × Euc(N) ↦ u p.1 p.2) (Icc 0 T ×ˢ univ) ∧
        (∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (u t)) ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ z : Euc(N), DifferentiableAt ℝ (fun s ↦ u s z) t) ∧
        (ContinuousOn (fun p : ℝ × Euc(N) ↦ deriv (fun s ↦ u s p.2) p.1) (Ioc 0 T ×ˢ univ) ∧
          (∀ i, ContinuousOn (fun p : ℝ × Euc(N) ↦ eucCoordPartial i (u p.1) p.2)
            (Ioc 0 T ×ˢ univ)) ∧
          (∀ i j, ContinuousOn (fun p : ℝ × Euc(N) ↦
            eucCoordPartial i (eucCoordPartial j (u p.1)) p.2) (Ioc 0 T ×ˢ univ))) ∧
        (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ∈ Icc 0 T, ∀ z : Euc(N), |u t z| ≤ C_u * (1 + ‖z‖ ^ 2)) ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ z, deriv (fun s ↦ u s z) t = parabolicGenerator b σ c (u t) z) ∧
        (∀ z : Euc(N), u 0 z = g z) := by rfl
end ParabolicCauchy

/-! ### 5. Domain-Authentic Witnesses and Growth-Factor Sharpness -/

/-- Spatially homogeneous positive witness for `IsClassicalParabolicCauchySolution`: for any `b`,
`σ`, `c₀`, `g₀`, and `T : ℝ`, `u(t, z) = g₀ * exp(c₀ * t)` solves `∂_t u = ℒ_{b,σ,c₀} u`. -/
theorem isClassicalParabolicCauchySolution_exp_const {κ : Type*} [Fintype κ] {N : ℕ}
    (b : Euc(N) → Euc(N)) (σ : Euc(N) → Matrix (Fin N) κ ℝ) (c₀ g₀ T : ℝ) :
    IsClassicalParabolicCauchySolution b σ (fun _ ↦ c₀) (fun _ ↦ g₀) T
      (fun t _ ↦ g₀ * Real.exp (c₀ * t)) := by
  have hderiv (t : ℝ) : deriv (fun s : ℝ ↦ g₀ * Real.exp (c₀ * s)) t =
      c₀ * (g₀ * Real.exp (c₀ * t)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ g₀ * Real.exp (c₀ * s))
        (g₀ * (Real.exp (c₀ * t) * c₀)) t := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul c₀).exp).const_mul g₀
    rw [hd.deriv]; ring
  have hp1 (i : Fin N) (t : ℝ) :
      eucCoordPartial i (fun _ : Euc(N) ↦ g₀ * Real.exp (c₀ * t)) = 0 := by ext z; simp
  have hp2 (i j : Fin N) (t : ℝ) : eucCoordPartial i (eucCoordPartial j
      (fun _ : Euc(N) ↦ g₀ * Real.exp (c₀ * t))) = 0 := by rw [hp1]; ext z; simp
  refine ⟨(continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).continuousOn,
    fun _ _ ↦ contDiff_const, fun _ _ _ ↦ ((differentiableAt_id.const_mul c₀).exp).const_mul g₀,
    ⟨?_, fun i ↦ by simp_rw [hp1]; exact continuousOn_const,
      fun i j ↦ by simp_rw [hp2]; exact continuousOn_const⟩,
    ⟨|g₀| * max 1 (Real.exp (c₀ * T)), by positivity, fun t ht z ↦ ?_⟩,
    fun t _ _ ↦ by rw [hderiv t, parabolicGenerator_apply]; simp [hp1], fun _ ↦ by simp⟩
  · simp_rw [hderiv]; exact (continuous_const.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))).continuousOn
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (c₀ * t) ≤ max 1 (Real.exp (c₀ * T)) := by
      rcases le_or_gt c₀ 0 with hc | hc
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc ht.1)).trans
          (le_max_left _ _)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc.le)).trans
          (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg g₀)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ‖z‖]))

/-- **Positive Wiener-space SDE witness**: on `MultiWienerSpace (Fin 1)`, scaled Brownian motion
`ξ_t = σ₀ • B_t` solves `IsMultiItoSDESolution` with `b = 0`, `σ = σ₀`, and `ξ₀ = 0`. -/
theorem isMultiItoSDESolution_smul_multiWienerCoord (σ₀ : ℝ) :
    IsMultiItoSDESolution (multiWienerFiltration (Fin 1))
      (multiWienerCoord (κ := Fin 1)) (multiWienerMeasure (Fin 1))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k) 0 (fun _ ↦ Matrix.of fun _ _ ↦ σ₀) 0
      (fun t ω ↦ σ₀ • WithLp.toLp 2 (fun i : Fin 1 ↦ multiWienerCoord i t ω)) := by
  let P := multiWienerMeasure (Fin 1); let ℱ := multiWienerFiltration (Fin 1)
  let B := multiWienerCoord (κ := Fin 1)
  let hB := fun k : Fin 1 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) k
  have hB_cont (k : Fin 1) : ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hbi (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  refine IsMultiItoSDESolution.of_coord fun i ↦ ?_; rcases Subsingleton.elim i 0 with rfl
  have hW_pred : IsStronglyPredictable ℱ (B 0) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (adapted_multiWienerCoord (0 : Fin 1) t).stronglyMeasurable)
      (continuous_multiWienerCoord 0)
  have hW_lp (t : ℝ≥0) : MemLp (B 0 t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le : (0 : ℝ≥0) ≤ t) 2
  refine isMultiItoProcess_iff.mpr
    ⟨stronglyMeasurable_zero, MemLp.zero, hW_pred.const_mul σ₀,
      .of_forall fun ω ↦ continuous_const.mul (continuous_multiWienerCoord 0 ω),
      fun t ↦ (hW_lp t).const_mul σ₀, hbi 0, fun _ ↦ hbi σ₀, fun t ↦ ?_⟩
  filter_upwards [((hB 0).itoIntegral_const_mul_indist (hB_cont 0) (H := 1) (hbi 1) σ₀)
    |>.ae_eq_eval t, ((hB 0).itoIntegral_one_indist (hB_cont 0)).ae_eq_eval t] with ω hcm h1
  have hcm' : (hB 0).itoIntegral (fun _ _ ↦ σ₀) t ω = σ₀ * (hB 0).itoIntegral 1 t ω := by
    simpa only [Pi.one_apply, mul_one] using hcm
  have h1' : (hB 0).itoIntegral 1 t ω = B 0 t ω := h1
  simp only [Pi.zero_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, integral_zero,
    add_zero, zero_add, Fin.sum_univ_one, Matrix.of_apply]; rw [hcm', h1']

/-- **Sharpness counterexample for Mao's increment bound**: on `MultiWienerSpace (Fin 1)` with
`b = 0`, `σ = 2`, `ξ₀ = 0`, `M = 4`, `T = s = 1/100`, `r = 0`, omitting `M` makes the bound
strictly smaller than `E[‖ξ_s - ξ_r‖²] = 4/100`. -/
theorem exists_isMultiItoSDESolution_not_bound_without_growth_factor :
    ∃ (b : Euc(1) → Euc(1)) (σ : Euc(1) → Matrix (Fin 1) (Fin 1) ℝ)
      (ξ₀ : MultiWienerSpace (Fin 1) → Euc(1)) (ξ : ℝ≥0 → MultiWienerSpace (Fin 1) → Euc(1))
      (M : ℝ) (T s r : ℝ≥0),
      IsMultiItoSDESolution (multiWienerFiltration (Fin 1))
        (multiWienerCoord (κ := Fin 1)) (multiWienerMeasure (Fin 1))
        (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k) b σ ξ₀ ξ ∧
      0 < M ∧ (∀ x, ‖b x‖ ^ 2 ≤ M * (1 + ‖x‖ ^ 2)) ∧
      (∀ x, (∑ i : Fin 1, ∑ k : Fin 1, σ x i k ^ 2) ≤ M * (1 + ‖x‖ ^ 2)) ∧ s ≤ T ∧ r ≤ T ∧
      2 * (1 + ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂(multiWienerMeasure (Fin 1))) * (1 + (T : ℝ)) *
          Real.exp (2 * (Real.sqrt M + M / 2) * (T : ℝ)) * |(s : ℝ) - (r : ℝ)| <
        ∫ ω, ‖ξ s ω - ξ r ω‖ ^ 2 ∂(multiWienerMeasure (Fin 1)) := by
  let P := multiWienerMeasure (Fin 1); let B := multiWienerCoord (κ := Fin 1)
  let ξ (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) : Euc(1) :=
    (2 : ℝ) • WithLp.toLp 2 (fun i : Fin 1 ↦ B i t ω)
  let T : ℝ≥0 := (1 : ℝ≥0) / 100
  refine ⟨0, fun _ ↦ Matrix.of fun _ _ ↦ 2, 0, ξ, 4, T, T, 0,
    isMultiItoSDESolution_smul_multiWienerCoord 2, by norm_num,
    fun x ↦ by simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero]; positivity,
    fun x ↦ by simp only [Fin.sum_univ_one, Matrix.of_apply]; nlinarith [sq_nonneg ‖x‖],
    le_rfl, zero_le, ?_⟩
  have hT_coe : (T : ℝ) = 1 / 100 := by simp [T]
  have hnorm_eq : (fun ω ↦ ‖ξ T ω - ξ 0 ω‖ ^ 2) = fun ω ↦ 4 * (B 0 T ω - B 0 0 ω) ^ 2 := by
    ext ω; rw [norm_sq_eq_sum_sq, Fin.sum_univ_one]
    simp only [ξ, B, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, multiWienerCoord_zero]; ring
  have hlhs : ∫ ω, ‖ξ T ω - ξ 0 ω‖ ^ 2 ∂P = 4 / 100 := by
    have hm := integral_pow_two_mul_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le : 0 ≤ T) 1
    rw [hnorm_eq, integral_const_mul]
    change 4 * ∫ ω, (multiWienerCoord 0 T ω - multiWienerCoord 0 0 ω) ^ (2 * 1) ∂P = 4 / 100
    rw [hm, hT_coe]; norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp_le : Real.exp (2 / 25 : ℝ) ≤ 25 / 23 := by
    have h1 := Real.add_one_le_exp (-2 / 25 : ℝ)
    rw [show (-2 / 25 : ℝ) = -(2 / 25 : ℝ) by ring, Real.exp_neg] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 / 25 : ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos (2 / 25 : ℝ)).ne'] at hmul; linarith
  rw [hlhs]; simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, integral_zero, add_zero,
    NNReal.coe_zero, sub_zero, hT_coe, hsqrt4]
  rw [abs_of_nonneg (by norm_num), show 2 * (2 + (4 : ℝ) / 2) * (1 / 100) = 2 / 25 by norm_num]
  nlinarith

end ProbabilityTheory
