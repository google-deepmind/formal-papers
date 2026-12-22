module

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Vector Itô Integration by Parts, Carathéodory Predictability, and $L^2$ Limits

This module provides reusable vector-valued stochastic calculus infrastructure on an arbitrary
filtered probability space `(Ω, mΩ, ℱ, P)` driven by a finite family of independent continuous
filtered Brownian motions `hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P` (without ambient
completeness or right-continuity hypotheses):

1. **Vector Itô integration by parts and initial congruence**:
   `ProbabilityTheory.IsVectorMultiItoProcess.integrable_inner_ibp`,
   `ProbabilityTheory.IsVectorMultiItoProcess.integral_inner_sub_eq`, and
   `ProbabilityTheory.IsVectorMultiItoProcess.congr_init`.
2. **Time-integral $L^2$ and path-continuity estimates for `BrownianIntegrable`**:
   `ProbabilityTheory.memLp_integral_Ioc_of_brownianIntegrable`,
   `ProbabilityTheory.integral_sq_integral_Ioc_le_of_brownianIntegrable`, and
   `ProbabilityTheory.ae_continuous_integral_Ioc_of_brownianIntegrable`.
3. **Carathéodory measurability and `BrownianIntegrable` closure**:
   `ProbabilityTheory.stronglyMeasurable_caratheodory_comp`,
   `ProbabilityTheory.isStronglyPredictable_caratheodory_comp`, and
   `ProbabilityTheory.brownianIntegrable_caratheodory_comp`.
4. **Cauchy $L^2$-limit extraction**:
   `ProbabilityTheory.exists_brownianIntegrable_vec_ae_eq_of_tendsto_eLpNorm` and
   `ProbabilityTheory.exists_stronglyMeasurable_vec_ae_eq_of_tendsto_eLpNorm`.

## References

* Shaolin Ji, Shige Peng, Ying Peng, Xichuan Zhang, *A Novel Control Method for Solving
  High-Dimensional Hamiltonian Systems Through Deep Neural Networks*, arXiv:2111.02636 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Vector Itô Integration by Parts and Initial Congruence -/

section VectorIBP

variable {Ω ι n : Type*} [Fintype ι] [Fintype n] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

/-- Joint `(timeMeasure t).prod P`-integrability of the vector Itô integration-by-parts
integrand `⟪X_s, c_s⟫ + ⟪Y_s, a_s⟫ + ∑ j, ⟪b_{j,s}, d_{j,s}⟫`. -/
theorem IsVectorMultiItoProcess.integrable_inner_ibp [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ Y₀ : Ω → EuclideanSpace ℝ n}
    {a c : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b d : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    (hY : IsVectorMultiItoProcess ℱ W P hW Y Y₀ c d) (t : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪X p.1 p.2, c p.1 p.2⟫_ℝ + ⟪Y p.1 p.2, a p.1 p.2⟫_ℝ +
          ∑ j : ι, ⟪b j p.1 p.2, d j p.1 p.2⟫_ℝ)
      ((timeMeasure t).prod P) := by
  have hcoord (i : n) :=
    (hX.coord i).integrable_ibp_integrand hW_cont (hY.coord i) t
  have hsum := integrable_finsetSum Finset.univ fun i _ ↦ hcoord i
  refine hsum.congr (.of_forall fun p ↦ ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.sum_add_distrib]
  have hswap : (∑ x : n, ∑ j : ι, (b j p.1 p.2).ofLp x * (d j p.1 p.2).ofLp x) =
      ∑ j : ι, ∑ x : n, (d j p.1 p.2).ofLp x * (b j p.1 p.2).ofLp x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hswap]
  congr 1
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Vector multi-Brownian Itô integration-by-parts formula**:
$$\mathbb{E}[\langle X_t, Y_t \rangle] - \mathbb{E}[\langle X_0, Y_0 \rangle]
  = \int_{(0, t] \times \Omega} \Bigl(\langle X_s, c_s \rangle + \langle Y_s, a_s \rangle
    + \sum_{j \in \iota} \langle b_{j,s}, d_{j,s} \rangle\Bigr)\,
    \mathrm{d}(\mathrm{timeMeasure}\,t \otimes P).$$ -/
theorem IsVectorMultiItoProcess.integral_inner_sub_eq [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ Y₀ : Ω → EuclideanSpace ℝ n}
    {a c : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b d : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    (hY : IsVectorMultiItoProcess ℱ W P hW Y Y₀ c d) (t : ℝ≥0) :
    (∫ ω, ⟪X t ω, Y t ω⟫_ℝ ∂P) - (∫ ω, ⟪X₀ ω, Y₀ ω⟫_ℝ ∂P) =
      ∫ p, (⟪X p.1 p.2, c p.1 p.2⟫_ℝ + ⟪Y p.1 p.2, a p.1 p.2⟫_ℝ +
        ∑ j : ι, ⟪b j p.1 p.2, d j p.1 p.2⟫_ℝ) ∂((timeMeasure t).prod P) := by
  have hint_t (i : n) : Integrable (fun ω ↦ (X t ω).ofLp i * (Y t ω).ofLp i) P :=
    ((hX.coord i).memLp_X t).integrable_mul ((hY.coord i).memLp_X t)
  have hint_0 (i : n) : Integrable (fun ω ↦ (X₀ ω).ofLp i * (Y₀ ω).ofLp i) P :=
    ((hX.coord i).memLp_init).integrable_mul ((hY.coord i).memLp_init)
  have hcoord (i : n) :=
    (hX.coord i).integral_mul_sub_eq hW_cont hW_orth (hY.coord i) t
  have hsum : (∑ i : n, ∫ ω, (X t ω).ofLp i * (Y t ω).ofLp i ∂P) -
      (∑ i : n, ∫ ω, (X₀ ω).ofLp i * (Y₀ ω).ofLp i ∂P) =
      ∑ i : n, ∫ p, ((X p.1 p.2).ofLp i * (c p.1 p.2).ofLp i +
        (Y p.1 p.2).ofLp i * (a p.1 p.2).ofLp i +
        ∑ j : ι, (b j p.1 p.2).ofLp i * (d j p.1 p.2).ofLp i) ∂((timeMeasure t).prod P) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_t i,
    ← integral_finsetSum Finset.univ fun i _ ↦ hint_0 i,
    ← integral_finsetSum Finset.univ fun i _ ↦
      (hX.coord i).integrable_ibp_integrand hW_cont (hY.coord i) t] at hsum
  have hL : (∫ ω, ⟪X t ω, Y t ω⟫_ℝ ∂P) =
      ∫ ω, ∑ i : n, (X t ω).ofLp i * (Y t ω).ofLp i ∂P := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h0 : (∫ ω, ⟪X₀ ω, Y₀ ω⟫_ℝ ∂P) =
      ∫ ω, ∑ i : n, (X₀ ω).ofLp i * (Y₀ ω).ofLp i ∂P := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hR : (∫ p, (⟪X p.1 p.2, c p.1 p.2⟫_ℝ + ⟪Y p.1 p.2, a p.1 p.2⟫_ℝ +
        ∑ j : ι, ⟪b j p.1 p.2, d j p.1 p.2⟫_ℝ) ∂((timeMeasure t).prod P)) =
      ∫ p, ∑ i : n, ((X p.1 p.2).ofLp i * (c p.1 p.2).ofLp i +
        (Y p.1 p.2).ofLp i * (a p.1 p.2).ofLp i +
        ∑ j : ι, (b j p.1 p.2).ofLp i * (d j p.1 p.2).ofLp i) ∂((timeMeasure t).prod P) := by
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [Finset.sum_add_distrib]
    have hswap : (∑ j : ι, ∑ x : n, (d j p.1 p.2).ofLp x * (b j p.1 p.2).ofLp x) =
        ∑ x : n, ∑ j : ι, (b j p.1 p.2).ofLp x * (d j p.1 p.2).ofLp x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hswap]
    congr 1
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hL, h0, hR]
  exact hsum

/-- Replace the initial value of an `IsVectorMultiItoProcess` by a `P`-a.e. equal
`ℱ 0`-strongly measurable `L²(P)` random vector. -/
theorem IsVectorMultiItoProcess.congr_init
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ X₀' : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    (hX₀_sm : StronglyMeasurable[ℱ 0] X₀') (hX₀_lp : MemLp X₀' 2 P)
    (hX₀_ae : X₀' =ᵐ[P] X₀) :
    IsVectorMultiItoProcess ℱ W P hW X X₀' a b := fun i ↦ by
  rw [isMultiItoProcess_iff]
  refine ⟨(stronglyMeasurable_euclidean_iff.mp hX₀_sm) i,
    (memLp_two_euclidean_iff.mp hX₀_lp) i,
    (hX i).isStronglyPredictable_X, (hX i).ae_continuous_X, (hX i).memLp_X,
    (hX i).brownianIntegrable_drift, (hX i).brownianIntegrable_diff, fun t ↦ ?_⟩
  filter_upwards [(hX i).ae_eq t, hX₀_ae] with ω ht h0
  have h0i : (X₀' ω).ofLp i = (X₀ ω).ofLp i :=
    congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) h0
  rw [ht, h0i]

end VectorIBP

/-! ### 2. Time-Integral $L^2$ and Continuity Estimates for `BrownianIntegrable` -/

section TimeIntegrals

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

private lemma memLp_and_integral_sq_integral_Ioc_le_core [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 T, H s ω ∂nnvolume) 2 P ∧
      ∫ ω, (∫ s in Set.Ioc 0 T, H s ω ∂nnvolume) ^ 2 ∂P ≤
        (T : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
    (hH.memLp_timeMeasure T).integrable_sq
  have hsq_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_prod.integral_prod_right
  have habs_meas : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) P := by
    have habs_prod : Integrable (fun p : ℝ≥0 × Ω ↦ |H p.1 p.2|) ((timeMeasure T).prod P) :=
      ((hH.memLp_timeMeasure T).integrable one_le_two).abs
    simpa only [timeMeasure_eq_nnvolume_restrict] using
      habs_prod.integral_prod_right.aestronglyMeasurable
  have hae_cs : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ≤
        (T : ℝ) * ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume := by
    filter_upwards [hsq_prod.prod_left_ae,
      ((hH.memLp_timeMeasure T).integrable one_le_two).prod_left_ae] with ω hωsq hωm
    exact sq_setIntegral_Ioc_abs_le
      ((memLp_two_iff_integrable_sq hωm.aestronglyMeasurable).mpr hωsq)
  have habs_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) 2 P :=
    (memLp_two_iff_integrable_sq habs_meas).mpr
      ((hsq_int.const_mul (T : ℝ)).mono' (habs_meas.pow 2) (hae_cs.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω))
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 T, H s ω ∂nnvolume) P :=
    (((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted T).mono
      (ℱ.le T)).aestronglyMeasurable
  have hmem : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 T, H s ω ∂nnvolume) 2 P := by
    refine habs_lp.mono hmeas (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)
  refine ⟨hmem, ?_⟩
  calc ∫ ω, (∫ s in Set.Ioc 0 T, H s ω ∂nnvolume) ^ 2 ∂P
      ≤ ∫ ω, (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ∂P := by
        refine integral_mono_ae hmem.integrable_sq habs_lp.integrable_sq (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [← sq_abs (∫ s in Set.Ioc 0 T, H s ω ∂nnvolume)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)
    _ ≤ ∫ ω, (T : ℝ) * (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ∂P :=
        integral_mono_ae habs_lp.integrable_sq (hsq_int.const_mul (T : ℝ)) hae_cs
    _ = (T : ℝ) * ∫ ω, (∫ s, (H s ω) ^ 2 ∂(timeMeasure T)) ∂P := by
        rw [integral_const_mul]; simp only [timeMeasure_eq_nnvolume_restrict]
    _ = (T : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
        rw [integral_prod_symm _ hsq_prod]

/-- The drift integral `ω ↦ ∫ s in Set.Ioc 0 T, H s ω ∂nnvolume` of a `BrownianIntegrable`
process belongs to `L²(P)`. -/
theorem memLp_integral_Ioc_of_brownianIntegrable [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 T, H s ω ∂nnvolume) 2 P :=
  (memLp_and_integral_sq_integral_Ioc_le_core hH T).1

/-- Cauchy–Schwarz $L^2$ bound for the time integral of a `BrownianIntegrable` process:
$$\mathbb{E}\!\left[\Bigl(\int_0^T H_s\,ds\Bigr)^2\right]
  \le T \int_{(0, T] \times \Omega} H_s(\omega)^2\,
  \mathrm{d}(\mathrm{timeMeasure}\,T \otimes P).$$ -/
theorem integral_sq_integral_Ioc_le_of_brownianIntegrable [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    ∫ ω, (∫ s in Set.Ioc 0 T, H s ω ∂nnvolume) ^ 2 ∂P ≤
      (T : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) :=
  (memLp_and_integral_sq_integral_Ioc_le_core hH T).2

/-- Almost every sample path of `t ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume` is continuous for a
`BrownianIntegrable` process. -/
theorem ae_continuous_integral_Ioc_of_brownianIntegrable [SFinite P] {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
  filter_upwards [hH.locallyBrownianIntegrable.ae_integrableOn] with ω hω
  exact continuous_integral_Ioc_of_forall_integrable hω

end TimeIntegrals

/-! ### 3. Carathéodory Measurability and `BrownianIntegrable` Closure -/

section Caratheodory

/-- **Carathéodory measurability lemma** (`ℝ`-valued): if `F : S → W → ℝ` is measurable in `s : S`
for each fixed `w : W` and continuous in `w : W` for each fixed `s : S` on a separable
pseudometric space `W`, and `u : S → W` is measurable, then `s ↦ F s (u s)` is strongly
measurable. -/
theorem stronglyMeasurable_caratheodory_comp {S W : Type*} [MeasurableSpace S]
    [PseudoMetricSpace W] [TopologicalSpace.SeparableSpace W] [MeasurableSpace W]
    [BorelSpace W] [Nonempty W] {F : S → W → ℝ} {u : S → W}
    (hF_meas : ∀ w : W, Measurable (fun s ↦ F s w))
    (hF_cont : ∀ s : S, Continuous (F s))
    (hu_meas : Measurable u) :
    StronglyMeasurable (fun s ↦ F s (u s)) := by
  classical
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq W
  let hasMin (k j : ℕ) (w : W) : Prop :=
    j ≤ k ∧ (∀ i ≤ k, dist w (D j) ≤ dist w (D i)) ∧
      (∀ i < j, dist w (D j) < dist w (D i))
  have hset_meas (k j : ℕ) : MeasurableSet {s : S | hasMin k j (u s)} := by
    have h1 : MeasurableSet {s : S | j ≤ k} :=
      if h : j ≤ k then by simp [h] else by simp [h]
    have h2 : MeasurableSet (⋂ i ≤ k, {s : S | dist (u s) (D j) ≤ dist (u s) (D i)}) :=
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le ((continuous_id.dist continuous_const).measurable.comp hu_meas)
          ((continuous_id.dist continuous_const).measurable.comp hu_meas)
    have h3 : MeasurableSet (⋂ i < j, {s : S | dist (u s) (D j) < dist (u s) (D i)}) :=
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt ((continuous_id.dist continuous_const).measurable.comp hu_meas)
          ((continuous_id.dist continuous_const).measurable.comp hu_meas)
    convert h1.inter (h2.inter h3) using 1
    ext s; simp [hasMin]
  let idx (k : ℕ) (w : W) : ℕ :=
    let hasLe (j : ℕ) : Prop := j ≤ k ∧ ∀ i ≤ k, dist w (D j) ≤ dist w (D i)
    have hex : ∃ j, hasLe j := by
      obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range (k + 1))
        (fun j ↦ dist w (D j)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
      exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj),
        fun i hi ↦ hmin i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))⟩
    Nat.find hex
  have hidx_mem (k : ℕ) (w : W) : hasMin k (idx k w) w := by
    let hasLe (j : ℕ) : Prop := j ≤ k ∧ ∀ i ≤ k, dist w (D j) ≤ dist w (D i)
    have hex : ∃ j, hasLe j := by
      obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range (k + 1))
        (fun j ↦ dist w (D j)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
      exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj),
        fun i hi ↦ hmin i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))⟩
    have hs := Nat.find_spec hex
    refine ⟨hs.1, hs.2, fun i hij ↦ ?_⟩
    by_contra hle
    push Not at hle
    have hi_le : hasLe i := ⟨hij.le.trans hs.1, fun m hm ↦ hle.trans (hs.2 m hm)⟩
    exact (Nat.find_min hex hij) hi_le
  have hidx_uniq (k j : ℕ) (w : W) (hj : hasMin k j w) : idx k w = j := by
    have hi := hidx_mem k w
    rcases lt_trichotomy (idx k w) j with h1 | h1 | h1
    · exact absurd (hj.2.2 (idx k w) h1) (not_lt_of_ge (hi.2.1 j hj.1))
    · exact h1
    · exact absurd (hi.2.2 j h1) (not_lt_of_ge (hj.2.1 (idx k w) hi.1))
  let approx (k : ℕ) (s : S) : ℝ :=
    ∑ j ∈ Finset.range (k + 1), if hasMin k j (u s) then F s (D j) else 0
  have happrox_eq (k : ℕ) (s : S) : approx k s = F s (D (idx k (u s))) := by
    have hmem : idx k (u s) ∈ Finset.range (k + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hidx_mem k (u s)).1)
    dsimp only [approx]
    rw [Finset.sum_eq_single (idx k (u s))]
    · rw [ite_eq_left (hidx_mem k (u s))]
    · intro j _ hne
      rw [ite_eq_right fun h ↦ hne (hidx_uniq k j (u s) h).symm]
    · intro hnot; exact absurd hmem hnot
  have happrox_meas (k : ℕ) : Measurable (approx k) :=
    Finset.measurable_sum (Finset.range (k + 1)) fun j _ ↦
      Measurable.ite (hset_meas k j) (hF_meas (D j)) measurable_const
  have hlim (s : S) : Tendsto (fun k ↦ approx k s) atTop (𝓝 (F s (u s))) := by
    have hD_lim : Tendsto (fun k ↦ D (idx k (u s))) atTop (𝓝 (u s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨j₀, hj₀⟩ := Metric.denseRange_iff.mp hD (u s) ε hε
      refine ⟨j₀, fun k hk ↦ ?_⟩
      rw [dist_comm]
      exact ((hidx_mem k (u s)).2.1 j₀ hk).trans_lt hj₀
    exact ((hF_cont s).tendsto (u s) |>.comp hD_lim).congr fun k ↦ (happrox_eq k s).symm
  exact (measurable_of_tendsto_metrizable happrox_meas
    (tendsto_pi_nhds.mpr hlim)).stronglyMeasurable

/-- Coordinatewise `IsStronglyPredictable` closure under Carathéodory maps taking values in
`EuclideanSpace ℝ m`. -/
theorem isStronglyPredictable_caratheodory_comp {m W : Type*}
    [PseudoMetricSpace W] [TopologicalSpace.SeparableSpace W] [MeasurableSpace W]
    [BorelSpace W] [Nonempty W]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {F : ℝ≥0 → Ω → W → EuclideanSpace ℝ m} {u : ℝ≥0 → Ω → W}
    (hF_pred : ∀ w : W, ∀ i : m, IsStronglyPredictable ℱ (fun t ω ↦ (F t ω w).ofLp i))
    (hF_cont : ∀ t : ℝ≥0, ∀ ω : Ω, Continuous (F t ω))
    (hu_meas : @Measurable (ℝ≥0 × Ω) W ℱ.predictable _ (Function.uncurry u))
    (i : m) :
    IsStronglyPredictable ℱ (fun t ω ↦ (F t ω (u t ω)).ofLp i) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact stronglyMeasurable_caratheodory_comp
    (S := ℝ≥0 × Ω) (W := W) (u := Function.uncurry u)
    (F := fun p w ↦ (F p.1 p.2 w).ofLp i)
    (fun w ↦ (hF_pred w i).measurable)
    (fun p ↦ (EuclideanSpace.proj i).continuous.comp (hF_cont p.1 p.2))
    hu_meas

/-- **`BrownianIntegrable` closure for Lipschitz Carathéodory compositions** on `[0, T]`:
if `(t, ω) ↦ 1_{t ≤ T} F t ω w` is coordinatewise `IsStronglyPredictable` for fixed `w`, `F` is
uniformly `L`-Lipschitz in `w` on `[0, T]`, `1_{t ≤ T} F t ω 0` is coordinatewise
`BrownianIntegrable`, and `u` is predictable with `MemLp 2` norm on `(timeMeasure T).prod P`, then
`(t, ω) ↦ if t ≤ T then (F t ω (u t ω)).ofLp i else 0` is `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_caratheodory_comp {m : Type*} [Fintype m] {W : Type*}
    [NormedAddCommGroup W] [SecondCountableTopology W]
    [MeasurableSpace W] [BorelSpace W]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {L : ℝ}
    {F : ℝ≥0 → Ω → W → EuclideanSpace ℝ m} {u : ℝ≥0 → Ω → W}
    (hF_pred : ∀ w : W, ∀ i : m,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (F t ω w).ofLp i else 0))
    (hF_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : W, ‖F t ω w - F t ω w'‖ ≤ L * ‖w - w'‖)
    (hF_zero : ∀ i : m, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (F t ω 0).ofLp i else 0))
    (hu_meas : @Measurable (ℝ≥0 × Ω) W ℱ.predictable _ (Function.uncurry u))
    (hu_lp : MemLp (fun p : ℝ≥0 × Ω ↦ u p.1 p.2) 2 ((timeMeasure T).prod P))
    (i : m) :
    BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (F t ω (u t ω)).ofLp i else 0) := by
  let G : ℝ≥0 → Ω → W → EuclideanSpace ℝ m :=
    fun t ω w ↦ if t ≤ T then F t ω w else 0
  have hG_pred (w : W) (j : m) : IsStronglyPredictable ℱ (fun t ω ↦ (G t ω w).ofLp j) := by
    convert hF_pred w j using 2 with t ω
    dsimp only [G]; split_ifs <;> simp
  have hG_cont (t : ℝ≥0) (ω : Ω) : Continuous (G t ω) := by
    dsimp only [G]
    by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte]
      have hM : 0 < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
      exact Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε / max L 1, div_pos hε hM, fun w' hw' ↦
        (hF_lip t ht ω w' w).trans_lt <| by
          calc L * ‖w' - w‖ ≤ max L 1 * dist w' w := by
                rw [dist_eq_norm]
                exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
            _ < max L 1 * (ε / max L 1) := mul_lt_mul_of_pos_left hw' hM
            _ = ε := mul_div_cancel₀ _ hM.ne'⟩
    · simp only [ht, ↓reduceIte]; exact continuous_const
  have hpred : IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (F t ω (u t ω)).ofLp i else 0) := by
    convert isStronglyPredictable_caratheodory_comp hG_pred hG_cont hu_meas i using 2 with t ω
    dsimp only [G]; split_ifs <;> simp
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have haesm : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then (F p.1 p.2 (u p.1 p.2)).ofLp i else 0)
      ((timeMeasure S).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  let f0Norm : ℝ≥0 × Ω → ℝ := fun p ↦ if p.1 ≤ T then ‖F p.1 p.2 0‖ else 0
  have hf0Norm_lp : MemLp f0Norm 2 ((timeMeasure S).prod P) := by
    have hvec_sm : StronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ WithLp.toLp 2 fun j : m ↦
          if p.1 ≤ T then (F p.1 p.2 0).ofLp j else 0) :=
      stronglyMeasurable_euclidean_iff.mpr fun j ↦
        (hF_zero j).isStronglyPredictable.mono ℱ.predictable_le_prod
    have hf0_eq : f0Norm = fun p : ℝ≥0 × Ω ↦
        ‖WithLp.toLp 2 fun j : m ↦ if p.1 ≤ T then (F p.1 p.2 0).ofLp j else 0‖ := by
      ext p; dsimp only [f0Norm]
      split_ifs with hp
      · exact congrArg norm (WithLp.ofLp_injective 2 rfl)
      · symm; rw [norm_eq_zero]; ext j; rfl
    have hf0_sm : StronglyMeasurable f0Norm := hf0_eq ▸ hvec_sm.norm
    refine (memLp_two_iff_integrable_sq hf0_sm.aestronglyMeasurable).mpr ?_
    have hsq_eq : (fun p : ℝ≥0 × Ω ↦ f0Norm p ^ 2) =
        fun p ↦ ∑ j : m, (if p.1 ≤ T then (F p.1 p.2 0).ofLp j else 0) ^ 2 := by
      ext p; dsimp only [f0Norm]
      split_ifs with hp
      · rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      · simp
    rw [hsq_eq]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      ((hF_zero j).memLp_timeMeasure S).integrable_sq
  have hu_S : MemLp (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then ‖u p.1 p.2‖ else 0) 2
      ((timeMeasure S).prod P) := by
    let μT := (timeMeasure T).prod P
    let μS := (timeMeasure S).prod P
    have hu_sm : Measurable[Prod.instMeasurableSpace] (Function.uncurry u) :=
      @Measurable.mono _ _ ℱ.predictable Prod.instMeasurableSpace _ _ _
        hu_meas ℱ.predictable_le_prod le_rfl
    have hmS : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then ‖u p.1 p.2‖ else 0) μS :=
      (Measurable.ite (measurableSet_Iic.preimage measurable_fst)
        hu_sm.norm measurable_const).aestronglyMeasurable
    have hsub_meas : μS.restrict (Iic T ×ˢ Set.univ) ≤ μT := by
      rw [← Measure.prod_restrict]
      refine Measure.prod_mono ?_ Measure.restrict_le_self
      rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
      exact Measure.restrict_mono (s := Iic T ∩ Ioc 0 S) (s' := Ioc 0 T)
        (fun _ ht ↦ ⟨ht.2.1, ht.1⟩) le_rfl
    have heLp : eLpNorm (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then ‖u p.1 p.2‖ else 0) 2 μS ≤
        eLpNorm (fun p : ℝ≥0 × Ω ↦ u p.1 p.2) 2 μT := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmS,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hu_lp.aestronglyMeasurable]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      calc ∫⁻ p, ‖if p.1 ≤ T then ‖u p.1 p.2‖ else 0‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μS
          = ∫⁻ p in Iic T ×ˢ Set.univ,
              ‖if p.1 ≤ T then ‖u p.1 p.2‖ else 0‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μS := by
            symm; refine setLIntegral_eq_of_support_subset fun p hp ↦ ⟨?_, trivial⟩
            by_contra hnot
            have hnot' : ¬p.1 ≤ T := hnot
            exact hp (by
              dsimp only
              rw [ite_eq_right hnot', eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)])
        _ ≤ ∫⁻ p in Iic T ×ˢ Set.univ, ‖u p.1 p.2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μS := by
            refine setLIntegral_mono_ae (by fun_prop) (.of_forall fun p hp ↦ ?_)
            have hpt : p.1 ≤ T := hp.1
            rw [ite_eq_left hpt, eNorm_norm]
        _ ≤ ∫⁻ p, ‖u p.1 p.2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μT := lintegral_mono' hsub_meas le_rfl
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (heLp.trans_lt hu_lp.eLpNorm_lt_top)
  refine (hf0Norm_lp.add (hu_S.const_mul (max L 0))).mono haesm (.of_forall fun p ↦ ?_)
  change ‖if p.1 ≤ T then (F p.1 p.2 (u p.1 p.2)).ofLp i else 0‖ ≤
    ‖f0Norm p + max L 0 * if p.1 ≤ T then ‖u p.1 p.2‖ else 0‖
  dsimp only [f0Norm]
  split_ifs with hp
  · have hnorm_i : ‖(F p.1 p.2 (u p.1 p.2)).ofLp i‖ ≤ ‖F p.1 p.2 (u p.1 p.2)‖ :=
      PiLp.norm_apply_le (F p.1 p.2 (u p.1 p.2)) i
    have htri := norm_le_norm_sub_add (F p.1 p.2 (u p.1 p.2)) (F p.1 p.2 0)
    have hlip := hF_lip p.1 hp p.2 (u p.1 p.2) 0
    rw [sub_zero] at hlip
    have hmul : L * ‖u p.1 p.2‖ ≤ max L 0 * ‖u p.1 p.2‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hnn : 0 ≤ ‖F p.1 p.2 0‖ + max L 0 * ‖u p.1 p.2‖ := by positivity
    rw [Real.norm_of_nonneg hnn]
    linarith [hnorm_i, htri, hlip, hmul]
  · simp

end Caratheodory

/-! ### 4. Cauchy $L^2$-Limit Extraction for Predictable and Terminal Processes -/

section CauchyLimits

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Extract a coordinatewise `BrownianIntegrable` vector process vanishing for `t > T` from a
coordinatewise `eLpNorm`-Cauchy sequence on `(timeMeasure T).prod P`. -/
theorem exists_brownianIntegrable_vec_ae_eq_of_tendsto_eLpNorm [IsProbabilityMeasure P] {T : ℝ≥0}
    {Z : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ k, ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Z k t ω).ofLp i))
    (hcauchy : ∀ i : n, CauchySeq fun k ↦
      ((hZ k i).memLp_timeMeasure T).toLp (fun p : ℝ≥0 × Ω ↦ (Z k p.1 p.2).ofLp i)) :
    ∃ ZLim : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (ZLim t ω).ofLp i)) ∧
      (∀ t ω, T < t → ZLim t ω = 0) ∧
      ∀ i : n, Tendsto (fun k ↦ eLpNorm
        (fun p : ℝ≥0 × Ω ↦ (Z k p.1 p.2).ofLp i - (ZLim p.1 p.2).ofLp i) 2
        ((timeMeasure T).prod P)) atTop (𝓝 0) := by
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  choose g hg_tend using fun i : n ↦ cauchySeq_tendsto_of_complete (hcauchy i)
  have hg_eLp (i : n) : Tendsto (fun k ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦ (Z k p.1 p.2).ofLp i - (g i : ℝ≥0 × Ω → ℝ) p) 2 μ)
      atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ (g i)).mp (hg_tend i)).congr fun k ↦
      eLpNorm_congr_ae ?_
    filter_upwards [((hZ k i).memLp_timeMeasure T).coeFn_toLp] with p hp
    exact congrArg (· - (g i : ℝ≥0 × Ω → ℝ) p) hp
  have hex_coord (i : n) : ∃ ZLim_i : ℝ≥0 → Ω → ℝ,
      BrownianIntegrable ℱ P ZLim_i ∧
      (∀ t ω, T < t → ZLim_i t ω = 0) ∧
      Function.uncurry ZLim_i =ᵐ[μ] (g i : ℝ≥0 × Ω → ℝ) := by
    obtain ⟨φ, _, hφ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) (hg_eLp i)).exists_seq_tendsto_ae
    let ZLim_i : ℝ≥0 → Ω → ℝ := fun t ω ↦
      if t ≤ T then (Filter.limsup (fun j ↦ ((Z (φ j) t ω).ofLp i : EReal)) atTop).toReal else 0
    have hZLim_pred : IsStronglyPredictable ℱ ZLim_i := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have hmeas_seq (j : ℕ) :
          Measurable (fun q : ℝ≥0 × Ω ↦ ((Z (φ j) q.1 q.2).ofLp i : EReal)) :=
        continuous_coe_real_ereal.measurable.comp
          (hZ (φ j) i).isStronglyPredictable.measurable
      exact (Measurable.ite (ℱ.measurable_fst_predictable measurableSet_Iic)
        (Measurable.limsup hmeas_seq).ereal_toReal measurable_const).stronglyMeasurable
    have hZLim_ae : Function.uncurry ZLim_i =ᵐ[μ] (g i : ℝ≥0 × Ω → ℝ) := by
      have hnull : μ ((Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
        rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
          compl_inter_self, measure_empty, zero_mul]
      have hle_ae : ∀ᵐ q ∂μ, q.1 ≤ T := by
        filter_upwards [compl_mem_ae_iff.mpr hnull] with q hq
        exact (by by_contra hnot; exact hq ⟨hnot, trivial⟩ : q.1 ∈ Ioc 0 T).2
      filter_upwards [hφ_ae, hle_ae] with q hlim hqle
      change (if q.1 ≤ T then _ else 0) = g i q
      have hlim_e : Tendsto (fun j ↦ ((Z (φ j) q.1 q.2).ofLp i : EReal)) atTop
          (𝓝 (g i q : EReal)) :=
        (continuous_coe_real_ereal.tendsto (g i q)).comp hlim
      rw [ite_eq_left hqle, hlim_e.limsup_eq, EReal.toReal_coe]
    refine ⟨ZLim_i, ⟨hZLim_pred, fun S ↦ ?_⟩, fun t ω ht ↦ ?_, hZLim_ae⟩
    · rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
      have haesm (S'' : ℝ≥0) :
          AEStronglyMeasurable (Function.uncurry ZLim_i) ((timeMeasure S'').prod P) :=
        (hZLim_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
      refine lt_of_le_of_lt ?_ ((Lp.memLp (g i)).ae_eq hZLim_ae.symm).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (haesm S),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (haesm T)]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hsub_meas : ((timeMeasure S).prod P).restrict (Iic T ×ˢ Set.univ) ≤ μ := by
        rw [← Measure.prod_restrict]
        refine Measure.prod_mono ?_ Measure.restrict_le_self
        rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
        exact Measure.restrict_mono (s := Iic T ∩ Ioc 0 S) (s' := Ioc 0 T)
          (fun _ ht ↦ ⟨ht.2.1, ht.1⟩) le_rfl
      calc ∫⁻ q, ‖Function.uncurry ZLim_i q‖ₑ ^ (2 : ℝ≥0∞).toReal ∂((timeMeasure S).prod P)
          = ∫⁻ q in Iic T ×ˢ Set.univ, ‖Function.uncurry ZLim_i q‖ₑ ^ (2 : ℝ≥0∞).toReal
              ∂((timeMeasure S).prod P) := by
            symm; refine setLIntegral_eq_of_support_subset fun q hq ↦ ⟨?_, trivial⟩
            by_contra hnot
            have h0 : Function.uncurry ZLim_i q = 0 := by
              change (if q.1 ≤ T then _ else 0) = 0
              exact ite_eq_right hnot
            exact hq (by dsimp only; rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)])
        _ ≤ ∫⁻ q, ‖Function.uncurry ZLim_i q‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ :=
            lintegral_mono' hsub_meas le_rfl
    · change (if t ≤ T then _ else 0) = 0
      exact ite_eq_right (not_le_of_gt ht)
  choose ZLim_i hZLim_bi hZLim_gt hZLim_ae using hex_coord
  refine ⟨fun t ω ↦ WithLp.toLp 2 fun i ↦ ZLim_i i t ω,
    fun i ↦ by simpa only [WithLp.ofLp_toLp] using hZLim_bi i,
    fun t ω ht ↦ ?_,
    fun i ↦ (hg_eLp i).congr fun k ↦ eLpNorm_congr_ae ?_⟩
  · ext i; exact hZLim_gt i t ω ht
  · filter_upwards [hZLim_ae i] with p hp
    change (Z k p.1 p.2).ofLp i - (g i : ℝ≥0 × Ω → ℝ) p =
      (Z k p.1 p.2).ofLp i - ZLim_i i p.1 p.2
    rw [← hp]; rfl

/-- Extract an `ℱ T`-strongly measurable `MemLp 2 P` limit from a Cauchy sequence of
`StronglyMeasurable[ℱ T]` random vectors in `L²(P)`. -/
theorem exists_stronglyMeasurable_vec_ae_eq_of_tendsto_eLpNorm [Fintype n] {T : ℝ≥0}
    {X : ℕ → Ω → EuclideanSpace ℝ n}
    (hX_sm : ∀ k, StronglyMeasurable[ℱ T] (X k)) (hX_lp : ∀ k, MemLp (X k) 2 P)
    (hcauchy : ∀ i : n, CauchySeq fun k ↦
      ((memLp_two_euclidean_iff.mp (hX_lp k)) i).toLp (fun ω ↦ (X k ω).ofLp i)) :
    ∃ XLim : Ω → EuclideanSpace ℝ n,
      StronglyMeasurable[ℱ T] XLim ∧ MemLp XLim 2 P ∧
      Tendsto (fun k ↦ eLpNorm (X k - XLim) 2 P) atTop (𝓝 0) := by
  choose g hg_tend using fun i : n ↦ cauchySeq_tendsto_of_complete (hcauchy i)
  have hg_eLp (i : n) : Tendsto (fun k ↦ eLpNorm
      (fun ω ↦ (X k ω).ofLp i - (g i : Ω → ℝ) ω) 2 P) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ (g i)).mp (hg_tend i)).congr fun k ↦
      eLpNorm_congr_ae ?_
    filter_upwards [((memLp_two_euclidean_iff.mp (hX_lp k)) i).coeFn_toLp] with ω hω
    exact congrArg (· - (g i : Ω → ℝ) ω) hω
  have hex_coord (i : n) : ∃ XLim_i : Ω → ℝ,
      StronglyMeasurable[ℱ T] XLim_i ∧ MemLp XLim_i 2 P ∧ XLim_i =ᵐ[P] (g i : Ω → ℝ) := by
    obtain ⟨φ, _, hφ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) (hg_eLp i)).exists_seq_tendsto_ae
    let XLim_i : Ω → ℝ := fun ω ↦
      (Filter.limsup (fun j ↦ ((X (φ j) ω).ofLp i : EReal)) atTop).toReal
    have hsm : StronglyMeasurable[ℱ T] XLim_i := by
      let _ : MeasurableSpace Ω := ℱ T
      have hmeas_seq (j : ℕ) : Measurable (fun ω ↦ ((X (φ j) ω).ofLp i : EReal)) :=
        continuous_coe_real_ereal.measurable.comp
          ((stronglyMeasurable_euclidean_iff.mp (hX_sm (φ j))) i).measurable
      exact (Measurable.limsup hmeas_seq).ereal_toReal.stronglyMeasurable
    have hae : XLim_i =ᵐ[P] (g i : Ω → ℝ) := by
      filter_upwards [hφ_ae] with ω hlim
      have hlim_e : Tendsto (fun j ↦ ((X (φ j) ω).ofLp i : EReal)) atTop (𝓝 (g i ω : EReal)) :=
        (continuous_coe_real_ereal.tendsto (g i ω)).comp hlim
      dsimp only [XLim_i]
      rw [hlim_e.limsup_eq, EReal.toReal_coe]
    exact ⟨XLim_i, hsm, (Lp.memLp (g i)).ae_eq hae.symm, hae⟩
  choose XLim_i hXLim_sm hXLim_lp hXLim_ae using hex_coord
  let XLim : Ω → EuclideanSpace ℝ n := fun ω ↦ WithLp.toLp 2 fun i ↦ XLim_i i ω
  have hXLim_sm' : StronglyMeasurable[ℱ T] XLim :=
    stronglyMeasurable_euclidean_iff.mpr fun i ↦ hXLim_sm i
  have hXLim_lp' : MemLp XLim 2 P :=
    memLp_two_euclidean_iff.mpr fun i ↦ hXLim_lp i
  refine ⟨XLim, hXLim_sm', hXLim_lp', ?_⟩
  have hcoord_tend (i : n) :
      Tendsto (fun k ↦ eLpNorm (fun ω ↦ (X k ω).ofLp i - (XLim ω).ofLp i) 2 P) atTop (𝓝 0) :=
    (hg_eLp i).congr fun k ↦ eLpNorm_congr_ae (hXLim_ae i |>.mono fun ω hω ↦ by
      change (X k ω).ofLp i - (g i : Ω → ℝ) ω = (X k ω).ofLp i - XLim_i i ω
      rw [hω])
  have hcoord_sq_tend (i : n) :
      Tendsto (fun k ↦ ∫ ω, ((X k ω).ofLp i - (XLim ω).ofLp i) ^ 2 ∂P) atTop (𝓝 0) := by
    have heq (k : ℕ) : ∫ ω, ((X k ω).ofLp i - (XLim ω).ofLp i) ^ 2 ∂P =
        (eLpNorm (fun ω ↦ (X k ω).ofLp i - (XLim ω).ofLp i) 2 P).toReal ^ 2 := by
      have hmem_k : MemLp (fun ω ↦ (X k ω).ofLp i - (XLim ω).ofLp i) 2 P :=
        ((memLp_two_euclidean_iff.mp (hX_lp k)) i).sub (memLp_two_euclidean_iff.mp hXLim_lp' i)
      rw [eLpNorm_two_toReal_eq_sqrt hmem_k, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp_rw [heq]
    have ht0 : Tendsto (fun k ↦ (eLpNorm (fun ω ↦ (X k ω).ofLp i - (XLim ω).ofLp i) 2 P).toReal)
        atTop (𝓝 0) := by
      have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hcoord_tend i)
      rw [Function.comp_def, ENNReal.toReal_zero] at hc
      exact hc
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using ht0.pow 2
  have hsq_tend : Tendsto (fun k ↦ ∫ ω, ‖(X k - XLim) ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have heq (k : ℕ) : ∫ ω, ‖(X k - XLim) ω‖ ^ 2 ∂P =
        ∑ i : n, ∫ ω, ((X k ω).ofLp i - (XLim ω).ofLp i) ^ 2 ∂P := by
      have hpw (ω : Ω) : ‖(X k - XLim) ω‖ ^ 2 =
          ∑ i : n, ((X k ω).ofLp i - (XLim ω).ofLp i) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change ‖(X k ω).ofLp i - (XLim ω).ofLp i‖ ^ 2 = _
          rw [Real.norm_eq_abs, sq_abs]
      simp_rw [hpw]
      exact integral_finsetSum Finset.univ fun i _ ↦
        (((memLp_two_euclidean_iff.mp (hX_lp k)) i).sub
          (memLp_two_euclidean_iff.mp hXLim_lp' i)).integrable_sq
    simp_rw [heq]
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hcoord_sq_tend i
  have heLp_eq (k : ℕ) : eLpNorm (X k - XLim) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ ω, ‖(X k - XLim) ω‖ ^ 2 ∂P)) := by
    have hmem : MemLp (X k - XLim) 2 P := (hX_lp k).sub hXLim_lp'
    have hnorm_lp : MemLp (fun ω ↦ ‖(X k - XLim) ω‖) 2 P := hmem.norm
    have he1 : eLpNorm (X k - XLim) 2 P = eLpNorm (fun ω ↦ ‖(X k - XLim) ω‖) 2 P :=
      eLpNorm_congr_norm_ae hmem.aestronglyMeasurable hnorm_lp.aestronglyMeasurable
        (.of_forall fun ω ↦ (norm_norm _).symm)
    rw [he1, ← ENNReal.ofReal_toReal hnorm_lp.eLpNorm_ne_top, eLpNorm_two_toReal_eq_sqrt hnorm_lp]
  simp_rw [heLp_eq]
  have hc := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp hsq_tend
  rw [Function.comp_apply, Real.sqrt_zero, ENNReal.ofReal_zero] at hc
  exact hc

end CauchyLimits

end ProbabilityTheory

end
