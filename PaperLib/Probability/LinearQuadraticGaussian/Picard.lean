module

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Global Strong Existence for Linear Multi-Brownian Itô SDEs via Picard Iteration

This module constructs global strong $L^2$ solutions to time-inhomogeneous affine-linear
stochastic differential equations driven by a finite family of continuous filtered Brownian motions
`(W k)_{k : ι}` on an arbitrary filtered probability space `(Ω, mΩ, ℱ, P)` (without requiring
filtration completeness, right-continuity, or cross-orthogonality of the Brownian channels):
$$dX_t = \bigl(A(t)\,X_t + b_t\bigr)\,dt
  + \sum_{k \in \iota} \bigl(C_k(t)\,X_t + \sigma_{k,t}\bigr)\,dW^{(k)}_t, \qquad X_0 = \xi_0.$$

1. **Matrix-vector `BrownianIntegrable` closure (`brownianIntegrable_mulVec_coord`)**:
   Multiplying an `EuclideanSpace ℝ n`-valued process with `BrownianIntegrable` coordinates by a
   Borel-measurable, compact-horizon bounded matrix function preserves `BrownianIntegrable`.
2. **One-step Itô operator (`linearItoSDEStep`) and Picard iterates (`linearItoSDEIter`)**:
   Canonical pathwise-continuous, strongly predictable vector Itô integral operator and recursive
   Picard approximations $X^{(0)}_t = \xi_0$, $X^{(m+1)} = \mathcal{T}(X^{(m)})$, each verified to
   satisfy `IsVectorMultiItoProcess`.
3. **Simplex $L^2$ estimates, Doob maximal series, and `linearItoSDE`**:
   Factorial $L^2$ decay $\mathbb{E}[\|\Delta^{(m)}_s\|^2] \le C_0 (L_T s)^m / m!$, Doob maximal
   bound $\mathbb{E}[\sup_{s \le T} \|\Delta^{(m)}_s\|^2] \le C_0 (L_T T)^m / m!$, almost-sure
   compact-uniform telescoping convergence to `linearItoSDE`, verification of
   `IsLinearItoSDESolution`, compact-horizon maximal $L^2$ convergence, and $\mathbb{R}$-linearity
   up to indistinguishability (`linearItoSDE_add_indist`, `linearItoSDE_smul_indist`,
   `linearItoSDE_sub_indist`).

## Main declarations

- `ProbabilityTheory.brownianIntegrable_mulVec_coord`
- `ProbabilityTheory.linearItoSDEStep`, `ProbabilityTheory.linearItoSDEStep_def`,
  `ProbabilityTheory.linearItoSDEStep_apply`,
  `ProbabilityTheory.isVectorMultiItoProcess_linearItoSDEStep`
- `ProbabilityTheory.linearItoSDEIter`, `ProbabilityTheory.linearItoSDEIter_zero`,
  `ProbabilityTheory.linearItoSDEIter_succ`,
  `ProbabilityTheory.isVectorMultiItoProcess_linearItoSDEIter`
- `ProbabilityTheory.linearItoSDE`, `ProbabilityTheory.linearItoSDE_def`,
  `ProbabilityTheory.isLinearItoSDESolution_linearItoSDE`,
  `ProbabilityTheory.exists_isLinearItoSDESolution`,
  `ProbabilityTheory.indist_linearItoSDE_of_isLinearItoSDESolution`,
  `ProbabilityTheory.tendsto_integral_sq_sSup_norm_linearItoSDEIter_sub`
- `ProbabilityTheory.linearItoSDE_zero_indist`,
  `ProbabilityTheory.linearItoSDE_add_indist`,
  `ProbabilityTheory.linearItoSDE_smul_indist`,
  `ProbabilityTheory.linearItoSDE_sub_indist`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ### 1. `BrownianIntegrable` Closure under Locally Bounded Matrix-Vector Multiplication -/

section MatrixBrownianIntegrable

variable {Ω n : Type*} [Fintype n] {mΩ : MeasurableSpace Ω}

private lemma brownianIntegrable_finsetSum {α : Type*} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (s : Finset α) {f : α → ℝ≥0 → Ω → ℝ}
    (hf : ∀ a ∈ s, BrownianIntegrable ℱ P (f a)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ a ∈ s, f a t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun t ω ↦ ∑ a ∈ (∅ : Finset α), f a t ω) = 0 := by ext t ω; simp
    rw [h0]
    refine ⟨stronglyMeasurable_zero, fun T ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    have hu0 : Function.uncurry (0 : ℝ≥0 → Ω → ℝ) = 0 := by ext ⟨t, ω⟩; rfl
    rw [hu0]
    exact MemLp.zero
  | @insert a s ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha, Pi.add_apply] using hadd

private lemma brownianIntegrable_det_mul {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∀ T : ℝ≥0, BddAbove ((fun s ↦ |g s|) '' Set.Icc 0 T))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun s ω ↦ g s * H s ω) := by
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ g s * H s ω) :=
    ((hg_meas.comp ℱ.measurable_fst_predictable).stronglyMeasurable).mul hH.isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  let B : ℝ := max 0 (sSup ((fun s ↦ |g s|) '' Set.Icc 0 T))
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ g p.1 * H p.1 p.2)
      ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hs_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
  refine ((hH.memLp_timeMeasure T).const_mul B).mono hm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae] with ⟨s, ω⟩ hp
  have hle : |g s| ≤ B :=
    (le_csSup (hg_bdd T) ⟨s, ⟨zero_le, hp⟩, rfl⟩).trans (le_max_right _ _)
  have hB_nn : 0 ≤ B := le_max_left 0 _
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg hB_nn]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Multiplying an `EuclideanSpace ℝ n`-valued process with `BrownianIntegrable` coordinates by a
measurable, compact-horizon bounded matrix function `A : ℝ≥0 → Matrix n n ℝ` preserves coordinate
`BrownianIntegrable`. -/
theorem brownianIntegrable_mulVec_coord {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ j : n, BrownianIntegrable ℱ P (fun s ω ↦ (X s ω).ofLp j)) (i : n) :
    BrownianIntegrable ℱ P (fun s ω ↦ (A s *ᵥ (X s ω).ofLp) i) := by
  have heq : (fun s ω ↦ (A s *ᵥ (X s ω).ofLp) i) =
      fun s ω ↦ ∑ j : n, A s i j * (X s ω).ofLp j := by
    ext s ω; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact brownianIntegrable_finsetSum Finset.univ fun j _ ↦
    brownianIntegrable_det_mul hA_meas.eval_matrix (fun T ↦ hA_bdd T i j) (hX j)

end MatrixBrownianIntegrable

/-! ### 2. One-Step Vector Itô Operator and Picard Iterates -/

section PicardOperator

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma ae_continuous_setIntegral_Ioc {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
  have hnat (k : ℕ) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (k : ℝ≥0)) nnvolume := by
    filter_upwards [((hH.memLp_timeMeasure (k : ℝ≥0)).integrable one_le_two).prod_left_ae]
      with ω hω
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
      Function.uncurry_apply_pair] using hω
  filter_upwards [ae_all_iff.mpr hnat] with ω hω
  refine continuous_integral_Ioc_of_forall_integrable fun T ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge T
  exact (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)

private lemma memLp_setIntegral_Ioc {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P := by
  have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    (hH.memLp_timeMeasure t).integrable_sq
  have hsq_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_prod.integral_prod_right
  have habs_meas : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) P := by
    have habs_prod : Integrable (fun p : ℝ≥0 × Ω ↦ |H p.1 p.2|) ((timeMeasure t).prod P) :=
      ((hH.memLp_timeMeasure t).integrable one_le_two).abs
    simpa only [timeMeasure_eq_nnvolume_restrict] using
      habs_prod.integral_prod_right.aestronglyMeasurable
  have hae_cs : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) ^ 2 ≤
        (t : ℝ) * ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume := by
    filter_upwards [hsq_prod.prod_left_ae,
      ((hH.memLp_timeMeasure t).integrable one_le_two).prod_left_ae] with ω hωsq hωm
    exact sq_setIntegral_Ioc_abs_le
      ((memLp_two_iff_integrable_sq hωm.aestronglyMeasurable).mpr hωsq)
  have habs_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) 2 P :=
    (memLp_two_iff_integrable_sq habs_meas).mpr
      ((hsq_int.const_mul (t : ℝ)).mono' (habs_meas.pow 2) (hae_cs.mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω))
  refine habs_lp.mono
    ((((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)

/-- One-step affine-linear vector Itô integral operator $\mathcal{T}(Y)$ mapping a candidate
trajectory `Y : ℝ≥0 → Ω → EuclideanSpace ℝ n` to
$$\mathcal{T}(Y)_t = X_0 + \int_0^t \bigl(A(s) Y_s + b_s\bigr)\,ds
  + \sum_{k \in \iota} \int_0^t \bigl(C_k(s) Y_s + \sigma_{k,s}\bigr)\,dW^{(k)}_s.$$ -/
def linearItoSDEStep (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (A : ℝ≥0 → Matrix n n ℝ) (b : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (C : ι → ℝ≥0 → Matrix n n ℝ) (σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (X₀ : Ω → EuclideanSpace ℝ n) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) :
    ℝ≥0 → Ω → EuclideanSpace ℝ n :=
  fun t ω ↦ WithLp.toLp 2 fun i : n ↦
    (X₀ ω).ofLp i +
      (∫ s in Set.Ioc 0 t, ((A s *ᵥ (Y s ω).ofLp) i + (b s ω).ofLp i) ∂nnvolume) +
      ∑ k : ι, (hW k).itoIntegral
        (fun s ω' ↦ (C k s *ᵥ (Y s ω').ofLp) i + (σ k s ω').ofLp i) t ω

/-- Definitional unfolding of `linearItoSDEStep`. -/
theorem linearItoSDEStep_def (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (A : ℝ≥0 → Matrix n n ℝ) (b : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (C : ι → ℝ≥0 → Matrix n n ℝ) (σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (X₀ : Ω → EuclideanSpace ℝ n) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) :
    linearItoSDEStep ℱ W P hW A b C σ X₀ Y =
      fun t ω ↦ WithLp.toLp 2 fun i : n ↦
        (X₀ ω).ofLp i +
          (∫ s in Set.Ioc 0 t, ((A s *ᵥ (Y s ω).ofLp) i + (b s ω).ofLp i) ∂nnvolume) +
          ∑ k : ι, (hW k).itoIntegral
            (fun s ω' ↦ (C k s *ᵥ (Y s ω').ofLp) i + (σ k s ω').ofLp i) t ω := rfl

/-- Coordinatewise evaluation of `linearItoSDEStep`. -/
@[simp, grind =]
theorem linearItoSDEStep_apply (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (A : ℝ≥0 → Matrix n n ℝ) (b : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (C : ι → ℝ≥0 → Matrix n n ℝ) (σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (X₀ : Ω → EuclideanSpace ℝ n) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (t : ℝ≥0) (ω : Ω) (i : n) :
    (linearItoSDEStep ℱ W P hW A b C σ X₀ Y t ω).ofLp i =
      (X₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 t, ((A s *ᵥ (Y s ω).ofLp) i + (b s ω).ofLp i) ∂nnvolume) +
        ∑ k : ι, (hW k).itoIntegral
          (fun s ω' ↦ (C k s *ᵥ (Y s ω').ofLp) i + (σ k s ω').ofLp i) t ω := rfl

/-- When `Y` has `BrownianIntegrable` coordinates, `linearItoSDEStep ℱ W P hW A b C σ X₀ Y` is a
vector $L^2$ multi-Brownian Itô process with initial value `X₀`, drift `A(s) Y_s + b_s`, and
channel-`k` diffusion `C_k(s) Y_s + σ_{k,s}`. -/
theorem isVectorMultiItoProcess_linearItoSDEStep {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hY : ∀ j : n, BrownianIntegrable ℱ P (fun s ω ↦ (Y s ω).ofLp j)) :
    IsVectorMultiItoProcess ℱ W P hW
      (linearItoSDEStep ℱ W P hW A b C σ X₀ Y) X₀
      (fun s ω ↦ WithLp.toLp 2 (A s *ᵥ (Y s ω).ofLp) + b s ω)
      (fun k s ω ↦ WithLp.toLp 2 (C k s *ᵥ (Y s ω).ofLp) + σ k s ω) := by
  intro i
  rw [isMultiItoProcess_iff]
  have hX₀_i_m : StronglyMeasurable[ℱ 0] (fun ω ↦ (X₀ ω).ofLp i) :=
    (stronglyMeasurable_euclidean_iff.mp hX₀_meas) i
  have hX₀_i_lp : MemLp (fun ω ↦ (X₀ ω).ofLp i) 2 P :=
    (memLp_two_euclidean_iff.mp hX₀_lp) i
  have hdr : BrownianIntegrable ℱ P
      (fun s ω ↦ (WithLp.toLp 2 (A s *ᵥ (Y s ω).ofLp) + b s ω).ofLp i) := by
    simpa only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp] using
      (brownianIntegrable_mulVec_coord hA_meas hA_bdd hY i).add (hb i)
  have hdf (k : ι) : BrownianIntegrable ℱ P
      (fun s ω ↦ (WithLp.toLp 2 (C k s *ᵥ (Y s ω).ofLp) + σ k s ω).ofLp i) := by
    simpa only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp] using
      (brownianIntegrable_mulVec_coord (hC_meas k) (fun T ↦ hC_bdd T k) hY i).add (hσ k i)
  have hpred_init : IsStronglyPredictable ℱ (fun _ ω ↦ (X₀ ω).ofLp i) :=
    ((brownianIntegrable_const_iff (P := P)).mpr ⟨hX₀_i_m, hX₀_i_lp⟩).isStronglyPredictable
  have hpred_ito : IsStronglyPredictable ℱ (fun t ω ↦
      ∑ k : ι, (hW k).itoIntegral
        (fun s ω' ↦ (C k s *ᵥ (Y s ω').ofLp) i + (σ k s ω').ofLp i) t ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hfn : (Function.uncurry fun t ω ↦
        ∑ k : ι, (hW k).itoIntegral
          (fun s ω' ↦ (C k s *ᵥ (Y s ω').ofLp) i + (σ k s ω').ofLp i) t ω) =
        ∑ k : ι, Function.uncurry ((hW k).itoIntegral
          (fun s ω' ↦ (C k s *ᵥ (Y s ω').ofLp) i + (σ k s ω').ofLp i)) := by
      ext ⟨t, ω⟩; simp
    change StronglyMeasurable _
    rw [hfn]
    refine Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦ ?_
    have hk : IsStronglyPredictable ℱ ((hW k).itoIntegral
        (fun s ω' ↦ (C k s *ᵥ (Y s ω').ofLp) i + (σ k s ω').ofLp i)) := by
      refine (hW k).isStronglyPredictable_itoIntegral (hW_cont k) ?_
      simpa only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp] using hdf k
    exact hk
  have hpred_dr : IsStronglyPredictable ℱ (fun t ω ↦
      ∫ s in Set.Ioc 0 t, ((A s *ᵥ (Y s ω).ofLp) i + (b s ω).ofLp i) ∂nnvolume) := by
    simpa only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp] using
      isStronglyPredictable_integral_Ioc hdr.isStronglyPredictable
  refine ⟨hX₀_i_m, hX₀_i_lp, (hpred_init.add hpred_dr).add hpred_ito, ?_, ?_, hdr, hdf,
    fun t ↦ .of_forall fun ω ↦ by
      simp only [linearItoSDEStep_apply, WithLp.ofLp_add, Pi.add_apply]⟩
  · have hc_dr : ∀ᵐ ω ∂P, Continuous (fun t ↦
        ∫ s in Set.Ioc 0 t, ((A s *ᵥ (Y s ω).ofLp) i + (b s ω).ofLp i) ∂nnvolume) := by
      simpa only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp] using
        ae_continuous_setIntegral_Ioc hdr
    have hc_ito (k : ι) : ∀ᵐ ω ∂P, Continuous (fun t ↦
        (hW k).itoIntegral
          (fun s ω' ↦ (C k s *ᵥ (Y s ω').ofLp) i + (σ k s ω').ofLp i) t ω) := by
      simpa only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp] using
        (hW k).ae_continuous_itoIntegral (hW_cont k) (hdf k)
    filter_upwards [hc_dr, ae_all_iff.mpr hc_ito] with ω h1 h2
    exact (continuous_const.add h1).add (continuous_finsetSum Finset.univ fun k _ ↦ h2 k)
  · intro t
    have hlp_dr : MemLp (fun ω ↦
        ∫ s in Set.Ioc 0 t, ((A s *ᵥ (Y s ω).ofLp) i + (b s ω).ofLp i) ∂nnvolume) 2 P := by
      simpa only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp] using
        memLp_setIntegral_Ioc hdr t
    have hlp_ito : MemLp (fun ω ↦
        ∑ k : ι, (hW k).itoIntegral
          (fun s ω' ↦ (C k s *ᵥ (Y s ω').ofLp) i + (σ k s ω').ofLp i) t ω) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦ by
        simpa only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp] using
          (hW k).memLp_itoIntegral (hW_cont k) (hdf k) t
    exact (hX₀_i_lp.add hlp_dr).add hlp_ito

/-- Recursive Picard iterates for the linear multi-Brownian Itô SDE:
`linearItoSDEIter ... 0 = fun _ ω ↦ X₀ ω`, and
`linearItoSDEIter ... (m + 1) = linearItoSDEStep ... (linearItoSDEIter ... m)`. -/
def linearItoSDEIter (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (A : ℝ≥0 → Matrix n n ℝ) (b : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (C : ι → ℝ≥0 → Matrix n n ℝ) (σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (X₀ : Ω → EuclideanSpace ℝ n) : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ n
  | 0 => fun _ ω ↦ X₀ ω
  | m + 1 =>
      linearItoSDEStep ℱ W P hW A b C σ X₀
        (linearItoSDEIter ℱ W P hW A b C σ X₀ m)

/-- Zeroth Picard iterate equals the constant-in-time initial condition `X₀`. -/
@[simp, grind =]
theorem linearItoSDEIter_zero (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (A : ℝ≥0 → Matrix n n ℝ) (b : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (C : ι → ℝ≥0 → Matrix n n ℝ) (σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (X₀ : Ω → EuclideanSpace ℝ n) :
    linearItoSDEIter ℱ W P hW A b C σ X₀ 0 = fun _ ω ↦ X₀ ω := rfl

/-- `(m + 1)`-st Picard iterate is obtained by applying `linearItoSDEStep` to the `m`-th
iterate. -/
@[simp, grind =]
theorem linearItoSDEIter_succ (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (A : ℝ≥0 → Matrix n n ℝ) (b : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (C : ι → ℝ≥0 → Matrix n n ℝ) (σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (X₀ : Ω → EuclideanSpace ℝ n) (m : ℕ) :
    linearItoSDEIter ℱ W P hW A b C σ X₀ (m + 1) =
      linearItoSDEStep ℱ W P hW A b C σ X₀
        (linearItoSDEIter ℱ W P hW A b C σ X₀ m) := rfl

private lemma isVectorMultiItoProcess_const_init {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) :
    IsVectorMultiItoProcess ℱ W P hW (fun _ ω ↦ X₀ ω) X₀ 0 0 := by
  intro i
  rw [isMultiItoProcess_iff]
  have hm : StronglyMeasurable[ℱ 0] (fun ω ↦ (X₀ ω).ofLp i) :=
    (stronglyMeasurable_euclidean_iff.mp hX₀_meas) i
  have hlp : MemLp (fun ω ↦ (X₀ ω).ofLp i) 2 P := (memLp_two_euclidean_iff.mp hX₀_lp) i
  have hbi0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, memLp_const 0⟩
  refine ⟨hm, hlp,
    ((brownianIntegrable_const_iff (P := P)).mpr ⟨hm, hlp⟩).isStronglyPredictable,
    .of_forall fun _ ↦ continuous_const, fun _ ↦ hlp,
    by simpa only [Pi.zero_apply, WithLp.ofLp_zero] using hbi0,
    fun _ ↦ by simpa only [Pi.zero_apply, WithLp.ofLp_zero] using hbi0, fun t ↦ ?_⟩
  have hito0 (k : ι) : (hW k).itoIntegral (fun _ _ ↦ (0 : ℝ)) t =ᵐ[P] 0 :=
    ((hW k).itoIntegral_zero_indist (hW_cont k)).ae_eq_eval t
  filter_upwards [ae_all_iff.mpr hito0] with ω hω
  simp only [Pi.zero_apply, WithLp.ofLp_zero, integral_zero, add_zero]
  have hsum0 : (∑ k : ι, (hW k).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hω k
  rw [hsum0, add_zero]

/-- Every Picard iterate `linearItoSDEIter ... m` is a vector $L^2$ multi-Brownian Itô process
(with drift `0` and diffusion `0` at `m = 0`, and with affine drift/diffusion driven by the
preceding iterate for `m + 1`). -/
theorem isVectorMultiItoProcess_linearItoSDEIter {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) (m : ℕ) :
    ∃ (a_m : ℝ≥0 → Ω → EuclideanSpace ℝ n) (d_m : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n),
      IsVectorMultiItoProcess ℱ W P hW
        (linearItoSDEIter ℱ W P hW A b C σ X₀ m) X₀ a_m d_m := by
  induction m with
  | zero =>
    exact ⟨0, 0, isVectorMultiItoProcess_const_init hW_cont hX₀_meas hX₀_lp⟩
  | succ m ih =>
    obtain ⟨a_m, d_m, hm⟩ := ih
    exact ⟨_, _, isVectorMultiItoProcess_linearItoSDEStep hW_cont hA_meas hA_bdd hb hC_meas
      hC_bdd hσ hX₀_meas hX₀_lp (hm.brownianIntegrable_coord hW_cont)⟩

end PicardOperator

/-! ### 3. Simplex $L^2$ Decay, Doob Maximal Series, and Global Strong Existence -/

section PicardConvergence

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma sum_sq_mulVec_le (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    ∑ i : n, ((M *ᵥ v.ofLp) i) ^ 2 ≤ (∑ i : n, ∑ j : n, (M i j) ^ 2) * ‖v‖ ^ 2 := by
  have hv : ∑ j : n, (v.ofLp j) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [← hv]
  calc ∑ i : n, ((M *ᵥ v.ofLp) i) ^ 2
      = ∑ i : n, (∑ j : n, M i j * v.ofLp j) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : n, ((∑ j : n, (M i j) ^ 2) * ∑ j : n, (v.ofLp j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v.ofLp
    _ = (∑ i : n, ∑ j : n, (M i j) ^ 2) * ∑ j : n, (v.ofLp j) ^ 2 := by rw [← Finset.sum_mul]

private lemma exists_frob_bound {M : ℝ≥0 → Matrix n n ℝ} {T : ℝ≥0}
    (hbdd : ∀ i j : n, BddAbove ((fun s ↦ |M s i j|) '' Set.Icc 0 T)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ≤ T, ∑ i : n, ∑ j : n, (M s i j) ^ 2 ≤ K := by
  let B (i j : n) : ℝ := max 0 (sSup ((fun s ↦ |M s i j|) '' Set.Icc 0 T))
  refine ⟨∑ i : n, ∑ j : n, (B i j) ^ 2,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun s hs ↦ ?_⟩
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hle : |M s i j| ≤ B i j :=
    (le_csSup (hbdd i j) ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans (le_max_right _ _)
  rw [← sq_abs (M s i j)]
  exact pow_le_pow_left₀ (abs_nonneg _) hle 2

private lemma summable_sqrt_mul_pow_div_factorial (C₀ R : ℝ) (hC₀ : 0 ≤ C₀) (hR : 0 ≤ R) :
    Summable (fun m : ℕ ↦ Real.sqrt (C₀ * R ^ m / (m.factorial : ℝ))) := by
  have hdom : Summable (fun m : ℕ ↦ C₀ * (4 * R) ^ m / (m.factorial : ℝ) + (2⁻¹ : ℝ) ^ m) :=
    (((Real.summable_pow_div_factorial (4 * R)).mul_left C₀).congr fun _ ↦ by ring).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun m ↦ ?_) hdom
  set x := C₀ * R ^ m / (m.factorial : ℝ)
  have hx : 0 ≤ x := by positivity
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have h4m : (2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) = C₀ * (4 * R) ^ m / (m.factorial : ℝ) := by
    dsimp only [x]; rw [← mul_assoc, ← mul_pow]; norm_num; ring
  have hamgm : 0 ≤ ((2 : ℝ) ^ m * Real.sqrt x - 1) ^ 2 := sq_nonneg _
  have hexp : ((2 : ℝ) ^ m * Real.sqrt x - 1) ^ 2 =
      (2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) - 2 * (2 : ℝ) ^ m * Real.sqrt x + 1 := by
    calc ((2 : ℝ) ^ m * Real.sqrt x - 1) ^ 2
        = ((2 : ℝ) ^ m) ^ 2 * (Real.sqrt x) ^ 2 - 2 * (2 : ℝ) ^ m * Real.sqrt x + 1 := by ring
      _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) - 2 * (2 : ℝ) ^ m * Real.sqrt x + 1 := by
          rw [hsq]; ring
  have h1 : 2 * (2 : ℝ) ^ m * Real.sqrt x ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) + 1 := by
    linarith [hamgm, hexp]
  have h2 : Real.sqrt x ≤ ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) + 1) / (2 * (2 : ℝ) ^ m) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine h2.trans ?_
  rw [add_div, h4m]
  have h3 : (C₀ * (4 * R) ^ m / (m.factorial : ℝ)) / (2 * (2 : ℝ) ^ m) ≤
      C₀ * (4 * R) ^ m / (m.factorial : ℝ) :=
    div_le_self (by positivity) (by linarith)
  have h4 : 1 / (2 * (2 : ℝ) ^ m) ≤ (2⁻¹ : ℝ) ^ m := by
    rw [inv_pow, one_div]
    exact inv_anti₀ h2m (by linarith)
  linarith

private lemma eLpNorm_two_le_ofReal_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫ x, (f x) ^ 2 ∂μ ≤ B) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt B) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    change ‖f x‖ₑ ^ ((2 : ℕ) : ℝ) = ENNReal.ofReal (f x ^ 2)
    rw [ENNReal.rpow_natCast, ← eNorm_pow, Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [hlint]
  calc (ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ)) ^ (2⁻¹ : ℝ)
      ≤ (ENNReal.ofReal B) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt B) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hB (by positivity), Real.sqrt_eq_rpow, one_div]

private lemma mulVec_diff_sq_bounds {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {D : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hD_bi : ∀ j : n, BrownianIntegrable ℱ P (fun s ω ↦ (D s ω).ofLp j))
    {T : ℝ≥0} {M_A M_C : ℝ}
    (hA_le : ∀ s ≤ T, ∑ i : n, ∑ j : n, (A s i j) ^ 2 ≤ M_A)
    (hC_le : ∀ s ≤ T, ∑ k : ι, ∑ i : n, ∑ j : n, (C k s i j) ^ 2 ≤ M_C)
    {s : ℝ≥0} (hsT : s ≤ T) :
    (∑ i : n, ∫ p, ((A p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2 ∂((timeMeasure s).prod P) ≤
        M_A * ∫ p, ‖D p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) ∧
    (∑ i : n, ∑ k : ι, ∫ p, ((C k p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2
          ∂((timeMeasure s).prod P) ≤
        M_C * ∫ p, ‖D p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) := by
  have hD_lp := (forall_brownianIntegrable_ofLp_iff.mp hD_bi).2 s
  have hD_tm : Integrable (fun p : ℝ≥0 × Ω ↦ ‖D p.1 p.2‖ ^ 2) ((timeMeasure s).prod P) :=
    (memLp_two_iff_integrable_sq_norm hD_lp.aestronglyMeasurable).mp hD_lp
  have hfst_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure s).prod P), p.1 ≤ T := by
    have hs_ae : ∀ᵐ u ∂(timeMeasure s), u ≤ T := by
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hu.2.trans hsT
    exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae
  have hA_int (i : n) : Integrable (fun p : ℝ≥0 × Ω ↦ ((A p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2)
      ((timeMeasure s).prod P) :=
    ((brownianIntegrable_mulVec_coord hA_meas hA_bdd hD_bi i).memLp_timeMeasure s).integrable_sq
  have hC_int (k : ι) (i : n) :
      Integrable (fun p : ℝ≥0 × Ω ↦ ((C k p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2)
        ((timeMeasure s).prod P) :=
    ((brownianIntegrable_mulVec_coord (hC_meas k) (fun U ↦ hC_bdd U k) hD_bi i).memLp_timeMeasure
      s).integrable_sq
  refine ⟨?_, ?_⟩
  · rw [← integral_finsetSum Finset.univ fun i _ ↦ hA_int i, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hA_int i)
      (hD_tm.const_mul M_A) (hfst_ae.mono fun p hp ↦ ?_)
    dsimp only
    exact (sum_sq_mulVec_le (A p.1) (D p.1 p.2)).trans
      (mul_le_mul_of_nonneg_right (hA_le p.1 hp) (sq_nonneg _))
  · rw [Finset.sum_comm]
    have hk_eq (k : ι) :
        ∑ i : n, ∫ p, ((C k p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2 ∂((timeMeasure s).prod P) =
          ∫ p, ∑ i : n, ((C k p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2 ∂((timeMeasure s).prod P) :=
      (integral_finsetSum Finset.univ fun i _ ↦ hC_int k i).symm
    simp_rw [hk_eq]
    rw [← integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ hC_int k i, ← integral_const_mul]
    refine integral_mono_ae
      (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ hC_int k i)
      (hD_tm.const_mul M_C) (hfst_ae.mono fun p hp ↦ ?_)
    dsimp only
    calc ∑ k : ι, ∑ i : n, ((C k p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2
        ≤ ∑ k : ι, (∑ i : n, ∑ j : n, (C k p.1 i j) ^ 2) * ‖D p.1 p.2‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ sum_sq_mulVec_le (C k p.1) (D p.1 p.2)
      _ = (∑ k : ι, ∑ i : n, ∑ j : n, (C k p.1 i j) ^ 2) * ‖D p.1 p.2‖ ^ 2 := by
          rw [← Finset.sum_mul]
      _ ≤ M_C * ‖D p.1 p.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hC_le p.1 hp) (sq_nonneg _)

/-- Linear-difference second-moment and maximal-second-moment bounds for any two candidates
`Y₁, Y₂` under `linearItoSDEStep` with identical `(X₀, b, σ)`. -/
private lemma linearItoSDEStep_sub_bounds {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P)
    {Y₁ Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hY₁ : ∀ j : n, BrownianIntegrable ℱ P (fun s ω ↦ (Y₁ s ω).ofLp j))
    (hY₂ : ∀ j : n, BrownianIntegrable ℱ P (fun s ω ↦ (Y₂ s ω).ofLp j))
    {T : ℝ≥0} {M_A M_C : ℝ} (hMA : 0 ≤ M_A) (hMC : 0 ≤ M_C)
    (hA_le : ∀ s ≤ T, ∑ i : n, ∑ j : n, (A s i j) ^ 2 ≤ M_A)
    (hC_le : ∀ s ≤ T, ∑ k : ι, ∑ i : n, ∑ j : n, (C k s i j) ^ 2 ≤ M_C) :
    let Z₁ := linearItoSDEStep ℱ W P hW A b C σ X₀ Y₁
    let Z₂ := linearItoSDEStep ℱ W P hW A b C σ X₀ Y₂
    let L : ℝ := 3 * (T : ℝ) * M_A + 12 * (Fintype.card ι : ℝ) * M_C
    (∀ s ≤ T, ∫ ω, ‖Z₁ s ω - Z₂ s ω‖ ^ 2 ∂P ≤
        L * ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) ∧
      ∫ ω, (sSup ((fun s ↦ ‖Z₁ s ω - Z₂ s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
        L * ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
  intro Z₁ Z₂ L
  let D : ℝ≥0 → Ω → EuclideanSpace ℝ n := Y₁ - Y₂
  have hD_bi (j : n) : BrownianIntegrable ℱ P (fun s ω ↦ (D s ω).ofLp j) := by
    have hfn : (fun s ω ↦ (D s ω).ofLp j) =
        (fun s ω ↦ (Y₁ s ω).ofLp j) - (fun s ω ↦ (Y₂ s ω).ofLp j) := by
      ext s ω; simp [D]
    rw [hfn]
    exact (hY₁ j).sub (hY₂ j)
  have hZ₁ := isVectorMultiItoProcess_linearItoSDEStep (hW := hW) hW_cont hA_meas hA_bdd hb
    hC_meas hC_bdd hσ hX₀_meas hX₀_lp hY₁
  have hZ₂ := isVectorMultiItoProcess_linearItoSDEStep (hW := hW) hW_cont hA_meas hA_bdd hb
    hC_meas hC_bdd hσ hX₀_meas hX₀_lp hY₂
  have hZ_diff : IsVectorMultiItoProcess ℱ W P hW (Z₁ - Z₂) 0
      (fun s ω ↦ WithLp.toLp 2 (A s *ᵥ (D s ω).ofLp))
      (fun k s ω ↦ WithLp.toLp 2 (C k s *ᵥ (D s ω).ofLp)) := by
    convert hZ₁.sub hW_cont hZ₂ using 1
    · exact (sub_self X₀).symm
    · ext s ω i
      simp only [D, Pi.sub_apply, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.add_apply,
        Matrix.mulVec_sub]
      ring
    · ext k s ω i
      simp only [D, Pi.sub_apply, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.add_apply,
        Matrix.mulVec_sub]
      ring
  refine ⟨fun s hsT ↦ ?_, ?_⟩
  · obtain ⟨hdr_s, hdf_s⟩ :=
      mulVec_diff_sq_bounds hA_meas hA_bdd hC_meas hC_bdd hD_bi hA_le hC_le hsT
    have h1 : ∫ ω, ‖(Z₁ - Z₂) s ω‖ ^ 2 ∂P ≤
        3 * (s : ℝ) * (∑ i : n, ∫ p, ((A p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2
            ∂((timeMeasure s).prod P)) +
        3 * (Fintype.card ι : ℝ) * (∑ i : n, ∑ k : ι,
          ∫ p, ((C k p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2 ∂((timeMeasure s).prod P)) := by
      rw [integral_norm_sq_euclidean_eq (hZ_diff.memLp s)]
      calc ∑ i : n, ∫ ω, (((Z₁ - Z₂) s ω).ofLp i) ^ 2 ∂P
          ≤ ∑ i : n, (3 * (∫ _ω, ((0 : EuclideanSpace ℝ n).ofLp i) ^ 2 ∂P) +
              3 * (s : ℝ) * (∫ p, ((A p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2
                ∂((timeMeasure s).prod P)) +
              3 * (Fintype.card ι : ℝ) * ∑ k : ι,
                ∫ p, ((C k p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2 ∂((timeMeasure s).prod P)) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa only [Pi.zero_apply, WithLp.ofLp_toLp] using
                (hZ_diff i).integral_sq_le_of_le hW_cont le_rfl
        _ = _ := by
            simp only [WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, integral_zero, mul_zero, zero_add,
              Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
    have hD_nn : 0 ≤ ∫ p, ‖D p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    have hmulA : 3 * (s : ℝ) * (M_A * ∫ p, ‖D p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) ≤
        3 * (T : ℝ) * M_A * ∫ p, ‖D p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hMA) hD_nn
    have hmulC : 3 * (Fintype.card ι : ℝ) *
        (M_C * ∫ p, ‖D p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) ≤
        12 * (Fintype.card ι : ℝ) * M_C * ∫ p, ‖D p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hMC) hD_nn
    have hm1 := mul_le_mul_of_nonneg_left hdr_s (by positivity : (0 : ℝ) ≤ 3 * (s : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left hdf_s
      (by positivity : (0 : ℝ) ≤ 3 * (Fintype.card ι : ℝ))
    dsimp only [L, D, Pi.sub_apply] at h1 hm1 hm2 hmulA hmulC ⊢
    linarith
  · obtain ⟨hdr_T, hdf_T⟩ :=
      mulVec_diff_sq_bounds hA_meas hA_bdd hC_meas hC_bdd hD_bi hA_le hC_le le_rfl
    let S_vec (ω : Ω) : ℝ := sSup ((fun s ↦ ‖(Z₁ - Z₂) s ω‖) '' Set.Icc 0 T)
    let S_coord (i : n) (ω : Ω) : ℝ := sSup ((fun s ↦ |((Z₁ - Z₂) s ω).ofLp i|) '' Set.Icc 0 T)
    have hpw_le : ∀ᵐ ω ∂P, (S_vec ω) ^ 2 ≤ ∑ i : n, (S_coord i ω) ^ 2 := by
      filter_upwards [hZ_diff.ae_continuous,
        ae_all_iff.mpr fun i : n ↦ (hZ_diff i).ae_continuous_X] with ω hω hωi
      have hnn : 0 ≤ ∑ i : n, (S_coord i ω) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsup_le : S_vec ω ≤ Real.sqrt (∑ i : n, (S_coord i ω) ^ 2) := by
        refine csSup_le ⟨‖(Z₁ - Z₂) 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        change ‖(Z₁ - Z₂) s ω‖ ≤ _
        rw [← Real.sqrt_sq (norm_nonneg ((Z₁ - Z₂) s ω)), EuclideanSpace.norm_sq_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (le_csSup (isCompact_Icc.image (hωi i).abs).bddAbove ⟨s, hs, rfl⟩) 2
      have hnn_vec : 0 ≤ S_vec ω :=
        (norm_nonneg ((Z₁ - Z₂) 0 ω)).trans
          (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
      exact (pow_le_pow_left₀ hnn_vec hsup_le 2).trans_eq (Real.sq_sqrt hnn)
    have h1 : ∫ ω, (S_vec ω) ^ 2 ∂P ≤ ∑ i : n, ∫ ω, (S_coord i ω) ^ 2 ∂P :=
      (integral_mono_ae (hZ_diff.memLp_sSup_norm_Icc hW_cont T).integrable_sq
        (integrable_finsetSum Finset.univ fun i _ ↦
          ((hZ_diff i).memLp_sSup_abs_Icc hW_cont T).integrable_sq) hpw_le).trans_eq
        (integral_finsetSum Finset.univ fun i _ ↦
          ((hZ_diff i).memLp_sSup_abs_Icc hW_cont T).integrable_sq)
    have h2 : ∑ i : n, ∫ ω, (S_coord i ω) ^ 2 ∂P ≤
        3 * (T : ℝ) * (∑ i : n, ∫ p, ((A p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2
            ∂((timeMeasure T).prod P)) +
        12 * (Fintype.card ι : ℝ) * (∑ i : n, ∑ k : ι,
          ∫ p, ((C k p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2 ∂((timeMeasure T).prod P)) := by
      calc ∑ i : n, ∫ ω, (S_coord i ω) ^ 2 ∂P
          ≤ ∑ i : n, (3 * (∫ _ω, ((0 : EuclideanSpace ℝ n).ofLp i) ^ 2 ∂P) +
              3 * (T : ℝ) * (∫ p, ((A p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2
                ∂((timeMeasure T).prod P)) +
              12 * (Fintype.card ι : ℝ) * ∑ k : ι,
                ∫ p, ((C k p.1 *ᵥ (D p.1 p.2).ofLp) i) ^ 2 ∂((timeMeasure T).prod P)) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa only [Pi.zero_apply, WithLp.ofLp_toLp] using
                (hZ_diff i).integral_sq_sSup_abs_le hW_cont T
        _ = _ := by
            simp only [WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, integral_zero, mul_zero, zero_add,
              Finset.sum_add_distrib, ← Finset.mul_sum]
    have hm1 := mul_le_mul_of_nonneg_left hdr_T (by positivity : (0 : ℝ) ≤ 3 * (T : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left hdf_T
      (by positivity : (0 : ℝ) ≤ 12 * (Fintype.card ι : ℝ))
    dsimp only [S_vec, L, D, Pi.sub_apply] at h1 h2 hm1 hm2 ⊢
    linarith

/-- Canonical strong solution of the linear multi-Brownian Itô SDE
$$dX_t = \bigl(A(t) X_t + b_t\bigr)\,dt
  + \sum_{k \in \iota} \bigl(C_k(t) X_t + \sigma_{k,t}\bigr)\,dW^{(k)}_t, \qquad X_0 = X_0,$$
defined via the telescoping Picard series
`X₀ ω + ∑' m : ℕ, (linearItoSDEIter ... (m + 1) t ω - linearItoSDEIter ... m t ω)` (defaulting to
`X₀ ω` at any sample point where the difference series fails to converge). -/
def linearItoSDE (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (A : ℝ≥0 → Matrix n n ℝ) (b : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (C : ι → ℝ≥0 → Matrix n n ℝ) (σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (X₀ : Ω → EuclideanSpace ℝ n) : ℝ≥0 → Ω → EuclideanSpace ℝ n :=
  fun t ω ↦
    X₀ ω + ∑' m : ℕ,
      (linearItoSDEIter ℱ W P hW A b C σ X₀ (m + 1) t ω -
        linearItoSDEIter ℱ W P hW A b C σ X₀ m t ω)

/-- Definitional unfolding of `linearItoSDE`. -/
theorem linearItoSDE_def (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (A : ℝ≥0 → Matrix n n ℝ) (b : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (C : ι → ℝ≥0 → Matrix n n ℝ) (σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (X₀ : Ω → EuclideanSpace ℝ n) :
    linearItoSDE ℱ W P hW A b C σ X₀ =
      fun t ω ↦
        X₀ ω + ∑' m : ℕ,
          (linearItoSDEIter ℱ W P hW A b C σ X₀ (m + 1) t ω -
            linearItoSDEIter ℱ W P hW A b C σ X₀ m t ω) := rfl

section CoreConvergence

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Compact-horizon Weierstrass M-test and $L^2(P)$ envelope for the Picard difference series on
`[0, T]`. -/
private lemma picard_horizon_envelope (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) (T : ℝ≥0) :
    let Y := linearItoSDEIter ℱ W P hW A b C σ X₀
    let Δ (m : ℕ) : ℝ≥0 → Ω → EuclideanSpace ℝ n := Y (m + 1) - Y m
    let S (m : ℕ) (ω : Ω) : ℝ := sSup ((fun s ↦ ‖Δ m s ω‖) '' Set.Icc 0 T)
    (∀ m : ℕ, MemLp (S m) 2 P) ∧
      MemLp (fun ω ↦ ∑' m : ℕ, S m ω) 2 P ∧
      ∀ᵐ ω ∂P,
        (∀ m : ℕ, Continuous (fun t ↦ Δ m t ω)) ∧
        (∀ m : ℕ, 0 ≤ S m ω ∧ ∀ s ∈ Set.Icc 0 T, ‖Δ m s ω‖ ≤ S m ω) ∧
        Summable (fun m : ℕ ↦ S m ω) := by
  intro Y Δ S
  choose a_m d_m hY using isVectorMultiItoProcess_linearItoSDEIter (hW := hW) hW_cont
    hA_meas hA_bdd hb hC_meas hC_bdd hσ hX₀_meas hX₀_lp
  have hΔ (m : ℕ) : IsVectorMultiItoProcess ℱ W P hW (Δ m) 0 (a_m (m + 1) - a_m m)
      (d_m (m + 1) - d_m m) := by
    simpa only [Δ, sub_self] using (hY (m + 1)).sub hW_cont (hY m)
  have hSm_lp (m : ℕ) : MemLp (S m) 2 P := (hΔ m).memLp_sSup_norm_Icc hW_cont T
  obtain ⟨M_A, hMA_nn, hMA_le⟩ := exists_frob_bound (hA_bdd T)
  choose M_Ck hMCk_nn hMCk_le using fun k : ι ↦ exists_frob_bound (hC_bdd T k)
  let M_C : ℝ := ∑ k : ι, M_Ck k
  have hMC_nn : 0 ≤ M_C := Finset.sum_nonneg fun k _ ↦ hMCk_nn k
  have hMC_le : ∀ s ≤ T, ∑ k : ι, ∑ i : n, ∑ j : n, (C k s i j) ^ 2 ≤ M_C :=
    fun s hs ↦ Finset.sum_le_sum fun k _ ↦ hMCk_le k s hs
  let L : ℝ := 3 * (T : ℝ) * M_A + 12 * (Fintype.card ι : ℝ) * M_C
  have hL_nn : 0 ≤ L := by positivity
  let C₀ : ℝ := ∫ ω, (S 0 ω) ^ 2 ∂P
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hstep (m : ℕ) := linearItoSDEStep_sub_bounds (hW := hW) hW_cont hA_meas hA_bdd hb
    hC_meas hC_bdd hσ hX₀_meas hX₀_lp
    ((hY (m + 1)).brownianIntegrable_coord hW_cont)
    ((hY m).brownianIntegrable_coord hW_cont) hMA_nn hMC_nn hMA_le hMC_le
  have hdecay : ∀ m : ℕ,
      (∀ s ≤ T, ∫ ω, ‖Δ m s ω‖ ^ 2 ∂P ≤ C₀ * (L * (s : ℝ)) ^ m / (m.factorial : ℝ)) ∧
        ∫ ω, (S m ω) ^ 2 ∂P ≤ C₀ * (L * (T : ℝ)) ^ m / (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      refine ⟨fun s hsT ↦ ?_, le_rfl⟩
      refine integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm ((hΔ 0).memLp s).aestronglyMeasurable).mp
          ((hΔ 0).memLp s))
        (hSm_lp 0).integrable_sq ((hΔ 0).ae_continuous.mono fun ω hω ↦ ?_)
      dsimp only
      exact pow_le_pow_left₀ (norm_nonneg _)
        (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨s, ⟨zero_le, hsT⟩, rfl⟩) 2
    | succ m ih =>
      have hprod_le : ∀ s ≤ T,
          ∫ p, ‖Δ m p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
            C₀ * L ^ m * (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        intro s hsT
        have hΔ_tm : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Δ m p.1 p.2‖ ^ 2)
            ((timeMeasure s).prod P) :=
          (memLp_two_iff_integrable_sq_norm
            ((hΔ m).memLp_timeMeasure hW_cont s).aestronglyMeasurable).mp
              ((hΔ m).memLp_timeMeasure hW_cont s)
        rw [integral_prod _ hΔ_tm, timeMeasure_eq_nnvolume_restrict]
        have hpow_int : IntegrableOn (fun u : ℝ≥0 ↦ (u : ℝ) ^ m) (Set.Ioc 0 s) nnvolume := by
          rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
          have hmem : MemLp (fun u : ℝ≥0 ↦ (u : ℝ) ^ m) 2 (timeMeasure s) := by
            refine MemLp.of_bound
              (NNReal.continuous_coe.measurable.pow_const m).aestronglyMeasurable ((s : ℝ) ^ m) ?_
            rw [timeMeasure_eq_nnvolume_restrict]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [Real.norm_of_nonneg (pow_nonneg u.coe_nonneg m)]
            exact pow_le_pow_left₀ u.coe_nonneg (NNReal.coe_le_coe.mpr hu.2) m
          exact hmem.integrable one_le_two
        have hrhs_int : IntegrableOn
            (fun u : ℝ≥0 ↦ (C₀ * L ^ m / (m.factorial : ℝ)) * (u : ℝ) ^ m)
            (Set.Ioc 0 s) nnvolume := hpow_int.const_mul _
        have hae_le : ∀ᵐ u ∂(nnvolume.restrict (Set.Ioc 0 s)),
            (∫ ω, ‖Δ m u ω‖ ^ 2 ∂P) ≤
              (C₀ * L ^ m / (m.factorial : ℝ)) * (u : ℝ) ^ m := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          refine (ih.1 u (hu.2.trans hsT)).trans_eq ?_
          rw [mul_pow]; ring
        calc ∫ u in Set.Ioc 0 s, (∫ ω, ‖Δ m u ω‖ ^ 2 ∂P) ∂nnvolume
            ≤ ∫ u in Set.Ioc 0 s,
                ((C₀ * L ^ m / (m.factorial : ℝ)) * (u : ℝ) ^ m) ∂nnvolume := by
              refine integral_mono_ae ?_ hrhs_int hae_le
              simpa only [← timeMeasure_eq_nnvolume_restrict] using hΔ_tm.integral_prod_left
          _ = (C₀ * L ^ m / (m.factorial : ℝ)) *
                ((s : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
              rw [integral_const_mul, setIntegral_Ioc_coe_pow_nnvolume]
          _ = C₀ * L ^ m * (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]; ring
      refine ⟨fun s hsT ↦ ?_, ?_⟩
      · calc ∫ ω, ‖Δ (m + 1) s ω‖ ^ 2 ∂P
            ≤ L * ∫ p, ‖Δ m p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := (hstep m).1 s hsT
          _ ≤ L * (C₀ * L ^ m * (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (hprod_le s hsT) hL_nn
          _ = C₀ * (L * (s : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              rw [mul_pow, pow_succ']; ring
      · calc ∫ ω, (S (m + 1) ω) ^ 2 ∂P
            ≤ L * ∫ p, ‖Δ m p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := (hstep m).2
          _ ≤ L * (C₀ * L ^ m * (T : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (hprod_le T le_rfl) hL_nn
          _ = C₀ * (L * (T : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              rw [mul_pow, pow_succ']; ring
  let bnd (m : ℕ) : ℝ := Real.sqrt (C₀ * (L * (T : ℝ)) ^ m / (m.factorial : ℝ))
  have hbnd_sum : Summable bnd :=
    summable_sqrt_mul_pow_div_factorial C₀ (L * (T : ℝ)) hC₀_nn (by positivity)
  have heLp_le (m : ℕ) : eLpNorm (S m) 2 P ≤ ENNReal.ofReal (bnd m) :=
    eLpNorm_two_le_ofReal_sqrt (hSm_lp m) (by positivity) (hdecay m).2
  have htsum_ne_top : (∑' m : ℕ, eLpNorm (S m) 2 P) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum heLp_le) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.sqrt_nonneg _) hbnd_sum]
    exact ENNReal.ofReal_lt_top
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let g (m : ℕ) : Lp ℝ 2 P := (hSm_lp m).toLp (S m)
  have hg_ne_top : (∑' m : ℕ, ‖g m‖ₑ) ≠ ⊤ := by
    simpa only [g, Lp.eNorm_toLp] using htsum_ne_top
  have hStot_lp : MemLp (fun ω ↦ ∑' m : ℕ, S m ω) 2 P := by
    have hae_g : ∀ᵐ ω ∂P, ∀ m : ℕ, g m ω = S m ω :=
      ae_all_iff.mpr fun m ↦ (hSm_lp m).coeFn_toLp
    have hae_eq : ⇑(∑' m : ℕ, g m) =ᵐ[P] fun ω ↦ ∑' m : ℕ, S m ω := by
      filter_upwards [Lp.coeFn_tsum hg_ne_top, hae_g] with ω h1 h2
      exact h1.trans (tsum_congr h2)
    exact (Lp.memLp (∑' m : ℕ, g m)).ae_eq hae_eq
  have hae_sum_norm := summable_norm_of_tsum_eLpNorm_ne_top one_le_two htsum_ne_top
  refine ⟨hSm_lp, hStot_lp, ?_⟩
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦ (hΔ m).ae_continuous, hae_sum_norm] with ω hc hsum_n
  have hS_props (m : ℕ) : 0 ≤ S m ω ∧ ∀ s ∈ Set.Icc 0 T, ‖Δ m s ω‖ ≤ S m ω := by
    have hbdd : BddAbove ((fun s ↦ ‖Δ m s ω‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image (hc m).norm).bddAbove
    exact ⟨(norm_nonneg (Δ m 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩),
      fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩⟩
  refine ⟨hc, hS_props, hsum_n.congr fun m ↦ Real.norm_of_nonneg (hS_props m).1⟩

omit [IsProbabilityMeasure P] in
private lemma picard_iter_eq_init_add_sum
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {A : ℝ≥0 → Matrix n n ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {C : ι → ℝ≥0 → Matrix n n ℝ} {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {X₀ : Ω → EuclideanSpace ℝ n} (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    linearItoSDEIter ℱ W P hW A b C σ X₀ N t ω =
      X₀ ω + ∑ m ∈ Finset.range N,
        (linearItoSDEIter ℱ W P hW A b C σ X₀ (m + 1) t ω -
          linearItoSDEIter ℱ W P hW A b C σ X₀ m t ω) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    abel

private lemma isStronglyPredictable_and_ae_continuous_linearItoSDE
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) :
    IsStronglyPredictable ℱ (linearItoSDE ℱ W P hW A b C σ X₀) ∧
      ∀ᵐ ω ∂P, Continuous (fun t ↦ linearItoSDE ℱ W P hW A b C σ X₀ t ω) := by
  let Y := linearItoSDEIter ℱ W P hW A b C σ X₀
  let Δ (m : ℕ) : ℝ≥0 → Ω → EuclideanSpace ℝ n := Y (m + 1) - Y m
  let X := linearItoSDE ℱ W P hW A b C σ X₀
  choose a_m d_m hY using isVectorMultiItoProcess_linearItoSDEIter (hW := hW) hW_cont
    hA_meas hA_bdd hb hC_meas hC_bdd hσ hX₀_meas hX₀_lp
  have hΔ (m : ℕ) : IsVectorMultiItoProcess ℱ W P hW (Δ m) 0 (a_m (m + 1) - a_m m)
      (d_m (m + 1) - d_m m) := by
    simpa only [Δ, sub_self] using (hY (m + 1)).sub hW_cont (hY m)
  refine ⟨?_, ?_⟩
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hinit_p : IsStronglyPredictable ℱ (fun _ ω ↦ X₀ ω) :=
      (isVectorMultiItoProcess_const_init (W := W) (hW := hW) hW_cont
        hX₀_meas hX₀_lp).isStronglyPredictable
    have htsum_p : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ ∑' m : ℕ, Δ m p.1 p.2) :=
      StronglyMeasurable.tsum fun m ↦ (hΔ m).isStronglyPredictable
    exact hinit_p.add htsum_p
  · have hK (K : ℕ) := (picard_horizon_envelope hW hW_cont hA_meas hA_bdd hb hC_meas hC_bdd
      hσ hX₀_meas hX₀_lp (K : ℝ≥0)).2.2
    filter_upwards [ae_all_iff.mpr hK] with ω hω
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    obtain ⟨K, hK_gt⟩ := exists_nat_gt t
    have hcontOn : ContinuousOn (fun s ↦ X s ω) (Set.Icc 0 (K : ℝ≥0)) :=
      continuousOn_const.add (continuousOn_tsum
        (fun m ↦ ((hω K).1 m).continuousOn) (hω K).2.2
        (fun m s hs ↦ ((hω K).2.1 m).2 s hs))
    exact hcontOn.continuousAt
      (Filter.mem_of_superset (Iic_mem_nhds hK_gt) fun s hs ↦ ⟨zero_le, hs⟩)

private lemma picard_horizon_remainder
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P)
    (hX_pred : IsStronglyPredictable ℱ (linearItoSDE ℱ W P hW A b C σ X₀)) (T : ℝ≥0) :
    let Y := linearItoSDEIter ℱ W P hW A b C σ X₀
    let X := linearItoSDE ℱ W P hW A b C σ X₀
    ∃ rem : ℕ → Ω → ℝ,
      (∀ N, MemLp (rem N) 2 P) ∧
      MemLp (fun t_ω : ℝ≥0 × Ω ↦ X t_ω.1 t_ω.2) 2 ((timeMeasure T).prod P) ∧
      MemLp (X T) 2 P ∧
      (∀ᵐ ω ∂P, ∀ N : ℕ, 0 ≤ rem N ω ∧ ∀ s ∈ Set.Icc 0 T, ‖Y N s ω - X s ω‖ ≤ rem N ω) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, (rem N ω) ^ 2 ∂P) atTop (𝓝 0) := by
  intro Y X
  let Δ (m : ℕ) : ℝ≥0 → Ω → EuclideanSpace ℝ n := Y (m + 1) - Y m
  obtain ⟨hSm_lp, hStot_lp, hae_env⟩ := picard_horizon_envelope hW hW_cont hA_meas hA_bdd hb
    hC_meas hC_bdd hσ hX₀_meas hX₀_lp T
  let S (m : ℕ) (ω : Ω) : ℝ := sSup ((fun s ↦ ‖Δ m s ω‖) '' Set.Icc 0 T)
  let Stot (ω : Ω) : ℝ := ∑' m : ℕ, S m ω
  let rem (N : ℕ) (ω : Ω) : ℝ := Stot ω - ∑ m ∈ Finset.range N, S m ω
  have hrem_lp (N : ℕ) : MemLp (rem N) 2 P :=
    hStot_lp.sub (memLp_finsetSum (Finset.range N) fun m _ ↦ hSm_lp m)
  have hae_rem : ∀ᵐ ω ∂P, ∀ N : ℕ,
      0 ≤ rem N ω ∧ rem N ω ≤ Stot ω ∧
      ∀ s ∈ Set.Icc 0 T, ‖X s ω‖ ≤ ‖X₀ ω‖ + Stot ω ∧ ‖Y N s ω - X s ω‖ ≤ rem N ω := by
    filter_upwards [hae_env] with ω ⟨_, hS_bds, hS_sum⟩ N
    have hS_nn (m : ℕ) : 0 ≤ S m ω := (hS_bds m).1
    have hrem_nn : 0 ≤ rem N ω :=
      sub_nonneg.mpr (hS_sum.sum_le_tsum (Finset.range N) fun m _ ↦ hS_nn m)
    have hrem_le : rem N ω ≤ Stot ω :=
      sub_le_self _ (Finset.sum_nonneg fun m _ ↦ hS_nn m)
    refine ⟨hrem_nn, hrem_le, fun s hs ↦ ?_⟩
    have hΔ_le (m : ℕ) : ‖Δ m s ω‖ ≤ S m ω := (hS_bds m).2 s hs
    have hΔ_sum_n : Summable (fun m : ℕ ↦ ‖Δ m s ω‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hΔ_le hS_sum
    have hΔ_sum : Summable (fun m : ℕ ↦ Δ m s ω) := hΔ_sum_n.of_norm
    have hX_le : ‖X s ω‖ ≤ ‖X₀ ω‖ + Stot ω := by
      have hts : ‖∑' m : ℕ, Δ m s ω‖ ≤ Stot ω :=
        (norm_tsum_le_tsum_norm hΔ_sum_n).trans (hΔ_sum_n.tsum_le_tsum hΔ_le hS_sum)
      have hX_def : X s ω = X₀ ω + ∑' m : ℕ, Δ m s ω := rfl
      rw [hX_def]
      exact (norm_add_le (X₀ ω) _).trans (add_le_add_right hts ‖X₀ ω‖)
    have hdiff_eq : X s ω - Y N s ω = ∑' k : ℕ, Δ (k + N) s ω := by
      have hX_def : X s ω = X₀ ω + ∑' m : ℕ, Δ m s ω := rfl
      have hYN : Y N s ω = X₀ ω + ∑ m ∈ Finset.range N, Δ m s ω :=
        picard_iter_eq_init_add_sum (hW := hW) N s ω
      rw [hX_def, hYN, ← hΔ_sum.sum_add_tsum_nat_add N]
      abel
    have htail_S : ∑' k : ℕ, S (k + N) ω = rem N ω := by
      dsimp only [rem, Stot]
      linarith [hS_sum.sum_add_tsum_nat_add N]
    have hdiff_le : ‖Y N s ω - X s ω‖ ≤ rem N ω := by
      rw [norm_sub_rev, hdiff_eq, ← htail_S]
      have hshift_n : Summable (fun k : ℕ ↦ ‖Δ (k + N) s ω‖) :=
        (summable_nat_add_iff N).mpr hΔ_sum_n
      have hshift_S : Summable (fun k : ℕ ↦ S (k + N) ω) :=
        (summable_nat_add_iff N).mpr hS_sum
      exact (norm_tsum_le_tsum_norm hshift_n).trans
        (hshift_n.tsum_le_tsum (fun k ↦ hΔ_le (k + N)) hshift_S)
    exact ⟨hX_le, hdiff_le⟩
  have hdom_lp : MemLp (fun ω ↦ ‖X₀ ω‖ + Stot ω) 2 P := hX₀_lp.norm.add hStot_lp
  have hXT_lp : MemLp (X T) 2 P := by
    have hm : AEStronglyMeasurable (X T) P :=
      ((hX_pred.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable
    refine hdom_lp.mono hm (hae_rem.mono fun ω hω ↦ ?_)
    have hb0 := (hω 0).2.2 T ⟨zero_le, le_rfl⟩
    rw [Real.norm_of_nonneg ((norm_nonneg (X T ω)).trans hb0.1)]
    exact hb0.1
  have hX_tm_lp : MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) := by
    have hm : AEStronglyMeasurable (Function.uncurry X) ((timeMeasure T).prod P) :=
      (hX_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    have hs_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
    refine (hdom_lp.comp_snd (timeMeasure T)).mono hm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae,
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_rem] with p hp1 hp2
    have hb0 := (hp2 0).2.2 p.1 ⟨zero_le, hp1⟩
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg ((norm_nonneg _).trans hb0.1)]
    exact hb0.1
  have hrem_tendsto : Tendsto (fun N : ℕ ↦ ∫ ω, (rem N ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (bound := fun ω ↦ (Stot ω) ^ 2)
      (fun N ↦ (hrem_lp N).integrable_sq.aestronglyMeasurable)
      hStot_lp.integrable_sq
      (fun N ↦ hae_rem.mono fun ω hω ↦ by
        obtain ⟨hnn, hle, _⟩ := hω N
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ hnn hle 2)
      (hae_env.mono fun ω ⟨_, _, hS_sum⟩ ↦ by
        have ht0 : Tendsto (fun N ↦ Stot ω - ∑ m ∈ Finset.range N, S m ω)
            atTop (𝓝 (Stot ω - Stot ω)) :=
          tendsto_const_nhds.sub hS_sum.hasSum.tendsto_sum_nat
        have ht : Tendsto (fun N ↦ rem N ω) atTop (𝓝 0) := by
          simpa only [rem, sub_self] using ht0
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using ht.pow 2)
    rwa [integral_const, smul_zero] at hlim
  exact ⟨rem, hrem_lp, hX_tm_lp, hXT_lp,
    hae_rem.mono fun ω hω N ↦ ⟨(hω N).1, fun s hs ↦ ((hω N).2.2 s hs).2⟩, hrem_tendsto⟩

/-- **Global strong existence and Picard convergence** for linear multi-Brownian Itô SDEs:
`linearItoSDE ℱ W P hW A b C σ X₀` is a strong $L^2$ solution (`IsLinearItoSDESolution`) and, on
every compact horizon `[0, T]`, the Picard iterates converge to it in running-supremum $L^2(P)$
norm:
$$\lim_{N \to \infty} \mathbb{E}\!\left[\sup_{s \in [0, T]}
  \bigl\|X^{(N)}_s - X_s\bigr\|^2\right] = 0.$$ -/
theorem isLinearItoSDESolution_linearItoSDE_and_tendsto
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) :
    IsLinearItoSDESolution ℱ W P hW A b C σ X₀
        (linearItoSDE ℱ W P hW A b C σ X₀) ∧
      ∀ T : ℝ≥0, Tendsto (fun N : ℕ ↦
        ∫ ω, (sSup ((fun s ↦ ‖linearItoSDEIter ℱ W P hW A b C σ X₀ N s ω -
          linearItoSDE ℱ W P hW A b C σ X₀ s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P) atTop (𝓝 0) := by
  let Y := linearItoSDEIter ℱ W P hW A b C σ X₀
  let X := linearItoSDE ℱ W P hW A b C σ X₀
  choose _ _ hY using isVectorMultiItoProcess_linearItoSDEIter (hW := hW) hW_cont
    hA_meas hA_bdd hb hC_meas hC_bdd hσ hX₀_meas hX₀_lp
  obtain ⟨hX_pred, hX_cont⟩ := isStronglyPredictable_and_ae_continuous_linearItoSDE hW hW_cont
    hA_meas hA_bdd hb hC_meas hC_bdd hσ hX₀_meas hX₀_lp
  have hhorizon (T : ℝ≥0) := picard_horizon_remainder hW hW_cont hA_meas hA_bdd hb hC_meas hC_bdd
    hσ hX₀_meas hX₀_lp hX_pred T
  have hX_bi (i : n) : BrownianIntegrable ℱ P (fun s ω ↦ (X s ω).ofLp i) :=
    forall_brownianIntegrable_ofLp_iff.mpr ⟨hX_pred, fun T ↦ (hhorizon T).choose_spec.2.1⟩ i
  have hsol : IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X := by
    let Z := linearItoSDEStep ℱ W P hW A b C σ X₀ X
    have hXZ_ae (t : ℝ≥0) : X t =ᵐ[P] Z t := by
      obtain ⟨rem, hrem_lp, hX_tm_lp, hXt_lp, hae_rem, hrem_lim⟩ := hhorizon t
      obtain ⟨M_A, hMA_nn, hMA_le⟩ := exists_frob_bound (hA_bdd t)
      choose M_Ck hMCk_nn hMCk_le using fun k : ι ↦ exists_frob_bound (hC_bdd t k)
      let M_C : ℝ := ∑ k : ι, M_Ck k
      have hMC_nn : 0 ≤ M_C := Finset.sum_nonneg fun k _ ↦ hMCk_nn k
      have hMC_le : ∀ s ≤ t, ∑ k : ι, ∑ i : n, ∑ j : n, (C k s i j) ^ 2 ≤ M_C :=
        fun s hs ↦ Finset.sum_le_sum fun k _ ↦ hMCk_le k s hs
      let L : ℝ := 3 * (t : ℝ) * M_A + 12 * (Fintype.card ι : ℝ) * M_C
      have hL_nn : 0 ≤ L := by positivity
      have hZ_proc := isVectorMultiItoProcess_linearItoSDEStep (hW := hW) hW_cont hA_meas hA_bdd hb
        hC_meas hC_bdd hσ hX₀_meas hX₀_lp hX_bi
      have hZt_lp : MemLp (Z t) 2 P := hZ_proc.memLp t
      have hXZ_int : Integrable (fun ω ↦ ‖X t ω - Z t ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm (hXt_lp.sub hZt_lp).aestronglyMeasurable).mp
          (hXt_lp.sub hZt_lp)
      have hle_seq (N : ℕ) : ∫ ω, ‖X t ω - Z t ω‖ ^ 2 ∂P ≤
          2 * (∫ ω, (rem (N + 1) ω) ^ 2 ∂P) +
            2 * L * (t : ℝ) * (∫ ω, (rem N ω) ^ 2 ∂P) := by
        have hstepN := (linearItoSDEStep_sub_bounds (hW := hW) hW_cont hA_meas hA_bdd hb
          hC_meas hC_bdd hσ hX₀_meas hX₀_lp
          ((hY N).brownianIntegrable_coord hW_cont) hX_bi
          hMA_nn hMC_nn hMA_le hMC_le).1 t le_rfl
        have hYN1_int : Integrable (fun ω ↦ ‖X t ω - Y (N + 1) t ω‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq_norm
            (hXt_lp.sub ((hY (N + 1)).memLp t)).aestronglyMeasurable).mp
              (hXt_lp.sub ((hY (N + 1)).memLp t))
        have hY1Z_int : Integrable (fun ω ↦ ‖Y (N + 1) t ω - Z t ω‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq_norm
            (((hY (N + 1)).memLp t).sub hZt_lp).aestronglyMeasurable).mp
              (((hY (N + 1)).memLp t).sub hZt_lp)
        have htri_sq : ∫ ω, ‖X t ω - Z t ω‖ ^ 2 ∂P ≤
            2 * (∫ ω, ‖X t ω - Y (N + 1) t ω‖ ^ 2 ∂P) +
              2 * (∫ ω, ‖Y (N + 1) t ω - Z t ω‖ ^ 2 ∂P) := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hYN1_int.const_mul 2) (hY1Z_int.const_mul 2)]
          refine integral_mono_ae hXZ_int ((hYN1_int.const_mul 2).add (hY1Z_int.const_mul 2))
            (.of_forall fun ω ↦ ?_)
          dsimp only
          have htr : ‖X t ω - Z t ω‖ ≤ ‖X t ω - Y (N + 1) t ω‖ + ‖Y (N + 1) t ω - Z t ω‖ :=
            norm_sub_le_norm_sub_add_norm_sub (X t ω) (Y (N + 1) t ω) (Z t ω)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
          nlinarith [sq_nonneg (‖X t ω - Y (N + 1) t ω‖ - ‖Y (N + 1) t ω - Z t ω‖)]
        have h1_le : ∫ ω, ‖X t ω - Y (N + 1) t ω‖ ^ 2 ∂P ≤ ∫ ω, (rem (N + 1) ω) ^ 2 ∂P := by
          refine integral_mono_ae hYN1_int (hrem_lp (N + 1)).integrable_sq
            (hae_rem.mono fun ω hω ↦ ?_)
          dsimp only; rw [norm_sub_rev]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hω (N + 1)).2 t ⟨zero_le, le_rfl⟩) 2
        have h2_prod : ∫ p, ‖Y N p.1 p.2 - X p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P) ≤
            (t : ℝ) * ∫ ω, (rem N ω) ^ 2 ∂P := by
          have hdiff_lp := ((hY N).memLp_timeMeasure hW_cont t).sub hX_tm_lp
          have hdiff_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Y N p.1 p.2 - X p.1 p.2‖ ^ 2)
              ((timeMeasure t).prod P) :=
            (memLp_two_iff_integrable_sq_norm hdiff_lp.aestronglyMeasurable).mp hdiff_lp
          have hs_ae : ∀ᵐ s ∂(timeMeasure t), s ≤ t := by
            rw [timeMeasure_eq_nnvolume_restrict]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
          have hrem_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (rem N p.2) ^ 2)
              ((timeMeasure t).prod P) :=
            ((hrem_lp N).comp_snd (timeMeasure t)).integrable_sq
          calc ∫ p, ‖Y N p.1 p.2 - X p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P)
              ≤ ∫ p, (rem N p.2) ^ 2 ∂((timeMeasure t).prod P) := by
                refine integral_mono_ae hdiff_int hrem_prod ?_
                filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae,
                  Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_rem] with p hp1 hp2
                exact pow_le_pow_left₀ (norm_nonneg _) ((hp2 N).2 p.1 ⟨zero_le, hp1⟩) 2
            _ = (t : ℝ) * ∫ ω, (rem N ω) ^ 2 ∂P := by
                rw [integral_prod _ hrem_prod]; dsimp only
                rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ,
                  ENNReal.coe_toReal]
        have hstepN' : ∫ ω, ‖Y (N + 1) t ω - Z t ω‖ ^ 2 ∂P ≤
            L * ((t : ℝ) * ∫ ω, (rem N ω) ^ 2 ∂P) :=
          hstepN.trans (mul_le_mul_of_nonneg_left h2_prod hL_nn)
        nlinarith
      have hrhs_lim : Tendsto (fun N : ℕ ↦
          2 * (∫ ω, (rem (N + 1) ω) ^ 2 ∂P) +
            2 * L * (t : ℝ) * (∫ ω, (rem N ω) ^ 2 ∂P)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero, add_zero] using
          ((hrem_lim.comp (tendsto_add_atTop_nat 1)).const_mul 2).add
            (hrem_lim.const_mul (2 * L * (t : ℝ)))
      have hle0 : ∫ ω, ‖X t ω - Z t ω‖ ^ 2 ∂P ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (.of_forall hle_seq)
      have heq0 : ∫ ω, ‖X t ω - Z t ω‖ ^ 2 ∂P = 0 :=
        le_antisymm hle0 (integral_nonneg fun _ ↦ sq_nonneg _)
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hXZ_int).mp heq0]
        with ω hω
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
    intro i
    rw [isMultiItoProcess_iff]
    refine ⟨(stronglyMeasurable_euclidean_iff.mp hX₀_meas) i,
      (memLp_two_euclidean_iff.mp hX₀_lp) i,
      (isStronglyPredictable_euclidean_iff.mp hX_pred) i,
      (ae_continuous_euclidean_iff.mp hX_cont) i,
      fun t ↦ (memLp_two_euclidean_iff.mp (hhorizon t).choose_spec.2.2.1) i,
      (brownianIntegrable_mulVec_coord hA_meas hA_bdd hX_bi i).add (hb i),
      fun k ↦ (brownianIntegrable_mulVec_coord (hC_meas k) (fun T ↦ hC_bdd T k) hX_bi i).add
        (hσ k i),
      fun t ↦ (hXZ_ae t).mono fun ω hω ↦ by dsimp only; rw [hω]; rfl⟩
  refine ⟨hsol, fun T ↦ ?_⟩
  obtain ⟨rem, hrem_lp, _, _, hae_rem, hrem_lim⟩ := hhorizon T
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem_lim
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hYX_proc := (hY N).sub hW_cont hsol.isVectorMultiItoProcess
  refine integral_mono_ae (hYX_proc.memLp_sSup_norm_Icc hW_cont T).integrable_sq
    (hrem_lp N).integrable_sq ?_
  filter_upwards [hYX_proc.ae_continuous, hae_rem] with ω hωc hωr
  dsimp only [Pi.sub_apply] at hωc ⊢
  have hnn : 0 ≤ sSup ((fun s ↦ ‖Y N s ω - X s ω‖) '' Set.Icc 0 T) :=
    (norm_nonneg (Y N 0 ω - X 0 ω)).trans
      (le_csSup (isCompact_Icc.image hωc.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hsup_le : sSup ((fun s ↦ ‖Y N s ω - X s ω‖) '' Set.Icc 0 T) ≤ rem N ω := by
    refine csSup_le ⟨‖Y N 0 ω - X 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (hωr N).2 s hs
  exact pow_le_pow_left₀ hnn hsup_le 2

end CoreConvergence

section PublicWellPosedness

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Global strong existence** for linear multi-Brownian Itô SDEs:
`linearItoSDE ℱ W P hW A b C σ X₀` satisfies `IsLinearItoSDESolution ℱ W P hW A b C σ X₀`. -/
theorem isLinearItoSDESolution_linearItoSDE
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) :
    IsLinearItoSDESolution ℱ W P hW A b C σ X₀
      (linearItoSDE ℱ W P hW A b C σ X₀) :=
  (isLinearItoSDESolution_linearItoSDE_and_tendsto hW hW_cont hA_meas hA_bdd hb
    hC_meas hC_bdd hσ hX₀_meas hX₀_lp).1

/-- **Existential global strong well-posedness** of the linear multi-Brownian Itô SDE:
there exists a strong $L^2$ solution `X` of
$dX_t = (A(t) X_t + b_t)\,dt + \sum_{k \in \iota} (C_k(t) X_t + \sigma_{k,t})\,dW^{(k)}_t$,
$X_0 = X_0$, and any other strong $L^2$ solution `X'` with `X₀' =ᵐ[P] X₀` is indistinguishable
from `X`. -/
theorem exists_isLinearItoSDESolution
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      IsLinearItoSDESolution ℱ W P hW A b C σ X₀ X ∧
        ∀ (X₀' : Ω → EuclideanSpace ℝ n) (X' : ℝ≥0 → Ω → EuclideanSpace ℝ n),
          X₀' =ᵐ[P] X₀ → IsLinearItoSDESolution ℱ W P hW A b C σ X₀' X' → X' ≡ᵐ[P] X :=
  ⟨linearItoSDE ℱ W P hW A b C σ X₀,
    isLinearItoSDESolution_linearItoSDE hW hW_cont hA_meas hA_bdd hb hC_meas hC_bdd hσ
      hX₀_meas hX₀_lp,
    fun _ _ hX₀' hX' ↦ hX'.indist hW_cont hA_bdd hC_bdd hX₀'
      (isLinearItoSDESolution_linearItoSDE hW hW_cont hA_meas hA_bdd hb hC_meas hC_bdd hσ
        hX₀_meas hX₀_lp)⟩

/-- Any strong $L^2$ solution `X` of the linear SDE with initial condition `X₀' =ᵐ[P] X₀` is
indistinguishable from `linearItoSDE ℱ W P hW A b C σ X₀`. -/
theorem indist_linearItoSDE_of_isLinearItoSDESolution
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ X₀' : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) (hX₀' : X₀' =ᵐ[P] X₀)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLinearItoSDESolution ℱ W P hW A b C σ X₀' X) :
    X ≡ᵐ[P] linearItoSDE ℱ W P hW A b C σ X₀ :=
  hX.indist hW_cont hA_bdd hC_bdd hX₀'
    (isLinearItoSDESolution_linearItoSDE hW hW_cont hA_meas hA_bdd hb hC_meas hC_bdd hσ
      hX₀_meas hX₀_lp)

/-- On every compact horizon `[0, T]`, the Picard iterates `linearItoSDEIter ... N` converge to
`linearItoSDE` in running-supremum $L^2(P)$ norm. -/
theorem tendsto_integral_sq_sSup_norm_linearItoSDEIter_sub
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) (T : ℝ≥0) :
    Tendsto (fun N : ℕ ↦
      ∫ ω, (sSup ((fun s ↦ ‖linearItoSDEIter ℱ W P hW A b C σ X₀ N s ω -
        linearItoSDE ℱ W P hW A b C σ X₀ s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P) atTop (𝓝 0) :=
  (isLinearItoSDESolution_linearItoSDE_and_tendsto hW hW_cont hA_meas hA_bdd hb
    hC_meas hC_bdd hσ hX₀_meas hX₀_lp).2 T

/-- Homogeneous zero-initial solution: when `X₀ =ᵐ[P] 0`, `b = 0`, and `σ = 0`, `linearItoSDE` is
indistinguishable from `0`. -/
theorem linearItoSDE_zero_indist
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {X₀ : Ω → EuclideanSpace ℝ n} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) (hX₀ : X₀ =ᵐ[P] 0) :
    linearItoSDE ℱ W P hW A 0 C 0 X₀ ≡ᵐ[P] 0 := by
  have hb0 (i : n) : BrownianIntegrable ℱ P
      (fun s ω ↦ ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ n) s ω).ofLp i) := by
    simpa only [Pi.zero_apply, WithLp.ofLp_zero] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, memLp_const 0⟩
  have h0_sol : IsLinearItoSDESolution ℱ W P hW A 0 C 0 0 0 := by
    rw [isLinearItoSDESolution_iff_isVectorMultiItoProcess]
    have hdr0 : (fun s (ω : Ω) ↦
        WithLp.toLp 2 (A s *ᵥ ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ n) s ω).ofLp) +
          (0 : ℝ≥0 → Ω → EuclideanSpace ℝ n) s ω) = 0 := by
      ext s ω i; simp
    have hdf0 : (fun k s (ω : Ω) ↦
        WithLp.toLp 2 (C k s *ᵥ ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ n) s ω).ofLp) +
          (0 : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n) k s ω) = 0 := by
      ext k s ω i; simp
    rw [hdr0, hdf0]
    exact isVectorMultiItoProcess_const_init (W := W) (hW := hW) hW_cont
      stronglyMeasurable_zero MemLp.zero
  exact (indist_linearItoSDE_of_isLinearItoSDESolution hW hW_cont hA_meas hA_bdd hb0
    hC_meas hC_bdd (fun _ ↦ hb0) hX₀_meas hX₀_lp hX₀.symm h0_sol).symm

/-- **Additivity up to indistinguishability** of the solution map `(X₀, b, σ) ↦ linearItoSDE`. -/
theorem linearItoSDE_add_indist
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b₁ b₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb₁ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b₁ s ω).ofLp i))
    (hb₂ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b₂ s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ₁ σ₂ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ₁ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ₁ k s ω).ofLp i))
    (hσ₂ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ₂ k s ω).ofLp i))
    {X₀₁ X₀₂ : Ω → EuclideanSpace ℝ n}
    (hX₀₁_meas : StronglyMeasurable[ℱ 0] X₀₁) (hX₀₁_lp : MemLp X₀₁ 2 P)
    (hX₀₂_meas : StronglyMeasurable[ℱ 0] X₀₂) (hX₀₂_lp : MemLp X₀₂ 2 P) :
    linearItoSDE ℱ W P hW A (b₁ + b₂) C (σ₁ + σ₂) (X₀₁ + X₀₂) ≡ᵐ[P]
      linearItoSDE ℱ W P hW A b₁ C σ₁ X₀₁ + linearItoSDE ℱ W P hW A b₂ C σ₂ X₀₂ := by
  have h1 := isLinearItoSDESolution_linearItoSDE hW hW_cont hA_meas hA_bdd hb₁ hC_meas
    hC_bdd hσ₁ hX₀₁_meas hX₀₁_lp
  have h2 := isLinearItoSDESolution_linearItoSDE hW hW_cont hA_meas hA_bdd hb₂ hC_meas
    hC_bdd hσ₂ hX₀₂_meas hX₀₂_lp
  have hb12 (i : n) : BrownianIntegrable ℱ P (fun s ω ↦ ((b₁ + b₂) s ω).ofLp i) := by
    have hfn : (fun s ω ↦ ((b₁ + b₂) s ω).ofLp i) =
        (fun s ω ↦ (b₁ s ω).ofLp i + (b₂ s ω).ofLp i) := by ext s ω; simp
    rw [hfn]; exact (hb₁ i).add (hb₂ i)
  have hσ12 (k : ι) (i : n) : BrownianIntegrable ℱ P (fun s ω ↦ ((σ₁ + σ₂) k s ω).ofLp i) := by
    have hfn : (fun s ω ↦ ((σ₁ + σ₂) k s ω).ofLp i) =
        (fun s ω ↦ (σ₁ k s ω).ofLp i + (σ₂ k s ω).ofLp i) := by ext s ω; simp
    rw [hfn]; exact (hσ₁ k i).add (hσ₂ k i)
  exact (indist_linearItoSDE_of_isLinearItoSDESolution (b := b₁ + b₂) (σ := σ₁ + σ₂)
    hW hW_cont hA_meas hA_bdd hb12 hC_meas hC_bdd hσ12
    (hX₀₁_meas.add hX₀₂_meas) (hX₀₁_lp.add hX₀₂_lp) Filter.EventuallyEq.rfl
    (h1.add hW_cont h2)).symm

/-- **Scalar homogeneity up to indistinguishability** of `(X₀, b, σ) ↦ linearItoSDE`. -/
theorem linearItoSDE_smul_indist
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp i))
    {X₀ : Ω → EuclideanSpace ℝ n}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) (c : ℝ) :
    linearItoSDE ℱ W P hW A (c • b) C (fun k ↦ c • σ k) (c • X₀) ≡ᵐ[P]
      c • linearItoSDE ℱ W P hW A b C σ X₀ := by
  have h := isLinearItoSDESolution_linearItoSDE hW hW_cont hA_meas hA_bdd hb hC_meas
    hC_bdd hσ hX₀_meas hX₀_lp
  have hbc (i : n) : BrownianIntegrable ℱ P (fun s ω ↦ ((c • b) s ω).ofLp i) := by
    simpa only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul] using (hb i).const_mul c
  have hσc (k : ι) (i : n) : BrownianIntegrable ℱ P (fun s ω ↦ ((c • σ k) s ω).ofLp i) := by
    simpa only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul] using (hσ k i).const_mul c
  exact (indist_linearItoSDE_of_isLinearItoSDESolution (b := c • b) (σ := fun k ↦ c • σ k)
    hW hW_cont hA_meas hA_bdd hbc hC_meas hC_bdd hσc
    (hX₀_meas.const_smul c) (hX₀_lp.const_smul c) Filter.EventuallyEq.rfl
    (h.smul hW_cont c)).symm

/-- **Subtraction up to indistinguishability** of `(X₀, b, σ) ↦ linearItoSDE`. -/
theorem linearItoSDE_sub_indist
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ≥0 → Matrix n n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {b₁ b₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hb₁ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b₁ s ω).ofLp i))
    (hb₂ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (b₂ s ω).ofLp i))
    {C : ι → ℝ≥0 → Matrix n n ℝ} (hC_meas : ∀ k, Measurable (C k))
    (hC_bdd : ∀ T : ℝ≥0, ∀ k : ι, ∀ i j : n, BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T))
    {σ₁ σ₂ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hσ₁ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ₁ k s ω).ofLp i))
    (hσ₂ : ∀ k : ι, ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (σ₂ k s ω).ofLp i))
    {X₀₁ X₀₂ : Ω → EuclideanSpace ℝ n}
    (hX₀₁_meas : StronglyMeasurable[ℱ 0] X₀₁) (hX₀₁_lp : MemLp X₀₁ 2 P)
    (hX₀₂_meas : StronglyMeasurable[ℱ 0] X₀₂) (hX₀₂_lp : MemLp X₀₂ 2 P) :
    linearItoSDE ℱ W P hW A (b₁ - b₂) C (σ₁ - σ₂) (X₀₁ - X₀₂) ≡ᵐ[P]
      linearItoSDE ℱ W P hW A b₁ C σ₁ X₀₁ - linearItoSDE ℱ W P hW A b₂ C σ₂ X₀₂ := by
  have h1 := isLinearItoSDESolution_linearItoSDE hW hW_cont hA_meas hA_bdd hb₁ hC_meas
    hC_bdd hσ₁ hX₀₁_meas hX₀₁_lp
  have h2 := isLinearItoSDESolution_linearItoSDE hW hW_cont hA_meas hA_bdd hb₂ hC_meas
    hC_bdd hσ₂ hX₀₂_meas hX₀₂_lp
  have hb12 (i : n) : BrownianIntegrable ℱ P (fun s ω ↦ ((b₁ - b₂) s ω).ofLp i) := by
    have hfn : (fun s ω ↦ ((b₁ - b₂) s ω).ofLp i) =
        (fun s ω ↦ (b₁ s ω).ofLp i) - (fun s ω ↦ (b₂ s ω).ofLp i) := by ext s ω; simp
    rw [hfn]; exact (hb₁ i).sub (hb₂ i)
  have hσ12 (k : ι) (i : n) : BrownianIntegrable ℱ P (fun s ω ↦ ((σ₁ - σ₂) k s ω).ofLp i) := by
    have hfn : (fun s ω ↦ ((σ₁ - σ₂) k s ω).ofLp i) =
        (fun s ω ↦ (σ₁ k s ω).ofLp i) - (fun s ω ↦ (σ₂ k s ω).ofLp i) := by ext s ω; simp
    rw [hfn]; exact (hσ₁ k i).sub (hσ₂ k i)
  exact (indist_linearItoSDE_of_isLinearItoSDESolution (b := b₁ - b₂) (σ := σ₁ - σ₂)
    hW hW_cont hA_meas hA_bdd hb12 hC_meas hC_bdd hσ12
    (hX₀₁_meas.sub hX₀₂_meas) (hX₀₁_lp.sub hX₀₂_lp) Filter.EventuallyEq.rfl
    (h1.sub hW_cont h2)).symm

end PublicWellPosedness

end PicardConvergence

end ProbabilityTheory

end
end
