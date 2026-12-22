module

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Martingale.ContinuousLimit

/-!
# Hilbert-Space Brownian Itô Integrals and Elementary Vector-Valued Stochastic Gains

This module builds on the scalar Brownian Itô integral infrastructure in
`PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic` and
`PaperLib.Probability.StochasticCalculus.MultiIto` to develop:

1. **Vector-valued predictable `L²` integrands and elementary simple holdings/gains
   (`ProbabilityTheory.HilbertBrownianIntegrable`, `ProbabilityTheory.simpleVectorHolding`,
   `ProbabilityTheory.simpleVectorGains`)**:
   predictable `E`-valued processes on `[0, ∞) × Ω` with finite expected squared norm on every
   finite horizon `(0, T]`, elementary step holdings `simpleVectorHolding τ n a`, and their
   stochastic gains `simpleVectorGains τ n a W` as continuous `E`-valued `L²`-martingales.
2. **Separable real Hilbert-space Brownian Itô integrals
   (`ProbabilityTheory.IsHilbertBrownianItoIntegral`, `ProbabilityTheory.hilbertIto`)**:
   finite-rank Hilbert-basis approximation, continuous `L²`-martingale construction via
   `exists_continuous_martingale_of_cauchySeq_Lp`, coordinatewise reduction to scalar Itô
   integrals, uniqueness up to indistinguishability, and linearity.

## Main declarations

* `ProbabilityTheory.HilbertBrownianIntegrable`,
  `ProbabilityTheory.simpleVectorHolding`,
  `ProbabilityTheory.simpleVectorGains`
* `ProbabilityTheory.IsHilbertBrownianItoIntegral`,
  `ProbabilityTheory.exists_isHilbertBrownianItoIntegral`,
  `ProbabilityTheory.hilbertIto`,
  `ProbabilityTheory.isHilbertBrownianItoIntegral_hilbertIto`,
  `ProbabilityTheory.martingale_hilbertIto`,
  `ProbabilityTheory.isStronglyPredictable_hilbertIto`,
  `ProbabilityTheory.ae_continuous_hilbertIto`,
  `ProbabilityTheory.memLp_hilbertIto`,
  `ProbabilityTheory.inner_hilbertIto_ae_eq`,
  `ProbabilityTheory.hilbertIto_zero_indist`,
  `ProbabilityTheory.hilbertIto_add_indist`

## References

* Luc Tri Tuyen, Vu Thai Luan, *A representation theorem for set-valued submartingales*,
  arXiv:2312.04006 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TopologicalSpace
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Elementary Vector-Valued Simple Holdings, Gains, and Integrable Domains -/

section VectorSimpleAndDomain

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Predictable `E`-valued processes on `[0, ∞) × Ω` with finite expected squared norm on every
finite horizon `(0, T]`. Applies identically to Hilbert and M-type 2 Banach stochastic
integration. -/
structure HilbertBrownianIntegrable (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [NormedAddCommGroup E] (Z : ℝ≥0 → Ω → E) : Prop where
  /-- Strong predictability relative to `ℱ`. -/
  isStronglyPredictable : IsStronglyPredictable ℱ Z
  /-- Expected square-integrability on `(0, T] × Ω` for every finite horizon `T`. -/
  memLp : ∀ T : ℝ≥0, MemLp (Function.uncurry Z) 2 ((timeMeasure T).prod P)

/-- Unfolding characterization of `ProbabilityTheory.HilbertBrownianIntegrable`. -/
@[simp, grind =]
theorem hilbertBrownianIntegrable_iff [NormedAddCommGroup E] {Z : ℝ≥0 → Ω → E} :
    HilbertBrownianIntegrable ℱ P Z ↔
      IsStronglyPredictable ℱ Z ∧
        ∀ T : ℝ≥0, MemLp (Function.uncurry Z) 2 ((timeMeasure T).prod P) :=
  ⟨fun h ↦ ⟨h.isStronglyPredictable, h.memLp⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

lemma HilbertBrownianIntegrable.add [NormedAddCommGroup E]
    {Z₁ Z₂ : ℝ≥0 → Ω → E} (h₁ : HilbertBrownianIntegrable ℱ P Z₁)
    (h₂ : HilbertBrownianIntegrable ℱ P Z₂) :
    HilbertBrownianIntegrable ℱ P (Z₁ + Z₂) :=
  ⟨h₁.isStronglyPredictable.add h₂.isStronglyPredictable, fun T ↦ (h₁.memLp T).add (h₂.memLp T)⟩

lemma HilbertBrownianIntegrable.sub [NormedAddCommGroup E]
    {Z₁ Z₂ : ℝ≥0 → Ω → E} (h₁ : HilbertBrownianIntegrable ℱ P Z₁)
    (h₂ : HilbertBrownianIntegrable ℱ P Z₂) :
    HilbertBrownianIntegrable ℱ P (Z₁ - Z₂) :=
  ⟨h₁.isStronglyPredictable.sub h₂.isStronglyPredictable, fun T ↦ (h₁.memLp T).sub (h₂.memLp T)⟩

lemma HilbertBrownianIntegrable.const_smul [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ℝ≥0 → Ω → E} (hZ : HilbertBrownianIntegrable ℱ P Z) (c : ℝ) :
    HilbertBrownianIntegrable ℱ P (fun t ω ↦ c • Z t ω) :=
  ⟨hZ.isStronglyPredictable.const_smul c, fun T ↦ (hZ.memLp T).const_smul c⟩

lemma HilbertBrownianIntegrable.ite_le_const [NormedAddCommGroup E]
    {Z : ℝ≥0 → Ω → E} (hZ : HilbertBrownianIntegrable ℱ P Z) (S : ℝ≥0) :
    HilbertBrownianIntegrable ℱ P (fun t ω ↦ if t ≤ S then Z t ω else 0) := by
  refine ⟨?_, fun T ↦ ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.ite (ℱ.measurable_fst_predictable measurableSet_Iic)
      hZ.isStronglyPredictable stronglyMeasurable_const
  · refine (hZ.memLp T).mono ?_ (.of_forall fun p ↦ ?_)
    · exact (((hZ.isStronglyPredictable.mono ℱ.predictable_le_prod).ite
        (measurableSet_Iic.preimage measurable_fst) stronglyMeasurable_const)).aestronglyMeasurable
    · rw [Function.uncurry_def]
      dsimp only
      split_ifs
      · exact le_rfl
      · simp

lemma HilbertBrownianIntegrable.comp_clm {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : ℝ≥0 → Ω → E}
    (hZ : HilbertBrownianIntegrable ℱ P Z) (T : E →L[ℝ] F) :
    HilbertBrownianIntegrable ℱ P (fun t ω ↦ T (Z t ω)) :=
  ⟨T.continuous.comp_stronglyMeasurable hZ.isStronglyPredictable, fun S ↦
    (hZ.memLp S).continuousLinearMap_comp T⟩

lemma HilbertBrownianIntegrable.comp_dual [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ℝ≥0 → Ω → E} (hZ : HilbertBrownianIntegrable ℱ P Z) (φ : StrongDual ℝ E) :
    BrownianIntegrable ℱ P (fun t ω ↦ φ (Z t ω)) := by
  refine ⟨φ.continuous.comp_stronglyMeasurable hZ.isStronglyPredictable, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  exact (hZ.memLp T).continuousLinearMap_comp φ

lemma HilbertBrownianIntegrable.coord [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : ℝ≥0 → Ω → E} (hZ : HilbertBrownianIntegrable ℱ P Z) (v : E) :
    BrownianIntegrable ℱ P (fun t ω ↦ ⟪Z t ω, v⟫_ℝ) := by
  refine ⟨?_, fun T ↦ ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (continuous_id.inner continuous_const).comp_stronglyMeasurable hZ.isStronglyPredictable
  · rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    refine ((hZ.memLp T).norm.const_mul ‖v‖).mono ?_ (.of_forall fun p ↦ ?_)
    · exact ((continuous_id.inner continuous_const).comp_stronglyMeasurable
        (hZ.isStronglyPredictable.mono ℱ.predictable_le_prod)).aestronglyMeasurable
    · rw [Function.uncurry_def, Function.uncurry_def]
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        mul_comm]
      exact abs_real_inner_le_norm (Z p.1 p.2) v

lemma hilbertBrownianIntegrable_zero [NormedAddCommGroup E] [IsProbabilityMeasure P] :
    HilbertBrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → E) :=
  ⟨stronglyMeasurable_const, fun _ ↦ memLp_const 0⟩

/-- Elementary `E`-valued simple holding on a grid `τ : ℕ → ℝ≥0` with `n` steps and heights
`a : ℕ → Ω → E`. -/
@[expose] def simpleVectorHolding [AddCommMonoid E] (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → E)
    (t : ℝ≥0) (ω : Ω) : E :=
  ∑ j ∈ range n, (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j ω) t

theorem simpleVectorHolding_def [AddCommMonoid E] (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → E) :
    simpleVectorHolding τ n a =
      fun t ω ↦ ∑ j ∈ range n, (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j ω) t :=
  rfl

@[simp, grind =]
theorem simpleVectorHolding_apply [AddCommMonoid E] (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → E)
    (t : ℝ≥0) (ω : Ω) :
    simpleVectorHolding τ n a t ω =
      ∑ j ∈ range n, (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j ω) t :=
  rfl

/-- Elementary `E`-valued stochastic gains `∑_{j < n} (W_{τ_{j+1} ∧ t} - W_{τ_j ∧ t}) • a_j`
driven by a scalar process `W`. -/
@[expose] def simpleVectorGains [AddCommGroup E] [Module ℝ E] (τ : ℕ → ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → E) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : E :=
  ∑ j ∈ range n, (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) • a j ω

theorem simpleVectorGains_def [AddCommGroup E] [Module ℝ E] (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → E)
    (W : ℝ≥0 → Ω → ℝ) :
    simpleVectorGains τ n a W =
      fun t ω ↦ ∑ j ∈ range n, (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) • a j ω :=
  rfl

@[simp, grind =]
theorem simpleVectorGains_apply [AddCommGroup E] [Module ℝ E] (τ : ℕ → ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → E) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    simpleVectorGains τ n a W t ω =
      ∑ j ∈ range n, (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) • a j ω :=
  rfl

lemma isStronglyPredictable_simpleVectorHolding [NormedAddCommGroup E]
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → E}
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) :
    IsStronglyPredictable ℱ (simpleVectorHolding τ n a) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦
    ∑ j ∈ range n, (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j p.2) p.1)
  refine Finset.stronglyMeasurable_fun_sum (range n) fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  let mⱼ : MeasurableSpace Ω := ℱ (τ j)
  have haj : StronglyMeasurable[mⱼ] (a j) := ha j hj_lt
  let f_approx : ℕ → @SimpleFunc Ω mⱼ E := haj.approx
  refine stronglyMeasurable_of_tendsto atTop (f := fun k (p : ℝ≥0 × Ω) ↦
    (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ f_approx k p.2) p.1) (fun k ↦ ?_) ?_
  · have heq : (fun p : ℝ≥0 × Ω ↦ (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ f_approx k p.2) p.1) =
        fun p ↦ ∑ v ∈ (f_approx k).range,
          (Ioc (τ j) (τ (j + 1)) ×ˢ ((f_approx k) ⁻¹' {v})).indicator (fun _ ↦ v) p := by
      ext p
      by_cases hp : p.1 ∈ Ioc (τ j) (τ (j + 1))
      · rw [Set.indicator_of_mem hp]
        symm
        rw [Finset.sum_eq_single (a := f_approx k p.2)
          (f := fun v : E ↦
            (Ioc (τ j) (τ (j + 1)) ×ˢ ((f_approx k) ⁻¹' {v})).indicator (fun _ ↦ v) p)
          (fun (v : E) _ hv ↦ ?_) (fun hnot ↦ ?_)]
        · simp [hp]
        · refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
          rw [Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff] at hmem
          exact hv hmem.2.symm
        · exact absurd ((f_approx k).mem_range_self p.2) hnot
      · rw [Set.indicator_of_notMem hp]
        symm
        refine Finset.sum_eq_zero fun (v : E) _ ↦ ?_
        refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
        rw [Set.mem_prod] at hmem
        exact hp hmem.1
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum _ fun (v : E) _ ↦ ?_
    have hfib : MeasurableSet[ℱ (τ j)] ((f_approx k) ⁻¹' {v}) :=
      (f_approx k).measurableSet_fiber v
    exact stronglyMeasurable_const.indicator
      (measurableSet_predictable_Ioc_prod (τ j) (τ (j + 1)) hfib)
  · rw [tendsto_pi_nhds]
    intro p
    by_cases hp : p.1 ∈ Ioc (τ j) (τ (j + 1))
    · simp only [Set.indicator_of_mem hp]
      exact haj.tendsto_approx p.2
    · simp only [Set.indicator_of_notMem hp, tendsto_const_nhds]

lemma memLp_simpleVectorHolding [NormedAddCommGroup E] [SFinite P]
    (τ : ℕ → ℝ≥0) {n : ℕ} {a : ℕ → Ω → E}
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    MemLp (Function.uncurry (simpleVectorHolding τ n a)) 2 ((timeMeasure t).prod P) := by
  have hnorm_mem : MemLp (Function.uncurry (simpleHolding τ n (fun j ω ↦ ‖a j ω‖))) 2
      ((timeMeasure t).prod P) :=
    memLp_simpleHolding τ (fun j hj ↦ (ha₂ j hj).norm) t
  refine hnorm_mem.mono
    ((isStronglyPredictable_simpleVectorHolding ha).mono ℱ.predictable_le_prod).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Function.uncurry_def, Function.uncurry_def]
  simp only [simpleVectorHolding_apply, simpleHolding_def]
  refine (norm_sum_le _ _).trans ?_
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ ?_)]
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hp : p.1 ∈ Ioc (τ j) (τ (j + 1)) <;> simp [Set.indicator, hp]
  · by_cases hp : p.1 ∈ Ioc (τ j) (τ (j + 1)) <;> simp [Set.indicator, hp, norm_nonneg]

lemma hilbertBrownianIntegrable_simpleVectorHolding [NormedAddCommGroup E] [SFinite P]
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → E}
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) :
    HilbertBrownianIntegrable ℱ P (simpleVectorHolding τ n a) :=
  ⟨isStronglyPredictable_simpleVectorHolding ha, fun t ↦ memLp_simpleVectorHolding τ ha ha₂ t⟩

lemma ae_continuous_simpleVectorGains [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → E) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ simpleVectorGains τ n a W t ω) := by
  filter_upwards [hc] with ω hω
  change Continuous (fun t ↦ ∑ j ∈ range n, (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) • a j ω)
  fun_prop

private lemma memLp_finset_sum_local [NormedAddCommGroup E] [IsFiniteMeasure P]
    {ι : Type*} (s : Finset ι) {f : ι → Ω → E} {p : ℝ≥0∞}
    (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using memLp_const (0 : E)
  | @insert a s ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have h_aem : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ insert a s, f i ω) P :=
      hadd.aestronglyMeasurable.congr (.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Finset.sum_insert ha])
    refine hadd.congr_norm h_aem (.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Finset.sum_insert ha]

private lemma martingale_finset_sum_local [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {ι : Type*} (s : Finset ι) {X : ι → ℝ≥0 → Ω → E}
    (hX : ∀ i ∈ s, Martingale (X i) ℱ P) :
    Martingale (fun t ω ↦ ∑ i ∈ s, X i t ω) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : Martingale (0 : ℝ≥0 → Ω → E) ℱ P := martingale_zero E ℱ P
    exact hz.congr (fun t ↦ by
      have heq : (fun ω ↦ ∑ i ∈ (∅ : Finset ι), X i t ω) = 0 := by ext ω; simp
      rw [heq]; exact hz.stronglyAdapted t) (fun _ ↦ .of_forall fun _ ↦ by simp)
  | @insert a s ha ih =>
    have hadd := (hX a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))
    refine hadd.congr (fun t ↦ ?_) (fun t ↦ .of_forall fun ω ↦ ?_)
    · have heq : (fun ω ↦ ∑ i ∈ insert a s, X i t ω) = X a t + fun ω ↦ ∑ i ∈ s, X i t ω := by
        ext ω; simp only [Finset.sum_insert ha, Pi.add_apply]
      rw [heq]; exact hadd.stronglyAdapted t
    · simp only [Finset.sum_insert ha, Pi.add_apply]

private lemma memLp_and_martingale_step_smul_of_bdd [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsProbabilityMeasure P] (hW : IsFilteredPreBrownianReal ℱ W P)
    {s u : ℝ≥0} (hsu : s ≤ u) {ξ : Ω → E}
    (hξ : StronglyMeasurable[ℱ s] ξ) {C : ℝ} (hξ_bdd : ∀ ω, ‖ξ ω‖ ≤ C) :
    (∀ t : ℝ≥0, MemLp (fun ω ↦ (W (min u t) ω - W (min s t) ω) • ξ ω) 2 P) ∧
      Martingale (fun t ω ↦ (W (min u t) ω - W (min s t) ω) • ξ ω) ℱ P := by
  let τ₂ : ℕ → ℝ≥0 := fun k ↦ if k = 0 then s else u
  have hτ₂ : MonotoneOn τ₂ (Set.Iic 1) := by
    intro i hi j hj hij
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    all_goals simp [τ₂, hsu] at hij ⊢
  let ΔW : ℝ≥0 → Ω → ℝ := fun t ω ↦ W (min u t) ω - W (min s t) ω
  have hΔW_eq : ∀ t ω, ΔW t ω = simpleGains τ₂ 1 (fun _ _ ↦ (1 : ℝ)) W t ω := fun t ω ↦ by
    rw [simpleGains_def]
    simp [ΔW, τ₂]
  have hΔW_mart : Martingale ΔW ℱ P := by
    have hm := hW.martingale_simpleGains (a := fun _ _ ↦ (1 : ℝ)) hτ₂
      (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ memLp_const (1 : ℝ))
    exact hm.congr (fun t ↦ by
      have heq : ΔW t = simpleGains τ₂ 1 (fun _ _ ↦ (1 : ℝ)) W t := funext (hΔW_eq t)
      rw [heq]; exact hm.stronglyAdapted t) (fun t ↦ .of_forall fun ω ↦ (hΔW_eq t ω).symm)
  have hΔW_mem2 : ∀ t : ℝ≥0, MemLp (ΔW t) 2 P := fun t ↦ by
    have hm2 := hW.memLp_simpleGains (a := fun _ _ ↦ (1 : ℝ)) hτ₂
      (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ memLp_const (1 : ℝ)) t
    exact hm2.ae_eq (.of_forall fun ω ↦ (hΔW_eq t ω).symm)
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hC_nonneg : 0 ≤ C := (norm_nonneg _).trans (hξ_bdd (Classical.arbitrary Ω))
  have hstep_of_simple (s₀ : @SimpleFunc Ω (ℱ s) E) :
      (∀ t : ℝ≥0, MemLp (fun ω ↦ ΔW t ω • s₀ ω) 2 P) ∧
        Martingale (fun t ω ↦ ΔW t ω • s₀ ω) ℱ P := by
    let : MeasurableSpace Ω := ℱ s
    have hdecomp : ∀ t ω, ΔW t ω • s₀ ω =
        ∑ v ∈ s₀.range,
          (simpleGains τ₂ 1 (fun _ ω' ↦ (s₀ ⁻¹' {v}).indicator (1 : Ω → ℝ) ω') W t ω) • v := by
      intro t ω
      have h1 : s₀ ω = ∑ v ∈ s₀.range, (s₀ ⁻¹' {v}).indicator (fun _ ↦ v) ω := by
        symm
        rw [Finset.sum_eq_single (a := s₀ ω)
          (f := fun v : E ↦ (s₀ ⁻¹' {v}).indicator (fun _ ↦ v) ω)
          (fun (v : E) _ hv ↦ ?_) (fun hnot ↦ ?_)]
        · simp
        · exact Set.indicator_of_notMem (s := s₀ ⁻¹' {v})
            (fun hmem ↦ hv (Set.mem_singleton_iff.mp hmem).symm) _
        · exact absurd (s₀.mem_range_self ω) hnot
      rw [h1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun (v : E) _ ↦ ?_
      rw [simpleGains_def]
      by_cases hmem : ω ∈ s₀ ⁻¹' {v}
      · simp [τ₂, ΔW, hmem]
      · simp [τ₂, ΔW, hmem]
    have hterm (v : E) :
        (∀ t : ℝ≥0, MemLp (fun ω ↦
          (simpleGains τ₂ 1 (fun _ ω' ↦ (s₀ ⁻¹' {v}).indicator (1 : Ω → ℝ) ω') W t ω) • v) 2 P) ∧
        Martingale (fun t ω ↦
          (simpleGains τ₂ 1 (fun _ ω' ↦ (s₀ ⁻¹' {v}).indicator (1 : Ω → ℝ) ω') W t ω) • v) ℱ P := by
      have ha_sm : ∀ j < 1,
          StronglyMeasurable[ℱ (τ₂ j)] (fun ω' ↦ (s₀ ⁻¹' {v}).indicator (1 : Ω → ℝ) ω') := by
        intro j hj
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        change StronglyMeasurable[ℱ s] ((s₀ ⁻¹' {v}).indicator (1 : Ω → ℝ))
        exact stronglyMeasurable_const.indicator (s₀.measurableSet_fiber v)
      have ha_lp : ∀ j < 1, MemLp (fun ω' ↦ (s₀ ⁻¹' {v}).indicator (1 : Ω → ℝ) ω') 2 P :=
        fun _ _ ↦ (memLp_const (1 : ℝ)).indicator
          (ℱ.le s _ (s₀.measurableSet_fiber v)).nullMeasurableSet
      let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
      have hgm := hW.martingale_simpleGains hτ₂ ha_sm ha_lp
      refine ⟨fun t ↦ (hW.memLp_simpleGains hτ₂ ha_sm ha_lp t).continuousLinearMap_comp L, ?_⟩
      refine ⟨fun t ↦ L.continuous.comp_stronglyMeasurable (hgm.stronglyAdapted t),
        fun {t₁ t₂} ht₁₂ ↦ ?_⟩
      have hce_L := L.comp_condExp_comm (hgm.integrable t₂) (m := ℱ t₁)
      have hce_g := hgm.condExp_ae_eq ht₁₂
      filter_upwards [hce_L, hce_g] with ω h1 h2
      have h1' : P[simpleGains τ₂ 1 (fun _ ω' ↦ (s₀ ⁻¹' {v}).indicator (1 : Ω → ℝ) ω') W t₂ |
          ℱ t₁] ω • v =
          P[fun ω' ↦ simpleGains τ₂ 1
            (fun _ ω'' ↦ (s₀ ⁻¹' {v}).indicator (1 : Ω → ℝ) ω'') W t₂ ω' • v |
            ℱ t₁] ω := h1
      rw [← h1', h2]
    refine ⟨fun t ↦ ?_, ?_⟩
    · have heq : (fun ω ↦ ΔW t ω • s₀ ω) = fun ω ↦ ∑ v ∈ s₀.range,
          (simpleGains τ₂ 1 (fun _ ω' ↦ (s₀ ⁻¹' {v}).indicator (1 : Ω → ℝ) ω') W t ω) • v :=
        funext (hdecomp t)
      rw [heq]
      exact memLp_finset_sum_local s₀.range fun (v : E) _ ↦ (hterm v).1 t
    · have hsum_mart : Martingale (fun t ω ↦ ∑ v ∈ s₀.range,
          (simpleGains τ₂ 1 (fun _ ω' ↦ (s₀ ⁻¹' {v}).indicator (1 : Ω → ℝ) ω') W t ω) • v) ℱ P :=
        martingale_finset_sum_local s₀.range fun (v : E) _ ↦ (hterm v).2
      exact hsum_mart.congr (fun t ↦ by
        have heq : (fun ω ↦ ΔW t ω • s₀ ω) = fun ω ↦ ∑ v ∈ s₀.range,
            (simpleGains τ₂ 1 (fun _ ω' ↦ (s₀ ⁻¹' {v}).indicator (1 : Ω → ℝ) ω') W t ω) • v :=
          funext (hdecomp t)
        rw [heq]; exact hsum_mart.stronglyAdapted t) (fun t ↦ .of_forall fun ω ↦ (hdecomp t ω).symm)
  have hΔW_smul_adapt {η : Ω → E} (hη_sm : StronglyMeasurable[ℱ s] η) :
      StronglyAdapted ℱ (fun t ω ↦ ΔW t ω • η ω) := by
    intro t
    by_cases hst : s ≤ t
    · exact (hΔW_mart.stronglyAdapted t).smul (hη_sm.mono (ℱ.mono hst))
    · have hts : t ≤ s := le_of_not_ge hst
      have h0 : (fun ω ↦ ΔW t ω • η ω) = 0 := by
        ext ω
        simp [ΔW, min_eq_right hts, min_eq_right (hts.trans hsu)]
      change StronglyMeasurable[ℱ t] (fun ω ↦ ΔW t ω • η ω)
      rw [h0]
      exact stronglyMeasurable_const
  have hΔW_smul_memLp (t : ℝ≥0) {η : Ω → E} (hη_sm : StronglyMeasurable[ℱ s] η)
      (hη_bdd : ∀ ω, ‖η ω‖ ≤ C) : MemLp (fun ω ↦ ΔW t ω • η ω) 2 P := by
    refine ((hΔW_mem2 t).norm.const_mul C).mono
      ((hΔW_smul_adapt hη_sm t).mono (ℱ.le t)).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hC_nonneg (norm_nonneg (ΔW t ω))), mul_comm]
    exact mul_le_mul_of_nonneg_right (hη_bdd ω) (norm_nonneg (ΔW t ω))
  let s_approx : ℕ → @SimpleFunc Ω (ℱ s) E := hξ.approxBounded C
  have hs_approx_bdd (k : ℕ) (ω : Ω) : ‖s_approx k ω‖ ≤ C :=
    hξ.norm_approxBounded_le hC_nonneg k ω
  refine ⟨fun t ↦ hΔW_smul_memLp t hξ hξ_bdd, ?_⟩
  refine martingale_of_tendsto_eLpNorm_one (fun k ↦ (hstep_of_simple (s_approx k)).2)
    (hΔW_smul_adapt hξ) (fun t ↦ ?_)
  have h_dom : Integrable (fun ω ↦ ‖ΔW t ω‖ * (2 * C)) P :=
    ((hΔW_mem2 t).norm.integrable one_le_two).mul_const _
  let F_diff (k : ℕ) (ω : Ω) : ℝ := ‖ΔW t ω • s_approx k ω - ΔW t ω • ξ ω‖
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F_diff k) P :=
    (((hstep_of_simple (s_approx k)).1 t).sub
      (hΔW_smul_memLp t hξ hξ_bdd)).norm.aestronglyMeasurable
  have h_bnd (k : ℕ) : ∀ᵐ ω ∂P, ‖F_diff k ω‖ ≤ ‖ΔW t ω‖ * (2 * C) := by
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp only [F_diff]
    rw [Real.norm_of_nonneg (norm_nonneg (ΔW t ω • s_approx k ω - ΔW t ω • ξ ω)),
      ← smul_sub, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (ΔW t ω))
    calc
      ‖s_approx k ω - ξ ω‖ ≤ ‖s_approx k ω‖ + ‖ξ ω‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hs_approx_bdd k ω) (hξ_bdd ω)
      _ = 2 * C := by ring
  have h_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ F_diff k ω) atTop (𝓝 (0 : ℝ)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp only [F_diff]
    have hpt : Tendsto (fun k ↦ s_approx k ω) atTop (𝓝 (ξ ω)) :=
      hξ.tendsto_approxBounded_of_norm_le (hξ_bdd ω)
    simpa only [sub_self, norm_zero] using
      (((tendsto_const_nhds (x := ΔW t ω)).smul hpt).sub
        (tendsto_const_nhds (x := ΔW t ω • ξ ω))).norm
  have h_int_lim : Tendsto (fun k ↦ ∫ ω, F_diff k ω ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun ω ↦ ‖ΔW t ω‖ * (2 * C))
        hF_meas h_dom h_bnd h_lim
  have h_eLp_eq (k : ℕ) :
      eLpNorm ((fun ω ↦ ΔW t ω • s_approx k ω) -
        fun ω ↦ (W (min u t) ω - W (min s t) ω) • ξ ω) 1 P =
      ENNReal.ofReal (∫ ω, F_diff k ω ∂P) := by
    have hm : Integrable (fun ω ↦ ΔW t ω • s_approx k ω - ΔW t ω • ξ ω) P :=
      (((hstep_of_simple (s_approx k)).1 t).sub (hΔW_smul_memLp t hξ hξ_bdd)).integrable one_le_two
    dsimp only [F_diff]
    rw [ofReal_integral_norm_eq_lintegral_eNorm hm,
      eLpNorm_one_eq_lintegral_eNorm (by exact hm.aestronglyMeasurable)]
    dsimp only [ΔW]
    rfl
  simpa only [h_eLp_eq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h_int_lim

lemma memLp_simpleVectorGains [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsProbabilityMeasure P] (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → E}
    (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_bdd : ∀ j < n, ∃ C : ℝ, ∀ ω, ‖a j ω‖ ≤ C) (t : ℝ≥0) :
    MemLp (simpleVectorGains τ n a W t) 2 P := by
  change MemLp (fun ω ↦ ∑ j ∈ range n,
    (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) • a j ω) 2 P
  refine memLp_finset_sum_local (range n) fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hle : τ j ≤ τ (j + 1) := hτ (Nat.le_of_lt hj_lt) (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j)
  obtain ⟨C, hC⟩ := ha_bdd j hj_lt
  exact (memLp_and_martingale_step_smul_of_bdd hW hle (ha j hj_lt) hC).1 t

lemma martingale_simpleVectorGains [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsProbabilityMeasure P] (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → E}
    (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_bdd : ∀ j < n, ∃ C : ℝ, ∀ ω, ‖a j ω‖ ≤ C) :
    Martingale (simpleVectorGains τ n a W) ℱ P := by
  have hsum : Martingale (fun t ω ↦ ∑ j ∈ range n,
      (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) • a j ω) ℱ P := by
    refine martingale_finset_sum_local (range n) fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hle : τ j ≤ τ (j + 1) := hτ (Nat.le_of_lt hj_lt) (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j)
    obtain ⟨C, hC⟩ := ha_bdd j hj_lt
    exact (memLp_and_martingale_step_smul_of_bdd hW hle (ha j hj_lt) hC).2
  exact hsum.congr (fun t ↦ by
    have heq : simpleVectorGains τ n a W t = fun ω ↦ ∑ j ∈ range n,
        (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) • a j ω := rfl
    rw [heq]; exact hsum.stronglyAdapted t) (fun _ ↦ .of_forall fun _ ↦ rfl)

lemma integral_simpleVectorGains_eq_zero [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsProbabilityMeasure P] (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → E}
    (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_bdd : ∀ j < n, ∃ C : ℝ, ∀ ω, ‖a j ω‖ ≤ C) (t : ℝ≥0) :
    ∫ ω, simpleVectorGains τ n a W t ω ∂P = 0 := by
  have hset := (martingale_simpleVectorGains hW hτ ha ha_bdd).setIntegral_eq
    (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  have h0 : simpleVectorGains τ n a W 0 = 0 := by
    ext ω; simp [simpleVectorGains]
  simpa only [Measure.restrict_univ, h0, Pi.zero_apply, integral_zero] using hset.symm

end VectorSimpleAndDomain

/-! ### Section 2: Separable Hilbert-Space Brownian Itô Integrals and Martingale Representation -/

section HilbertItoAndRepresentation

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma countable_hilbertBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] :
    ∃ (w : Set H) (_ : HilbertBasis w ℝ H), Countable w := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hex (x : w) : ∃ d ∈ D, dist (b x) d < 1 / 2 := by
    have hne : (Metric.ball (b x) (1 / 2) ∩ D).Nonempty :=
      hD_dense.inter_open_nonempty (Metric.ball (b x) (1 / 2)) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr (by norm_num))
    obtain ⟨d, hdB, hdD⟩ := hne
    exact ⟨d, hdD, Metric.mem_ball'.mp hdB⟩
  choose d hdD hd_dist using hex
  have hinj : Function.Injective (fun x : w ↦ (⟨d x, hdD x⟩ : D)) := by
    intro x y hxy
    by_contra hne
    have hxy_eq : d x = d y := Subtype.ext_iff.mp hxy
    have hdist_lt : dist (b x) (b y) < 1 := by
      calc
        dist (b x) (b y) ≤ dist (b x) (d x) + dist (b y) (d y) := by
          rw [hxy_eq]; exact dist_triangle_right _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (hd_dist x) (hd_dist y)
        _ = 1 := by norm_num
    have hnorm_sq : dist (b x) (b y) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.2 hne, b.orthonormal.1 x, b.orthonormal.1 y]
      ring
    nlinarith [dist_nonneg (x := b x) (y := b y)]
  have : Countable D := hD_count.to_subtype
  exact ⟨w, b, hinj.countable⟩

private lemma exists_finset_exhaustion (α : Type*) [Countable α] :
    ∃ S : ℕ → Finset α, Monotone S ∧ ∀ i : α, ∃ n : ℕ, i ∈ S n := by
  classical
  rcases isEmpty_or_nonempty α with hemp | hne
  · exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.empty_subset _, fun i ↦ IsEmpty.elim hemp i⟩
  · obtain ⟨f, hf⟩ := exists_surjective_nat α
    refine ⟨fun n ↦ (Finset.range (n + 1)).image f, fun m n hmn ↦ ?_, fun i ↦ ?_⟩
    · exact Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))
    · obtain ⟨k, rfl⟩ := hf i
      exact ⟨k, Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩

private lemma norm_sum_smul_orthonormal_sq {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {v : ι → K} (hv : Orthonormal ℝ v) (I : Finset ι) (c : ι → ℝ) :
    ‖∑ i ∈ I, c i • v i‖ ^ 2 = ∑ i ∈ I, (c i) ^ 2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih]
    have horth : ⟪c a • v a, ∑ i ∈ I, c i • v i⟫_ℝ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [inner_smul_left, inner_smul_right, hv.2 (ne_of_mem_of_not_mem hi ha).symm,
        mul_zero, mul_zero]
    rw [horth, norm_smul, Real.norm_eq_abs, hv.1 a, mul_one, sq_abs]
    ring

/-- Specification predicate for the separable real Hilbert-space Brownian Itô integral
`I = ∫ Z dW` of a predictable `L²` integrand `Z : ℝ≥0 → Ω → H`. -/
def IsHilbertBrownianItoIntegral (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Z I : ℝ≥0 → Ω → H) : Prop :=
  Martingale I ℱ P ∧ IsStronglyPredictable ℱ I ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω)) ∧
    (∀ t : ℝ≥0, MemLp (I t) 2 P) ∧
    ∀ v : H, IsBrownianItoIntegral ℱ W P (fun s ω' ↦ ⟪Z s ω', v⟫_ℝ) (fun t ω ↦ ⟪I t ω, v⟫_ℝ)

/-- Indistinguishability of any two separable real Hilbert-space Brownian Itô integrals for the
same integrand `Z`. -/
theorem IsHilbertBrownianItoIntegral.indist [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H]
    (hW : IsFilteredPreBrownianReal ℱ W P) {Z I₁ I₂ : ℝ≥0 → Ω → H}
    (hZ : HilbertBrownianIntegrable ℱ P Z)
    (h₁ : IsHilbertBrownianItoIntegral ℱ W P Z I₁)
    (h₂ : IsHilbertBrownianItoIntegral ℱ W P Z I₂) :
    I₁ ≡ᵐ[P] I₂ := by
  obtain ⟨w, b, hw_count⟩ := countable_hilbertBasis (H := H)
  have : Countable w := hw_count
  have hcoord (k : w) :
      (fun t ω ↦ ⟪I₁ t ω, b k⟫_ℝ) ≡ᵐ[P] (fun t ω ↦ ⟪I₂ t ω, b k⟫_ℝ) :=
    (h₁.2.2.2.2 (b k)).indist hW (hZ.coord (b k)) (h₂.2.2.2.2 (b k))
  have hall : ∀ᵐ ω ∂P, ∀ k : w, ∀ t, ⟪I₁ t ω, b k⟫_ℝ = ⟪I₂ t ω, b k⟫_ℝ := ae_all_iff.mpr hcoord
  filter_upwards [hall] with ω hω t
  apply b.repr.injective
  ext k
  rw [b.repr_apply_apply, b.repr_apply_apply,
    real_inner_comm (I₁ t ω) (b k), real_inner_comm (I₂ t ω) (b k)]
  exact hω k t

/-- Existence of a continuous `L²`-martingale realization of the separable real Hilbert-space
Brownian Itô integral `∫₀ᵗ Zₛ dWₛ`. -/
theorem exists_isHilbertBrownianItoIntegral [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z : ℝ≥0 → Ω → H} (hZ : HilbertBrownianIntegrable ℱ P Z) :
    ∃ I : ℝ≥0 → Ω → H, IsHilbertBrownianItoIntegral ℱ W P Z I := by
  classical
  obtain ⟨w, b, hw_count⟩ := countable_hilbertBasis (H := H)
  have : Countable w := hw_count
  obtain ⟨S, hS_mono, hS_cov⟩ := exists_finset_exhaustion w
  let Z_coord (k : w) (t : ℝ≥0) (ω : Ω) : ℝ := ⟪b k, Z t ω⟫_ℝ
  have hZ_coord (k : w) : BrownianIntegrable ℱ P (Z_coord k) := by
    simpa only [Z_coord, real_inner_comm] using hZ.coord (b k)
  let approxIto (n : ℕ) (t : ℝ≥0) (ω : Ω) : H :=
    ∑ k ∈ S n, (hW.itoIntegral (Z_coord k) t ω) • b k
  have happrox_mart (n : ℕ) : Martingale (approxIto n) ℱ P := by
    refine martingale_finset_sum_local (S n) fun k _ ↦ ?_
    let L : ℝ →L[ℝ] H := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (b k)
    have hkm := hW.martingale_itoIntegral hc (hZ_coord k)
    refine ⟨fun t ↦ L.continuous.comp_stronglyMeasurable (hkm.stronglyAdapted t),
      fun {s t} hst ↦ ?_⟩
    have hce_L := L.comp_condExp_comm (hkm.integrable t) (m := ℱ s)
    have hce_k := hkm.condExp_ae_eq hst
    filter_upwards [hce_L, hce_k] with ω h1 h2
    have h1' : P[hW.itoIntegral (Z_coord k) t | ℱ s] ω • b k =
        P[fun ω' ↦ hW.itoIntegral (Z_coord k) t ω' • b k | ℱ s] ω := h1
    rw [← h1', h2]
  have happrox_cont (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ approxIto n t ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ S n, Continuous (fun t ↦ hW.itoIntegral (Z_coord k) t ω) :=
      ae_ball_iff (S n).countable_toSet |>.mpr fun k _ ↦
        hW.ae_continuous_itoIntegral hc (hZ_coord k)
    filter_upwards [hall] with ω hω
    change Continuous (fun t ↦ ∑ k ∈ S n, (hW.itoIntegral (Z_coord k) t ω) • b k)
    fun_prop
  have happrox_memLp (n : ℕ) (t : ℝ≥0) : MemLp (approxIto n t) 2 P := by
    refine memLp_finset_sum_local (S n) fun k _ ↦ ?_
    let L : ℝ →L[ℝ] H := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (b k)
    exact (hW.memLp_itoIntegral hc (hZ_coord k) t).continuousLinearMap_comp L
  let E_coord (t : ℝ≥0) (k : w) : ℝ :=
    ∫ p, (Z_coord k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)
  have hE_nonneg (t : ℝ≥0) (k : w) : 0 ≤ E_coord t k := integral_nonneg fun _ ↦ sq_nonneg _
  have hE_summable (t : ℝ≥0) : Summable (E_coord t) := by
    let μt : Measure (ℝ≥0 × Ω) := (timeMeasure t).prod P
    have hmeas_k (k : w) :
        Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal ((Z_coord k p.1 p.2) ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((((hZ_coord k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).pow_const 2))
    have htsum_eq : ∑' k : w, ∫⁻ p, ENNReal.ofReal ((Z_coord k p.1 p.2) ^ 2) ∂μt =
        ∫⁻ p, ENNReal.ofReal (‖Z p.1 p.2‖ ^ 2) ∂μt := by
      rw [← lintegral_tsum fun k ↦ (hmeas_k k).aemeasurable]
      refine lintegral_congr fun p ↦ ?_
      have hparseval := b.hasSum_norm_inner_sq (Z p.1 p.2)
      simp only [Real.norm_eq_abs, sq_abs] at hparseval
      dsimp only [Z_coord]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sq_nonneg ⟪b k, Z p.1 p.2⟫_ℝ)
        (by simpa [Real.norm_eq_abs, sq_abs] using b.summable_norm_inner_sq (Z p.1 p.2)),
        hparseval.tsum_eq]
    let C_fin : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (‖Z p.1 p.2‖ ^ 2) ∂μt
    have h_fin : C_fin < ∞ := by
      have h2 := (hZ.memLp t).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((hZ.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable)] at h2
      simp only [ENNReal.toReal_ofNat] at h2
      have h_eq : C_fin = ∫⁻ p, ‖Function.uncurry Z p‖ₑ ^ (2 : ℝ) ∂μt := by
        refine lintegral_congr fun p ↦ ?_
        rw [Function.uncurry_apply_pair, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _) 2]
        norm_cast
      rw [h_eq]
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℝ))).mp
        (by simpa [μt, one_div] using h2 :
          (∫⁻ p : ℝ≥0 × Ω, ‖Function.uncurry Z p‖ₑ ^ (2 : ℝ) ∂μt) ^ (1 / (2 : ℝ)) < ∞)
    have h_bound (s : Finset w) : ∑ k ∈ s, E_coord t k ≤ C_fin.toReal := by
      have h_eq_k (k : w) : ENNReal.ofReal (E_coord t k) =
          ∫⁻ p, ENNReal.ofReal ((Z_coord k p.1 p.2) ^ 2) ∂μt := by
        have hint_k : Integrable (fun p : ℝ≥0 × Ω ↦ (Z_coord k p.1 p.2) ^ 2) μt := by
          have hm : MemLp (Function.uncurry (Z_coord k)) 2 μt :=
            (hZ_coord k).memLp_timeMeasure t
          simpa [Function.uncurry_def, Real.norm_eq_abs, sq_abs] using hm.integrable_sq
        rw [ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun _ ↦ sq_nonneg _)]
      have h_enn_le : ENNReal.ofReal (∑ k ∈ s, E_coord t k) ≤ C_fin := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hE_nonneg t k)]
        simp_rw [h_eq_k]
        rw [← (show ∑' k : w, ∫⁻ p, ENNReal.ofReal ((Z_coord k p.1 p.2) ^ 2) ∂μt = C_fin from
          htsum_eq)]
        exact sum_le_tsum s
      exact (ENNReal.ofReal_le_iff_le_toReal h_fin.ne).mp h_enn_le
    exact summable_of_sum_le (hE_nonneg t) h_bound
  have hcau (t : ℝ≥0) : CauchySeq (fun n ↦ (happrox_memLp n t).toLp (approxIto n t)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have h_hasSum := Metric.tendsto_atTop.mp (hE_summable t).hasSum (ε ^ 2 / 2) (by positivity)
    obtain ⟨s₀, hs₀⟩ := h_hasSum
    choose idx hidx using hS_cov
    let N : ℕ := s₀.sup idx
    have hs₀_sub : s₀ ⊆ S N := fun k hk ↦ hS_mono (Finset.le_sup hk) (hidx k)
    have hN (n : ℕ) (hn : N ≤ n) :
        dist (∑ k ∈ S n, E_coord t k) (∑' k : w, E_coord t k) < ε ^ 2 / 2 :=
      hs₀ (S n) (hs₀_sub.trans (hS_mono hn))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    suffices h_sq : dist ((happrox_memLp m t).toLp (approxIto m t))
        ((happrox_memLp n t).toLp (approxIto n t)) ^ 2 < ε ^ 2 by
      nlinarith [dist_nonneg (x := (happrox_memLp m t).toLp (approxIto m t))
        (y := (happrox_memLp n t).toLp (approxIto n t))]
    have h_dist_eq (i j : ℕ) (hij : i ≤ j) :
        dist ((happrox_memLp j t).toLp (approxIto j t))
          ((happrox_memLp i t).toLp (approxIto i t)) ^ 2 =
          ∑ k ∈ S j \ S i, E_coord t k := by
      rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
      have hdiff : ∀ ω, approxIto j t ω - approxIto i t ω =
          ∑ k ∈ S j \ S i, (hW.itoIntegral (Z_coord k) t ω) • b k := fun ω ↦ by
        dsimp only [approxIto]
        rw [← Finset.sum_sdiff (hS_mono hij), add_sub_cancel_right]
      have hnorm_sq : ∀ ω, ‖approxIto j t ω - approxIto i t ω‖ ^ 2 =
          ∑ k ∈ S j \ S i, (hW.itoIntegral (Z_coord k) t ω) ^ 2 := fun ω ↦ by
        rw [hdiff ω, norm_sum_smul_orthonormal_sq b.orthonormal]
      have hint_diff : Integrable (fun ω ↦ ‖approxIto j t ω - approxIto i t ω‖ ^ 2) P := by
        simpa [Real.norm_eq_abs, sq_abs] using
          ((happrox_memLp j t).sub (happrox_memLp i t)).norm.integrable_sq
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((happrox_memLp j t).sub (happrox_memLp i t)).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      have hint_finset (J : Finset w) :
          Integrable (fun ω ↦ ∑ k ∈ J, (hW.itoIntegral (Z_coord k) t ω) ^ 2) P := by
        induction J using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
          simp_rw [Finset.sum_insert ha]
          exact ((hW.memLp_itoIntegral hc (hZ_coord a) t).integrable_sq).add ihs
      have h_int_finset (I : Finset w) :
          ∫ ω, (∑ k ∈ I, (hW.itoIntegral (Z_coord k) t ω) ^ 2) ∂P = ∑ k ∈ I, E_coord t k := by
        induction I using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [integral_add ((hW.memLp_itoIntegral hc (hZ_coord a) t).integrable_sq) (hint_finset s),
            ih, hW.integral_sq_itoIntegral hc (hZ_coord a) t]
      have h_int_eq : ∫ ω, ‖approxIto j t ω - approxIto i t ω‖ ^ 2 ∂P =
          ∑ k ∈ S j \ S i, E_coord t k := by
        simp_rw [hnorm_sq]
        exact h_int_finset (S j \ S i)
      have h_enn_eq : (∫⁻ ω, ‖approxIto j t ω - approxIto i t ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
          ENNReal.ofReal (Real.sqrt (∫ ω, ‖approxIto j t ω - approxIto i t ω‖ ^ 2 ∂P)) := by
        have h_lint : ∫⁻ ω, ‖approxIto j t ω - approxIto i t ω‖ₑ ^ (2 : ℝ) ∂P =
            ENNReal.ofReal (∫ ω, ‖approxIto j t ω - approxIto i t ω‖ ^ 2 ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_diff (.of_forall fun _ ↦ sq_nonneg _)]
          refine lintegral_congr fun ω ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_pow
            (norm_nonneg (approxIto j t ω - approxIto i t ω)) 2]
          norm_cast
        rw [h_lint, ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun ω ↦ sq_nonneg ‖approxIto j t ω - approxIto i t ω‖)
          (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ)), Real.sqrt_eq_rpow]
      dsimp only [Pi.sub_apply]
      rw [h_enn_eq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt
        (integral_nonneg fun ω ↦ sq_nonneg ‖approxIto j t ω - approxIto i t ω‖),
        h_int_eq]
    rcases le_total m n with hmn | hnm
    · rw [dist_comm, h_dist_eq m n hmn]
      have hsub_eq : ∑ k ∈ S n \ S m, E_coord t k =
          (∑ k ∈ S n, E_coord t k) - ∑ k ∈ S m, E_coord t k := by
        rw [← Finset.sum_sdiff (hS_mono hmn), add_sub_cancel_right]
      rw [hsub_eq]
      have hn' := Real.dist_eq _ _ ▸ hN n hn
      have hm' := Real.dist_eq _ _ ▸ hN m hm
      rw [abs_lt] at hn' hm'
      linarith
    · rw [h_dist_eq n m hnm]
      have hsub_eq : ∑ k ∈ S m \ S n, E_coord t k =
          (∑ k ∈ S m, E_coord t k) - ∑ k ∈ S n, E_coord t k := by
        rw [← Finset.sum_sdiff (hS_mono hnm), add_sub_cancel_right]
      rw [hsub_eq]
      have hn' := Real.dist_eq _ _ ▸ hN n hn
      have hm' := Real.dist_eq _ _ ▸ hN m hm
      rw [abs_lt] at hn' hm'
      linarith
  obtain ⟨Y, hY_mart, hY_pred, hY_lp, -, φ, hφ, hY_cont⟩ :=
    exists_continuous_martingale_of_cauchySeq_Lp happrox_mart happrox_cont happrox_memLp hcau
  refine ⟨Y, hY_mart, hY_pred, hY_cont.mono fun ω hω ↦ hω.1, fun t ↦ (hY_lp t).1, fun v ↦ ?_⟩
  let I_v := hW.itoIntegral (fun s ω' ↦ ⟪Z s ω', v⟫_ℝ)
  have hZ_v := hZ.coord v
  have hcoord_eq (t : ℝ≥0) :
      (fun ω ↦ ⟪Y t ω, v⟫_ℝ) =ᵐ[P] I_v t := by
    have hbi_finset (I : Finset w) :
        BrownianIntegrable ℱ P (fun s' ω' ↦ ∑ k ∈ I, ⟪b k, v⟫_ℝ * Z_coord k s' ω') := by
      classical
      induction I using Finset.induction_on with
      | empty =>
        refine ⟨?_, fun T ↦ ?_⟩
        · simp only [Finset.sum_empty]
          exact stronglyMeasurable_const
        · simp only [Finset.sum_empty]
          exact memLp_const (0 : ℝ)
      | @insert a s ha ih =>
        have hadd := ((hZ_coord a).const_mul ⟪b a, v⟫_ℝ).add ih
        have heq : (fun s' ω' ↦ ∑ k ∈ insert a s, ⟪b k, v⟫_ℝ * Z_coord k s' ω') =
            ((fun s' ω' ↦ ⟪b a, v⟫_ℝ * Z_coord a s' ω') +
              fun s' ω' ↦ ∑ k ∈ s, ⟪b k, v⟫_ℝ * Z_coord k s' ω') := by
          ext s' ω'; simp only [Finset.sum_insert ha, Pi.add_apply]
        rw [heq]
        exact hadd
    let Z_v_approx (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
      ∑ k ∈ S n, ⟪b k, v⟫_ℝ * Z_coord k s ω
    have hZ_v_approx (n : ℕ) : BrownianIntegrable ℱ P (Z_v_approx n) := hbi_finset (S n)
    have hinner_finset (I : Finset w) :
        (fun ω ↦ ⟪∑ k ∈ I, (hW.itoIntegral (Z_coord k) t ω) • b k, v⟫_ℝ) =ᵐ[P]
          hW.itoIntegral (fun s' ω' ↦ ∑ k ∈ I, ⟪b k, v⟫_ℝ * Z_coord k s' ω') t := by
      classical
      induction I using Finset.induction_on with
      | empty =>
        have h0 : hW.itoIntegral (0 : ℝ≥0 → Ω → ℝ) t =ᵐ[P] 0 :=
          (hW.itoIntegral_zero_indist hc).ae_eq_eval t
        filter_upwards [h0] with ω h0ω
        simp only [Finset.sum_empty, inner_zero_left]
        exact h0ω.symm
      | @insert a s ha ih =>
        have h_bi_a := (hZ_coord a).const_mul ⟪b a, v⟫_ℝ
        have h_bi_s := hbi_finset s
        have h_add := (hW.itoIntegral_add_indist hc h_bi_a h_bi_s).ae_eq_eval t
        have h_mul := (hW.itoIntegral_const_mul_indist hc (hZ_coord a) ⟪b a, v⟫_ℝ).ae_eq_eval t
        have heq : (fun s' ω' ↦ ∑ k ∈ insert a s, ⟪b k, v⟫_ℝ * Z_coord k s' ω') =
            ((fun s' ω' ↦ ⟪b a, v⟫_ℝ * Z_coord a s' ω') +
              fun s' ω' ↦ ∑ k ∈ s, ⟪b k, v⟫_ℝ * Z_coord k s' ω') := by
          ext s' ω'; simp only [Finset.sum_insert ha, Pi.add_apply]
        rw [heq]
        filter_upwards [ih, h_add, h_mul] with ω h_ih h_addω h_mulω
        rw [Finset.sum_insert ha, inner_add_left, inner_smul_left, conj_trivial, h_ih, h_addω]
        dsimp only [Pi.add_apply]
        rw [h_mulω, mul_comm]
    have hinner_approx (n : ℕ) :
        (fun ω ↦ ⟪approxIto n t ω, v⟫_ℝ) =ᵐ[P] hW.itoIntegral (Z_v_approx n) t :=
      hinner_finset (S n)
    have h_inner_memLp {f : Ω → H} (hf : MemLp f 2 P) : MemLp (fun ω ↦ ⟪f ω, v⟫_ℝ) 2 P := by
      simpa only [innerSL_apply_apply, real_inner_comm] using
        hf.continuousLinearMap_comp (innerSL ℝ v)
    have hL1_left : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ⟪approxIto n t ω, v⟫_ℝ - ⟪Y t ω, v⟫_ℝ) 1 P)
        atTop (𝓝 0) := by
      have h_le (n : ℕ) : eLpNorm (fun ω ↦ ⟪approxIto n t ω, v⟫_ℝ - ⟪Y t ω, v⟫_ℝ) 1 P ≤
          ENNReal.ofReal ‖v‖ * eLpNorm (approxIto n t - Y t) 2 P := by
        calc
          eLpNorm (fun ω ↦ ⟪approxIto n t ω, v⟫_ℝ - ⟪Y t ω, v⟫_ℝ) 1 P
              ≤ eLpNorm (fun ω ↦ ⟪approxIto n t ω, v⟫_ℝ - ⟪Y t ω, v⟫_ℝ) 2 P :=
                eLpNorm_le_eLpNorm_of_exponent_le one_le_two
          _ ≤ eLpNorm (‖v‖ • (approxIto n t - Y t)) 2 P := by
                refine eLpNorm_mono_eNorm
                  ((h_inner_memLp (happrox_memLp n t)).sub
                    (h_inner_memLp (hY_lp t).1)).aestronglyMeasurable fun ω ↦ ?_
                rw [← ofReal_norm, ← ofReal_norm,
                  ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),
                  ← inner_sub_left, Pi.smul_apply, Pi.sub_apply, norm_smul,
                  Real.norm_of_nonneg (norm_nonneg _), mul_comm]
                exact abs_real_inner_le_norm _ _
          _ = ENNReal.ofReal ‖v‖ * eLpNorm (approxIto n t - Y t) 2 P := by
                rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
      have h_rhs_tendsto : Tendsto (fun n ↦ ENNReal.ofReal ‖v‖ * eLpNorm (approxIto n t - Y t) 2 P)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul (hY_lp t).2 (Or.inr ENNReal.ofReal_ne_top)
      rw [ENNReal.tendsto_nhds_zero] at h_rhs_tendsto ⊢
      intro ε hε
      filter_upwards [h_rhs_tendsto ε hε] with n hn
      exact (h_le n).trans hn
    have hL1_right : Tendsto (fun n ↦ eLpNorm (hW.itoIntegral (Z_v_approx n) t - I_v t) 1 P)
        atTop (𝓝 0) := by
      have h_sq_lim : Tendsto (fun n ↦ ∫ ω, (hW.itoIntegral (Z_v_approx n) t ω - I_v t ω) ^ 2 ∂P)
          atTop (𝓝 0) := by
        have h_diff_bi (n : ℕ) :
            BrownianIntegrable ℱ P (Z_v_approx n - fun s ω ↦ ⟪Z s ω, v⟫_ℝ) := by
          let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact ⟨(hZ_v_approx n).isStronglyPredictable.sub hZ_v.isStronglyPredictable,
            fun T ↦ ((hZ_v_approx n).memLp T).sub (hZ_v.memLp T)⟩
        have h_eq_int (n : ℕ) : ∫ ω, (hW.itoIntegral (Z_v_approx n) t ω - I_v t ω) ^ 2 ∂P =
            ∫ p, (Z_v_approx n p.1 p.2 - ⟪Z p.1 p.2, v⟫_ℝ) ^ 2 ∂((timeMeasure t).prod P) := by
          have hsub_ind := (hW.itoIntegral_sub_indist hc (hZ_v_approx n) hZ_v).ae_eq_eval t
          have h_iso := hW.integral_sq_itoIntegral hc (h_diff_bi n) t
          simp only [Pi.sub_apply] at h_iso
          rw [← h_iso]
          exact integral_congr_ae
            (hsub_ind.mono fun ω hω ↦ by dsimp only [I_v]; rw [hω]; rfl)
        simp_rw [h_eq_int]
        have h_dom : Integrable (fun p : ℝ≥0 × Ω ↦ (2 * ‖v‖ * ‖Z p.1 p.2‖) ^ 2)
            ((timeMeasure t).prod P) := by
          have hm : MemLp (fun p : ℝ≥0 × Ω ↦ 2 * ‖v‖ * ‖Z p.1 p.2‖) 2
              ((timeMeasure t).prod P) := (hZ.memLp t).norm.const_mul (2 * ‖v‖)
          simpa [Real.norm_eq_abs, sq_abs] using hm.integrable_sq
        let F_sq (n : ℕ) (p : ℝ≥0 × Ω) : ℝ := (Z_v_approx n p.1 p.2 - ⟪Z p.1 p.2, v⟫_ℝ) ^ 2
        have hF_sq_meas (n : ℕ) : AEStronglyMeasurable (F_sq n) ((timeMeasure t).prod P) :=
          (((h_diff_bi n).isStronglyPredictable.mono
            ℱ.predictable_le_prod).aestronglyMeasurable).pow 2
        have h_bnd_sq (n : ℕ) : ∀ᵐ p ∂((timeMeasure t).prod P),
            ‖F_sq n p‖ ≤ (2 * ‖v‖ * ‖Z p.1 p.2‖) ^ 2 := by
          refine Eventually.of_forall fun p ↦ ?_
          dsimp only [F_sq]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine sq_le_sq.mpr ?_
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg v))
            (norm_nonneg (Z p.1 p.2)))]
          have h_approx_le : |Z_v_approx n p.1 p.2| ≤ ‖v‖ * ‖Z p.1 p.2‖ := by
            have hproj : Z_v_approx n p.1 p.2 =
                ⟪∑ k ∈ S n, Z_coord k p.1 p.2 • b k, v⟫_ℝ := by
              rw [sum_inner]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [real_inner_smul_left, mul_comm]
            rw [hproj]
            refine (abs_real_inner_le_norm _ _).trans ?_
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
            have hnorm_le : ‖∑ k ∈ S n, Z_coord k p.1 p.2 • b k‖ ^ 2 ≤ ‖Z p.1 p.2‖ ^ 2 := by
              rw [norm_sum_smul_orthonormal_sq b.orthonormal]
              have htsum := b.tsum_norm_inner_sq (Z p.1 p.2)
              simp only [Real.norm_eq_abs, sq_abs] at htsum
              rw [← htsum]
              exact Summable.sum_le_tsum (S n) (fun k _ ↦ sq_nonneg (Z_coord k p.1 p.2))
                (by simpa [Real.norm_eq_abs, sq_abs] using b.summable_norm_inner_sq (Z p.1 p.2))
            nlinarith [norm_nonneg (∑ k ∈ S n, Z_coord k p.1 p.2 • b k), norm_nonneg (Z p.1 p.2)]
          calc
            |Z_v_approx n p.1 p.2 - ⟪Z p.1 p.2, v⟫_ℝ|
                ≤ |Z_v_approx n p.1 p.2| + |⟪Z p.1 p.2, v⟫_ℝ| := abs_sub _ _
            _ ≤ ‖v‖ * ‖Z p.1 p.2‖ + ‖v‖ * ‖Z p.1 p.2‖ :=
                add_le_add h_approx_le (by rw [mul_comm]; exact abs_real_inner_le_norm _ _)
            _ = 2 * ‖v‖ * ‖Z p.1 p.2‖ := by ring
        have h_lim_sq : ∀ᵐ p ∂((timeMeasure t).prod P),
            Tendsto (fun n ↦ F_sq n p) atTop (𝓝 (0 : ℝ)) := by
          refine Eventually.of_forall fun p ↦ ?_
          dsimp only [F_sq]
          have h_inner_sum : HasSum (fun k : w ↦ ⟪b k, v⟫_ℝ * Z_coord k p.1 p.2)
              ⟪Z p.1 p.2, v⟫_ℝ := by
            simpa only [Z_coord, real_inner_comm (Z p.1 p.2), mul_comm] using
              b.hasSum_inner_mul_inner (Z p.1 p.2) v
          have hS_tendsto : Tendsto S atTop atTop := by
            rw [Filter.tendsto_atTop_atTop]
            intro s
            choose N hN using hS_cov
            refine ⟨s.sup N, fun n hn i hi ↦ hS_mono ((Finset.le_sup hi).trans hn) (hN i)⟩
          have h_lim_p := h_inner_sum.comp hS_tendsto
          simpa only [Function.comp_def, Pi.zero_apply, sub_self, sq, mul_zero] using
            (h_lim_p.sub (tendsto_const_nhds (x := ⟪Z p.1 p.2, v⟫_ℝ))).pow 2
        simpa only [integral_zero] using
          tendsto_integral_of_dominated_convergence
            (fun p ↦ (2 * ‖v‖ * ‖Z p.1 p.2‖) ^ 2)
            hF_sq_meas h_dom h_bnd_sq h_lim_sq
      have h_le_l2 (n : ℕ) : eLpNorm (hW.itoIntegral (Z_v_approx n) t - I_v t) 1 P ≤
          ENNReal.ofReal
            (Real.sqrt (∫ ω, (hW.itoIntegral (Z_v_approx n) t ω - I_v t ω) ^ 2 ∂P)) := by
        calc
          eLpNorm (hW.itoIntegral (Z_v_approx n) t - I_v t) 1 P
              ≤ eLpNorm (hW.itoIntegral (Z_v_approx n) t - I_v t) 2 P :=
                eLpNorm_le_eLpNorm_of_exponent_le one_le_two
          _ = ENNReal.ofReal
                (Real.sqrt (∫ ω, (hW.itoIntegral (Z_v_approx n) t ω - I_v t ω) ^ 2 ∂P)) := by
                have hm := (hW.memLp_itoIntegral hc (hZ_v_approx n) t).sub
                  (hW.memLp_itoIntegral hc hZ_v t)
                have hint_sq : Integrable
                    (fun ω ↦ (hW.itoIntegral (Z_v_approx n) t ω -
                      hW.itoIntegral (fun s ω' ↦ ⟪Z s ω', v⟫_ℝ) t ω) ^ 2) P :=
                  hm.integrable_sq.congr (Eventually.of_forall fun ω ↦ by dsimp only [Pi.sub_apply])
                rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
                    hm.aestronglyMeasurable]
                simp only [ENNReal.toReal_ofNat, Pi.sub_apply]
                dsimp only [I_v]
                rw [Real.sqrt_eq_rpow,
                  ← ENNReal.ofReal_rpow_of_nonneg
                    (integral_nonneg fun ω ↦ sq_nonneg _) (by norm_num),
                  ofReal_integral_eq_lintegral_ofReal hint_sq
                    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
                refine congrArg (fun x ↦ x ^ ((1 : ℝ) / 2)) ?_
                refine lintegral_congr fun ω ↦ ?_
                rw [← ofReal_norm, ← sq_abs (hW.itoIntegral (Z_v_approx n) t ω -
                    hW.itoIntegral (fun t ω ↦ ⟪Z t ω, v⟫_ℝ) t ω),
                  ← Real.norm_eq_abs, ENNReal.ofReal_pow (norm_nonneg _) 2,
                  ENNReal.rpow_two]
      have h_rhs_tendsto : Tendsto
          (fun n ↦ ENNReal.ofReal
            (Real.sqrt (∫ ω, (hW.itoIntegral (Z_v_approx n) t ω - I_v t ω) ^ 2 ∂P)))
          atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero, ENNReal.ofReal_zero] using
          ENNReal.tendsto_ofReal h_sq_lim.sqrt
      rw [ENNReal.tendsto_nhds_zero] at h_rhs_tendsto ⊢
      intro ε hε
      filter_upwards [h_rhs_tendsto ε hε] with n hn
      exact (h_le_l2 n).trans hn
    have hL1_diff : eLpNorm (fun ω ↦ ⟪Y t ω, v⟫_ℝ - I_v t ω) 1 P = 0 := by
      refine tendsto_nhds_unique (l := (atTop : Filter ℕ))
        (f := fun _ : ℕ ↦ eLpNorm (fun ω ↦ ⟪Y t ω, v⟫_ℝ - I_v t ω) 1 P)
        tendsto_const_nhds ?_
      have h_sum_tendsto : Tendsto (fun n ↦
          eLpNorm (fun ω ↦ ⟪approxIto n t ω, v⟫_ℝ - ⟪Y t ω, v⟫_ℝ) 1 P +
            eLpNorm (hW.itoIntegral (Z_v_approx n) t - I_v t) 1 P) atTop (𝓝 0) := by
        simpa only [add_zero] using hL1_left.add hL1_right
      rw [ENNReal.tendsto_nhds_zero] at h_sum_tendsto ⊢
      intro ε hε
      filter_upwards [h_sum_tendsto ε hε] with n hn
      have h_ae_eq : (fun ω ↦ ⟪Y t ω, v⟫_ℝ - I_v t ω) =ᵐ[P]
          (fun ω ↦ -(⟪approxIto n t ω, v⟫_ℝ - ⟪Y t ω, v⟫_ℝ) +
            (hW.itoIntegral (Z_v_approx n) t ω - I_v t ω)) := by
        filter_upwards [hinner_approx n] with ω hω
        rw [hω]
        ring
      have h_le_n : eLpNorm (fun ω ↦ ⟪Y t ω, v⟫_ℝ - I_v t ω) 1 P ≤
          eLpNorm (fun ω ↦ ⟪approxIto n t ω, v⟫_ℝ - ⟪Y t ω, v⟫_ℝ) 1 P +
            eLpNorm (hW.itoIntegral (Z_v_approx n) t - I_v t) 1 P := by
        rw [eLpNorm_congr_ae h_ae_eq]
        refine (eLpNorm_add_le le_rfl).trans ?_
        rw [← Pi.neg_def, eLpNorm_neg]
        rfl
      exact h_le_n.trans hn
    have h_zero := (eLpNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≠ 0)).mp hL1_diff
    exact h_zero.mono fun ω hω ↦ sub_eq_zero.mp hω
  have hbase := hW.isBrownianItoIntegral_itoIntegral hc hZ_v
  have hsm_t (t : ℝ≥0) : StronglyMeasurable[ℱ t] (fun ω ↦ ⟪Y t ω, v⟫_ℝ) := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ v).continuous.comp_stronglyMeasurable (hY_pred.stronglyAdapted t)
  have hsm_pred : IsStronglyPredictable ℱ (fun t ω ↦ ⟪Y t ω, v⟫_ℝ) := by
    change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ ⟪Y p.1 p.2, v⟫_ℝ)
    simpa only [Function.uncurry_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ v).continuous.comp_stronglyMeasurable hY_pred
  refine isBrownianItoIntegral_iff.mpr ⟨hbase.martingale.congr hsm_t (fun t ↦ (hcoord_eq t).symm),
    hsm_pred,
    (hY_cont.mono fun ω hω ↦ (continuous_id.inner continuous_const).comp hω.1),
    fun t ↦ by
      simpa only [innerSL_apply_apply, real_inner_comm] using
        (hY_lp t).1.continuousLinearMap_comp (innerSL ℝ v),
    fun t n τ a hτ ha ha₂ ht ↦ ?_⟩
  have h_eLp_eq (m : ℕ) : eLpNorm (simpleGains (τ m) (n m) (a m) W t - fun ω ↦ ⟪Y t ω, v⟫_ℝ) 2 P =
      eLpNorm (simpleGains (τ m) (n m) (a m) W t - I_v t) 2 P :=
    eLpNorm_congr_ae ((hcoord_eq t).mono fun ω hω ↦ by simp [hω])
  simp_rw [h_eLp_eq]
  exact hbase.tendsto_simpleGains t n τ a hτ ha ha₂ ht

/-- Canonical separable real Hilbert-space Brownian Itô stochastic integral
`∫₀ᵗ Zₛ dWₛ`, chosen as a continuous `L²` martingale satisfying
`IsHilbertBrownianItoIntegral ℱ W P Z`. -/
noncomputable def hilbertIto [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (Z : ℝ≥0 → Ω → H) : ℝ≥0 → Ω → H :=
  @dite _ (HilbertBrownianIntegrable ℱ P Z) (Classical.propDecidable _)
    (fun hZ ↦ Classical.choose (exists_isHilbertBrownianItoIntegral hW hc hZ))
    (fun _ ↦ 0)

/-- `hilbertIto hW hc Z` satisfies `IsHilbertBrownianItoIntegral ℱ W P Z` whenever `Z` is
`HilbertBrownianIntegrable`. -/
theorem isHilbertBrownianItoIntegral_hilbertIto [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z : ℝ≥0 → Ω → H} (hZ : HilbertBrownianIntegrable ℱ P Z) :
    IsHilbertBrownianItoIntegral ℱ W P Z (hilbertIto hW hc Z) := by
  unfold hilbertIto
  rw [dite_eq_left_of_eq_true (eq_true hZ)]
  exact Classical.choose_spec (exists_isHilbertBrownianItoIntegral hW hc hZ)

/-- `hilbertIto hW hc Z` is an `(ℱ, P)`-martingale. -/
theorem martingale_hilbertIto [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z : ℝ≥0 → Ω → H} (hZ : HilbertBrownianIntegrable ℱ P Z) :
    Martingale (hilbertIto hW hc Z) ℱ P :=
  (isHilbertBrownianItoIntegral_hilbertIto hW hc hZ).1

/-- `hilbertIto hW hc Z` is `ℱ`-strongly predictable. -/
theorem isStronglyPredictable_hilbertIto [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z : ℝ≥0 → Ω → H} (hZ : HilbertBrownianIntegrable ℱ P Z) :
    IsStronglyPredictable ℱ (hilbertIto hW hc Z) :=
  (isHilbertBrownianItoIntegral_hilbertIto hW hc hZ).2.1

/-- `hilbertIto hW hc Z` has `P`-almost surely continuous sample paths. -/
theorem ae_continuous_hilbertIto [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z : ℝ≥0 → Ω → H} (hZ : HilbertBrownianIntegrable ℱ P Z) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ hilbertIto hW hc Z t ω) :=
  (isHilbertBrownianItoIntegral_hilbertIto hW hc hZ).2.2.1

/-- `hilbertIto hW hc Z t` lies in `L²(P; H)` for every `t : ℝ≥0`. -/
theorem memLp_hilbertIto [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z : ℝ≥0 → Ω → H} (hZ : HilbertBrownianIntegrable ℱ P Z) (t : ℝ≥0) :
    MemLp (hilbertIto hW hc Z t) 2 P :=
  (isHilbertBrownianItoIntegral_hilbertIto hW hc hZ).2.2.2.1 t

/-- Inner products of `hilbertIto hW hc Z t` against `v : H` agree `P`-almost surely with the
scalar Itô integral `hW.itoIntegral (fun s ω ↦ ⟪Z s ω, v⟫_ℝ) t`. -/
theorem inner_hilbertIto_ae_eq [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z : ℝ≥0 → Ω → H} (hZ : HilbertBrownianIntegrable ℱ P Z) (v : H) (t : ℝ≥0) :
    (fun ω ↦ ⟪hilbertIto hW hc Z t ω, v⟫_ℝ) =ᵐ[P]
      hW.itoIntegral (fun s ω ↦ ⟪Z s ω, v⟫_ℝ) t :=
  ((isHilbertBrownianItoIntegral_hilbertIto hW hc hZ).2.2.2.2 v).indist hW (hZ.coord v)
    (hW.isBrownianItoIntegral_itoIntegral hc (hZ.coord v)) |>.ae_eq_eval t

/-- `hilbertIto hW hc Z` is `P`-indistinguishable from any process `I` satisfying
`IsHilbertBrownianItoIntegral ℱ W P Z I`. -/
theorem hilbertIto_indist_of_isHilbertBrownianItoIntegral
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z I : ℝ≥0 → Ω → H} (hZ : HilbertBrownianIntegrable ℱ P Z)
    (hI : IsHilbertBrownianItoIntegral ℱ W P Z I) :
    hilbertIto hW hc Z ≡ᵐ[P] I :=
  (isHilbertBrownianItoIntegral_hilbertIto hW hc hZ).indist hW hZ hI

/-- `hilbertIto hW hc 0` is `P`-indistinguishable from `0`. -/
theorem hilbertIto_zero_indist [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    hilbertIto hW hc (0 : ℝ≥0 → Ω → H) ≡ᵐ[P] 0 := by
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, fun _ ↦ memLp_const 0⟩
  have h0_int : IsHilbertBrownianItoIntegral ℱ W P (0 : ℝ≥0 → Ω → H) 0 := by
    refine ⟨martingale_zero H ℱ P, stronglyMeasurable_const,
      Eventually.of_forall fun _ ↦ continuous_const, fun _ ↦ memLp_const 0, fun v ↦ ?_⟩
    have hzero_fn : (fun (t : ℝ≥0) (ω : Ω) ↦ ⟪(0 : ℝ≥0 → Ω → H) t ω, v⟫_ℝ) = 0 := by
      ext t ω; simp
    rw [hzero_fn]
    have hbase := hW.isBrownianItoIntegral_itoIntegral hc h0_bi
    refine isBrownianItoIntegral_iff.mpr ⟨martingale_zero ℝ ℱ P, stronglyMeasurable_const,
      Eventually.of_forall fun _ ↦ continuous_const, fun _ ↦ memLp_const 0,
      fun t n τ a hτ ha ha₂ ht ↦ ?_⟩
    have heq : ∀ m, eLpNorm (simpleGains (τ m) (n m) (a m) W t - (0 : ℝ≥0 → Ω → ℝ) t) 2 P =
        eLpNorm (simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral 0 t) 2 P := fun m ↦
      eLpNorm_congr_ae (((hW.itoIntegral_zero_indist hc).ae_eq_eval t).symm.mono fun ω hω ↦ by
        dsimp only [Pi.sub_apply]
        rw [← hω])
    simp_rw [heq]
    exact hbase.tendsto_simpleGains t n τ a hτ ha ha₂ ht
  exact hilbertIto_indist_of_isHilbertBrownianItoIntegral
    hW hc hilbertBrownianIntegrable_zero h0_int

/-- Additivity of `hilbertIto` up to `P`-indistinguishability. -/
theorem hilbertIto_add_indist [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z₁ Z₂ : ℝ≥0 → Ω → H} (hZ₁ : HilbertBrownianIntegrable ℱ P Z₁)
    (hZ₂ : HilbertBrownianIntegrable ℱ P Z₂) :
    hilbertIto hW hc (Z₁ + Z₂) ≡ᵐ[P] hilbertIto hW hc Z₁ + hilbertIto hW hc Z₂ := by
  have hI₁ := isHilbertBrownianItoIntegral_hilbertIto hW hc hZ₁
  have hI₂ := isHilbertBrownianItoIntegral_hilbertIto hW hc hZ₂
  have hsum : IsHilbertBrownianItoIntegral ℱ W P (Z₁ + Z₂)
      (hilbertIto hW hc Z₁ + hilbertIto hW hc Z₂) := by
    refine ⟨hI₁.1.add hI₂.1, hI₁.2.1.add hI₂.2.1,
      ?_, fun t ↦ (hI₁.2.2.2.1 t).add (hI₂.2.2.2.1 t), fun v ↦ ?_⟩
    · filter_upwards [hI₁.2.2.1, hI₂.2.2.1] with ω h1 h2
      exact h1.add h2
    · have hcoord_eq : (fun t ω ↦ ⟪(Z₁ + Z₂) t ω, v⟫_ℝ) =
          (fun t ω ↦ ⟪Z₁ t ω, v⟫_ℝ) + fun t ω ↦ ⟪Z₂ t ω, v⟫_ℝ := by
        ext t ω; simp [inner_add_left]
      have hcoord_I : (fun t ω ↦ ⟪(hilbertIto hW hc Z₁ + hilbertIto hW hc Z₂) t ω, v⟫_ℝ) =
          (fun t ω ↦ ⟪hilbertIto hW hc Z₁ t ω, v⟫_ℝ) +
            fun t ω ↦ ⟪hilbertIto hW hc Z₂ t ω, v⟫_ℝ := by
        ext t ω; simp [inner_add_left]
      rw [hcoord_eq, hcoord_I]
      have hbase := hW.isBrownianItoIntegral_itoIntegral hc ((hZ₁.coord v).add (hZ₂.coord v))
      have hae : (fun t ω ↦ ⟪hilbertIto hW hc Z₁ t ω, v⟫_ℝ + ⟪hilbertIto hW hc Z₂ t ω, v⟫_ℝ) ≡ᵐ[P]
          hW.itoIntegral ((fun t ω ↦ ⟪Z₁ t ω, v⟫_ℝ) + fun t ω ↦ ⟪Z₂ t ω, v⟫_ℝ) := by
        have h1 := (hI₁.2.2.2.2 v).indist hW (hZ₁.coord v)
          (hW.isBrownianItoIntegral_itoIntegral hc (hZ₁.coord v))
        have h2 := (hI₂.2.2.2.2 v).indist hW (hZ₂.coord v)
          (hW.isBrownianItoIntegral_itoIntegral hc (hZ₂.coord v))
        have h3 := (hW.itoIntegral_add_indist hc (hZ₁.coord v) (hZ₂.coord v)).symm
        filter_upwards [h1, h2, h3] with ω h1ω h2ω h3ω t
        dsimp only [Pi.add_apply] at h1ω h2ω h3ω ⊢
        rw [h1ω t, h2ω t, h3ω t]
      have hsm_sum (t : ℝ≥0) : StronglyMeasurable[ℱ t]
          (((fun t ω ↦ ⟪hilbertIto hW hc Z₁ t ω, v⟫_ℝ) +
            (fun t ω ↦ ⟪hilbertIto hW hc Z₂ t ω, v⟫_ℝ)) t) := by
        have h := (innerSL ℝ v).continuous.comp_stronglyMeasurable
          ((hI₁.1.add hI₂.1).stronglyAdapted t)
        simpa only [innerSL_apply_apply, real_inner_comm, Pi.add_def, inner_add_right] using h
      refine isBrownianItoIntegral_iff.mpr
        ⟨hbase.martingale.congr hsm_sum (fun t ↦ (hae.ae_eq_eval t).symm),
        (hI₁.2.2.2.2 v).isStronglyPredictable.add (hI₂.2.2.2.2 v).isStronglyPredictable,
        ?_, fun t ↦ ((hI₁.2.2.2.2 v).memLp t).add ((hI₂.2.2.2.2 v).memLp t),
        fun t n τ a hτ ha ha₂ ht ↦ ?_⟩
      · filter_upwards [(hI₁.2.2.2.2 v).ae_continuous, (hI₂.2.2.2.2 v).ae_continuous] with ω h1 h2
        exact h1.add h2
      · have heq : ∀ m, eLpNorm (simpleGains (τ m) (n m) (a m) W t -
            ((fun t ω ↦ ⟪hilbertIto hW hc Z₁ t ω, v⟫_ℝ) +
              fun t ω ↦ ⟪hilbertIto hW hc Z₂ t ω, v⟫_ℝ) t) 2 P =
            eLpNorm (simpleGains (τ m) (n m) (a m) W t -
              hW.itoIntegral ((fun t ω ↦ ⟪Z₁ t ω, v⟫_ℝ) +
                fun t ω ↦ ⟪Z₂ t ω, v⟫_ℝ) t) 2 P := fun m ↦
          eLpNorm_congr_ae ((hae.ae_eq_eval t).symm.mono fun ω hω ↦ by simp [hω])
        simp_rw [heq]
        exact hbase.tendsto_simpleGains t n τ a hτ ha ha₂ ht
  exact hilbertIto_indist_of_isHilbertBrownianItoIntegral hW hc (hZ₁.add hZ₂) hsum

end HilbertItoAndRepresentation

end ProbabilityTheory

end

end
