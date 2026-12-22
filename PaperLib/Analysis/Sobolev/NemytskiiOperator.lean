module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.Wkp.Local.Approximation
import TauCeti.MeasureTheory.Function.Lp.L1Convergence
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Multivariate Superposition (Nemytskii) Operators in First-Order Sobolev Spaces

This module develops the multivariate `C^1` Sobolev chain rule and norm bounds for autonomous
Nemytskii (superposition) operators `x ↦ g(u₁(x), ..., uᵣ(x))` acting on tuples
`u : Fin r → TauCeti.W1p mu Omega p` over an open subset `Omega` of a finite-dimensional real
inner product space `E`.

## Main declarations

* `W1p.NemytskiiOperator.featureVector`: the almost-everywhere defined vector-valued
  representative
  `x ↦ (W1p.value (u 0) x, ..., W1p.value (u (r - 1)) x) ∈ EuclideanSpace ℝ (Fin r)`.
* `W1p.NemytskiiOperator.featureFDeriv`: the weak differential map
  `E → E →L[ℝ] EuclideanSpace ℝ (Fin r)` assembled from the component weak gradients
  `W1p.gradient (u i) x`.
* `W1p.NemytskiiOperator.hasWeakFDerivOn_comp_of_contDiff`: multivariate `C^1` Sobolev chain rule
  for `1 ≤ p < ∞` when `g : EuclideanSpace ℝ (Fin r) → ℝ` is `C^1` with bounded derivative.
* `W1p.NemytskiiOperator.exists_comp_of_contDiff_of_lipschitzWith`: construction of `g ∘ u` inside
  `W1p mu Omega p` for `1 ≤ p < ∞` when `g` is `C^1` and globally Lipschitz (assuming either
  `mu Omega ≠ ⊤` or `g 0 = 0`).

## References

* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge University Press,
  1990, Chapter II.
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., American Mathematical Society, 2017,
  Section 12.4.
* Jingye Li, Alex Bespalov, Jinglai Li, *Nemytskii neural operator: a nonlinear model reduction
  method for parametrized partial differential equations*, arXiv:2511.07684 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped BigOperators ContDiff Distributions ENNReal NNReal TauCeti Topology

namespace MeasureTheory

lemma memLp_finset_sum_real {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {q : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) q ν) :
    MemLp (fun x => ∑ i ∈ s, f i x) q ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

end MeasureTheory

namespace W1p.NemytskiiOperator

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Vector-valued `L^p` representative `x ↦ (W1p.value (u 0) x, ..., W1p.value (u (r - 1)) x)`
in `EuclideanSpace ℝ (Fin r)` associated with a tuple `u : Fin r → W1p mu Omega p`. -/
def featureVector {r : ℕ} (u : Fin r → W1p mu Omega p) (x : E) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i : Fin r => W1p.value (u i) x

theorem featureVector_def {r : ℕ} (u : Fin r → W1p mu Omega p) (x : E) :
    featureVector u x = WithLp.toLp 2 fun i : Fin r => W1p.value (u i) x := by
  unfold featureVector
  rfl

@[simp]
theorem featureVector_apply {r : ℕ} (u : Fin r → W1p mu Omega p) (x : E) (i : Fin r) :
    featureVector u x i = W1p.value (u i) x := by
  unfold featureVector
  rfl

/-- Weak differential map `x ↦ (v ↦ (⟪W1p.gradient (u i) x, v⟫)_{i : Fin r})` in
`E →L[ℝ] EuclideanSpace ℝ (Fin r)` associated with `u : Fin r → W1p mu Omega p`. -/
def featureFDeriv {r : ℕ} (u : Fin r → W1p mu Omega p) (x : E) :
    E →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin r => innerSL ℝ (W1p.gradient (u i) x))

@[simp]
theorem featureFDeriv_apply {r : ℕ} (u : Fin r → W1p mu Omega p) (x v : E) (i : Fin r) :
    featureFDeriv u x v i = inner ℝ (W1p.gradient (u i) x) v := by
  unfold featureFDeriv
  simp

theorem norm_featureVector_le_sum {r : ℕ} (u : Fin r → W1p mu Omega p) (x : E) :
    ‖featureVector u x‖ ≤ ∑ i : Fin r, |W1p.value (u i) x| := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i : Fin r, ‖featureVector u x i‖ ^ 2 ≤ (∑ i : Fin r, |W1p.value (u i) x|) ^ 2 := by
    simp only [featureVector_apply, Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
  exact (Real.sqrt_le_sqrt h1).trans
    (le_of_eq (Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _)))

theorem norm_featureFDeriv_le_sum {r : ℕ} (u : Fin r → W1p mu Omega p) (x : E) :
    ‖featureFDeriv u x‖ ≤ ∑ i : Fin r, ‖W1p.gradient (u i) x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _) ?_
  intro v
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i : Fin r, ‖featureFDeriv u x v i‖ ^ 2 ≤
      (∑ i : Fin r, ‖W1p.gradient (u i) x‖ * ‖v‖) ^ 2 := by
    have hterm : ∀ i : Fin r, ‖featureFDeriv u x v i‖ ^ 2 ≤
        (‖W1p.gradient (u i) x‖ * ‖v‖) ^ 2 := by
      intro i
      rw [featureFDeriv_apply, Real.norm_eq_abs]
      exact sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm _ _)
    exact (Finset.sum_le_sum fun i _ => hterm i).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    Real.sqrt (∑ i : Fin r, ‖featureFDeriv u x v i‖ ^ 2)
      ≤ Real.sqrt ((∑ i : Fin r, ‖W1p.gradient (u i) x‖ * ‖v‖) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ∑ i : Fin r, ‖W1p.gradient (u i) x‖ * ‖v‖ :=
      Real.sqrt_sq (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ i : Fin r, ‖W1p.gradient (u i) x‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm

theorem norm_featureFDeriv_sub_le_sum {r : ℕ} (u₁ u₂ : Fin r → W1p mu Omega p) (x : E) :
    ‖featureFDeriv u₁ x - featureFDeriv u₂ x‖ ≤
      ∑ i : Fin r, ‖W1p.gradient (u₁ i) x - W1p.gradient (u₂ i) x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _) ?_
  intro v
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i : Fin r, ‖(featureFDeriv u₁ x - featureFDeriv u₂ x) v i‖ ^ 2 ≤
      (∑ i : Fin r, ‖W1p.gradient (u₁ i) x - W1p.gradient (u₂ i) x‖ * ‖v‖) ^ 2 := by
    have hterm : ∀ i : Fin r, ‖(featureFDeriv u₁ x - featureFDeriv u₂ x) v i‖ ^ 2 ≤
        (‖W1p.gradient (u₁ i) x - W1p.gradient (u₂ i) x‖ * ‖v‖) ^ 2 := by
      intro i
      rw [sub_apply, PiLp.sub_apply, featureFDeriv_apply, featureFDeriv_apply,
        ← inner_sub_left, Real.norm_eq_abs]
      exact sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm _ _)
    exact (Finset.sum_le_sum fun i _ => hterm i).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    Real.sqrt (∑ i : Fin r, ‖(featureFDeriv u₁ x - featureFDeriv u₂ x) v i‖ ^ 2)
      ≤ Real.sqrt ((∑ i : Fin r, ‖W1p.gradient (u₁ i) x - W1p.gradient (u₂ i) x‖ * ‖v‖) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = ∑ i : Fin r, ‖W1p.gradient (u₁ i) x - W1p.gradient (u₂ i) x‖ * ‖v‖ :=
      Real.sqrt_sq (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ i : Fin r, ‖W1p.gradient (u₁ i) x - W1p.gradient (u₂ i) x‖) * ‖v‖ :=
      (Finset.sum_mul _ _ _).symm

lemma aestronglyMeasurable_featureVector {r : ℕ} (u : Fin r → W1p mu Omega p) :
    AEStronglyMeasurable (featureVector u) (mu.restrict Omega) := by
  have hind : ∀ (m : ℕ) (v : Fin m → W1p mu Omega p),
      AEStronglyMeasurable (featureVector v) (mu.restrict Omega) := by
    intro m
    induction m with
    | zero =>
      intro v
      have : featureVector v = fun _ => 0 := by ext x i; exact Fin.elim0 i
      rw [this]
      exact aestronglyMeasurable_const
    | succ m ih =>
      intro v
      have h_prev := ih (fun i => v i.castSucc)
      have h_last : AEStronglyMeasurable (fun x => W1p.value (v (Fin.last m)) x)
          (mu.restrict Omega) := Lp.aestronglyMeasurable _
      let embed : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin (m + 1)) :=
        fun q => WithLp.toLp 2 (Fin.snoc (fun i => q.1 i) q.2)
      have hembed_cont : Continuous embed := by
        refine (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap.continuous.comp
          ?_
        refine continuous_pi fun i => ?_
        revert i
        refine Fin.lastCases ?_ ?_
        · simpa [Fin.snoc_last] using continuous_snd
        · intro j
          have hcoord : Continuous (fun z : EuclideanSpace ℝ (Fin m) => z j) :=
            ((ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ)).continuous.comp
              (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.continuous
          simpa only [Fin.snoc_castSucc, Function.comp_def] using hcoord.comp continuous_fst
      have heq : featureVector v = embed ∘ fun x =>
          (featureVector (fun i => v i.castSucc) x, W1p.value (v (Fin.last m)) x) := by
        ext x i
        refine Fin.lastCases ?_ ?_ i
        · simp [embed, featureVector_apply, Fin.snoc_last]
        · intro j
          simp [embed, featureVector_apply, Fin.snoc_castSucc]
      rw [heq]
      exact hembed_cont.comp_aestronglyMeasurable (h_prev.prodMk h_last)
  exact hind r u

lemma aestronglyMeasurable_featureFDeriv {r : ℕ} (u : Fin r → W1p mu Omega p) :
    AEStronglyMeasurable (featureFDeriv u) (mu.restrict Omega) := by
  have hind : ∀ (m : ℕ) (v : Fin m → W1p mu Omega p),
      AEStronglyMeasurable (featureFDeriv v) (mu.restrict Omega) := by
    intro m
    induction m with
    | zero =>
      intro v
      have : featureFDeriv v = fun _ => 0 := by ext x w i; exact Fin.elim0 i
      rw [this]
      exact aestronglyMeasurable_const
    | succ m ih =>
      intro v
      have h_prev := ih (fun i => v i.castSucc)
      have h_last : AEStronglyMeasurable (fun x => innerSL ℝ (W1p.gradient (v (Fin.last m)) x))
          (mu.restrict Omega) :=
        (innerSL ℝ (E := E)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
      let piLin : (Fin (m + 1) → (E →L[ℝ] ℝ)) →ₗ[ℝ] (E →L[ℝ] (Fin (m + 1) → ℝ)) :=
        { toFun := ContinuousLinearMap.pi
          map_add' := fun f g => by ext x i; simp
          map_smul' := fun c f => by ext x i; simp }
      have hpi_cont : Continuous (ContinuousLinearMap.pi :
          (Fin (m + 1) → (E →L[ℝ] ℝ)) → (E →L[ℝ] (Fin (m + 1) → ℝ))) := by
        have hbound : ∀ f : Fin (m + 1) → (E →L[ℝ] ℝ), ‖piLin f‖ ≤ 1 * ‖f‖ := by
          intro f
          rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun w => ?_
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg w))]
          intro i
          calc
            ‖ContinuousLinearMap.pi f w i‖ = ‖f i w‖ := rfl
            _ ≤ ‖f i‖ * ‖w‖ := ContinuousLinearMap.le_opNorm (f i) w
            _ ≤ ‖f‖ * ‖w‖ := mul_le_mul_of_nonneg_right (norm_le_pi_norm f i) (norm_nonneg w)
        exact (piLin.mkContinuous 1 hbound).continuous
      let embed : (E →L[ℝ] EuclideanSpace ℝ (Fin m)) × (E →L[ℝ] ℝ) →
          (E →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :=
        fun q =>
          (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i => Fin.lastCases q.2
              (fun j => (((ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ)).comp
                ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.comp q.1))) i)
      have hembed_cont : Continuous embed := by
        refine ((ContinuousLinearMap.compL ℝ E (Fin (m + 1) → ℝ)
          (EuclideanSpace ℝ (Fin (m + 1))) _).continuous.comp hpi_cont).comp ?_
        refine continuous_pi fun i => ?_
        revert i
        refine Fin.lastCases ?_ ?_
        · simpa only [Fin.lastCases_last] using continuous_snd
        · intro j
          simpa only [Fin.lastCases_castSucc, Function.comp_def,
            ContinuousLinearMap.compL_apply] using
            (((ContinuousLinearMap.compL ℝ E (Fin m → ℝ) ℝ
              (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ)).continuous.comp
              ((ContinuousLinearMap.compL ℝ E (EuclideanSpace ℝ (Fin m)) (Fin m → ℝ)
                (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap).continuous.comp
                continuous_fst)))
      have heq : featureFDeriv v = embed ∘ fun x =>
          (featureFDeriv (fun i => v i.castSucc) x,
            innerSL ℝ (W1p.gradient (v (Fin.last m)) x)) := by
        ext x w i
        refine Fin.lastCases ?_ ?_ i
        · simp [embed, featureFDeriv_apply]
        · intro j
          simp [embed, featureFDeriv_apply]
      rw [heq]
      exact hembed_cont.comp_aestronglyMeasurable (h_prev.prodMk h_last)
  exact hind r u

private lemma exists_seq_tendsto_ae_tuple {r : ℕ} {V : Opens E}
    (a : ℕ → Fin r → W1p mu V p) (w : Fin r → W1p mu V p)
    (hval : ∀ i : Fin r, Tendsto (fun n => W1p.value (a n i)) atTop (𝓝 (W1p.value (w i)))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂mu.restrict (V : Set E), ∀ i : Fin r,
        Tendsto (fun k => W1p.value (a (ns k) i) x) atTop (𝓝 (W1p.value (w i) x)) := by
  induction r with
  | zero =>
    exact ⟨id, strictMono_id, .of_forall fun _ i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨ns₁, hns₁, hae₁⟩ := ih (fun n i => a n i.castSucc) (fun i => w i.castSucc)
      (fun i => hval i.castSucc)
    have hlast : Tendsto (fun k => W1p.value (a (ns₁ k) (Fin.last r))) atTop
        (𝓝 (W1p.value (w (Fin.last r)))) :=
      (hval (Fin.last r)).comp hns₁.tendsto_atTop
    obtain ⟨ns₂, hns₂, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp hlast).exists_seq_tendsto_ae
    refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, ?_⟩
    filter_upwards [hae₁, hae₂] with x hx₁ hx₂ i
    refine Fin.lastCases ?_ ?_ i
    · exact hx₂
    · intro j
      exact (hx₁ j).comp hns₂.tendsto_atTop

private lemma tendsto_finset_sum_ennreal {ι : Type*} (s : Finset ι) (a : ℕ → ι → ℝ≥0∞)
    (ha : ∀ i ∈ s, Tendsto (fun k => a k i) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ i ∈ s, a k i) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert b s hb ih =>
    have h1 := ha b (Finset.mem_insert_self b s)
    have h2 := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have heq : (fun k => ∑ i ∈ insert b s, a k i) = fun k => a k b + ∑ i ∈ s, a k i := by
      ext k
      simp [Finset.sum_insert hb]
    rw [heq]
    simpa using h1.add h2

private lemma lintegral_finset_sum_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) ν) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂ν = ∑ i ∈ s, ∫⁻ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert b s hb ih =>
    have h1 := hf b (Finset.mem_insert_self b s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert b s, f i x) = fun x => f b x + ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert hb]
    rw [heq, lintegral_add_left' h1, h2, Finset.sum_insert hb]

private lemma tendsto_lintegral_enorm_finset_sum {α H ι : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup H] (s : Finset ι) (f : ℕ → ι → α → H)
    (hmeas : ∀ k, ∀ i ∈ s, AEStronglyMeasurable (f k i) ν)
    (htend : ∀ i ∈ s, Tendsto (fun k => ∫⁻ x, ‖f k i x‖ₑ ∂ν) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ x, ‖∑ i ∈ s, f k i x‖ₑ ∂ν) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert b s hb ih =>
    have h1 := htend b (Finset.mem_insert_self b s)
    have h2 := ih (fun k i hi => hmeas k i (Finset.mem_insert_of_mem hi))
      (fun i hi => htend i (Finset.mem_insert_of_mem hi))
    refine TauCeti.tendsto_lintegral_zero_of_le_add
      (.of_forall fun k => .of_forall fun x => ?_)
      (.of_forall fun k => (hmeas k b (Finset.mem_insert_self b s)).eNorm) h1 h2
    simp only [Finset.sum_insert hb, Pi.add_apply]
    exact eNorm_add_le _ _

end Definitions

section C1ChainRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma locallyIntegrableOn_comp_featureVector {r : ℕ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} {M : ℝ≥0} (hlip : LipschitzWith M g)
    (u : Fin r → W1p mu Omega p) :
    LocallyIntegrableOn (fun x => g (featureVector u x)) (Omega : Set E) mu := by
  refine locallyIntegrableOn_of_locallyIntegrable_restrict ?_
  have hmem : MemLp (fun x => g (featureVector u x) - g 0) p (mu.restrict Omega) := by
    have hmeas : AEStronglyMeasurable (fun x => g (featureVector u x) - g 0) (mu.restrict Omega) :=
      (hlip.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_featureVector u)).sub
        aestronglyMeasurable_const
    have hsum : MemLp (fun x => (M : ℝ) * ∑ i : Fin r, |W1p.value (u i) x|) p
        (mu.restrict Omega) :=
      (memLp_finset_sum_real Finset.univ _ fun i _ =>
        (Lp.memLp (W1p.value (u i))).norm).const_mul (M : ℝ)
    refine hsum.mono' hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    calc
      dist (g (featureVector u x)) (g 0) ≤ (M : ℝ) * dist (featureVector u x) 0 :=
        hlip.dist_le_mul _ _
      _ = (M : ℝ) * ‖featureVector u x‖ := by rw [dist_zero_right]
      _ ≤ (M : ℝ) * ∑ i : Fin r, |W1p.value (u i) x| :=
        mul_le_mul_of_nonneg_left (norm_featureVector_le_sum u x) M.coe_nonneg
  have hloc1 : LocallyIntegrable (fun x => g (featureVector u x) - g 0) (mu.restrict Omega) :=
    hmem.locallyIntegrable Fact.out
  have hloc2 : LocallyIntegrable (fun _ : E => g 0) (mu.restrict Omega) :=
    locallyIntegrable_const _
  have heq : (fun x => g (featureVector u x)) =
      (fun x => g (featureVector u x) - g 0) + fun _ : E => g 0 := by
    ext x
    simp
  rw [heq]
  exact hloc1.add hloc2

omit [FiniteDimensional ℝ E] in
private lemma memLp_fderiv_comp_featureFDeriv {r : ℕ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ≥0}
    (hM : ∀ z, ‖fderiv ℝ g z‖₊ ≤ M) (u : Fin r → W1p mu Omega p) :
    MemLp (fun x => (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)) p
      (mu.restrict Omega) := by
  have hcont : Continuous (fderiv ℝ g) := (contDiff_one_iff_fderiv.mp hg).2
  have hcomp_cont : Continuous (fun q : (EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ) ×
      (E →L[ℝ] EuclideanSpace ℝ (Fin r)) => q.1.comp q.2) :=
    (ContinuousLinearMap.compL ℝ E (EuclideanSpace ℝ (Fin r)) ℝ).isBoundedBilinearMap.continuous
  have hmeas : AEStronglyMeasurable
      (fun x => (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)) (mu.restrict Omega) :=
    hcomp_cont.comp_aestronglyMeasurable
      ((hcont.comp_aestronglyMeasurable (aestronglyMeasurable_featureVector u)).prodMk
        (aestronglyMeasurable_featureFDeriv u))
  have hsum : MemLp (fun x => (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖) p
      (mu.restrict Omega) :=
    (memLp_finset_sum_real Finset.univ _ fun i _ =>
      (Lp.memLp (W1p.gradient (u i))).norm).const_mul (M : ℝ)
  refine hsum.mono' hmeas ?_
  filter_upwards with x
  calc
    ‖(fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)‖
      ≤ ‖fderiv ℝ g (featureVector u x)‖ * ‖featureFDeriv u x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖ :=
      mul_le_mul (hM _) (norm_featureFDeriv_le_sum u x) (norm_nonneg _) M.coe_nonneg

private lemma locallyIntegrableOn_fderiv_comp_featureFDeriv {r : ℕ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ≥0}
    (hM : ∀ z, ‖fderiv ℝ g z‖₊ ≤ M) (u : Fin r → W1p mu Omega p) (v : E) :
    LocallyIntegrableOn
      (fun x => ((fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)) v)
      (Omega : Set E) mu := by
  refine locallyIntegrableOn_of_locallyIntegrable_restrict ?_
  have hmem : MemLp
      (fun x => ((fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)) v) p
      (mu.restrict Omega) := by
    have hclm := memLp_fderiv_comp_featureFDeriv hg hM u
    refine (hclm.norm.const_mul ‖v‖).mono'
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
        hclm.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [mul_comm]
    exact ContinuousLinearMap.le_opNorm _ v
  exact hmem.locallyIntegrable Fact.out

private lemma hasWeakFDerivOn_comp_testFunctions {r : ℕ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : ContDiff ℝ 1 g)
    {V : Opens E} (hVΩ : V ≤ Omega) (phi : Fin r → 𝓓(Omega, ℝ)) :
    HasWeakFDerivOn mu V
      (fun x => g (featureVector
        (fun i => W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p (phi i))) x))
      (fun x => (fderiv ℝ g (featureVector
        (fun i => W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p (phi i))) x)).comp
        (featureFDeriv
          (fun i => W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p (phi i))) x)) := by
  let ψ : E → EuclideanSpace ℝ (Fin r) :=
    fun x => WithLp.toLp 2 fun i : Fin r => (phi i : E → ℝ) x
  let Dψ : E → E →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    fun x => (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin r => fderiv ℝ (phi i : E → ℝ) x)
  have hψ_cont : ContinuousOn ψ (V : Set E) := by
    refine ((WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toContinuousLinearMap.continuous.comp
      (continuous_pi fun i => (phi i).contDiff.continuous)).continuousOn
  have hψ_diff : ∀ x : E, HasFDerivAt ψ (Dψ x) x := by
    intro x
    have hpi : HasFDerivAt (fun y (i : Fin r) => (phi i : E → ℝ) y)
        (ContinuousLinearMap.pi fun i : Fin r => fderiv ℝ (phi i : E → ℝ) x) x :=
      hasFDerivAt_pi.mpr fun i => ((phi i).contDiff.differentiable (by simp) x).hasFDerivAt
    exact (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  have hDψ_loc : LocallyIntegrableOn (fderiv ℝ ψ) (V : Set E) mu := by
    have hDψ_eq : fderiv ℝ ψ = Dψ := funext fun x => (hψ_diff x).fderiv
    rw [hDψ_eq]
    have hcont : Continuous Dψ := by
      refine (ContinuousLinearMap.compL ℝ E (Fin r → ℝ)
        (EuclideanSpace ℝ (Fin r)) _).continuous.comp ?_
      have hpi_cont : Continuous (ContinuousLinearMap.pi :
          (Fin r → (E →L[ℝ] ℝ)) → (E →L[ℝ] (Fin r → ℝ))) := by
        let piLin : (Fin r → (E →L[ℝ] ℝ)) →ₗ[ℝ] (E →L[ℝ] (Fin r → ℝ)) :=
          { toFun := ContinuousLinearMap.pi
            map_add' := fun f g => by ext x i; simp
            map_smul' := fun c f => by ext x i; simp }
        have hbound : ∀ f : Fin r → (E →L[ℝ] ℝ), ‖piLin f‖ ≤ 1 * ‖f‖ := by
          intro f
          rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun w => ?_
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg w))]
          intro i
          calc
            ‖ContinuousLinearMap.pi f w i‖ = ‖f i w‖ := rfl
            _ ≤ ‖f i‖ * ‖w‖ := ContinuousLinearMap.le_opNorm (f i) w
            _ ≤ ‖f‖ * ‖w‖ := mul_le_mul_of_nonneg_right (norm_le_pi_norm f i) (norm_nonneg w)
        exact (piLin.mkContinuous 1 hbound).continuous
      exact hpi_cont.comp (continuous_pi fun i =>
        (contDiff_one_iff_fderiv.mp ((phi i).contDiff.of_le (by simp))).2)
    exact (hcont.locallyIntegrable (μ := mu)).locallyIntegrableOn (V : Set E)
  have hweak_ψ : HasWeakFDerivOn mu V ψ Dψ := by
    have hDψ_eq : fderiv ℝ ψ = Dψ := funext fun x => (hψ_diff x).fderiv
    rw [← hDψ_eq]
    exact hasWeakFDerivOn_of_differentiableOn hDψ_loc fun x _ => (hψ_diff x).differentiableAt
  have hchain : HasWeakFDerivOn mu V (fun x => g (ψ x)) (fun x => (fderiv ℝ g (ψ x)).comp (Dψ x)) :=
    hweak_ψ.contDiff_comp hψ_cont hg
  have hv_ae : (fun x => featureVector
      (fun i => W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p (phi i))) x)
      =ᵐ[mu.restrict (V : Set E)] ψ := by
    have hall : ∀ i : Fin r, (fun x => W1p.value
        (W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p (phi i))) x)
        =ᵐ[mu.restrict (V : Set E)] (phi i : E → ℝ) :=
      fun i => W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) hVΩ (phi i)
    filter_upwards [ae_all_iff.mpr hall] with x hx
    ext i
    exact hx i
  have hD_ae : (fun x => featureFDeriv
      (fun i => W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p (phi i))) x)
      =ᵐ[mu.restrict (V : Set E)] Dψ := by
    have hall : ∀ i : Fin r, ⇑(W1p.gradient
        (W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p (phi i))))
        =ᵐ[mu.restrict (V : Set E)] fun x => _root_.gradient (phi i : E → ℝ) x := by
      intro i
      refine (W1p.gradient_restrictL_ae hVΩ _).trans ?_
      refine ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) ?_
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae p _
    filter_upwards [ae_all_iff.mpr hall] with x hx
    ext v i
    simp only [featureFDeriv_apply, Dψ, ContinuousLinearMap.comp_apply]
    rw [hx i, _root_.gradient, InnerProductSpace.toDual_symm_apply]
    rfl
  refine (hchain.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hv_ae] with x hx
    rw [hx]
  · filter_upwards [hv_ae, hD_ae] with x hx hDx
    rw [hx, hDx]

private lemma hasWeakFDerivOn_comp_of_contDiff_aux {r : ℕ} (hp : p ≠ (∞ : ℝ≥0∞))
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ≥0}
    (hM : ∀ z, ‖fderiv ℝ g z‖₊ ≤ M) (u : Fin r → W1p mu Omega p)
    {V : Opens E} (hVc : IsCompact (closure (V : Set E)))
    (hVO : closure (V : Set E) ⊆ (Omega : Set E)) :
    HasWeakFDerivOn mu V (fun x => g (featureVector u x))
      fun x => (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x) := by
  have hlip : LipschitzWith M g :=
    lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable one_ne_zero) hM
  have hcont : Continuous (fderiv ℝ g) := (contDiff_one_iff_fderiv.mp hg).2
  have hVΩ : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  have : IsFiniteMeasure (mu.restrict (V : Set E)) := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  set w : Fin r → W1p mu V p := fun i => W1p.restrictL hVΩ (u i)
  have happrox : ∀ i : Fin r, ∃ a_i : ℕ → W1p mu V p,
      (∀ n, ∃ phi_i : 𝓓(Omega, ℝ),
        W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p phi_i) = a_i n) ∧
      Tendsto a_i atTop (𝓝 (w i)) := by
    intro i
    obtain ⟨a_i, ha_mem, ha_lim⟩ := mem_closure_iff_seq_limit.mp
      (W1p.restrictL_mem_closure_range_ofTestFunctionₗ hp hVc hVO (u i))
    exact ⟨a_i, ha_mem, ha_lim⟩
  choose a ha_mem ha_lim using happrox
  have hval : ∀ i : Fin r, Tendsto (fun n => W1p.value (a i n)) atTop (𝓝 (W1p.value (w i))) :=
    fun i => (W1p.value.continuous.tendsto (w i)).comp (ha_lim i)
  have hgrad : ∀ i : Fin r,
      Tendsto (fun n => W1p.gradient (a i n)) atTop (𝓝 (W1p.gradient (w i))) :=
    fun i => (W1p.gradient.continuous.tendsto (w i)).comp (ha_lim i)
  obtain ⟨ns, hns, hns_ae⟩ :=
    exists_seq_tendsto_ae_tuple (fun n i => a i n) w hval
  have hconv_val : Tendsto (fun k => ∫⁻ x in (V : Set E),
      ‖g (featureVector (fun i => a i (ns k)) x) - g (featureVector w x)‖ₑ ∂mu) atTop (𝓝 0) := by
    have hsum_tendsto : Tendsto (fun k => ∑ i : Fin r,
        ∫⁻ x in (V : Set E), ‖W1p.value (a i (ns k)) x - W1p.value (w i) x‖ₑ ∂mu)
        atTop (𝓝 0) :=
      tendsto_finset_sum_ennreal Finset.univ _ fun i _ =>
        (tendsto_lintegral_enorm_sub_of_tendsto_Lp (hval i)).comp hns.tendsto_atTop
    have hmul := ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) hsum_tendsto
      (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hmul)
      (fun _ => zero_le) fun k => ?_
    rw [← lintegral_finset_sum_ae Finset.univ
        (fun i x => ‖W1p.value (a i (ns k)) x - W1p.value (w i) x‖ₑ)
        (fun i _ => ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).eNorm),
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← eDist_eq_eNorm_sub]
    calc
      edist (g (featureVector (fun i => a i (ns k)) x)) (g (featureVector w x))
        ≤ (M : ℝ≥0∞) * edist (featureVector (fun i => a i (ns k)) x) (featureVector w x) :=
          hlip _ _
      _ ≤ (M : ℝ≥0∞) * ∑ i : Fin r, ‖W1p.value (a i (ns k)) x - W1p.value (w i) x‖ₑ := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [edist_dist, dist_eq_norm, ofReal_norm]
        have hnorm : ‖featureVector (fun i => a i (ns k)) x - featureVector w x‖ ≤
            ∑ i : Fin r, ‖W1p.value (a i (ns k)) x - W1p.value (w i) x‖ := by
          rw [EuclideanSpace.norm_eq]
          have hsq : ∑ i : Fin r,
              ‖(featureVector (fun i => a i (ns k)) x - featureVector w x) i‖ ^ 2 ≤
              (∑ i : Fin r, ‖W1p.value (a i (ns k)) x - W1p.value (w i) x‖) ^ 2 := by
            simp only [PiLp.sub_apply, featureVector_apply]
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
          exact (Real.sqrt_le_sqrt hsq).trans
            (le_of_eq (Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)))
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hnorm).trans (by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
          simp [Real.eNorm_eq_ofReal_abs])
  have hconv_grad : Tendsto (fun k => ∫⁻ x in (V : Set E),
      ‖(fderiv ℝ g (featureVector (fun i => a i (ns k)) x)).comp
          (featureFDeriv (fun i => a i (ns k)) x) -
        (fderiv ℝ g (featureVector w x)).comp (featureFDeriv w x)‖ₑ ∂mu) atTop (𝓝 0) := by
    have hvec_ae : ∀ᵐ x ∂mu.restrict (V : Set E),
        Tendsto (fun k => featureVector (fun i => a i (ns k)) x) atTop
          (𝓝 (featureVector w x)) := by
      filter_upwards [hns_ae] with x hx
      have hpi : Tendsto (fun k (i : Fin r) => W1p.value (a i (ns k)) x) atTop
          (𝓝 fun i : Fin r => W1p.value (w i) x) :=
        tendsto_pi_nhds.mpr hx
      exact ((WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toContinuousLinearMap.continuous.tendsto
        _).comp hpi
    have hdecomp : ∀ (u' : Fin r → W1p mu V p) (x : E),
        (fderiv ℝ g (featureVector u' x)).comp (featureFDeriv u' x) =
          ∑ i : Fin r, (fderiv ℝ g (featureVector u' x) (EuclideanSpace.single i 1)) •
            innerSL ℝ (W1p.gradient (u' i) x) := by
      intro u' x
      ext v
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      have hfv_expand : featureFDeriv u' x v =
          ∑ i : Fin r, (inner ℝ (W1p.gradient (u' i) x) v) • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [featureFDeriv_apply, Pi.single_apply]
      conv_lhs => rw [hfv_expand, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hterm_tend : ∀ i : Fin r, Tendsto (fun k => ∫⁻ x in (V : Set E),
        ‖(fderiv ℝ g (featureVector (fun j => a j (ns k)) x) (EuclideanSpace.single i 1)) •
            innerSL ℝ (W1p.gradient (a i (ns k)) x) -
          (fderiv ℝ g (featureVector w x) (EuclideanSpace.single i 1)) •
            innerSL ℝ (W1p.gradient (w i) x)‖ₑ ∂mu) atTop (𝓝 0) := by
      intro i
      have heval_cont : Continuous (fun z : EuclideanSpace ℝ (Fin r) =>
          fderiv ℝ g z (EuclideanSpace.single i 1)) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp hcont
      have hinner_enorm : ∀ y : E, ‖innerSL ℝ y‖ₑ = ‖y‖ₑ := fun y => by
        have hnorm : ‖innerSL ℝ y‖ = ‖y‖ := by
          refine le_antisymm ?_ ?_
          · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun w => ?_
            rw [innerSL_apply_apply]
            exact abs_real_inner_le_norm y w
          · by_cases hy : y = 0
            · simp [hy]
            · have hle := ContinuousLinearMap.le_opNorm (innerSL ℝ y) y
              rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq,
                Real.norm_of_nonneg (mul_nonneg (norm_nonneg y) (norm_nonneg y))] at hle
              exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hy)
        rw [← ofReal_norm, hnorm, ofReal_norm]
      have hg₀_int :
          ∫⁻ x in (V : Set E), ‖innerSL ℝ (W1p.gradient (w i) x)‖ₑ ∂mu ≠ (∞ : ℝ≥0∞) := by
        simp_rw [hinner_enorm]
        exact ((Lp.memLp (W1p.gradient (w i))).integrable Fact.out).2.ne
      have hgg : Tendsto (fun k => ∫⁻ x in (V : Set E),
          ‖innerSL ℝ (W1p.gradient (a i (ns k)) x) -
            innerSL ℝ (W1p.gradient (w i) x)‖ₑ ∂mu) atTop (𝓝 0) := by
        have heq : (fun k => ∫⁻ x in (V : Set E),
            ‖innerSL ℝ (W1p.gradient (a i (ns k)) x) -
              innerSL ℝ (W1p.gradient (w i) x)‖ₑ ∂mu) =
            fun k => ∫⁻ x in (V : Set E),
              ‖W1p.gradient (a i (ns k)) x - W1p.gradient (w i) x‖ₑ ∂mu := by
          ext k
          refine lintegral_congr fun x => ?_
          rw [← map_sub, hinner_enorm]
        rw [heq]
        exact (tendsto_lintegral_enorm_sub_of_tendsto_Lp (hgrad i)).comp hns.tendsto_atTop
      exact TauCeti.tendsto_lintegral_enorm_smul_sub
        (fun k => heval_cont.comp_aestronglyMeasurable (aestronglyMeasurable_featureVector _))
        ((innerSL ℝ (E := E)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
        (fun _ => Filter.Eventually.of_forall fun x => by
          rw [← NNReal.coe_le_coe]
          calc
            ‖fderiv ℝ g (featureVector _ x) (EuclideanSpace.single i (1 : ℝ))‖
              ≤ ‖fderiv ℝ g (featureVector _ x)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (M : ℝ) * 1 := mul_le_mul (hM _) (by simp) (norm_nonneg _) M.coe_nonneg
            _ = (M : ℝ) := mul_one _)
        (hvec_ae.mono fun x hx => (heval_cont.tendsto _).comp hx)
        hg₀_int
        hgg
    have heq_sum : (fun k => ∫⁻ x in (V : Set E),
        ‖(fderiv ℝ g (featureVector (fun i => a i (ns k)) x)).comp
            (featureFDeriv (fun i => a i (ns k)) x) -
          (fderiv ℝ g (featureVector w x)).comp (featureFDeriv w x)‖ₑ ∂mu) =
        fun k => ∫⁻ x in (V : Set E),
          ‖∑ i : Fin r,
            ((fderiv ℝ g (featureVector (fun j => a j (ns k)) x) (EuclideanSpace.single i 1)) •
                innerSL ℝ (W1p.gradient (a i (ns k)) x) -
              (fderiv ℝ g (featureVector w x) (EuclideanSpace.single i 1)) •
                innerSL ℝ (W1p.gradient (w i) x))‖ₑ ∂mu := by
      ext k
      refine lintegral_congr fun x => ?_
      rw [hdecomp _ x, hdecomp w x, ← Finset.sum_sub_distrib]
    rw [heq_sum]
    refine tendsto_lintegral_enorm_finset_sum Finset.univ _
      (fun k i _ => ?_) (fun i _ => hterm_tend i)
    have heval_cont : Continuous (fun z : EuclideanSpace ℝ (Fin r) =>
        fderiv ℝ g z (EuclideanSpace.single i 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp hcont
    exact ((heval_cont.comp_aestronglyMeasurable (aestronglyMeasurable_featureVector _)).smul
      ((innerSL ℝ (E := E)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).sub
      ((heval_cont.comp_aestronglyMeasurable (aestronglyMeasurable_featureVector _)).smul
        ((innerSL ℝ (E := E)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)))
  have hweak_seq : ∀ k : ℕ, HasWeakFDerivOn mu V
      (fun x => g (featureVector (fun i => a i (ns k)) x))
      (fun x => (fderiv ℝ g (featureVector (fun i => a i (ns k)) x)).comp
        (featureFDeriv (fun i => a i (ns k)) x)) := by
    intro k
    choose phi_k hphi_k using fun i => ha_mem i (ns k)
    have heq : (fun i => W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p (phi_k i))) =
        fun i => a i (ns k) := funext hphi_k
    exact heq ▸ hasWeakFDerivOn_comp_testFunctions hg hVΩ phi_k
  refine ((hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    (locallyIntegrableOn_comp_featureVector hlip w)
    (locallyIntegrableOn_fderiv_comp_featureFDeriv hg hM w)
    hweak_seq hconv_val hconv_grad).congr_ae ?_).congr_ae_deriv ?_
  · have hall : ∀ i : Fin r, W1p.value (w i) =ᵐ[mu.restrict (V : Set E)] W1p.value (u i) :=
      fun i => W1p.value_restrictL_ae hVΩ (u i)
    filter_upwards [ae_all_iff.mpr hall] with x hx
    congr 1
    ext i
    simp [featureVector_apply, hx i]
  · have hall_v : ∀ i : Fin r, W1p.value (w i) =ᵐ[mu.restrict (V : Set E)] W1p.value (u i) :=
      fun i => W1p.value_restrictL_ae hVΩ (u i)
    have hall_g : ∀ i : Fin r,
        W1p.gradient (w i) =ᵐ[mu.restrict (V : Set E)] W1p.gradient (u i) :=
      fun i => W1p.gradient_restrictL_ae hVΩ (u i)
    filter_upwards [ae_all_iff.mpr hall_v, ae_all_iff.mpr hall_g] with x hxv hxg
    have hfv : featureVector w x = featureVector u x := by
      ext i
      simp [featureVector_apply, hxv i]
    have hfd : featureFDeriv w x = featureFDeriv u x := by
      ext v i
      simp [featureFDeriv_apply, hxg i]
    rw [hfv, hfd]

/-- **Multivariate `C^1` chain rule for `W^{1,p}(Ω)` (`1 ≤ p < ∞`).** If
`g : EuclideanSpace ℝ (Fin r) → ℝ` is `C^1` with uniformly bounded Fréchet derivative
`‖fderiv ℝ g z‖₊ ≤ M` and `u : Fin r → W1p mu Omega p`, then `x ↦ g (featureVector u x)` admits
the weak Fréchet derivative `x ↦ (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)` on
`Ω`. -/
theorem hasWeakFDerivOn_comp_of_contDiff {r : ℕ} (hp : p ≠ (∞ : ℝ≥0∞))
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ≥0}
    (hM : ∀ z, ‖fderiv ℝ g z‖₊ ≤ M) (u : Fin r → W1p mu Omega p) :
    HasWeakFDerivOn mu Omega (fun x => g (featureVector u x))
      fun x => (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x) :=
  hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun _ hVc hVO =>
    hasWeakFDerivOn_comp_of_contDiff_aux hp hg hM u hVc hVO

/-- **Sobolev regularity of `C^1` Lipschitz superposition operators (`1 ≤ p < ∞`).** When
`g : EuclideanSpace ℝ (Fin r) → ℝ` is `C^1` with `‖fderiv ℝ g z‖₊ ≤ M` and either `mu Ω ≠ ⊤` or
`g 0 = 0`, the composition `x ↦ g (featureVector u x)` defines an element of `W1p mu Omega p`
with weak gradient given almost everywhere by the Riesz representative of
`(fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)`. -/
theorem exists_comp_of_contDiff_of_lipschitzWith {r : ℕ} (hp : p ≠ (∞ : ℝ≥0∞))
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ≥0}
    (hM : ∀ z, ‖fderiv ℝ g z‖₊ ≤ M) (u : Fin r → W1p mu Omega p)
    (hfin : mu (Omega : Set E) ≠ ⊤ ∨ g 0 = 0) :
    ∃ w : W1p mu Omega p,
      (W1p.value w =ᵐ[mu.restrict Omega] fun x => g (featureVector u x)) ∧
      (W1p.gradient w =ᵐ[mu.restrict Omega]
        fun x => (InnerProductSpace.toDual ℝ E).symm
          ((fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x))) ∧
      ‖W1p.gradient w‖ ≤ (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i)‖ := by
  have hlip : LipschitzWith M g :=
    lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable one_ne_zero) hM
  have hmeas_val : AEStronglyMeasurable (fun x => g (featureVector u x)) (mu.restrict Omega) :=
    hlip.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_featureVector u)
  have hmem_sub : MemLp (fun x => g (featureVector u x) - g 0) p (mu.restrict Omega) := by
    have hsum : MemLp (fun x => (M : ℝ) * ∑ i : Fin r, |W1p.value (u i) x|) p
        (mu.restrict Omega) :=
      (memLp_finset_sum_real Finset.univ _ fun i _ =>
        (Lp.memLp (W1p.value (u i))).norm).const_mul (M : ℝ)
    refine hsum.mono' (hmeas_val.sub aestronglyMeasurable_const) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    calc
      dist (g (featureVector u x)) (g 0) ≤ (M : ℝ) * dist (featureVector u x) 0 :=
        hlip.dist_le_mul _ _
      _ = (M : ℝ) * ‖featureVector u x‖ := by rw [dist_zero_right]
      _ ≤ (M : ℝ) * ∑ i : Fin r, |W1p.value (u i) x| :=
        mul_le_mul_of_nonneg_left (norm_featureVector_le_sum u x) M.coe_nonneg
  have hmem_val : MemLp (fun x => g (featureVector u x)) p (mu.restrict Omega) := by
    rcases hfin with hmeas_fin | hg0
    · have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hmeas_fin
      have hadd := hmem_sub.add (memLp_const (g 0))
      have heq : (fun x => g (featureVector u x)) =
          (fun x => g (featureVector u x) - g 0) + fun _ : E => g 0 := by
        ext x
        simp
      rwa [heq]
    · simpa [hg0] using hmem_sub
  let G_fn : E → E := fun x =>
    (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x))
  have hmem_grad : MemLp G_fn p (mu.restrict Omega) := by
    have hclm := memLp_fderiv_comp_featureFDeriv hg hM u
    refine (hclm.norm).mono'
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
        hclm.aestronglyMeasurable) ?_
    filter_upwards with x
    dsimp [G_fn]
    rw [LinearIsometryEquiv.norm_map]
  let w : W1p mu Omega p := W1p.mk (hmem_val.toLp _) (hmem_grad.toLp _)
    (((hasWeakFDerivOn_comp_of_contDiff hp hg hM u).congr_ae
      (MemLp.coeFn_toLp _).symm).congr_ae_deriv (by
      filter_upwards [MemLp.coeFn_toLp hmem_grad] with x hx
      ext v
      simp [G_fn, hx, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]))
  have hw_val : W1p.value w =ᵐ[mu.restrict Omega] fun x => g (featureVector u x) := by
    rw [W1p.value_mk]
    exact MemLp.coeFn_toLp hmem_val
  have hw_grad : W1p.gradient w =ᵐ[mu.restrict Omega] G_fn := by
    rw [W1p.gradient_mk]
    exact MemLp.coeFn_toLp hmem_grad
  have hnorm_grad : ‖W1p.gradient w‖ ≤ (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i)‖ := by
    have h1 : eLpNorm G_fn p (mu.restrict Omega) ≤
        eLpNorm (fun x => (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖) p (mu.restrict Omega) := by
      refine eLpNorm_mono hmem_grad.aestronglyMeasurable fun x => ?_
      dsimp [G_fn]
      rw [LinearIsometryEquiv.norm_map, abs_of_nonneg
        (mul_nonneg M.coe_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _))]
      calc
        ‖(fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)‖
          ≤ ‖fderiv ℝ g (featureVector u x)‖ * ‖featureFDeriv u x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖ :=
          mul_le_mul (hM _) (norm_featureFDeriv_le_sum u x) (norm_nonneg _) M.coe_nonneg
    have h2 : eLpNorm (fun x => (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖) p
        (mu.restrict Omega) ≤
        ENNReal.ofReal ((M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i)‖) := by
      rw [ENNReal.ofReal_mul M.coe_nonneg,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
      have hsmul : eLpNorm (fun x => (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖) p
          (mu.restrict Omega) =
          ENNReal.ofReal (M : ℝ) *
            eLpNorm (fun x => ∑ i : Fin r, ‖W1p.gradient (u i) x‖) p (mu.restrict Omega) := by
        have hfn : (fun x => (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖) =
            (M : ℝ) • fun x => ∑ i : Fin r, ‖W1p.gradient (u i) x‖ := by
          ext x
          simp
        rw [hfn, eLpNorm_const_smul]
        simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg M.coe_nonneg]
      rw [hsmul]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hsum_elp : ∀ s : Finset (Fin r),
          eLpNorm (fun x => ∑ i ∈ s, ‖W1p.gradient (u i) x‖) p (mu.restrict Omega) ≤
            ∑ i ∈ s, ENNReal.ofReal ‖W1p.gradient (u i)‖ := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp
        | @insert a s ha ih =>
          have heq : (fun x => ∑ i ∈ insert a s, ‖W1p.gradient (u i) x‖) =
              (fun x => ‖W1p.gradient (u a) x‖) + fun x => ∑ i ∈ s, ‖W1p.gradient (u i) x‖ := by
            ext x
            simp [Finset.sum_insert ha]
          rw [heq, Finset.sum_insert ha]
          refine (eLpNorm_add_le (f := fun x => ‖W1p.gradient (u a) x‖)
            Fact.out).trans (add_le_add ?_ ih)
          rw [eLpNorm_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          exact Lp.aestronglyMeasurable (W1p.gradient (u a))
      exact hsum_elp Finset.univ
    rw [Lp.norm_def, W1p.gradient_mk, eLpNorm_congr_ae (MemLp.coeFn_toLp hmem_grad)]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg M.coe_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)) (h1.trans h2)
  exact ⟨w, hw_val, hw_grad, hnorm_grad⟩

end C1ChainRule

end W1p.NemytskiiOperator
