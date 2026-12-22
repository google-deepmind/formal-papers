module

public import PaperLib.Analysis.PDE.QuasilinearEvolution.BallSteklov
public import PaperLib.Analysis.PDE.QuasilinearEvolution.StepChains
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Nonautonomous Linear Evolution Family on `X` via Steklov Step Chains

Constructs the nonautonomous linear evolution family `katoLinearEvoX` on `X` associated with a
trajectory `v : ℝ → Y` in a closed `S`-ball `‖S (v t)‖ ≤ R_S` with `ι ∘ v` continuous on `[0, T]`.
All declarations are proved under standard Lean axioms.

## Main declarations

* `PaperLib.QuasilinearEvolution.steklovStepSemigroupX`,
  `PaperLib.QuasilinearEvolution.steklovStepSemigroupY`: frozen-coefficient semigroup sequences on
  `X` and `Y` generated at the Steklov cell averages.
* `PaperLib.QuasilinearEvolution.stepPiece_steklovStepVal_eq`: identification of `stepPiece` for the
  truncated Steklov averages with `steklovStepFun v T N` on `(0, T]`.
* `PaperLib.QuasilinearEvolution.uniformCauchySeqOn_stepEvoX_steklov`: uniform Cauchy property of
  the Steklov step evolution operators on `X` over `{(t, s) | 0 ≤ s ∧ s ≤ t ∧ t ≤ T}`.
* `PaperLib.QuasilinearEvolution.katoLinearEvoX`: strong-limit nonautonomous `X`-evolution family on
  `0 ≤ s ≤ t ≤ T` (extended by `1` outside), with uniform convergence, cocycle identity,
  exponential growth bound, joint continuity, and uniform `L¹` operator convergence on `(0, t]`.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped Topology NNReal ENNReal
open Filter MeasureTheory Set

open QuasilinearEvolution

namespace PaperLib.QuasilinearEvolution

open TauCeti.Semigroups

/-! ### 1. Steklov frozen-semigroup chains -/

section SteklovChains

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) {S : Y ≃L[ℝ] X}
  {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
  (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T) {v : ℝ → Y}
  (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
  (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))

include hι_inj d hv_ball hv_cont

private lemma integrableOn_of_S_ball : IntegrableOn v (Set.Icc 0 T) volume := by
  have hv_bdd : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ d.R := fun t ht ↦ d.R_spec (v t) (hv_ball t ht)
  exact integrableOn_Icc_of_norm_bdd_of_weak_continuousOn hv_bdd
    (weak_continuousOn_of_norm_bdd_of_continuousOn_map hι_inj hv_bdd hv_cont)

include hT

private lemma norm_S_steklovStepVal_branch_le (N j : ℕ) :
    ‖S (if j < N then steklovStepVal v T N j else 0)‖ ≤ R_S := by
  by_cases hj : j < N
  · have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le j) hj
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    exact norm_S_steklovStepVal_le S hT hN
      (integrableOn_of_S_ball hι_inj d hv_ball hv_cont) hv_ball j hj
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, map_zero, norm_zero]
    exact d.R_S_pos.le

/-- Frozen-coefficient `C₀`-semigroup sequence on `X` associated with the truncated Steklov
cell averages `if j < N then steklovStepVal v T N j else 0`. -/
def steklovStepSemigroupX (N j : ℕ) : StronglyContinuousSemigroup X :=
  d.semigroupX (norm_S_steklovStepVal_branch_le hι_inj d hT hv_ball hv_cont N j)

/-- Restricted frozen-coefficient `C₀`-semigroup sequence on `Y` associated with the truncated
Steklov cell averages `if j < N then steklovStepVal v T N j else 0`. -/
def steklovStepSemigroupY (N j : ℕ) : StronglyContinuousSemigroup Y :=
  d.semigroupY hι_inj (norm_S_steklovStepVal_branch_le hι_inj d hT hv_ball hv_cont N j)

/-- Generator of `steklovStepSemigroupX`. -/
theorem steklovStepSemigroupX_generator (N j : ℕ) :
    (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N j).generator =
      -(A (if j < N then steklovStepVal v T N j else 0)) :=
  d.semigroupX_generator _

/-- Uniform quasi-contractivity bound on `X` for `steklovStepSemigroupX`. -/
theorem norm_steklovStepSemigroupX_le (N j : ℕ) (τ : ℝ≥0) :
    ‖steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N j τ‖ ≤ Real.exp (d.ω * (τ : ℝ)) :=
  d.norm_semigroupX_le _ τ

/-- Generator of `steklovStepSemigroupY`. -/
theorem steklovStepSemigroupY_generator (N j : ℕ) :
    (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N j).generator =
      -partInSubspace (A (if j < N then steklovStepVal v T N j else 0)) ι hι_inj :=
  d.semigroupY_generator hι_inj _

/-- Intertwining between `steklovStepSemigroupY` and `steklovStepSemigroupX`. -/
@[simp] theorem map_steklovStepSemigroupY_apply (N j : ℕ) (τ : ℝ≥0) (y : Y) :
    ι (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N j τ y) =
      steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N j τ (ι y) :=
  d.map_semigroupY_apply hι_inj _ τ y

/-- Exponential `S`-norm growth bound for `steklovStepSemigroupY`. -/
theorem norm_S_steklovStepSemigroupY_apply_le (N j : ℕ) (τ : ℝ≥0) (y : Y) :
    ‖S (steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N j τ y)‖ ≤
      Real.exp ((d.ω + d.boundB) * (τ : ℝ)) * ‖S y‖ :=
  d.norm_S_semigroupY_apply_le hι_inj _ τ y

/-- Commutator Duhamel identity for `steklovStepSemigroupY` and `steklovStepSemigroupX`. -/
theorem S_steklovStepSemigroupY_apply_eq_duhamel (N j : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (y : Y) :
    S ((steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N j).realOperator τ y) =
      (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N j).realOperator τ (S y) -
        ∫ s in Set.Ioc 0 τ,
          (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N j).realOperator (τ - s)
            (B (if j < N then steklovStepVal v T N j else 0)
              (S ((steklovStepSemigroupY hι_inj d hT hv_ball hv_cont N j).realOperator s y))) :=
  d.S_semigroupY_apply_eq_duhamel hι_inj _ hτ y

end SteklovChains

/-- On `Set.Ioc 0 T` with `0 < N`, `stepPiece` of the truncated Steklov cell averages coincides
with `steklovStepFun v T N`. -/
theorem stepPiece_steklovStepVal_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) {T : ℝ} {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Ioc 0 T) :
    stepPiece (fun j ↦ if j < N then steklovStepVal v T N j else 0) T N r =
      steklovStepFun v T N r := by
  have hj : stepGridIndex T N r < N := stepGridIndex_lt hN r
  rw [stepPiece_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj h,
    steklovStepFun_of_mem v N (Set.Ioc_subset_Icc_self hr), stepGridIndex_def, steklovGridIndex_def]

private lemma measurable_stepGridIndex (T : ℝ) (N : ℕ) : Measurable (stepGridIndex T N) := by
  have hlin : Measurable fun r : ℝ ↦ r * (N : ℝ) / T :=
    ((continuous_id.mul continuous_const).div_const T).measurable
  have h_eq : stepGridIndex T N = fun r ↦ min (N - 1) (Nat.floor (r * (N : ℝ) / T)) :=
    funext (stepGridIndex_def T N)
  rw [h_eq]; exact measurable_const.min (Nat.measurable_floor.comp hlin)

private lemma integrableOn_steklovStepFun_Ioc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) (T : ℝ) {N : ℕ} (hN : 0 < N) :
    IntegrableOn (steklovStepFun v T N) (Set.Ioc 0 T) volume := by
  let cell : ℕ → Set ℝ := fun j ↦ {r : ℝ | steklovGridIndex T N r = j}
  have hmeas_idx : Measurable (steklovGridIndex T N) := by
    have h_eq : steklovGridIndex T N = stepGridIndex T N := by
      ext r; rw [steklovGridIndex_def, stepGridIndex_def]
    rw [h_eq]; exact measurable_stepGridIndex T N
  let g : ℕ → ℝ → Y := fun j ↦ (cell j).indicator (fun _ ↦ steklovStepVal v T N j)
  have hsum : IntegrableOn (∑ j ∈ Finset.range N, g j) (Set.Ioc 0 T) volume :=
    Finset.sum_induction g (fun f ↦ IntegrableOn f (Set.Ioc 0 T) volume)
      (fun _ _ ha hb ↦ ha.add hb) integrableOn_zero fun j _ ↦
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator
        (hmeas_idx (measurableSet_singleton j))
  refine hsum.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
  simp only [Finset.sum_apply, g]
  have hlt : steklovGridIndex T N r < N := by
    rw [steklovGridIndex_def, ← stepGridIndex_def]; exact stepGridIndex_lt hN r
  rw [Finset.sum_eq_single (steklovGridIndex T N r)]
  · dsimp only [cell]
    rw [Set.indicator_of_mem rfl, steklovStepFun_of_mem v N (Set.Ioc_subset_Icc_self hr)]
  · intro j _ hj; dsimp only [cell]
    rw [Set.indicator_of_notMem fun (h : steklovGridIndex T N r = j) ↦ hj h.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot

section UniformCauchy

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) {S : Y ≃L[ℝ] X}
  {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
  (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T) {v : ℝ → Y}
  (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
  (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))

private lemma aestronglyMeasurable_twoGridIntegrand
    (w₁ w₂ : ℕ → Y) (TX₁ : ℕ → StronglyContinuousSemigroup X)
    (TY₂ : ℕ → StronglyContinuousSemigroup Y) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (t s : ℝ) (y : Y) :
    AEStronglyMeasurable (fun r : ℝ ↦
      stepEvoX TX₁ T N₁ t r ((A_Y (stepPiece w₂ T N₂ r) - A_Y (stepPiece w₁ T N₁ r))
        (stepEvoY TY₂ T N₂ r s y))) (volume.restrict (Set.Ioc s t)) := by
  let cell : ℕ → ℕ → Set ℝ := fun j₁ j₂ ↦
    {r : ℝ | stepGridIndex T N₁ r = j₁ ∧ stepGridIndex T N₂ r = j₂}
  let term : ℕ → ℕ → ℝ → X := fun j₁ j₂ r ↦
    stepEvoX TX₁ T N₁ t r ((A_Y (w₂ j₂) - A_Y (w₁ j₁)) (stepEvoY TY₂ T N₂ r s y))
  have hterm_cont : ∀ j₁ j₂, Continuous (term j₁ j₂) := fun j₁ j₂ ↦
    continuousOn_univ.mp (continuousOn_stepEvoX_comp TX₁ T N₁ continuousOn_const continuousOn_id
      ((A_Y (w₂ j₂) - A_Y (w₁ j₁)).continuous.continuousOn.comp
        ((continuous_stepEvoY_apply TY₂ T N₂ y).continuousOn.comp
          (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ Set.mem_univ _)
        fun _ _ ↦ Set.mem_univ _))
  have hsum_sm : StronglyMeasurable fun r : ℝ ↦
      ∑ j₁ ∈ Finset.range N₁, ∑ j₂ ∈ Finset.range N₂, (cell j₁ j₂).indicator (term j₁ j₂) r :=
    Finset.stronglyMeasurable_fun_sum _ fun j₁ _ ↦
      Finset.stronglyMeasurable_fun_sum _ fun j₂ _ ↦
        (hterm_cont j₁ j₂).stronglyMeasurable.indicator
          (((measurable_stepGridIndex T N₁) (measurableSet_singleton j₁)).inter
            ((measurable_stepGridIndex T N₂) (measurableSet_singleton j₂)))
  refine hsum_sm.aestronglyMeasurable.congr (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  have hj₁ : stepGridIndex T N₁ r ∈ Finset.range N₁ := Finset.mem_range.mpr (stepGridIndex_lt hN₁ r)
  have hj₂ : stepGridIndex T N₂ r ∈ Finset.range N₂ := Finset.mem_range.mpr (stepGridIndex_lt hN₂ r)
  have h_inner : ∀ j₁ ∈ Finset.range N₁,
      (∑ j₂ ∈ Finset.range N₂, (cell j₁ j₂).indicator (term j₁ j₂) r) =
        if stepGridIndex T N₁ r = j₁ then term j₁ (stepGridIndex T N₂ r) r else 0 := fun j₁ _ ↦ by
    rw [Finset.sum_eq_single (stepGridIndex T N₂ r)]
    · by_cases h1 : stepGridIndex T N₁ r = j₁ <;> simp [cell, h1]
    · intro j₂ _ hj₂_ne; simp [cell, hj₂_ne.symm]
    · intro hnot; exact absurd hj₂ hnot
  rw [Finset.sum_congr rfl h_inner, Finset.sum_eq_single (stepGridIndex T N₁ r)]
  · simp [term, stepPiece_apply]
  · intro j₁ _ hj₁_ne; simp [hj₁_ne.symm]
  · intro hnot; exact absurd hj₁ hnot

include hι_inj d hT hv_ball hv_cont

private lemma uniformCauchySeqOn_stepEvoX_steklov_iota (y : Y) :
    UniformCauchySeqOn
      (fun N (p : ℝ × ℝ) ↦
        stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N p.1 p.2 (ι y))
      Filter.atTop {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} := by
  rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
  let TX := steklovStepSemigroupX hι_inj d hT hv_ball hv_cont
  let TY := steklovStepSemigroupY hι_inj d hT hv_ball hv_cont
  let w : ℕ → ℕ → Y := fun N j ↦ if j < N then steklovStepVal v T N j else 0
  let K_Y : ℝ := ‖(S.symm : X →L[ℝ] Y)‖ * Real.exp ((d.ω + d.boundB) * T) * ‖S y‖
  let C : ℝ := Real.exp (d.ω * T) * d.C₁ * ‖ι‖ * K_Y
  have hKY_nn : 0 ≤ K_Y := by have := d.ω_nonneg; have := d.boundB_nonneg; positivity
  have hC_nn : 0 ≤ C := by have := d.ω_nonneg; have := d.C₁_nonneg; positivity
  have hv_int : IntegrableOn v (Set.Icc 0 T) volume :=
    integrableOn_of_S_ball hι_inj d hv_ball hv_cont
  have hv_Ioc : IntegrableOn v (Set.Ioc 0 T) volume := hv_int.mono_set Set.Ioc_subset_Icc_self
  have hlim_scaled : Tendsto
      (fun N : ℕ ↦ (C + 1) * ∫ r in Set.Ioc 0 T, ‖steklovStepFun v T N r - v r‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_integral_norm_steklovStepFun_sub hT hv_int).const_mul (C + 1)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim_scaled (ε / 2) (by positivity)
  refine ⟨max M₀ 1, fun N₁ hN₁ N₂ hN₂ ⟨t, s⟩ ⟨hs, hst, ht⟩ ↦ ?_⟩
  dsimp only at hs hst ht
  have hN₁_pos : 0 < N₁ := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right M₀ 1) hN₁)
  have hN₂_pos : 0 < N₂ := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right M₀ 1) hN₂)
  have hdiff := stepEvoX_sub_stepEvoX_apply_eq_integral ι A A_Y (w N₁) (w N₂) (TX N₁) (TX N₂)
    (TY N₂) hT hN₁_pos hN₂_pos hs hst ht
    (fun j _ ↦ steklovStepSemigroupX_generator hι_inj d hT hv_ball hv_cont N₁ j)
    (fun j _ z ↦ d.A_Y_spec _ z (norm_S_steklovStepVal_branch_le hι_inj d hT hv_ball hv_cont N₁ j))
    (fun j _ ↦ steklovStepSemigroupX_generator hι_inj d hT hv_ball hv_cont N₂ j)
    (fun j _ z ↦ d.A_Y_spec _ z (norm_S_steklovStepVal_branch_le hι_inj d hT hv_ball hv_cont N₂ j))
    (fun j _ τ z ↦ map_steklovStepSemigroupY_apply hι_inj d hT hv_ball hv_cont N₂ j τ z) y
  let g : ℝ → X := fun r ↦
    stepEvoX (TX N₁) T N₁ t r ((A_Y (stepPiece (w N₂) T N₂ r) - A_Y (stepPiece (w N₁) T N₁ r))
      (stepEvoY (TY N₂) T N₂ r s y))
  let h₁ : ℝ → ℝ := fun r ↦ ‖steklovStepFun v T N₂ r - v r‖
  let h₂ : ℝ → ℝ := fun r ↦ ‖steklovStepFun v T N₁ r - v r‖
  let h : ℝ → ℝ := fun r ↦ C * (h₁ r + h₂ r)
  have hh₁ : IntegrableOn h₁ (Set.Ioc 0 T) volume :=
    ((integrableOn_steklovStepFun_Ioc v T hN₂_pos).sub hv_Ioc).norm
  have hh₂ : IntegrableOn h₂ (Set.Ioc 0 T) volume :=
    ((integrableOn_steklovStepFun_Ioc v T hN₁_pos).sub hv_Ioc).norm
  have hh_Ioc : IntegrableOn h (Set.Ioc 0 T) volume := (hh₁.add hh₂).const_mul C
  have hsub : Set.Ioc s t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc hs ht
  have hpt : ∀ r ∈ Set.Ioc s t, ‖g r‖ ≤ h r := fun r hr ↦ by
    have hr0 : 0 ≤ r := hs.trans hr.1.le
    have hrT : r ∈ Set.Ioc 0 T := hsub hr
    have h_evoX : ‖stepEvoX (TX N₁) T N₁ t r‖ ≤ Real.exp (d.ω * T) :=
      (norm_stepEvoX_le (TX N₁) T
        (fun j _ τ ↦ norm_steklovStepSemigroupX_le hι_inj d hT hv_ball hv_cont N₁ j τ)
        hN₁_pos hr0 hr.2 ht).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.1]) d.ω_nonneg))
    have h_evoY : ‖stepEvoY (TY N₂) T N₂ r s y‖ ≤ K_Y := by
      have hS_y : ‖S (stepEvoY (TY N₂) T N₂ r s y)‖ ≤
          Real.exp ((d.ω + d.boundB) * T) * ‖S y‖ :=
        (norm_S_stepEvoY_apply_le S (TY N₂) T
          (fun j _ τ z ↦ norm_S_steklovStepSemigroupY_apply_le hι_inj d hT hv_ball hv_cont N₂ j τ z)
          hN₂_pos hs hr.1.le (hr.2.trans ht) y).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (by linarith [hr.2]) (add_nonneg d.ω_nonneg d.boundB_nonneg))) (norm_nonneg _))
      exact (show ‖stepEvoY (TY N₂) T N₂ r s y‖ = ‖S.symm (S (stepEvoY (TY N₂) T N₂ r s y))‖ by
          rw [S.symm_apply_apply]).trans_le (((S.symm : X →L[ℝ] Y).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hS_y (norm_nonneg _)).trans_eq (by dsimp [K_Y]; ring)))
    have h_AY : ‖A_Y (stepPiece (w N₂) T N₂ r) - A_Y (stepPiece (w N₁) T N₁ r)‖ ≤
        d.C₁ * ‖ι‖ * (h₁ r + h₂ r) := by
      have hball : ∀ N, ‖S (stepPiece (w N) T N r)‖ ≤ R_S := fun N ↦ by
        rw [stepPiece_apply]; exact norm_S_steklovStepVal_branch_le hι_inj d hT hv_ball hv_cont N _
      have h12_eq : ι (stepPiece (w N₂) T N₂ r) - ι (stepPiece (w N₁) T N₁ r) =
          ι (steklovStepFun v T N₂ r - steklovStepFun v T N₁ r) := by
        rw [stepPiece_steklovStepVal_eq v hN₁_pos hrT,
          stepPiece_steklovStepVal_eq v hN₂_pos hrT, ← map_sub]
      have htri : ‖steklovStepFun v T N₂ r - steklovStepFun v T N₁ r‖ ≤ h₁ r + h₂ r := by
        simpa only [h₁, h₂, sub_sub_sub_cancel_right] using
          norm_sub_le (steklovStepFun v T N₂ r - v r) (steklovStepFun v T N₁ r - v r)
      exact (((d.A_Y_lipschitz _ _ (hball N₂) (hball N₁)).trans_eq (congrArg (d.C₁ * ‖·‖)
        h12_eq)).trans (mul_le_mul_of_nonneg_left ((ι.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left htri (norm_nonneg _))) d.C₁_nonneg)).trans_eq (by ring)
    have hg_le : ‖g r‖ ≤
        ‖stepEvoX (TX N₁) T N₁ t r‖ * (‖A_Y (stepPiece (w N₂) T N₂ r) -
          A_Y (stepPiece (w N₁) T N₁ r)‖ * ‖stepEvoY (TY N₂) T N₂ r s y‖) :=
      ((stepEvoX (TX N₁) T N₁ t r).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((A_Y (stepPiece (w N₂) T N₂ r) - A_Y (stepPiece (w N₁) T N₁ r)).le_opNorm _)
        (norm_nonneg _))
    exact hg_le.trans ((mul_le_mul h_evoX (mul_le_mul h_AY h_evoY (norm_nonneg _) (by
      have := d.C₁_nonneg; positivity)) (by positivity) (Real.exp_nonneg _)).trans_eq
      (by dsimp [h, C]; ring))
  have hg_int : IntegrableOn g (Set.Ioc s t) volume :=
    (hh_Ioc.mono_set hsub).mono' (aestronglyMeasurable_twoGridIntegrand (w N₁) (w N₂)
      (TX N₁) (TY N₂) N₁ N₂ hN₁_pos hN₂_pos t s y)
      (ae_restrict_mem measurableSet_Ioc |>.mono fun r hr ↦ hpt r hr)
  have hI_le : ∫ r in Set.Ioc s t, ‖g r‖ ≤ ∫ r in Set.Ioc 0 T, h r :=
    (setIntegral_mono_on hg_int.norm (hh_Ioc.mono_set hsub) measurableSet_Ioc hpt).trans
      (setIntegral_mono_set hh_Ioc
        (Eventually.of_forall fun _ ↦ mul_nonneg hC_nn (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        (Filter.EventuallySubset.of_subset hsub))
  have hh_int_eq : ∫ r in Set.Ioc 0 T, h r =
      C * (∫ r in Set.Ioc 0 T, h₁ r) + C * (∫ r in Set.Ioc 0 T, h₂ r) := by
    dsimp [h]; rw [integral_const_mul, integral_add hh₁ hh₂, mul_add]
  have h_bound : ∀ {N}, M₀ ≤ N → C * ∫ r in Set.Ioc 0 T, ‖steklovStepFun v T N r - v r‖ < ε / 2 :=
    fun {N} hMN ↦ by
      have hM := hM₀ N hMN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by linarith)
        (integral_nonneg fun _ ↦ norm_nonneg _))] at hM
      exact (mul_le_mul_of_nonneg_right (by linarith)
        (integral_nonneg fun _ ↦ norm_nonneg _)).trans_lt hM
  have hN₁_bound := h_bound (le_trans (le_max_left M₀ 1) hN₁)
  have hN₂_bound := h_bound (le_trans (le_max_left M₀ 1) hN₂)
  rw [dist_eq_norm, hdiff]
  exact ((norm_integral_le_integral_norm g).trans hI_le).trans_lt (by linarith [hh_int_eq])

/-- Uniform Cauchy property on `{(t, s) | 0 ≤ s ∧ s ≤ t ∧ t ≤ T}` of the Steklov step
evolution operators on `X` for every `x : X`. -/
theorem uniformCauchySeqOn_stepEvoX_steklov (hι_dense : Dense (Set.range ι)) (x : X) :
    UniformCauchySeqOn
      (fun N (p : ℝ × ℝ) ↦
        stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N p.1 p.2 x)
      Filter.atTop {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} := by
  rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
  let M : ℝ := Real.exp (d.ω * T)
  have hM : 0 < M := Real.exp_pos _
  obtain ⟨y, hy⟩ := Metric.mem_closure_range_iff.mp
    ((hι_dense.closure_eq ▸ trivial : x ∈ closure (Set.range ι))) (ε / (3 * M)) (by positivity)
  obtain ⟨M₀, hM₀⟩ := Metric.uniformCauchySeqOn_iff.mp
    (uniformCauchySeqOn_stepEvoX_steklov_iota hι_inj d hT hv_ball hv_cont y) (ε / 3) (by positivity)
  let TX := steklovStepSemigroupX hι_inj d hT hv_ball hv_cont
  refine ⟨max M₀ 1, fun N₁ hN₁ N₂ hN₂ p hp ↦ ?_⟩
  have hN₁_pos : 0 < N₁ := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right M₀ 1) hN₁)
  have hN₂_pos : 0 < N₂ := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right M₀ 1) hN₂)
  have h_mid := hM₀ N₁ (le_trans (le_max_left M₀ 1) hN₁) N₂ (le_trans (le_max_left M₀ 1) hN₂) p hp
  have hy_norm : ‖x - ι y‖ < ε / (3 * M) := by simpa only [dist_eq_norm, norm_sub_rev] using hy
  have h_rem : ∀ N, 0 < N → ∀ z : X, ‖z‖ < ε / (3 * M) →
      ‖stepEvoX (TX N) T N p.1 p.2 z‖ < ε / 3 := fun N hN z hz ↦ by
    have h_op : ‖stepEvoX (TX N) T N p.1 p.2‖ ≤ M :=
      (norm_stepEvoX_le (TX N) T
        (fun j _ τ ↦ norm_steklovStepSemigroupX_le hι_inj d hT hv_ball hv_cont N j τ)
        hN hp.1 hp.2.1 hp.2.2).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hp.1, hp.2.2]) d.ω_nonneg))
    exact (((stepEvoX (TX N) T N p.1 p.2).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right h_op (norm_nonneg z))).trans_lt
      ((mul_lt_mul_of_pos_left hz hM).trans_eq (by field_simp [hM.ne']))
  have h1 := h_rem N₁ hN₁_pos (x - ι y) hy_norm
  have h2 := h_rem N₂ hN₂_pos (ι y - x) (by simpa only [norm_sub_rev] using hy_norm)
  rw [dist_eq_norm] at h_mid ⊢
  have hsplit : stepEvoX (TX N₁) T N₁ p.1 p.2 x - stepEvoX (TX N₂) T N₂ p.1 p.2 x =
      stepEvoX (TX N₁) T N₁ p.1 p.2 (x - ι y) +
        (stepEvoX (TX N₁) T N₁ p.1 p.2 (ι y) - stepEvoX (TX N₂) T N₂ p.1 p.2 (ι y)) +
        stepEvoX (TX N₂) T N₂ p.1 p.2 (ι y - x) := by simp only [map_sub]; abel
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

end UniformCauchy

/-! ### 2. Strong-limit nonautonomous `X`-evolution family `katoLinearEvoX` -/

private lemma aestronglyMeasurable_strongCont_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K : Set ℝ} (hK : MeasurableSet K) (L : ℝ → X →L[ℝ] X)
    (hL : ∀ x : X, ContinuousOn (fun r ↦ L r x) K) {w : ℝ → X}
    (hw : AEStronglyMeasurable w (volume.restrict K)) :
    AEStronglyMeasurable (fun r ↦ L r (w r)) (volume.restrict K) := by
  let μ := volume.restrict K
  let w' := hw.mk w
  have hs_asm : ∀ s : SimpleFunc ℝ X, AEStronglyMeasurable (fun r ↦ L r (s r)) μ := fun s ↦ by
    let g : X → ℝ → X := fun c ↦ (s ⁻¹' {c}).indicator (fun r ↦ L r c)
    have hsum : AEStronglyMeasurable (∑ c ∈ s.range, g c) μ :=
      Finset.sum_induction g (fun f ↦ AEStronglyMeasurable f μ)
        (fun _ _ ha hb ↦ ha.add hb) aestronglyMeasurable_zero fun c _ ↦
        ((hL c).aestronglyMeasurable hK).indicator (s.measurableSet_fiber c)
    refine hsum.congr (Eventually.of_forall fun r ↦ ?_)
    simp only [Finset.sum_apply, g]
    rw [Finset.sum_eq_single (s r)]
    · simp
    · intro c _ hc; simp [hc.symm]
    · intro hnot; exact absurd (s.mem_range_self r) hnot
  have hlim_ae : AEStronglyMeasurable (fun r ↦ L r (w' r)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hs_asm (hw.stronglyMeasurable_mk.approx n))
      (Eventually.of_forall fun r ↦
        ((L r).continuous.tendsto _).comp (hw.stronglyMeasurable_mk.tendsto_approx r))
  exact hlim_ae.congr (hw.ae_eq_mk.mono fun r hr ↦ by dsimp only; rw [hr])

section LinearEvoX

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (Set.range ι))
  {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X}
  {f : Y → Y} {R_S : ℝ} (d : KatoBallBounds ι S A A_Y B f R_S) {T : ℝ} (hT : 0 < T)
  {v : ℝ → Y} (hv_ball : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S)
  (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))

include hι_inj hι_dense d hT hv_ball hv_cont

private lemma tendsto_stepEvoX_steklov_limUnder {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (x : X) :
    Tendsto (fun N : ℕ ↦
      stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N t s x) atTop
      (𝓝 (limUnder Filter.atTop (fun N : ℕ ↦
        stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N t s x))) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    ((uniformCauchySeqOn_stepEvoX_steklov hι_inj d hT hv_ball hv_cont hι_dense x).cauchySeq
      (x := (t, s)) ⟨hs, hst, ht⟩)
  rwa [hL.limUnder_eq]

/-- Strong-limit nonautonomous linear evolution operator family on `X` associated with `v` on
`0 ≤ s ≤ t ≤ T` (extended by `1` outside). -/
def katoLinearEvoX (t s : ℝ) : X →L[ℝ] X :=
  if h : 0 ≤ s ∧ s ≤ t ∧ t ≤ T then
    let lim := fun x ↦ tendsto_stepEvoX_steklov_limUnder hι_inj hι_dense d hT hv_ball hv_cont
      h.1 h.2.1 h.2.2 x
    LinearMap.mkContinuous
      { toFun := fun x ↦ limUnder Filter.atTop (fun N : ℕ ↦
          stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N t s x)
        map_add' := fun x₁ x₂ ↦ tendsto_nhds_unique ((lim (x₁ + x₂)).congr fun N ↦
          (stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N t s).map_add x₁ x₂)
          ((lim x₁).add (lim x₂))
        map_smul' := fun c x ↦ by
          have hc := (lim (c • x)).congr fun N ↦
            (stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N t s).map_smul c x
          simpa only [RingHom.id_apply] using tendsto_nhds_unique hc ((lim x).const_smul c) }
      (Real.exp (d.ω * (t - s)))
      (fun x ↦ le_of_tendsto (lim x).norm ((eventually_ge_atTop 1).mono fun N hN ↦
        ((stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N t s).le_opNorm
          x).trans (mul_le_mul_of_nonneg_right
            (norm_stepEvoX_le (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T
              (fun j _ τ ↦ norm_steklovStepSemigroupX_le hι_inj d hT hv_ball hv_cont N j τ)
              hN h.1 h.2.1 h.2.2) (norm_nonneg x))))
  else 1

/-- Pointwise convergence of the Steklov step evolution operators to `katoLinearEvoX` on
`0 ≤ s ≤ t ≤ T`. -/
theorem tendsto_stepEvoX_katoLinearEvoX_apply {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (x : X) :
    Tendsto
      (fun N : ℕ ↦ stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N t s x)
      Filter.atTop (𝓝 (katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s x)) := by
  rw [katoLinearEvoX]
  simp only [hs, hst, ht, and_self, ↓reduceDIte, LinearMap.mkContinuous_apply]
  exact tendsto_stepEvoX_steklov_limUnder hι_inj hι_dense d hT hv_ball hv_cont hs hst ht x

/-- Uniform convergence of the Steklov step evolution operators to `katoLinearEvoX` on
`{p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}` for every `x : X`. -/
theorem tendstoUniformlyOn_stepEvoX_katoLinearEvoX (x : X) :
    TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦
        stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N p.1 p.2 x)
      (fun p : ℝ × ℝ ↦ katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.1 p.2 x)
      Filter.atTop {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} :=
  (uniformCauchySeqOn_stepEvoX_steklov hι_inj d hT hv_ball hv_cont
    hι_dense x).tendstoUniformlyOn_of_tendsto fun _ hp ↦
      tendsto_stepEvoX_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont hp.1 hp.2.1 hp.2.2
        x

/-- Identity property `katoLinearEvoX ... s s = 1` at equal times. -/
theorem katoLinearEvoX_self (s : ℝ) :
    katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont s s = 1 := by
  by_cases hs : 0 ≤ s ∧ s ≤ s ∧ s ≤ T
  · ext x
    have hlim := tendsto_stepEvoX_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont
      hs.1 hs.2.1 hs.2.2 x
    simp_rw [stepEvoX_self_apply] at hlim
    simpa only [one_apply_eq_self] using tendsto_nhds_unique hlim tendsto_const_nhds
  · rw [katoLinearEvoX, dite_eq_right_iff.mpr fun h ↦ absurd h hs]

/-- Pointwise identity property `katoLinearEvoX ... s s x = x` at equal times. -/
@[simp] theorem katoLinearEvoX_self_apply (s : ℝ) (x : X) :
    katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont s s x = x := by
  rw [katoLinearEvoX_self]; rfl

/-- When `t ≤ s`, `katoLinearEvoX ... t s = 1`. -/
theorem katoLinearEvoX_of_le {t s : ℝ} (hts : t ≤ s) :
    katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s = 1 := by
  rcases hts.eq_or_lt with rfl | hlt
  · exact katoLinearEvoX_self hι_inj hι_dense d hT hv_ball hv_cont t
  · rw [katoLinearEvoX, dite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (not_le_of_gt hlt)]

/-- Pointwise cocycle composition law for `katoLinearEvoX` on `0 ≤ s ≤ r ≤ t ≤ T`. -/
theorem katoLinearEvoX_comp_apply {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t)
    (ht : t ≤ T) (x : X) :
    katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t r
      (katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont r s x) =
      katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s x := by
  let TX := steklovStepSemigroupX hι_inj d hT hv_ball hv_cont
  let U := katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont
  have hr0 : 0 ≤ r := hs.trans hsr
  have h1 := tendsto_stepEvoX_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont hs hsr
    (hrt.trans ht) x
  have h2 : Tendsto (fun N : ℕ ↦ stepEvoX (TX N) T N t r (U r s x)) atTop (𝓝 (U t r (U r s x))) :=
    tendsto_stepEvoX_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont hr0 hrt ht (U r s x)
  have h3 := tendsto_stepEvoX_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont hs
    (hsr.trans hrt) ht x
  have h_diff_norm : Tendsto (fun N : ℕ ↦
      ‖stepEvoX (TX N) T N t r (stepEvoX (TX N) T N r s x) - stepEvoX (TX N) T N t r (U r s x)‖)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_sub_nhds_zero_iff.mpr h1)).const_mul (Real.exp (d.ω * T)))
    rw [← map_sub]
    have hnorm := norm_stepEvoX_le (TX N) T
      (fun j _ τ ↦ norm_steklovStepSemigroupX_le hι_inj d hT hv_ball hv_cont N j τ)
      hN hr0 hrt ht
    exact ((stepEvoX (TX N) T N t r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hnorm.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith) d.ω_nonneg))) (norm_nonneg _))
  have h_comp_lim : Tendsto (fun N : ℕ ↦ stepEvoX (TX N) T N t s x)
      atTop (𝓝 (U t r (U r s x))) := by
    simpa only [zero_add] using
      ((tendsto_zero_iff_norm_tendsto_zero.mpr h_diff_norm).add h2).congr fun N ↦ by
        rw [sub_add_cancel, stepEvoX_comp_apply (TX N) hT.le N hsr hrt x]
  exact tendsto_nhds_unique h_comp_lim h3

/-- Cocycle composition law for `katoLinearEvoX` on `0 ≤ s ≤ r ≤ t ≤ T`. -/
theorem katoLinearEvoX_comp {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (ht : t ≤ T) :
    katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t r ∘L
        katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont r s =
      katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s :=
  ContinuousLinearMap.ext fun x ↦
    katoLinearEvoX_comp_apply hι_inj hι_dense d hT hv_ball hv_cont hs hsr hrt ht x

/-- Exponential operator-norm bound for `katoLinearEvoX` on `0 ≤ s ≤ t ≤ T`. -/
theorem norm_katoLinearEvoX_le {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t s‖ ≤ Real.exp (d.ω * (t - s)) := by
  rw [katoLinearEvoX]; simp only [hs, hst, ht, and_self, ↓reduceDIte]
  exact LinearMap.mkContinuous_norm_le _ (Real.exp_nonneg _) _

/-- Joint strong continuity of `(t, s) ↦ katoLinearEvoX ... t s x` on
`{p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}`. -/
theorem continuousOn_katoLinearEvoX_apply (x : X) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont p.1 p.2 x)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} :=
  (tendstoUniformlyOn_stepEvoX_katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont x).continuousOn
    (Eventually.frequently (Eventually.of_forall fun N ↦
      continuousOn_stepEvoX_apply (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N x))

/-- Uniform `L¹((0, t]; X)` convergence of `stepEvoX ... T N t · (z ·)` to
`katoLinearEvoX ... t · (z ·)` across all `t ∈ [0, T]` for any `z : ℝ → X` integrable on
`Set.Ioc 0 T`. -/
theorem tendsto_integral_norm_stepEvoX_sub_katoLinearEvoX {z : ℝ → X}
    (hz : IntegrableOn z (Set.Ioc 0 T) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      ∫ r in Set.Ioc 0 t,
        ‖stepEvoX (steklovStepSemigroupX hι_inj d hT hv_ball hv_cont N) T N t r (z r) -
          katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont t r (z r)‖ < ε := by
  let TX := steklovStepSemigroupX hι_inj d hT hv_ball hv_cont
  let U := katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont
  let M : ℝ := Real.exp (d.ω * T)
  have hM : 0 < M := Real.exp_pos _
  have hδ_pos : 0 < ε / (6 * M) := by positivity
  obtain ⟨g, hg_eLp, hg_memLp⟩ := (memLp_one_iff_integrable.mpr hz).exists_simpleFunc_eLpNorm_sub_lt
    (by simp) (ENNReal.ofReal_ne_zero_iff.mpr hδ_pos)
  have hsub_int : IntegrableOn (z - ⇑g) (Set.Ioc 0 T) volume :=
    hz.sub (memLp_one_iff_integrable.mp hg_memLp)
  have hsub_norm_lt : ∫ r in Set.Ioc 0 T, ‖z r - g r‖ < ε / (6 * M) := by
    have hl := eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hsub_int] at hl
    rw [hl] at hg_eLp; exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hg_eLp
  have h_fin_unif : ∀ᶠ N in Filter.atTop, ∀ c ∈ g.range,
      ∀ p ∈ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T},
        ‖stepEvoX (TX N) T N p.1 p.2 c - U p.1 p.2 c‖ < ε / (3 * T) := by
    rw [eventually_all_finset]; intro c _
    exact (Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_stepEvoX_katoLinearEvoX hι_inj hι_dense d hT hv_ball hv_cont c)
      (ε / (3 * T)) (by positivity)).mono fun N hN p hp ↦ by
        simpa only [dist_eq_norm, norm_sub_rev] using hN p hp
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp h_fin_unif
  refine ⟨max M₀ 1, fun N hN t ht ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right M₀ 1) hN)
  have hN_M₀ : M₀ ≤ N := le_trans (le_max_left M₀ 1) hN
  have h_sub_Ioc : Set.Ioc 0 t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc le_rfl ht.2
  have hz_t : IntegrableOn z (Set.Ioc 0 t) volume := hz.mono_set h_sub_Ioc
  have hsub_t : IntegrableOn (fun r ↦ z r - g r) (Set.Ioc 0 t) volume :=
    hsub_int.mono_set h_sub_Ioc
  have h_lhs_asm : AEStronglyMeasurable (fun r ↦
      stepEvoX (TX N) T N t r (z r) - U t r (z r)) (volume.restrict (Set.Ioc 0 t)) :=
    (aestronglyMeasurable_strongCont_apply measurableSet_Ioc (fun r ↦ stepEvoX (TX N) T N t r)
      (fun x ↦ (continuousOn_stepEvoX_apply (TX N) T N x).comp
        (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨hr.1.le, hr.2, ht.2⟩)
      hz_t.aestronglyMeasurable).sub
      (aestronglyMeasurable_strongCont_apply measurableSet_Ioc (fun r ↦ U t r)
        (fun x ↦ (continuousOn_katoLinearEvoX_apply hι_inj hι_dense d hT hv_ball hv_cont x).comp
          (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨hr.1.le, hr.2, ht.2⟩)
        hz_t.aestronglyMeasurable)
  have h_op_bound : ∀ r ∈ Set.Ioc 0 t, ‖stepEvoX (TX N) T N t r - U t r‖ ≤ 2 * M := fun r hr ↦ by
    have h1 : ‖stepEvoX (TX N) T N t r‖ ≤ M := (norm_stepEvoX_le (TX N) T
      (fun j _ τ ↦ norm_steklovStepSemigroupX_le hι_inj d hT hv_ball hv_cont N j τ)
      hN_pos hr.1.le hr.2 ht.2).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.1, ht.2]) d.ω_nonneg))
    have h2 : ‖U t r‖ ≤ M := (norm_katoLinearEvoX_le hι_inj hι_dense d hT hv_ball hv_cont
      hr.1.le hr.2 ht.2).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.1, ht.2]) d.ω_nonneg))
    exact (norm_sub_le _ _).trans (by linarith)
  have h_lhs_int : IntegrableOn
      (fun r ↦ ‖stepEvoX (TX N) T N t r (z r) - U t r (z r)‖) (Set.Ioc 0 t) volume :=
    (hz_t.norm.const_mul (2 * M)).mono' h_lhs_asm.norm
      (ae_restrict_mem measurableSet_Ioc |>.mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), ← sub_apply]
        exact ((stepEvoX (TX N) T N t r - U t r).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (h_op_bound r hr) (norm_nonneg _)))
  let rhs : ℝ → ℝ := fun r ↦ 2 * M * ‖z r - g r‖ + ε / (3 * T)
  have hrhs_int : IntegrableOn rhs (Set.Ioc 0 t) volume :=
    (hsub_t.norm.const_mul (2 * M)).add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hpt : ∀ r ∈ Set.Ioc 0 t,
      ‖stepEvoX (TX N) T N t r (z r) - U t r (z r)‖ ≤ rhs r := fun r hr ↦ by
    have heq : stepEvoX (TX N) T N t r (z r) - U t r (z r) =
        (stepEvoX (TX N) T N t r - U t r) (z r - g r) +
          (stepEvoX (TX N) T N t r (g r) - U t r (g r)) := by simp only [sub_apply, map_sub]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (((stepEvoX (TX N) T N t r - U t r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h_op_bound r hr) (norm_nonneg _)))
      (hM₀ N hN_M₀ (g r) (g.mem_range_self r) (t, r) ⟨hr.1.le, hr.2, ht.2⟩).le)
  have h_mono := setIntegral_mono_on h_lhs_int hrhs_int measurableSet_Ioc hpt
  have hrhs_eval : ∫ r in Set.Ioc 0 t, rhs r =
      2 * M * (∫ r in Set.Ioc 0 t, ‖z r - g r‖) + volume.real (Set.Ioc 0 t) * (ε / (3 * T)) := by
    dsimp [rhs]; rw [integral_add (hsub_t.norm.const_mul (2 * M))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      integral_const_mul, setIntegral_const, smul_eq_mul]
  have hterm1 : 2 * M * ∫ r in Set.Ioc 0 t, ‖z r - g r‖ < ε / 3 :=
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hsub_int.norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.EventuallySubset.of_subset h_sub_Ioc))
      (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_left hsub_norm_lt (by positivity)).trans_eq
        (by field_simp [hM.ne']; norm_num))
  have hterm2 : volume.real (Set.Ioc 0 t) * (ε / (3 * T)) ≤ ε / 3 := by
    rw [Real.volume_real_Ioc_of_le ht.1, sub_zero]
    exact (mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans_eq (by field_simp [hT.ne'])
  linarith [h_mono, hrhs_eval, hterm1, hterm2]
end LinearEvoX
end PaperLib.QuasilinearEvolution
end
