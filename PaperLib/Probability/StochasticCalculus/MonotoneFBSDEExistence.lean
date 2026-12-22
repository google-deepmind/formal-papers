module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.MonotoneFBSDEContinuation
public import PaperLib.Probability.StochasticCalculus.MonotoneFBSDEIteration
public import PaperLib.Probability.StochasticCalculus.VectorItoCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LinearBSDEExt
import PaperLib.Probability.StochasticCalculus.MonotoneFBSDE
import PaperLib.Probability.StochasticCalculus.MultiIto
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Existence for Coupled Monotone FBSDEs via Continuation

This module concludes the Peng--Wu method of continuation by iterating the contraction induction
step `ProbabilityTheory.hasMonotoneContinuation_step` from the `α = 0` base case
`ProbabilityTheory.hasMonotoneContinuation_zero` up to `α = 1`, yielding global strong $L^2$
existence on any finite horizon $[0, T]$ for coupled Lipschitz monotone FBSDEs driven by a finite
family of independent continuous filtered Brownian motions
`hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` with
`ℱ T ≤ (Filtration.natural ...).nullAugment P T` under both monotonicity sign conventions
$s \in \{1, -1\}$.

## Main declarations

* `ProbabilityTheory.exists_monotoneFBSDESolution`: global strong $L^2$ existence for coupled
  Lipschitz monotone FBSDEs under $s = 1$ or $s = -1$.
* `ProbabilityTheory.exists_monotoneFBSDESolution_multiWienerSpace`: concrete domain-authentic
  nonlinear coupled witness on `piGluedWienerProcess (Fin 2)` with `Nontrivial` path space.
* `ProbabilityTheory.exists_nonunique_zeroMono_FBSDESolution`: sharpness counterexample with
  monotonicity constant $\beta_2 = 0$ admitting distinct solutions on $[0, 1]$.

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

/-! ### 1. Global Strong Existence (`α = 1`) -/

section GlobalExistence

/-- **Global strong $L^2$ existence for coupled monotone FBSDEs** on $[0, T]$ under either
monotonicity sign convention $s \in \{1, -1\}$, proved by iterating the Peng--Wu continuation
step `hasMonotoneContinuation_step` from `α = 0` (`hasMonotoneContinuation_zero`) to `α = 1`. -/
theorem exists_monotoneFBSDESolution {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : ι) ↦ B j t ω))
    (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {s β₁ β₂ : ℝ} (hs : s = 1 ∨ s = -1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_pred : ∀ w : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))), ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (b t ω w).ofLp i else 0))
    (hσ_pred : ∀ w : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))), ∀ i : n, ∀ j : ι,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (σ t ω w).ofLp (i, j) else 0))
    (hf_pred : ∀ w : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))), ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (f t ω w).ofLp i else 0))
    (hb_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (b t ω 0).ofLp i else 0))
    (hσ_zero : ∀ i : n, ∀ j : ι,
      BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (σ t ω 0).ofLp (i, j) else 0))
    (hf_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (f t ω 0).ofLp i else 0))
    (hA_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      ‖WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
        WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w'))‖ ≤ β₁ * ‖w - w'‖)
    (hA_mono : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      β₂ * ‖w - w'‖ ^ 2 ≤ s * ⟪WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
        WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w')), w - w'⟫_ℝ)
    (hg_sm : ∀ x : EuclideanSpace ℝ n, StronglyMeasurable[ℱ T] (fun ω ↦ g ω x))
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 P)
    (hg_lip : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n, ‖g ω x - g ω x'‖ ≤ β₁ * ‖x - x'‖)
    (hg_mono : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n,
      β₂ * ‖x - x'‖ ^ 2 ≤ -s * ⟪g ω x - g ω x', x - x'⟫_ℝ)
    {a : Ω → EuclideanSpace ℝ n} (ha_sm : StronglyMeasurable[ℱ 0] a) (ha_lp : MemLp a 2 P) :
    ∃ (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)),
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X a
        (fun t ω ↦ if t ≤ T then b t ω
          (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) else 0)
        (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦
          (σ t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))).ofLp (i, j)) else 0) ∧
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
        (fun t ω ↦ if t ≤ T then -f t ω
          (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) else 0)
        (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0) ∧
      (Y T =ᵐ[P] fun ω ↦ g ω (X T ω)) ∧
      (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) ∧
      (∀ t ω, T < t → Z t ω = 0) := by
  have := hB.isProbabilityMeasure
  let δ₀ : ℝ := min 1 β₂ / (2 * (β₁ + 1))
  have hδ₀_pos : 0 < δ₀ := div_pos (lt_min zero_lt_one hβ₂) (by positivity)
  let N : ℕ := Nat.ceil (1 / δ₀)
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (one_div_pos.mpr hδ₀_pos)
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_ge : 1 / δ₀ ≤ (N : ℝ) := Nat.le_ceil _
  let δ : ℝ := 1 / (N : ℝ)
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ δ₀ := (one_div_le hN_cast_pos hδ₀_pos).mpr hN_ge
  have hstep : ∀ k : ℕ, k ≤ N → HasMonotoneContinuation hB T s b σ f g a ((k : ℝ) * δ) := by
    intro k
    induction k with
    | zero =>
      intro _; simpa only [Nat.cast_zero, zero_mul] using
        hasMonotoneContinuation_zero hB hc hmeas T hnat hs b σ f g ha_sm ha_lp
    | succ m ih =>
      intro hm
      have hα_nn : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg m) hδ_nn
      have hαδ_le : (m : ℝ) * δ + δ ≤ 1 := by
        have hsum : (m : ℝ) * δ + δ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring
        rw [hsum]
        calc ((m + 1 : ℕ) : ℝ) * δ ≤ (N : ℝ) * (1 / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hδ_nn
          _ = 1 := mul_one_div_cancel hN_cast_pos.ne'
      have hprev := ih (Nat.le_of_succ_le hm)
      have hnext := hasMonotoneContinuation_step hB hc hmeas T hnat hs hβ₁ hβ₂
        hb_pred hσ_pred hf_pred hb_zero hσ_zero hf_zero hA_lip hA_mono
        hg_sm hg_zero hg_lip hg_mono a ha_sm ha_lp hα_nn hδ_nn hαδ_le hδ_le hprev
      rwa [show ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ by push_cast; ring]
  have hcont1 : HasMonotoneContinuation hB T s b σ f g a 1 := by
    have hN1 : (N : ℝ) * δ = 1 := mul_one_div_cancel hN_cast_pos.ne'
    simpa only [hN1] using hstep N le_rfl
  rw [hasMonotoneContinuation_iff] at hcont1
  have hbi0 : ∀ i : n, BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := fun _ ↦
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  obtain ⟨X, Y, Z, hX, hY, hYT, hZ_bi, hZ_gt⟩ := hcont1 0 0 0 0
    (fun i ↦ hbi0 i) (fun i _ ↦ hbi0 i) (fun i ↦ hbi0 i) stronglyMeasurable_zero MemLp.zero
  have hX_simp : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X a
      (fun t ω ↦ if t ≤ T then b t ω
        (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦
        (σ t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))).ofLp (i, j)) else 0) := by
    simpa only [sub_self, zero_smul, one_smul, zero_add, Pi.zero_apply, add_zero] using hX
  have hY_simp : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y
      (Y 0)
      (fun t ω ↦ if t ≤ T then -f t ω
        (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0) := by
    simpa only [sub_self, zero_smul, one_smul, zero_add, Pi.zero_apply, sub_zero] using hY
  have hYT_simp : Y T =ᵐ[P] fun ω ↦ g ω (X T ω) := by
    simpa only [sub_self, zero_smul, one_smul, zero_add, Pi.zero_apply, add_zero] using hYT
  exact ⟨X, Y, Z, hX_simp, hY_simp, hYT_simp, hZ_bi, hZ_gt⟩

end GlobalExistence

/-! ### 2. Domain-Authentic Nonlinear Witness and Sharpness Counterexample -/

section Witnesses

private abbrev DualVec (n ι : Type*) :=
  WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))

private abbrev PhaseVec (n ι : Type*) :=
  WithLp 2 (EuclideanSpace ℝ n × DualVec n ι)

private abbrev mkPhaseVec {n ι : Type*} (x y : EuclideanSpace ℝ n)
    (z : EuclideanSpace ℝ (n × ι)) : PhaseVec n ι :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (y, z))

private abbrev pvX {n ι : Type*} (w : PhaseVec n ι) : EuclideanSpace ℝ n := (WithLp.ofLp w).1

private abbrev pvY {n ι : Type*} (w : PhaseVec n ι) : EuclideanSpace ℝ n :=
  (WithLp.ofLp (WithLp.ofLp w).2).1

private abbrev pvZ {n ι : Type*} (w : PhaseVec n ι) : EuclideanSpace ℝ (n × ι) :=
  (WithLp.ofLp (WithLp.ofLp w).2).2

private lemma inner_mkPhaseVec {n ι : Type*} [Fintype n] [Fintype ι]
    (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ n) (z₁ z₂ : EuclideanSpace ℝ (n × ι)) :
    ⟪mkPhaseVec x₁ y₁ z₁, mkPhaseVec x₂ y₂ z₂⟫_ℝ =
      ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ := by
  change ⟪x₁, x₂⟫_ℝ + (⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ) = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ
  ring

private lemma norm_sq_mkPhaseVec {n ι : Type*} [Fintype n] [Fintype ι]
    (x y : EuclideanSpace ℝ n) (z : EuclideanSpace ℝ (n × ι)) :
    ‖mkPhaseVec x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkPhaseVec, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma coord_sq_le_norm_sq {m : Type*} [Fintype m] (v : EuclideanSpace ℝ m) (i : m) :
    (v.ofLp i) ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : (v.ofLp i) ^ 2 = ‖v.ofLp i‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [h1]
  exact Finset.single_le_sum (f := fun j : m ↦ ‖v.ofLp j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ s in Set.Ioc a b, φ (s : ℝ) ∂nnvolume = ∫ r in (a : ℝ)..(b : ℝ), φ r := by
  have h1 : ∫ r in Set.Ioc (a : ℝ) (b : ℝ), φ r =
      ∫ r in Set.Ioc (a : ℝ) (b : ℝ), φ r ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (a : ℝ) (b : ℝ)) ↦
        a.coe_nonneg.trans hr.1.le]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) = Set.Ioc a b := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab), h1,
    setIntegral_map measurableSet_Ioc hφ.aestronglyMeasurable NNReal.continuous_coe.aemeasurable,
    hpre]

private lemma isVectorMultiItoProcess_det_zero_diff {Ω ι n : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (x_det a_det : ℝ≥0 → EuclideanSpace ℝ n)
    (hx_cont : ∀ i : n, Continuous (fun t : ℝ≥0 ↦ (x_det t).ofLp i))
    (ha_meas : ∀ i : n, Measurable (fun t : ℝ≥0 ↦ (a_det t).ofLp i))
    (ha_bdd : ∀ S : ℝ≥0, ∀ i : n, ∃ M : ℝ, ∀ t ≤ S, |(a_det t).ofLp i| ≤ M)
    (hx_int : ∀ i : n, ∀ t : ℝ≥0,
      (x_det t).ofLp i = (x_det 0).ofLp i + ∫ s in Set.Ioc 0 t, (a_det s).ofLp i ∂nnvolume) :
    IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (fun t _ ↦ x_det t) (fun _ ↦ x_det 0) (fun t _ ↦ a_det t) 0 := fun i ↦ by
  rw [isMultiItoProcess_iff]
  have ha_bi : BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ (a_det t).ofLp i) :=
    brownianIntegrable_fst (ha_meas i) fun S ↦ by
      obtain ⟨M, hM⟩ := ha_bdd S i
      refine (memLp_const M).mono (ha_meas i).aestronglyMeasurable ?_
      filter_upwards [ae_mem_Ioc_timeMeasure S] with t ht
      rw [Real.norm_eq_abs]
      exact (hM t ht.2).trans (le_abs_self M)
  have hb0_bi : BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  refine ⟨stronglyMeasurable_const, memLp_const _,
    (MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hx_cont i)),
    .of_forall (fun _ ↦ hx_cont i), fun t ↦ memLp_const _, ha_bi, fun _ ↦ hb0_bi, fun t ↦ ?_⟩
  have hito0 (j : ι) : (hB.coord_isFilteredPreBrownianReal j).itoIntegral
      (fun s ω ↦ ((0 : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n) j s ω).ofLp i) t =ᵐ[P] 0 := by
    have h0 := ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_zero_indist (hc j)).ae_eq_eval t
    exact h0
  filter_upwards [ae_all_iff.mpr hito0] with ω hω
  rw [hx_int i t, Finset.sum_eq_zero fun j _ ↦ hω j, add_zero]

/-- **Domain-authentic nonlinear coupled witness** on the two-dimensional canonical Wiener space
`Fin 2 → ℕ → C(unitInterval, ℝ)` with `piGluedWienerMeasure (Fin 2)` and
`piGluedWienerProcess (Fin 2)`: the coupled nonlinear FBSDE with sine interactions admits a
globally unique strong $L^2$ solution `(X, Y, Z)` on `[0, 1]`. -/
theorem exists_monotoneFBSDESolution_multiWienerSpace :
    let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin 2)
    let B : Fin 2 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2)
    let hm : ∀ t, StronglyMeasurable (fun ω (j : Fin 2) ↦ B j t ω) := fun t ↦
      (Measurable.of_eval fun j ↦
        (measurable_gluedWienerProcess t).comp (measurable_pi_apply j)).stronglyMeasurable
    let ℱ := Filtration.natural (fun u ω (j : Fin 2) ↦ B j u ω) hm
    let hB : IsFilteredIndepPreBrownian ℱ B P :=
      isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
    let b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ (Fin 1) ×
        WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1 × Fin 2))) →
        EuclideanSpace ℝ (Fin 1) :=
      fun _ _ w ↦ (WithLp.ofLp (WithLp.ofLp w).2).1 + WithLp.toLp 2 fun _ : Fin 1 ↦
        (1 / 8 : ℝ) * Real.sin
          ((WithLp.ofLp w).1.ofLp 0 + (WithLp.ofLp (WithLp.ofLp w).2).2.ofLp (0, 0))
    let σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ (Fin 1) ×
        WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1 × Fin 2))) →
        EuclideanSpace ℝ (Fin 1 × Fin 2) :=
      fun _ _ w ↦ (WithLp.ofLp (WithLp.ofLp w).2).2 + WithLp.toLp 2 fun _ : Fin 1 × Fin 2 ↦
        (1 / 8 : ℝ) * Real.sin
          ((WithLp.ofLp w).1.ofLp 0 + (WithLp.ofLp (WithLp.ofLp w).2).1.ofLp 0)
    let f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ (Fin 1) ×
        WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1 × Fin 2))) →
        EuclideanSpace ℝ (Fin 1) :=
      fun _ _ w ↦ -((WithLp.ofLp w).1 + WithLp.toLp 2 fun _ : Fin 1 ↦
        (1 / 8 : ℝ) * Real.sin ((WithLp.ofLp (WithLp.ofLp w).2).1.ofLp 0 +
          (WithLp.ofLp (WithLp.ofLp w).2).2.ofLp (0, 1)))
    let g : Ω → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ -x + WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 4 : ℝ) * Real.sin (x.ofLp 0)
    let a : Ω → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
    Nontrivial Ω ∧
    (∃ (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1 × Fin 2)),
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X a
        (fun t ω ↦ if t ≤ 1 then b t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦
          (σ t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))).ofLp (i, j)) else 0) ∧
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
        (fun t ω ↦ if t ≤ 1 then -f t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0) ∧
      (Y 1 =ᵐ[P] fun ω ↦ g ω (X 1 ω)) ∧
      (∀ i : Fin 1, ∀ j : Fin 2, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) ∧
      (∀ t ω, 1 < t → Z t ω = 0)) ∧
    (∀ (X₁ X₂ Y₁ Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
        (Z₁ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1 × Fin 2)),
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₁ a
        (fun t ω ↦ if t ≤ 1 then b t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦
          (σ t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω)))).ofLp (i, j)) else 0) →
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y₁ (Y₁ 0)
        (fun t ω ↦ if t ≤ 1 then -f t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦ (Z₁ t ω).ofLp (i, j)) else 0) →
      (Y₁ 1 =ᵐ[P] fun ω ↦ g ω (X₁ 1 ω)) →
      (∀ i : Fin 1, ∀ j : Fin 2, BrownianIntegrable ℱ P (fun t ω ↦ (Z₁ t ω).ofLp (i, j))) →
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₂ a
        (fun t ω ↦ if t ≤ 1 then b t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦
          (σ t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω)))).ofLp (i, j)) else 0) →
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y₂ (Y₂ 0)
        (fun t ω ↦ if t ≤ 1 then -f t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦ (Z₂ t ω).ofLp (i, j)) else 0) →
      (Y₂ 1 =ᵐ[P] fun ω ↦ g ω (X₂ 1 ω)) →
      (∀ i : Fin 1, ∀ j : Fin 2, BrownianIntegrable ℱ P (fun t ω ↦ (Z₂ t ω).ofLp (i, j))) →
      X₁ ≡ᵐ[P] X₂ ∧ Y₁ ≡ᵐ[P] Y₂ ∧
        Function.uncurry Z₁ =ᵐ[(timeMeasure 1).prod P] Function.uncurry Z₂) := by
  intro Ω P B hm ℱ hB b σ f g a
  have hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω) := fun j ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)
  let nlF (w : PhaseVec (Fin 1) (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 8 : ℝ) * Real.sin ((pvY w).ofLp 0 + (pvZ w).ofLp (0, 1))
  let nlB (w : PhaseVec (Fin 1) (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 8 : ℝ) * Real.sin ((pvX w).ofLp 0 + (pvZ w).ofLp (0, 0))
  let nlS (w : PhaseVec (Fin 1) (Fin 2)) : EuclideanSpace ℝ (Fin 1 × Fin 2) :=
    WithLp.toLp 2 fun _ : Fin 1 × Fin 2 ↦
      (1 / 8 : ℝ) * Real.sin ((pvX w).ofLp 0 + (pvY w).ofLp 0)
  let G (w : PhaseVec (Fin 1) (Fin 2)) : PhaseVec (Fin 1) (Fin 2) :=
    mkPhaseVec (nlF w) (nlB w) (nlS w)
  have hG_lip (w w' : PhaseVec (Fin 1) (Fin 2)) : ‖G w - G w'‖ ≤ (1 / 2 : ℝ) * ‖w - w'‖ := by
    have hsq : ‖G w - G w'‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖w - w'‖) ^ 2 := by
      have hsub : G w - G w' = mkPhaseVec (nlF w - nlF w') (nlB w - nlB w') (nlS w - nlS w') :=
        rfl
      have hF : ‖nlF w - nlF w'‖ ^ 2 ≤ (1 / 32 : ℝ) * ‖w - w'‖ ^ 2 := by
        have hs1 := Real.abs_sin_sub_sin_le ((pvY w).ofLp 0 + (pvZ w).ofLp (0, 1))
          ((pvY w').ofLp 0 + (pvZ w').ofLp (0, 1))
        have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hs1 2
        rw [sq_abs, sq_abs] at hsq1
        have hrew : ((pvY w).ofLp 0 + (pvZ w).ofLp (0, 1)) -
            ((pvY w').ofLp 0 + (pvZ w').ofLp (0, 1)) =
            (pvY w - pvY w').ofLp 0 + (pvZ w - pvZ w').ofLp (0, 1) := by
          simp only [PiLp.sub_apply]; ring
        have hsum : (((pvY w).ofLp 0 + (pvZ w).ofLp (0, 1)) -
            ((pvY w').ofLp 0 + (pvZ w').ofLp (0, 1))) ^ 2 ≤
            2 * (((pvY w - pvY w').ofLp 0) ^ 2 + ((pvZ w - pvZ w').ofLp (0, 1)) ^ 2) := by
          rw [hrew]
          linarith [sq_nonneg ((pvY w - pvY w').ofLp 0 - (pvZ w - pvZ w').ofLp (0, 1))]
        have hnw : ‖w - w'‖ ^ 2 = ‖pvX w - pvX w'‖ ^ 2 + ‖pvY w - pvY w'‖ ^ 2 +
            ‖pvZ w - pvZ w'‖ ^ 2 := by
          have hwe : w - w' = mkPhaseVec (pvX w - pvX w') (pvY w - pvY w') (pvZ w - pvZ w') :=
            rfl
          rw [hwe, norm_sq_mkPhaseVec]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        change ‖(nlF w).ofLp 0 - (nlF w').ofLp 0‖ ^ 2 ≤ _
        rw [Real.norm_eq_abs, sq_abs]
        have hsin : ((nlF w).ofLp 0 - (nlF w').ofLp 0) ^ 2 =
            (1 / 64 : ℝ) * (Real.sin ((pvY w).ofLp 0 + (pvZ w).ofLp (0, 1)) -
              Real.sin ((pvY w').ofLp 0 + (pvZ w').ofLp (0, 1))) ^ 2 := by
          dsimp only [nlF]; rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]; ring
        have hy := coord_sq_le_norm_sq (pvY w - pvY w') 0
        have hz := coord_sq_le_norm_sq (pvZ w - pvZ w') (0, 1)
        linarith [hsq1, hsum, hsin, hnw, hy, hz, sq_nonneg ‖pvX w - pvX w'‖]
      have hB' : ‖nlB w - nlB w'‖ ^ 2 ≤ (1 / 32 : ℝ) * ‖w - w'‖ ^ 2 := by
        have hs1 := Real.abs_sin_sub_sin_le ((pvX w).ofLp 0 + (pvZ w).ofLp (0, 0))
          ((pvX w').ofLp 0 + (pvZ w').ofLp (0, 0))
        have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hs1 2
        rw [sq_abs, sq_abs] at hsq1
        have hrew : ((pvX w).ofLp 0 + (pvZ w).ofLp (0, 0)) -
            ((pvX w').ofLp 0 + (pvZ w').ofLp (0, 0)) =
            (pvX w - pvX w').ofLp 0 + (pvZ w - pvZ w').ofLp (0, 0) := by
          simp only [PiLp.sub_apply]; ring
        have hsum : (((pvX w).ofLp 0 + (pvZ w).ofLp (0, 0)) -
            ((pvX w').ofLp 0 + (pvZ w').ofLp (0, 0))) ^ 2 ≤
            2 * (((pvX w - pvX w').ofLp 0) ^ 2 + ((pvZ w - pvZ w').ofLp (0, 0)) ^ 2) := by
          rw [hrew]
          linarith [sq_nonneg ((pvX w - pvX w').ofLp 0 - (pvZ w - pvZ w').ofLp (0, 0))]
        have hnw : ‖w - w'‖ ^ 2 = ‖pvX w - pvX w'‖ ^ 2 + ‖pvY w - pvY w'‖ ^ 2 +
            ‖pvZ w - pvZ w'‖ ^ 2 := by
          have hwe : w - w' = mkPhaseVec (pvX w - pvX w') (pvY w - pvY w') (pvZ w - pvZ w') :=
            rfl
          rw [hwe, norm_sq_mkPhaseVec]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        change ‖(nlB w).ofLp 0 - (nlB w').ofLp 0‖ ^ 2 ≤ _
        rw [Real.norm_eq_abs, sq_abs]
        have hsin : ((nlB w).ofLp 0 - (nlB w').ofLp 0) ^ 2 =
            (1 / 64 : ℝ) * (Real.sin ((pvX w).ofLp 0 + (pvZ w).ofLp (0, 0)) -
              Real.sin ((pvX w').ofLp 0 + (pvZ w').ofLp (0, 0))) ^ 2 := by
          dsimp only [nlB]; rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]; ring
        have hx := coord_sq_le_norm_sq (pvX w - pvX w') 0
        have hz := coord_sq_le_norm_sq (pvZ w - pvZ w') (0, 0)
        linarith [hsq1, hsum, hsin, hnw, hx, hz, sq_nonneg ‖pvY w - pvY w'‖]
      have hS : ‖nlS w - nlS w'‖ ^ 2 ≤ (1 / 16 : ℝ) * ‖w - w'‖ ^ 2 := by
        have hs1 := Real.abs_sin_sub_sin_le ((pvX w).ofLp 0 + (pvY w).ofLp 0)
          ((pvX w').ofLp 0 + (pvY w').ofLp 0)
        have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hs1 2
        rw [sq_abs, sq_abs] at hsq1
        have hrew : ((pvX w).ofLp 0 + (pvY w).ofLp 0) -
            ((pvX w').ofLp 0 + (pvY w').ofLp 0) =
            (pvX w - pvX w').ofLp 0 + (pvY w - pvY w').ofLp 0 := by
          simp only [PiLp.sub_apply]; ring
        have hsum : (((pvX w).ofLp 0 + (pvY w).ofLp 0) -
            ((pvX w').ofLp 0 + (pvY w').ofLp 0)) ^ 2 ≤
            2 * (((pvX w - pvX w').ofLp 0) ^ 2 + ((pvY w - pvY w').ofLp 0) ^ 2) := by
          rw [hrew]
          linarith [sq_nonneg ((pvX w - pvX w').ofLp 0 - (pvY w - pvY w').ofLp 0)]
        have hnw : ‖w - w'‖ ^ 2 = ‖pvX w - pvX w'‖ ^ 2 + ‖pvY w - pvY w'‖ ^ 2 +
            ‖pvZ w - pvZ w'‖ ^ 2 := by
          have hwe : w - w' = mkPhaseVec (pvX w - pvX w') (pvY w - pvY w') (pvZ w - pvZ w') :=
            rfl
          rw [hwe, norm_sq_mkPhaseVec]
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
        change ‖(nlS w).ofLp (0, 0) - (nlS w').ofLp (0, 0)‖ ^ 2 +
          ‖(nlS w).ofLp (0, 1) - (nlS w').ofLp (0, 1)‖ ^ 2 ≤ _
        simp only [Real.norm_eq_abs, sq_abs]
        have hsin0 : ((nlS w).ofLp (0, 0) - (nlS w').ofLp (0, 0)) ^ 2 =
            (1 / 64 : ℝ) * (Real.sin ((pvX w).ofLp 0 + (pvY w).ofLp 0) -
              Real.sin ((pvX w').ofLp 0 + (pvY w').ofLp 0)) ^ 2 := by
          dsimp only [nlS]; rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]; ring
        have hsin1 : ((nlS w).ofLp (0, 1) - (nlS w').ofLp (0, 1)) ^ 2 =
            (1 / 64 : ℝ) * (Real.sin ((pvX w).ofLp 0 + (pvY w).ofLp 0) -
              Real.sin ((pvX w').ofLp 0 + (pvY w').ofLp 0)) ^ 2 := by
          dsimp only [nlS]; rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]; ring
        have hx := coord_sq_le_norm_sq (pvX w - pvX w') 0
        have hy := coord_sq_le_norm_sq (pvY w - pvY w') 0
        linarith [hsq1, hsum, hsin0, hsin1, hnw, hx, hy, sq_nonneg ‖pvZ w - pvZ w'‖]
      rw [hsub, norm_sq_mkPhaseVec]
      nlinarith [sq_nonneg ‖w - w'‖]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity :
      0 ≤ (1 / 2 : ℝ) * ‖w - w'‖)] using Real.sqrt_le_sqrt hsq
  have hA_eq (t : ℝ≥0) (ω : Ω) (w : PhaseVec (Fin 1) (Fin 2)) :
      WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) = w + G w := by
    have hf_neg : -f t ω w = pvX w + nlF w := by dsimp only [f, nlF]; rw [neg_neg]
    rw [hf_neg]
    rfl
  have hA_lip : ∀ t ≤ (1 : ℝ≥0), ∀ ω : Ω, ∀ w w' : PhaseVec (Fin 1) (Fin 2),
      ‖WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
        WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w'))‖ ≤
        (3 / 2 : ℝ) * ‖w - w'‖ := fun t _ ω w w' ↦ by
    rw [hA_eq t ω w, hA_eq t ω w',
      show (w + G w) - (w' + G w') = (w - w') + (G w - G w') by abel]
    exact (norm_add_le _ _).trans (by linarith [hG_lip w w'])
  have hA_mono : ∀ t ≤ (1 : ℝ≥0), ∀ ω : Ω, ∀ w w' : PhaseVec (Fin 1) (Fin 2),
      (1 / 2 : ℝ) * ‖w - w'‖ ^ 2 ≤ (1 : ℝ) *
        ⟪WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
          WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w')), w - w'⟫_ℝ := by
    intro t _ ω w w'
    rw [hA_eq t ω w, hA_eq t ω w', one_mul,
      show (w + G w) - (w' + G w') = (w - w') + (G w - G w') by abel,
      inner_add_left, real_inner_self_eq_norm_sq]
    have hcs : |⟪G w - G w', w - w'⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖w - w'‖ ^ 2 := by
      calc |⟪G w - G w', w - w'⟫_ℝ|
          ≤ ‖G w - G w'‖ * ‖w - w'‖ := abs_real_inner_le_norm _ _
        _ ≤ ((1 / 2 : ℝ) * ‖w - w'‖) * ‖w - w'‖ :=
              mul_le_mul_of_nonneg_right (hG_lip w w') (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ‖w - w'‖ ^ 2 := by ring
    linarith [neg_le_of_abs_le hcs]
  let Gg (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 4 : ℝ) * Real.sin (x.ofLp 0)
  have hGg_lip (x x' : EuclideanSpace ℝ (Fin 1)) : ‖Gg x - Gg x'‖ ≤ (1 / 4 : ℝ) * ‖x - x'‖ := by
    have hsq : ‖Gg x - Gg x'‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖x - x'‖) ^ 2 := by
      have hs1 := Real.abs_sin_sub_sin_le (x.ofLp 0) (x'.ofLp 0)
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hs1 2
      rw [sq_abs, sq_abs] at hsq1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      change ‖(Gg x).ofLp 0 - (Gg x').ofLp 0‖ ^ 2 ≤ _
      rw [Real.norm_eq_abs, sq_abs]
      have hsin : ((Gg x).ofLp 0 - (Gg x').ofLp 0) ^ 2 =
          (1 / 16 : ℝ) * (Real.sin (x.ofLp 0) - Real.sin (x'.ofLp 0)) ^ 2 := by
        dsimp only [Gg]; rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]; ring
      have hx := coord_sq_le_norm_sq (x - x') 0
      change ((x - x').ofLp 0) ^ 2 ≤ ‖x - x'‖ ^ 2 at hx
      change (x.ofLp 0 - x'.ofLp 0) ^ 2 ≤ ‖x - x'‖ ^ 2 at hx
      linarith [hsq1, hsin, hx]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity :
      0 ≤ (1 / 4 : ℝ) * ‖x - x'‖)] using Real.sqrt_le_sqrt hsq
  have hg_lip : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ (Fin 1),
      ‖g ω x - g ω x'‖ ≤ (3 / 2 : ℝ) * ‖x - x'‖ := fun _ x x' ↦ by
    change ‖(-x + Gg x) - (-x' + Gg x')‖ ≤ _
    rw [show (-x + Gg x) - (-x' + Gg x') = -(x - x') + (Gg x - Gg x') by abel]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [hGg_lip x x', norm_nonneg (x - x')])
  have hg_mono : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ (Fin 1),
      (1 / 2 : ℝ) * ‖x - x'‖ ^ 2 ≤ -(1 : ℝ) * ⟪g ω x - g ω x', x - x'⟫_ℝ := fun _ x x' ↦ by
    change _ ≤ -(1 : ℝ) * ⟪(-x + Gg x) - (-x' + Gg x'), x - x'⟫_ℝ
    rw [show (-x + Gg x) - (-x' + Gg x') = -(x - x') + (Gg x - Gg x') by abel,
      inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq]
    have hcs : |⟪Gg x - Gg x', x - x'⟫_ℝ| ≤ (1 / 4 : ℝ) * ‖x - x'‖ ^ 2 := by
      calc |⟪Gg x - Gg x', x - x'⟫_ℝ|
          ≤ ‖Gg x - Gg x'‖ * ‖x - x'‖ := abs_real_inner_le_norm _ _
        _ ≤ ((1 / 4 : ℝ) * ‖x - x'‖) * ‖x - x'‖ :=
              mul_le_mul_of_nonneg_right (hGg_lip x x') (norm_nonneg _)
        _ = (1 / 4 : ℝ) * ‖x - x'‖ ^ 2 := by ring
    linarith [abs_le.mp hcs]
  have hb_pred : ∀ w : PhaseVec (Fin 1) (Fin 2), ∀ i : Fin 1,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ 1 then (b t ω w).ofLp i else 0) :=
    fun w i ↦ ((Measurable.ite measurableSet_Iic measurable_const measurable_const).comp
      ℱ.measurable_fst_predictable).stronglyMeasurable
  have hσ_pred : ∀ w : PhaseVec (Fin 1) (Fin 2), ∀ i : Fin 1, ∀ j : Fin 2,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ 1 then (σ t ω w).ofLp (i, j) else 0) :=
    fun w i j ↦ ((Measurable.ite measurableSet_Iic measurable_const measurable_const).comp
      ℱ.measurable_fst_predictable).stronglyMeasurable
  have hf_pred : ∀ w : PhaseVec (Fin 1) (Fin 2), ∀ i : Fin 1,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ 1 then (f t ω w).ofLp i else 0) :=
    fun w i ↦ ((Measurable.ite measurableSet_Iic measurable_const measurable_const).comp
      ℱ.measurable_fst_predictable).stronglyMeasurable
  have hbi0 : BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hb_zero : ∀ i : Fin 1, BrownianIntegrable ℱ P
      (fun t ω ↦ if t ≤ 1 then (b t ω 0).ofLp i else 0) := fun i ↦ by
    simpa [b, Real.sin_zero] using hbi0
  have hσ_zero : ∀ i : Fin 1, ∀ j : Fin 2, BrownianIntegrable ℱ P
      (fun t ω ↦ if t ≤ 1 then (σ t ω 0).ofLp (i, j) else 0) := fun i j ↦ by
    simpa [σ, Real.sin_zero] using hbi0
  have hf_zero : ∀ i : Fin 1, BrownianIntegrable ℱ P
      (fun t ω ↦ if t ≤ 1 then (f t ω 0).ofLp i else 0) := fun i ↦ by
    simpa [f, Real.sin_zero] using hbi0
  refine ⟨inferInstance, ?_, fun X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX₁ hY₁ hYT₁ hZ₁ hX₂ hY₂ hYT₂ hZ₂ ↦ ?_⟩
  · exact exists_monotoneFBSDESolution (s := 1) (β₁ := 3 / 2) (β₂ := 1 / 2)
      (b := b) (σ := σ) (f := f) (g := g) (a := a)
      hB hc hm 1 (ℱ.le_nullAugment P 1) (Or.inl rfl)
      (by norm_num) (by norm_num) hb_pred hσ_pred hf_pred hb_zero hσ_zero hf_zero
      hA_lip hA_mono (fun _ ↦ stronglyMeasurable_const) (memLp_const _) hg_lip hg_mono
      stronglyMeasurable_const (memLp_const _)
  · exact monotoneFBSDESolution_indist (s := 1) (β₂ := 1 / 2)
      (b := b) (σ := σ) (f := f) (g := g)
      hB hc (Or.inl rfl) (by norm_num) hA_mono hg_mono
      EventuallyEq.rfl hX₁ hY₁ hYT₁ hZ₁ hX₂ hY₂ hYT₂ hZ₂

/-- **Sharpness counterexample ($\beta_2 = 0$)**: the monotone FBSDE condition with constant
$\beta_2 = 0$ fails to guarantee uniqueness even for Lipschitz skew-symmetric linear coefficients on
`[0, 1]`, admitting both the trivial zero solution and the oscillatory solution
`X(t) = (sin(π (t ∧ 1) / 2), 0)`, `Y(t) = (0, cos(π (t ∧ 1) / 2))`, `Z = 0`. -/
theorem exists_nonunique_zeroMono_FBSDESolution :
    let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin 2)
    let B : Fin 2 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2)
    let hm : ∀ t, StronglyMeasurable (fun ω (j : Fin 2) ↦ B j t ω) := fun t ↦
      (Measurable.of_eval fun j ↦
        (measurable_gluedWienerProcess t).comp (measurable_pi_apply j)).stronglyMeasurable
    let ℱ := Filtration.natural (fun u ω (j : Fin 2) ↦ B j u ω) hm
    let hB : IsFilteredIndepPreBrownian ℱ B P :=
      isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
    let J (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v.ofLp 1 else -v.ofLp 0
    let b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ (Fin 2) ×
        WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2 × Fin 2))) →
        EuclideanSpace ℝ (Fin 2) :=
      fun _ _ w ↦ (Real.pi / 2 : ℝ) • J (WithLp.ofLp (WithLp.ofLp w).2).1
    let σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ (Fin 2) ×
        WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2 × Fin 2))) →
        EuclideanSpace ℝ (Fin 2 × Fin 2) := fun _ _ _ ↦ 0
    let f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ (Fin 2) ×
        WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2 × Fin 2))) →
        EuclideanSpace ℝ (Fin 2) :=
      fun _ _ w ↦ -((Real.pi / 2 : ℝ) • J (WithLp.ofLp w).1)
    let g : Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let a : Ω → EuclideanSpace ℝ (Fin 2) := 0
    Nontrivial Ω ∧
    (∀ t ≤ (1 : ℝ≥0), ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ (Fin 2) ×
        WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2 × Fin 2))),
      ‖WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
        WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w'))‖ ≤
        (Real.pi / 2 : ℝ) * ‖w - w'‖) ∧
    (∀ t ≤ (1 : ℝ≥0), ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ (Fin 2) ×
        WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2 × Fin 2))),
      (0 : ℝ) * ‖w - w'‖ ^ 2 ≤
        (1 : ℝ) * ⟪WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
          WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w')), w - w'⟫_ℝ) ∧
    (∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ (Fin 2),
      ‖g ω x - g ω x'‖ ≤ (Real.pi / 2 : ℝ) * ‖x - x'‖) ∧
    (∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ (Fin 2),
      (0 : ℝ) * ‖x - x'‖ ^ 2 ≤ -(1 : ℝ) * ⟪g ω x - g ω x', x - x'⟫_ℝ) ∧
    (∃ (X₁ X₂ Y₁ Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2))
        (Z₁ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2)),
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₁ a
        (fun t ω ↦ if t ≤ 1 then b t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦
          (σ t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω)))).ofLp (i, j)) else 0) ∧
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y₁ (Y₁ 0)
        (fun t ω ↦ if t ≤ 1 then -f t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦ (Z₁ t ω).ofLp (i, j)) else 0) ∧
      (Y₁ 1 =ᵐ[P] fun ω ↦ g ω (X₁ 1 ω)) ∧
      (∀ i : Fin 2, ∀ j : Fin 2, BrownianIntegrable ℱ P (fun t ω ↦ (Z₁ t ω).ofLp (i, j))) ∧
      (∀ t ω, 1 < t → Z₁ t ω = 0) ∧
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₂ a
        (fun t ω ↦ if t ≤ 1 then b t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦
          (σ t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω)))).ofLp (i, j)) else 0) ∧
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y₂ (Y₂ 0)
        (fun t ω ↦ if t ≤ 1 then -f t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω)))
          else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦ (Z₂ t ω).ofLp (i, j)) else 0) ∧
      (Y₂ 1 =ᵐ[P] fun ω ↦ g ω (X₂ 1 ω)) ∧
      (∀ i : Fin 2, ∀ j : Fin 2, BrownianIntegrable ℱ P (fun t ω ↦ (Z₂ t ω).ofLp (i, j))) ∧
      (∀ t ω, 1 < t → Z₂ t ω = 0) ∧
      ¬ (X₁ ≡ᵐ[P] X₂) ∧ ¬ (Y₁ ≡ᵐ[P] Y₂)) := by
  intro Ω P B hm ℱ hB J b σ f g a
  have hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω) := fun j ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)
  have hJ_lin (u v : EuclideanSpace ℝ (Fin 2)) : J (u - v) = J u - J v := by
    ext i; fin_cases i <;> simp [J]; ring
  have hJ_norm_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [J, Real.norm_eq_abs]; ring
  have hJ_inner (v : EuclideanSpace ℝ (Fin 2)) : ⟪J v, v⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [J]; ring
  have hA_eq (t : ℝ≥0) (ω : Ω) (w : PhaseVec (Fin 2) (Fin 2)) :
      WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) =
        mkPhaseVec ((Real.pi / 2 : ℝ) • J (pvX w)) ((Real.pi / 2 : ℝ) • J (pvY w)) 0 := by
    dsimp only [f, b, σ]; rw [neg_neg]
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ ω w w'
    rw [hA_eq t ω w, hA_eq t ω w']
    have hsq : ‖mkPhaseVec ((Real.pi / 2 : ℝ) • J (pvX w)) ((Real.pi / 2 : ℝ) • J (pvY w))
          (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) -
        mkPhaseVec ((Real.pi / 2 : ℝ) • J (pvX w')) ((Real.pi / 2 : ℝ) • J (pvY w'))
          (0 : EuclideanSpace ℝ (Fin 2 × Fin 2))‖ ^ 2 ≤
        ((Real.pi / 2 : ℝ) * ‖w - w'‖) ^ 2 := by
      have hsub : mkPhaseVec ((Real.pi / 2 : ℝ) • J (pvX w)) ((Real.pi / 2 : ℝ) • J (pvY w))
            (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) -
          mkPhaseVec ((Real.pi / 2 : ℝ) • J (pvX w')) ((Real.pi / 2 : ℝ) • J (pvY w'))
            (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) =
          mkPhaseVec ((Real.pi / 2 : ℝ) • J (pvX w - pvX w'))
            ((Real.pi / 2 : ℝ) • J (pvY w - pvY w'))
            (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) := by
        change mkPhaseVec ((Real.pi / 2 : ℝ) • J (pvX w) - (Real.pi / 2 : ℝ) • J (pvX w'))
            ((Real.pi / 2 : ℝ) • J (pvY w) - (Real.pi / 2 : ℝ) • J (pvY w'))
            ((0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) - 0) = _
        rw [← smul_sub, ← smul_sub, hJ_lin, hJ_lin, sub_zero]
      rw [hsub, norm_sq_mkPhaseVec, norm_smul, norm_smul, norm_zero, mul_pow, mul_pow,
        Real.norm_of_nonneg (by positivity), hJ_norm_sq, hJ_norm_sq, zero_pow two_ne_zero, add_zero]
      have hnw : ‖w - w'‖ ^ 2 = ‖pvX w - pvX w'‖ ^ 2 + ‖pvY w - pvY w'‖ ^ 2 +
          ‖pvZ w - pvZ w'‖ ^ 2 := by
        have hwe : w - w' = mkPhaseVec (pvX w - pvX w') (pvY w - pvY w') (pvZ w - pvZ w') := rfl
        rw [hwe, norm_sq_mkPhaseVec]
      rw [mul_pow, hnw]
      nlinarith [sq_nonneg (Real.pi / 2), sq_nonneg ‖pvZ w - pvZ w'‖]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity :
      0 ≤ (Real.pi / 2 : ℝ) * ‖w - w'‖)] using Real.sqrt_le_sqrt hsq
  · intro t _ ω w w'
    rw [hA_eq t ω w, hA_eq t ω w', zero_mul, one_mul]
    have hsub : mkPhaseVec ((Real.pi / 2 : ℝ) • J (pvX w)) ((Real.pi / 2 : ℝ) • J (pvY w))
          (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) -
        mkPhaseVec ((Real.pi / 2 : ℝ) • J (pvX w')) ((Real.pi / 2 : ℝ) • J (pvY w'))
          (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) =
        mkPhaseVec ((Real.pi / 2 : ℝ) • J (pvX w - pvX w'))
          ((Real.pi / 2 : ℝ) • J (pvY w - pvY w'))
          (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) := by
      change mkPhaseVec ((Real.pi / 2 : ℝ) • J (pvX w) - (Real.pi / 2 : ℝ) • J (pvX w'))
          ((Real.pi / 2 : ℝ) • J (pvY w) - (Real.pi / 2 : ℝ) • J (pvY w'))
          ((0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) - 0) = _
      rw [← smul_sub, ← smul_sub, hJ_lin, hJ_lin, sub_zero]
    have hwe : w - w' = mkPhaseVec (pvX w - pvX w') (pvY w - pvY w') (pvZ w - pvZ w') := rfl
    rw [hsub, hwe, inner_mkPhaseVec, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      inner_zero_left, hJ_inner, hJ_inner, mul_zero, add_zero, add_zero]
  · intro _ x x'; dsimp only [g]; rw [sub_zero, norm_zero]; positivity
  · intro _ x x'; simp [g]
  · let X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := 0
    let Y₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := 0
    let Z₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2) := 0
    let x_det (t : ℝ≥0) : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then Real.sin (Real.pi / 2 * min (t : ℝ) 1) else 0
    let y_det (t : ℝ≥0) : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else Real.cos (Real.pi / 2 * min (t : ℝ) 1)
    let ax_det (t : ℝ≥0) : EuclideanSpace ℝ (Fin 2) :=
      if t ≤ 1 then (Real.pi / 2 : ℝ) • J (y_det t) else 0
    let ay_det (t : ℝ≥0) : EuclideanSpace ℝ (Fin 2) :=
      if t ≤ 1 then (Real.pi / 2 : ℝ) • J (x_det t) else 0
    let X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ x_det t
    let Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ y_det t
    let Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2) := 0
    have hbi0 : BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
    have hzero_ito : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) 0 0 0 :=
      isVectorMultiItoProcess_det_zero_diff hB hc 0 0 (fun _ ↦ continuous_const)
        (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨0, by simp⟩) (fun _ _ ↦ by simp)
    have hJ0 : J (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> simp [J]
    have hx_cont : ∀ i : Fin 2, Continuous (fun t : ℝ≥0 ↦ (x_det t).ofLp i) := fun i ↦ by
      fin_cases i
      · exact Real.continuous_sin.comp
          (continuous_const.mul (NNReal.continuous_coe.min continuous_const))
      · exact continuous_const
    have hy_cont : ∀ i : Fin 2, Continuous (fun t : ℝ≥0 ↦ (y_det t).ofLp i) := fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact Real.continuous_cos.comp
          (continuous_const.mul (NNReal.continuous_coe.min continuous_const))
    have hax_meas : ∀ i : Fin 2, Measurable (fun t : ℝ≥0 ↦ (ax_det t).ofLp i) := fun i ↦ by
      fin_cases i
      · change Measurable (fun t : ℝ≥0 ↦ (ax_det t).ofLp 0)
        rw [show (fun t : ℝ≥0 ↦ (ax_det t).ofLp 0) = fun t : ℝ≥0 ↦
            if t ≤ 1 then (Real.pi / 2 : ℝ) * (y_det t).ofLp 1 else 0 from by
          ext t; by_cases ht : t ≤ 1 <;> simp [ax_det, ht, J]]
        exact Measurable.ite measurableSet_Iic
          (measurable_const.mul (hy_cont 1).measurable) measurable_const
      · change Measurable (fun t : ℝ≥0 ↦ (ax_det t).ofLp 1)
        rw [show (fun t : ℝ≥0 ↦ (ax_det t).ofLp 1) = fun t : ℝ≥0 ↦
            if t ≤ 1 then -((Real.pi / 2 : ℝ) * (y_det t).ofLp 0) else 0 from by
          ext t; by_cases ht : t ≤ 1 <;> simp [ax_det, ht, J]]
        exact Measurable.ite measurableSet_Iic
          (measurable_const.mul (hy_cont 0).measurable).neg measurable_const
    have hay_meas : ∀ i : Fin 2, Measurable (fun t : ℝ≥0 ↦ (ay_det t).ofLp i) := fun i ↦ by
      fin_cases i
      · change Measurable (fun t : ℝ≥0 ↦ (ay_det t).ofLp 0)
        rw [show (fun t : ℝ≥0 ↦ (ay_det t).ofLp 0) = fun t : ℝ≥0 ↦
            if t ≤ 1 then (Real.pi / 2 : ℝ) * (x_det t).ofLp 1 else 0 from by
          ext t; by_cases ht : t ≤ 1 <;> simp [ay_det, ht, J]]
        exact Measurable.ite measurableSet_Iic
          (measurable_const.mul (hx_cont 1).measurable) measurable_const
      · change Measurable (fun t : ℝ≥0 ↦ (ay_det t).ofLp 1)
        rw [show (fun t : ℝ≥0 ↦ (ay_det t).ofLp 1) = fun t : ℝ≥0 ↦
            if t ≤ 1 then -((Real.pi / 2 : ℝ) * (x_det t).ofLp 0) else 0 from by
          ext t; by_cases ht : t ≤ 1 <;> simp [ay_det, ht, J]]
        exact Measurable.ite measurableSet_Iic
          (measurable_const.mul (hx_cont 0).measurable).neg measurable_const
    have hax_bdd : ∀ S : ℝ≥0, ∀ i : Fin 2, ∃ M : ℝ, ∀ t ≤ S, |(ax_det t).ofLp i| ≤ M :=
      fun _ i ↦ ⟨Real.pi / 2, fun t _ ↦ by
        fin_cases i
        · by_cases ht : t ≤ 1
          · change |(ax_det t).ofLp 0| ≤ Real.pi / 2
            simp only [ax_det, ht, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, J, y_det]
            rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
          · have h0 : (ax_det t).ofLp 0 = 0 := by simp [ax_det, ht]
            change |(ax_det t).ofLp 0| ≤ Real.pi / 2; rw [h0, abs_zero]; positivity
        · by_cases ht : t ≤ 1
          · have h0 : (ax_det t).ofLp 1 = 0 := by simp [ax_det, ht, J, y_det]
            change |(ax_det t).ofLp 1| ≤ Real.pi / 2; rw [h0, abs_zero]; positivity
          · have h0 : (ax_det t).ofLp 1 = 0 := by simp [ax_det, ht]
            change |(ax_det t).ofLp 1| ≤ Real.pi / 2; rw [h0, abs_zero]; positivity⟩
    have hay_bdd : ∀ S : ℝ≥0, ∀ i : Fin 2, ∃ M : ℝ, ∀ t ≤ S, |(ay_det t).ofLp i| ≤ M :=
      fun _ i ↦ ⟨Real.pi / 2, fun t _ ↦ by
        fin_cases i
        · by_cases ht : t ≤ 1
          · have h0 : (ay_det t).ofLp 0 = 0 := by simp [ay_det, ht, J, x_det]
            change |(ay_det t).ofLp 0| ≤ Real.pi / 2; rw [h0, abs_zero]; positivity
          · have h0 : (ay_det t).ofLp 0 = 0 := by simp [ay_det, ht]
            change |(ay_det t).ofLp 0| ≤ Real.pi / 2; rw [h0, abs_zero]; positivity
        · by_cases ht : t ≤ 1
          · change |(ay_det t).ofLp 1| ≤ Real.pi / 2
            simp only [ay_det, ht, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, J, x_det,
              Fin.isValue, one_ne_zero]
            rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi / 2)]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
          · have h0 : (ay_det t).ofLp 1 = 0 := by simp [ay_det, ht]
            change |(ay_det t).ofLp 1| ≤ Real.pi / 2; rw [h0, abs_zero]; positivity⟩
    have hsplit_int (ψ : ℝ → ℝ) (hψ : Continuous ψ) (t : ℝ≥0) :
        ∫ s in Set.Ioc 0 t, (if s ≤ (1 : ℝ≥0) then ψ (s : ℝ) else 0) ∂nnvolume =
          ∫ r in (0 : ℝ)..(min (t : ℝ) 1), ψ r := by
      let m : ℝ≥0 := min t 1
      have hm_le_t : m ≤ t := min_le_left t 1
      have hm_le_one : m ≤ 1 := min_le_right t 1
      have hm_coe : (m : ℝ) = min (t : ℝ) 1 := NNReal.coe_min t 1
      have hinter : Set.Ioc (0 : ℝ≥0) t = Set.Ioc 0 m ∪ Set.Ioc m t :=
        (Set.Ioc_union_Ioc_eq_Ioc zero_le hm_le_t).symm
      have hint_on : IntegrableOn (fun s : ℝ≥0 ↦ if s ≤ 1 then ψ (s : ℝ) else 0)
          (Set.Ioc 0 t) nnvolume := by
        have hbd : ContinuousOn (fun r : ℝ ↦ ψ r) (Set.Icc 0 (t : ℝ)) := hψ.continuousOn
        obtain ⟨r₀, _, hr₀⟩ :=
          isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr t.coe_nonneg) hbd.abs
        refine Measure.integrableOn_of_bounded (M := |ψ r₀|) (measure_Ioc_lt_top.ne)
          ((Measurable.ite measurableSet_Iic
            (hψ.measurable.comp NNReal.continuous_coe.measurable)
            measurable_const).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs]
        by_cases hs1 : s ≤ 1
        · simp only [hs1, ↓reduceIte]
          exact hr₀ ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
        · simp only [hs1, ↓reduceIte, abs_zero]
          exact abs_nonneg _
      rw [hinter, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_on.mono_set (Set.Ioc_subset_Ioc_right hm_le_t))
        (hint_on.mono_set (Set.Ioc_subset_Ioc_left zero_le))]
      have h1 : ∫ s in Set.Ioc 0 m, (if s ≤ (1 : ℝ≥0) then ψ (s : ℝ) else 0) ∂nnvolume =
          ∫ s in Set.Ioc 0 m, ψ (s : ℝ) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_eq_left (hs.2.trans hm_le_one)
      have h2 : ∫ s in Set.Ioc m t, (if s ≤ (1 : ℝ≥0) then ψ (s : ℝ) else 0) ∂nnvolume = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hgt : (1 : ℝ≥0) < s := by
          rcases le_or_gt t 1 with ht1 | ht1
          · exfalso
            have hmt : m = t := min_eq_left ht1
            rw [hmt] at hs
            exact hs.1.not_ge hs.2
          · have hm1 : m = 1 := min_eq_right ht1.le
            exact hm1 ▸ hs.1
        exact ite_eq_right hgt.not_ge
      rw [h1, h2, add_zero, setIntegral_Ioc_nnvolume_eq_intervalIntegral zero_le ψ hψ,
        NNReal.coe_zero, hm_coe]
    have hx_int : ∀ i : Fin 2, ∀ t : ℝ≥0,
        (x_det t).ofLp i = (x_det 0).ofLp i +
          ∫ s in Set.Ioc 0 t, (ax_det s).ofLp i ∂nnvolume := by
      intro i t
      fin_cases i
      · change (x_det t).ofLp 0 =
          (x_det 0).ofLp 0 + ∫ s in Set.Ioc 0 t, (ax_det s).ofLp 0 ∂nnvolume
        have hax0 : (fun s : ℝ≥0 ↦ (ax_det s).ofLp 0) =
            fun s : ℝ≥0 ↦ if s ≤ (1 : ℝ≥0) then
              (Real.pi / 2 : ℝ) * Real.cos (Real.pi / 2 * (s : ℝ)) else 0 := by
          ext s
          by_cases hs : s ≤ 1
          · simp only [ax_det, hs, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, J,
              y_det, Fin.isValue, one_ne_zero]
            rw [min_eq_left (NNReal.coe_le_one.mpr hs)]
          · simp [ax_det, hs]
        rw [hax0, hsplit_int (fun r : ℝ ↦ Real.pi / 2 * Real.cos (Real.pi / 2 * r))
          (continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))) t]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r : ℝ ↦ Real.sin (Real.pi / 2 * r))
          (f' := fun r : ℝ ↦ (Real.pi / 2 : ℝ) * Real.cos (Real.pi / 2 * r))
          (a := (0 : ℝ)) (b := min (t : ℝ) 1)
          (fun r _ ↦ by
            have hlin : HasDerivAt (fun u : ℝ ↦ Real.pi / 2 * u) (Real.pi / 2) r := by
              simpa using (hasDerivAt_id r).const_mul (Real.pi / 2)
            exact (hlin.sin).congr_deriv (by ring))
          ((continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        rw [hftc]
        simp [x_det]
      · have hax1 : (fun s : ℝ≥0 ↦ (ax_det s).ofLp 1) = 0 := by
          ext s; by_cases hs : s ≤ 1 <;> simp [ax_det, hs, J, y_det]
        change (x_det t).ofLp 1 =
          (x_det 0).ofLp 1 + ∫ s in Set.Ioc 0 t, (ax_det s).ofLp 1 ∂nnvolume
        simp [x_det, hax1]
    have hy_int : ∀ i : Fin 2, ∀ t : ℝ≥0,
        (y_det t).ofLp i = (y_det 0).ofLp i +
          ∫ s in Set.Ioc 0 t, (ay_det s).ofLp i ∂nnvolume := by
      intro i t
      fin_cases i
      · have hay0 : (fun s : ℝ≥0 ↦ (ay_det s).ofLp 0) = 0 := by
          ext s; by_cases hs : s ≤ 1 <;> simp [ay_det, hs, J, x_det]
        change (y_det t).ofLp 0 =
          (y_det 0).ofLp 0 + ∫ s in Set.Ioc 0 t, (ay_det s).ofLp 0 ∂nnvolume
        simp [y_det, hay0]
      · change (y_det t).ofLp 1 =
          (y_det 0).ofLp 1 + ∫ s in Set.Ioc 0 t, (ay_det s).ofLp 1 ∂nnvolume
        have hay1 : (fun s : ℝ≥0 ↦ (ay_det s).ofLp 1) =
            fun s : ℝ≥0 ↦ if s ≤ (1 : ℝ≥0) then
              -(Real.pi / 2 : ℝ) * Real.sin (Real.pi / 2 * (s : ℝ)) else 0 := by
          ext s
          by_cases hs : s ≤ 1
          · simp only [ay_det, hs, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, J,
              x_det, Fin.isValue, one_ne_zero]
            rw [min_eq_left (NNReal.coe_le_one.mpr hs)]; ring
          · simp [ay_det, hs]
        rw [hay1, hsplit_int (fun r : ℝ ↦ -(Real.pi / 2 : ℝ) * Real.sin (Real.pi / 2 * r))
          (continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))) t]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r : ℝ ↦ Real.cos (Real.pi / 2 * r))
          (f' := fun r : ℝ ↦ -(Real.pi / 2 : ℝ) * Real.sin (Real.pi / 2 * r))
          (a := (0 : ℝ)) (b := min (t : ℝ) 1)
          (fun r _ ↦ by
            have hlin : HasDerivAt (fun u : ℝ ↦ Real.pi / 2 * u) (Real.pi / 2) r := by
              simpa using (hasDerivAt_id r).const_mul (Real.pi / 2)
            exact (hlin.cos).congr_deriv (by ring))
          ((continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        rw [hftc]
        simp [y_det]
    have hX₁_ito : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        X₁ a (fun t ω ↦ if t ≤ 1 then b t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω)) else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦
          (σ t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω))).ofLp (i, j)) else 0) := by
      have ha1 : a = 0 := rfl
      have hb1 : (fun t ω ↦ if t ≤ 1 then b t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω)) else 0) =
          0 := by ext t ω i; simp [X₁, Y₁, Z₁, b, hJ0]
      have hσ1 : (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦
            (σ t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω))).ofLp (i, j)) else 0) = 0 := by
        ext j t ω i; by_cases ht : t ≤ 1 <;> simp [σ, ht]
      rw [hb1, hσ1]; simpa only [ha1, X₁] using hzero_ito
    have hY₁_ito : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        Y₁ (Y₁ 0) (fun t ω ↦ if t ≤ 1 then -f t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω)) else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦ (Z₁ t ω).ofLp (i, j)) else 0) := by
      have hf1 : (fun t ω ↦ if t ≤ 1 then -f t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω)) else 0) =
          0 := by ext t ω i; simp [X₁, Y₁, Z₁, f, hJ0]
      have hz1 : (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦ (Z₁ t ω).ofLp (i, j)) else 0) =
          0 := by ext j t ω i; by_cases ht : t ≤ 1 <;> simp [Z₁, ht]
      rw [hf1, hz1]; simpa only [Y₁, Pi.zero_apply] using hzero_ito
    have hX₂_ito : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        X₂ a (fun t ω ↦ if t ≤ 1 then b t ω (mkPhaseVec (X₂ t ω) (Y₂ t ω) (Z₂ t ω)) else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦
          (σ t ω (mkPhaseVec (X₂ t ω) (Y₂ t ω) (Z₂ t ω))).ofLp (i, j)) else 0) := by
      have h0 := isVectorMultiItoProcess_det_zero_diff hB hc x_det ax_det hx_cont hax_meas hax_bdd
        hx_int
      have ha0 : (fun _ : Ω ↦ x_det 0) = a := by
        ext ω i; fin_cases i <;> simp [x_det, a]
      have hb_eq : (fun t ω ↦ ax_det t) = fun t ω ↦
          if t ≤ 1 then b t ω (mkPhaseVec (X₂ t ω) (Y₂ t ω) (Z₂ t ω)) else 0 := rfl
      have hσ_eq : (0 : Fin 2 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) = fun j t ω ↦
          if t ≤ 1 then WithLp.toLp 2 (fun i ↦
            (σ t ω (mkPhaseVec (X₂ t ω) (Y₂ t ω) (Z₂ t ω))).ofLp (i, j)) else 0 := by
        ext j t ω i; by_cases ht : t ≤ 1 <;> simp [σ, ht]
      rwa [ha0, hb_eq, hσ_eq] at h0
    have hY₂_ito : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        Y₂ (Y₂ 0) (fun t ω ↦ if t ≤ 1 then -f t ω (mkPhaseVec (X₂ t ω) (Y₂ t ω) (Z₂ t ω)) else 0)
        (fun j t ω ↦ if t ≤ 1 then WithLp.toLp 2 (fun i ↦ (Z₂ t ω).ofLp (i, j)) else 0) := by
      have h0 := isVectorMultiItoProcess_det_zero_diff hB hc y_det ay_det hy_cont hay_meas hay_bdd
        hy_int
      have hf_eq : (fun t ω ↦ ay_det t) = fun t ω ↦
          if t ≤ 1 then -f t ω (mkPhaseVec (X₂ t ω) (Y₂ t ω) (Z₂ t ω)) else 0 := by
        ext t ω i; dsimp only [ay_det, f, X₂]; by_cases ht : t ≤ 1 <;> simp [ht]
      have hz_eq : (0 : Fin 2 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) = fun j t ω ↦
          if t ≤ 1 then WithLp.toLp 2 (fun i ↦ (Z₂ t ω).ofLp (i, j)) else 0 := by
        ext j t ω i; by_cases ht : t ≤ 1 <;> simp [Z₂, ht]
      rwa [hf_eq, hz_eq] at h0
    have hYT₂ : Y₂ 1 =ᵐ[P] fun ω ↦ g ω (X₂ 1 ω) := .of_forall fun ω ↦ by
      ext i; fin_cases i <;> simp [Y₂, y_det, g]
    have hneX : ¬ (X₁ ≡ᵐ[P] X₂) := by
      intro hind
      have h1 := hind.ae_eq_eval 1
      obtain ⟨ω, hω⟩ := h1.exists
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hω
      simp [X₁, X₂, x_det] at h0
    have hneY : ¬ (Y₁ ≡ᵐ[P] Y₂) := by
      intro hind
      have h0 := hind.ae_eq_eval 0
      obtain ⟨ω, hω⟩ := h0.exists
      have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hω
      simp [Y₁, Y₂, y_det] at h0'
    exact ⟨X₁, X₂, Y₁, Y₂, Z₁, Z₂, hX₁_ito, hY₁_ito, .rfl, fun _ _ ↦ hbi0, fun _ _ _ ↦ rfl,
      hX₂_ito, hY₂_ito, hYT₂, fun _ _ ↦ hbi0, fun _ _ _ ↦ rfl, hneX, hneY⟩

end Witnesses

end ProbabilityTheory
