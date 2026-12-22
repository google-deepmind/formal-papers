module

public import PaperLib.Analysis.Sobolev.GeometricRigidity
public import PaperLib.Analysis.Sobolev.GeometricRigidity.BallKorn

import PaperLib.Analysis.Sobolev.GeometricRigidity.LipschitzBallRigidity
import PaperLib.Analysis.Sobolev.GeometricRigidity.MatrixCofactor
import PaperLib.Analysis.Sobolev.LipschitzExhaustion
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Interior Ball $L^2$ Geometric Rigidity via Lipschitz Truncation

This module proves scale- and translation-invariant interior ball $L^2$ geometric rigidity for
$W^{1,2}$ vector fields on Euclidean balls in dimensions $n \ge 2$ under standard Lean axioms,
completing the Friesecke–James–Müller interior ball argument from the Lipschitz case
(`PaperLib.GeometricRigidity.exists_lipschitz_interior_rigidity_unitBall`):

1. **Unit-ball $W^{1,2}$ interior rigidity**
   (`PaperLib.GeometricRigidity.exists_interior_ball_rigidity_unitBall`):
   using a smooth cutoff, Hardy–Littlewood maximal-function truncation, the Sobolev oscillation
   bound, McShane–Kirszbraun coordinate extension, and Stampacchia level-set derivative agreement,
   every $(v, Dv) \in W^{1,2}(B(0, 1), \mathbb{R}^n)$ is approximated by a globally
   $K_0(n)$-Lipschitz map with $L^2$ gradient error controlled by
   $\|\mathrm{dist}(Dv, \mathrm{SO}(n))\|_{L^2(B(0, 1))}^2$, yielding interior rigidity on
   $B(0, 1/32)$.
2. **General-ball interior rigidity** (`PaperLib.GeometricRigidity.exists_interior_ball_rigidity`):
   translation and positive dilation invariance transfer the unit-ball bound to every pair
   $B(x_0, r/32) \subset B(x_0, r)$ with the exact same constant $C(n)$.

## Main declarations

* `PaperLib.GeometricRigidity.exists_interior_ball_rigidity_unitBall`
* `PaperLib.GeometricRigidity.exists_interior_ball_rigidity`
-/

public section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Pointwise
  Topology

open GeometricRigidity

namespace PaperLib.GeometricRigidity

/-! ### 1. Local Matrix and Sobolev Helpers -/

section LocalHelpers

private theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private theorem dist_sq_le_two_add_two_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    A.distSpecialOrthogonal ^ 2 ≤ 2 * B.distSpecialOrthogonal ^ 2 + 2 * ‖A - B‖ ^ 2 := by
  have h2 : A.distSpecialOrthogonal ≤ B.distSpecialOrthogonal + ‖A - B‖ := by
    linarith [(abs_le.mp (distSpecialOrthogonal_sub_le A B)).2]
  have h3 : A.distSpecialOrthogonal ^ 2 ≤ (B.distSpecialOrthogonal + ‖A - B‖) ^ 2 :=
    pow_le_pow_left₀ (Matrix.distSpecialOrthogonal_nonneg _) h2 2
  nlinarith [sq_nonneg (B.distSpecialOrthogonal - ‖A - B‖)]

private theorem norm_sub_sq_le_two_add_two {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ ^ 2 ≤ 2 * ‖b - c‖ ^ 2 + 2 * ‖a - b‖ ^ 2 := by
  have htri : ‖a - c‖ ≤ ‖b - c‖ + ‖a - b‖ := by
    have hsplit : a - c = (b - c) + (a - b) := by abel
    rw [hsplit]; exact norm_add_le _ _
  have hsq : ‖a - c‖ ^ 2 ≤ (‖b - c‖ + ‖a - b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖b - c‖ - ‖a - b‖)]

private theorem w1p_gradient_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : TauCeti.W1p μ U p) :
    TauCeti.W1p.gradient (u - v) = TauCeti.W1p.gradient u - TauCeti.W1p.gradient v :=
  map_sub TauCeti.W1p.gradient u v

private theorem w1p_value_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : TauCeti.W1p μ U p) :
    TauCeti.W1p.value (u - v) = TauCeti.W1p.value u - TauCeti.W1p.value v :=
  map_sub TauCeti.W1p.value u v

private theorem w1p_restrict_sub_const_value_ae {n : ℕ}
    {U₁ U₂ : Opens (EuclideanSpace ℝ (Fin n))} (hU : U₂ ≤ U₁)
    [IsFiniteMeasure (volume.restrict (U₂ : Set (EuclideanSpace ℝ (Fin n))))]
    (g : TauCeti.W1p volume U₁ 2) (c : ℝ) :
    ∀ᵐ x ∂volume.restrict (U₂ : Set (EuclideanSpace ℝ (Fin n))),
      TauCeti.W1p.value (TauCeti.W1p.restrictL hU g - TauCeti.W1p.const c) x =
        TauCeti.W1p.value g x - c := by
  have hsub : TauCeti.W1p.value (TauCeti.W1p.restrictL hU g - TauCeti.W1p.const c) =
      TauCeti.W1p.value (TauCeti.W1p.restrictL hU g) -
        TauCeti.W1p.value (TauCeti.W1p.const c : TauCeti.W1p volume U₂ 2) :=
    w1p_value_sub _ _
  have hconst : TauCeti.W1p.value (TauCeti.W1p.const c : TauCeti.W1p volume U₂ 2) =ᵐ[
      volume.restrict (U₂ : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ c := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const _ _ _
  have hsub_ae : TauCeti.W1p.value (TauCeti.W1p.restrictL hU g - TauCeti.W1p.const c) =ᵐ[
      volume.restrict (U₂ : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ TauCeti.W1p.value (TauCeti.W1p.restrictL hU g) x -
        TauCeti.W1p.value (TauCeti.W1p.const c : TauCeti.W1p volume U₂ 2) x := by
    rw [hsub]; exact Lp.coeFn_sub _ _
  filter_upwards [hsub_ae, TauCeti.W1p.value_restrictL_ae hU g, hconst] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

private theorem w1p_restrict_sub_const_gradient_ae {n : ℕ}
    {U₁ U₂ : Opens (EuclideanSpace ℝ (Fin n))} (hU : U₂ ≤ U₁)
    [IsFiniteMeasure (volume.restrict (U₂ : Set (EuclideanSpace ℝ (Fin n))))]
    (g : TauCeti.W1p volume U₁ 2) (c : ℝ) :
    TauCeti.W1p.gradient (TauCeti.W1p.restrictL hU g - TauCeti.W1p.const c) =ᵐ[
      volume.restrict (U₂ : Set (EuclideanSpace ℝ (Fin n)))]
      TauCeti.W1p.gradient g := by
  have hsub : TauCeti.W1p.gradient (TauCeti.W1p.restrictL hU g - TauCeti.W1p.const c) =
      TauCeti.W1p.gradient (TauCeti.W1p.restrictL hU g) := by
    rw [w1p_gradient_sub, TauCeti.W1p.gradient_const, sub_zero]
  rw [hsub]
  exact TauCeti.W1p.gradient_restrictL_ae hU g

end LocalHelpers

/-! ### 2. Lipschitz Truncation and Unit-Ball $W^{1,2}$ Interior Rigidity -/

section UnitBallRigidity

private theorem exists_unitBall_cutoff (n : ℕ) :
    ∃ (η : EuclideanSpace ℝ (Fin n) → ℝ) (M_η : ℝ),
      ContDiff ℝ ∞ η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8),
        η x = 1 ∧ _root_.gradient η x = 0) ∧
      HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∧
      0 ≤ M_η ∧ (∀ x, |η x| ≤ M_η) ∧ (∀ x, ‖_root_.gradient η x‖ ≤ M_η) := by
  obtain ⟨η, M_η, hη_cd, hη_range, hη_int, hη_cpt, hη_ts, hM_nn, hη_le, hgrad_le⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)).exists_contDiff_cutoff_with_bounds
      Metric.isOpen_ball (Metric.closedBall_subset_ball (by norm_num : (3 / 8 : ℝ) < 1 / 2))
  refine ⟨η, M_η, hη_cd, fun x ↦ hη_range (mem_range_self x), fun x hx ↦ ?_,
    hη_cpt, hη_ts, hM_nn, hη_le, hgrad_le⟩
  have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    mem_interior_iff_mem_nhds.mp (hη_int (Metric.ball_subset_closedBall hx))
  exact ⟨hev.eq_of_nhds, by rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]⟩

private theorem norm_le_two_sqrt_add_one_add_dist_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ 2 * √(n : ℝ) + 1 + A.distSpecialOrthogonal ^ 2 := by
  by_cases h : 2 * √(n : ℝ) ≤ ‖A‖
  · have h1 := norm_le_two_mul_distSpecialOrthogonal_of_le h
    nlinarith [sq_nonneg (A.distSpecialOrthogonal - 1), Real.sqrt_nonneg (n : ℝ)]
  · push Not at h; nlinarith [sq_nonneg A.distSpecialOrthogonal]

private theorem norm_sq_le_four_dim_add_four_dist_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 ≤ 4 * (n : ℝ) + 4 * A.distSpecialOrthogonal ^ 2 := by
  by_cases h : 2 * √(n : ℝ) ≤ ‖A‖
  · have h2 : ‖A‖ ^ 2 ≤ (2 * A.distSpecialOrthogonal) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_two_mul_distSpecialOrthogonal_of_le h) 2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · push Not at h
    have h2 : ‖A‖ ^ 2 ≤ (2 * √(n : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.le 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h2
    nlinarith [sq_nonneg A.distSpecialOrthogonal]

private theorem maximalFunction_cutoff_term_le {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} {M_η : ℝ}
    (hη_one : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8),
      η x = 1 ∧ _root_.gradient η x = 0)
    (hM_nn : 0 ≤ M_η) (hgrad_le : ∀ x, ‖_root_.gradient η x‖ ≤ M_η)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hv : MemVectorW12 (ballOpens 0 1) v Dv)
    (hE_lt : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2 < 1)
    {g : TauCeti.W1p volume (ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1) 2} {i : Fin n}
    (hg_grad : ∀ᵐ x ∂volume.restrict (ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1 : Set _),
      ∀ j : Fin n, TauCeti.W1p.gradient g x j = fderivMatrix (Dv x) i j)
    {gtilde : TauCeti.W1p volume (ballOpens (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) 2}
    (hgtilde_val : ∀ᵐ x ∂volume.restrict
        (ballOpens (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) : Set _),
      TauCeti.W1p.value gtilde x =
        TauCeti.W1p.value g x -
          ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), TauCeti.W1p.value g y) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
      TauCeti.maximalFunction volume
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).indicator
          (fun y ↦ TauCeti.W1p.value gtilde y • _root_.gradient η y)) x ≤
        ENNReal.ofReal
          ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))).toReal⁻¹ * M_η *
            (2 ^ (n + 1) * (1 / 2 : ℝ) *
              ((2 * √(n : ℝ) + 1) *
                (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))).toReal + 1))) := by
  let A_cut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).indicator
      (fun y ↦ TauCeti.W1p.value gtilde y • _root_.gradient η y)
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := ballOpens 0 1
  have hB₁_coe : (B₁ : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 1 := coe_ballOpens _ _
  have hB₂_coe : (ballOpens (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :
      Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 (1 / 2) := coe_ballOpens _ _
  have hbdd₁ : IsBounded (B₁ : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hB₁_coe]; exact Metric.isBounded_ball
  set c_avg : ℝ := ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
    TauCeti.W1p.value g y
  set V₈ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))).toReal
  set V₂ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))).toReal
  have hgrad_int : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ‖TauCeti.W1p.gradient g y‖ ≤ (2 * √(n : ℝ) + 1) * V₂ + 1 := by
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := Metric.ball_subset_ball (by norm_num)
    have hgrad_B₂ : IntegrableOn (fun y ↦ ‖TauCeti.W1p.gradient g y‖)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) volume := by
      have : Fact ((volume : Measure (EuclideanSpace ℝ (Fin n))) (B₁ : Set _) < ⊤) :=
        ⟨hbdd₁.measure_lt_top⟩
      have h1 : IntegrableOn (fun y ↦ ‖TauCeti.W1p.gradient g y‖) (B₁ : Set _) volume :=
        (Lp.memLp (TauCeti.W1p.gradient g)).norm.integrable one_le_two
      exact h1.mono_set (by rw [hB₁_coe]; exact hsub)
    have hdist_int : IntegrableOn (fun y ↦ (fderivMatrix (Dv y)).distSpecialOrthogonal ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
      rw [← hB₁_coe]; exact hv.integrableOn_distSpecialOrthogonal_sq hbdd₁
    have hdist_B₂ := hdist_int.mono_set hsub
    have hmono : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        ‖TauCeti.W1p.gradient g y‖ ≤
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
          ((2 * √(n : ℝ) + 1) + (fderivMatrix (Dv y)).distSpecialOrthogonal ^ 2) := by
      refine integral_mono_ae hgrad_B₂
        ((integrableOn_const measure_ball_lt_top.ne).add hdist_B₂) ?_
      have hsub' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ⊆ (B₁ : Set _) := by
        rw [hB₁_coe]; exact hsub
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' hg_grad] with y hy
      have hrow_le : ‖TauCeti.W1p.gradient g y‖ ≤ ‖fderivMatrix (Dv y)‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum_sq]
        calc ∑ j : Fin n, ‖TauCeti.W1p.gradient g y j‖ ^ 2
            = ∑ j : Fin n, (fderivMatrix (Dv y) i j) ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hy j, Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ r : Fin n, ∑ j : Fin n, (fderivMatrix (Dv y) r j) ^ 2 :=
              Finset.single_le_sum (f := fun r ↦ ∑ j : Fin n, (fderivMatrix (Dv y) r j) ^ 2)
                (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact hrow_le.trans (norm_le_two_sqrt_add_one_add_dist_sq (fderivMatrix (Dv y)))
    have hE₂_le : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        (fderivMatrix (Dv y)).distSpecialOrthogonal ^ 2 ≤
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          (fderivMatrix (Dv y)).distSpecialOrthogonal ^ 2 :=
      setIntegral_mono_set hdist_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
    rw [integral_add (integrableOn_const measure_ball_lt_top.ne) hdist_B₂,
      setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm V₂] at hmono
    linarith
  have hpoinc : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      |TauCeti.W1p.value g y - c_avg| ≤
      2 ^ (n + 1) * (1 / 2 : ℝ) * ((2 * √(n : ℝ) + 1) * V₂ + 1) := by
    have hpw := TauCeti.W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset (c := (0 : _))
      (R := 1 / 2) (by rw [hB₁_coe]; exact Metric.ball_subset_ball (by norm_num)) g
    rw [finrank_euclideanSpace_fin] at hpw
    exact hpw.trans (mul_le_mul_of_nonneg_left hgrad_int (by positivity))
  have hlint_Acut : ∫⁻ y, ‖A_cut y‖ₑ ∂volume ≤
      ENNReal.ofReal (M_η * (2 ^ (n + 1) * (1 / 2 : ℝ) * ((2 * √(n : ℝ) + 1) * V₂ + 1))) := by
    have hval_int : IntegrableOn (fun y ↦ |TauCeti.W1p.value g y - c_avg|)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) volume := by
      have : Fact ((volume : Measure (EuclideanSpace ℝ (Fin n))) (B₁ : Set _) < ⊤) :=
        ⟨hbdd₁.measure_lt_top⟩
      have h1 : IntegrableOn (fun y ↦ TauCeti.W1p.value g y - c_avg) (B₁ : Set _) volume :=
        ((Lp.memLp (TauCeti.W1p.value g)).sub (memLp_const c_avg)).integrable one_le_two
      exact (h1.mono_set (by rw [hB₁_coe]; exact Metric.ball_subset_ball (by norm_num))).abs
    have hle_ae : ∀ᵐ y ∂volume, ‖A_cut y‖ₑ ≤
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).indicator
          (fun z ↦ ENNReal.ofReal (M_η * |TauCeti.W1p.value g z - c_avg|)) y := by
      have hgtilde_all :=
        (ae_restrict_iff' (ballOpens (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).isOpen.measurableSet
          ).mp hgtilde_val
      filter_upwards [hgtilde_all] with y hy
      by_cases hyB : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
      · have hyB' : y ∈ (ballOpens (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) : Set _) :=
          hB₂_coe.symm ▸ hyB
        simp only [A_cut, indicator_of_mem hyB, eNorm_smul, Real.eNorm_eq_ofReal_abs, hy hyB']
        rw [ENNReal.ofReal_mul hM_nn, mul_comm (ENNReal.ofReal M_η)]
        refine mul_le_mul_right ?_ _
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hgrad_le y)
      · simp only [A_cut, indicator_of_notMem hyB, eNorm_zero, zero_le]
    calc ∫⁻ y, ‖A_cut y‖ₑ ∂volume
        ≤ ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ENNReal.ofReal (M_η * |TauCeti.W1p.value g y - c_avg|) ∂volume := by
          rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
          exact lintegral_mono_ae hle_ae
      _ = ENNReal.ofReal (M_η * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            |TauCeti.W1p.value g y - c_avg|) := by
          rw [← integral_const_mul]
          exact (ofReal_integral_eq_lintegral_ofReal (hval_int.const_mul M_η)
            (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hM_nn (abs_nonneg _))).symm
      _ ≤ ENNReal.ofReal
            (M_η * (2 ^ (n + 1) * (1 / 2 : ℝ) * ((2 * √(n : ℝ) + 1) * V₂ + 1))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpoinc hM_nn)
  intro x hx
  refine TauCeti.maximalFunction_le fun r hr ↦ ?_
  by_cases hr8 : r ≤ 1 / 8
  · have hzero : ∀ y ∈ Metric.ball x r, ‖A_cut y‖ₑ = 0 := fun y hy ↦ by
      have hy38 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8) := by
        rw [Metric.mem_ball] at hx hy ⊢
        calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
          _ < r + 1 / 4 := add_lt_add hy hx
          _ ≤ 1 / 8 + 1 / 4 := by linarith
          _ = 3 / 8 := by norm_num
      have hgrad0 : _root_.gradient η y = 0 := (hη_one y hy38).2
      have hA0 : A_cut y = 0 := by
        by_cases hyB : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
        · simp only [A_cut, indicator_of_mem hyB, hgrad0, smul_zero]
        · simp only [A_cut, indicator_of_notMem hyB]
      simp [hA0]
    rw [setLAverage_eq, lintegral_congr_ae ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
      hzero), lintegral_zero, ENNReal.zero_div]
    exact zero_le
  · push Not at hr8
    have hvol_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)) :=
      Metric.measure_ball_pos volume 0 (by norm_num)
    have hvol_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)) < ⊤ :=
      measure_ball_lt_top
    have hvol_eq : volume (Metric.ball x (1 / 8)) =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)) := by
      have hpre : (fun z : EuclideanSpace ℝ (Fin n) ↦ z + x) ⁻¹' Metric.ball x (1 / 8) =
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) := by
        ext z; simp [Metric.mem_ball, dist_eq_norm]
      rw [← hpre]
      exact ((measurePreserving_add_right volume x).measure_preimage
        Metric.isOpen_ball.measurableSet.nullMeasurableSet).symm
    have hvol_le : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)) ≤
        volume (Metric.ball x r) := by
      rw [← hvol_eq]; exact measure_mono (Metric.ball_subset_ball hr8.le)
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
    calc (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖A_cut y‖ₑ ∂volume
        ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)))⁻¹ *
            ∫⁻ y, ‖A_cut y‖ₑ ∂volume :=
          mul_le_mul' (ENNReal.inv_le_inv.mpr hvol_le) (setLIntegral_le_lintegral _ _)
      _ ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)))⁻¹ *
            ENNReal.ofReal (M_η * (2 ^ (n + 1) * (1 / 2 : ℝ) *
              ((2 * √(n : ℝ) + 1) * V₂ + 1))) := mul_le_mul_right hlint_Acut _
      _ = ENNReal.ofReal (V₈⁻¹ * M_η * (2 ^ (n + 1) * (1 / 2 : ℝ) *
            ((2 * √(n : ℝ) + 1) * V₂ + 1))) := by
          have hV8_pos : 0 < V₈ := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
          have hinv : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)))⁻¹ =
              ENNReal.ofReal V₈⁻¹ := by
            rw [ENNReal.ofReal_inv_of_pos hV8_pos, ENNReal.ofReal_toReal hvol_lt_top.ne]
          rw [hinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hV8_pos.le)]
          congr 1; ring

private theorem exists_lipschitz_extension_agree_ae {n : ℕ}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {Λ₀ : ℝ} (hΛ₀_pos : 0 < Λ₀)
    (h : Fin n → TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2)
    (hh_grad_B4 : ∀ i : Fin n, ∀ᵐ x ∂volume.restrict
        (ballOpens (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) : Set _),
      ∀ j : Fin n, TauCeti.W1p.gradient (h i) x j = fderivMatrix (Dv x) i j) :
    let B : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ∩
        ⋃ i : Fin n, {x | ENNReal.ofReal (2 * Λ₀) <
          TauCeti.maximalFunction volume (TauCeti.W1p.gradient (h i)) x}
    let K₀ : ℝ≥0 := Real.toNNReal (√(n : ℝ)) *
      (4 * Sobolev.sobolevMaximalOscConst n * Real.toNNReal Λ₀)
    ∃ vtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      LipschitzWith K₀ vtilde ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)),
        x ∉ B → fderivMatrix (fderiv ℝ vtilde x) = fderivMatrix (Dv x) := by
  intro B K₀
  set K_coord : ℝ≥0 := 4 * Sobolev.sobolevMaximalOscConst n * Real.toNNReal Λ₀
  have hosc (i : Fin n) :=
    Sobolev.W1p.exists_fullMeasure_oscillation_bound (μ := volume) (p := 2) (by norm_num) (h i)
  choose G hG_meas hG_compl _ hG_osc using hosc
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    (⋂ i : Fin n, G i) ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) \ B)
  have hLipOn_coord (i : Fin n) : LipschitzOnWith K_coord (TauCeti.W1p.value (h i)) S := by
    intro x hx y hy
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]
    have hxM : TauCeti.maximalFunction volume (TauCeti.W1p.gradient (h i)) x ≤
        ENNReal.ofReal (2 * Λ₀) := by
      by_contra hlt; push Not at hlt; exact hx.2.2 ⟨hx.2.1, mem_iUnion.mpr ⟨i, hlt⟩⟩
    have hyM : TauCeti.maximalFunction volume (TauCeti.W1p.gradient (h i)) y ≤
        ENNReal.ofReal (2 * Λ₀) := by
      by_contra hlt; push Not at hlt; exact hy.2.2 ⟨hy.2.1, mem_iUnion.mpr ⟨i, hlt⟩⟩
    have hosc_xy := hG_osc i x (mem_iInter.mp hx.1 i) y (mem_iInter.mp hy.1 i)
    rw [finrank_euclideanSpace_fin] at hosc_xy
    calc ‖TauCeti.W1p.value (h i) x - TauCeti.W1p.value (h i) y‖ₑ
        ≤ (Sobolev.sobolevMaximalOscConst n : ℝ≥0∞) * ‖x - y‖ₑ *
            (TauCeti.maximalFunction volume (TauCeti.W1p.gradient (h i)) x +
              TauCeti.maximalFunction volume (TauCeti.W1p.gradient (h i)) y) := hosc_xy
      _ ≤ (Sobolev.sobolevMaximalOscConst n : ℝ≥0∞) * ‖x - y‖ₑ *
            (ENNReal.ofReal (2 * Λ₀) + ENNReal.ofReal (2 * Λ₀)) :=
          mul_le_mul_right (add_le_add hxM hyM) _
      _ = (K_coord : ℝ≥0∞) * ‖x - y‖ₑ := by
          have h4 : ENNReal.ofReal (2 * Λ₀) + ENNReal.ofReal (2 * Λ₀) =
              (4 : ℝ≥0∞) * (Real.toNNReal Λ₀ : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              show 2 * Λ₀ + 2 * Λ₀ = 4 * Λ₀ by ring, ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
            rfl
          rw [h4]; simp only [K_coord, ENNReal.coe_mul, ENNReal.coe_ofNat]; ring
  choose vtilde_coord hvtilde_coord_lip hvtilde_coord_eq using fun i ↦ (hLipOn_coord i).extend_real
  let vtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ vtilde_coord i x
  have hvtilde_lip : LipschitzWith K₀ vtilde := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin n, ‖(vtilde x - vtilde y) i‖ ^ 2 ≤
        ∑ _i : Fin n, ((K_coord : ℝ) * dist x y) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : ‖(vtilde x - vtilde y) i‖ = dist (vtilde_coord i x) (vtilde_coord i y) := by
        simp [vtilde, Real.dist_eq]
      rw [h1]
      exact pow_le_pow_left₀ dist_nonneg ((hvtilde_coord_lip i).dist_le_mul x y) 2
    calc ∑ i : Fin n, ‖(vtilde x - vtilde y) i‖ ^ 2
        ≤ (n : ℝ) * ((K_coord : ℝ) * dist x y) ^ 2 := by simpa using hsum
      _ = ((K₀ : ℝ) * dist x y) ^ 2 := by
          have hK0 : (K₀ : ℝ) = √(n : ℝ) * (K_coord : ℝ) := by
            simp [K₀, K_coord, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
          rw [hK0, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  let B₄ : Opens (EuclideanSpace ℝ (Fin n)) := ballOpens 0 (1 / 4)
  have hB₄_coe : (B₄ : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 (1 / 4) := coe_ballOpens _ _
  have hB₄_fin : IsFiniteMeasure (volume.restrict (B₄ : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ, hB₄_coe]; exact measure_ball_lt_top⟩
  have hcoord_agree (i : Fin n) : ∀ᵐ x ∂volume.restrict (B₄ : Set _),
      x ∈ S → ∀ j : Fin n, _root_.gradient (vtilde_coord i) x j = fderivMatrix (Dv x) i j := by
    have hv_mem : MemLp (vtilde_coord i) 2 (volume.restrict (B₄ : Set _)) :=
      (hvtilde_coord_lip i).continuous.continuousOn.memLp_restrict_of_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))
        B₄.isOpen.measurableSet (by rw [hB₄_coe]; exact Metric.ball_subset_closedBall) 2
    have hdf_mem : MemLp (fderiv ℝ (vtilde_coord i)) 2 (volume.restrict (B₄ : Set _)) :=
      MemLp.of_bound (measurable_fderiv ℝ (vtilde_coord i)).aestronglyMeasurable (K_coord : ℝ)
        (Filter.Eventually.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ (hvtilde_coord_lip i))
    obtain ⟨wi, hwi_val, hwi_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hv_mem hdf_mem
      ((hvtilde_coord_lip i).locallyLipschitz.locallyLipschitzOn).hasWeakFDerivOn_fderiv
    let hiB₄ : TauCeti.W1p volume B₄ 2 := TauCeti.W1p.restrictL (le_top : B₄ ≤ ⊤) (h i)
    filter_upwards [TauCeti.W1p.gradient_ae_eq_on_eq (by norm_num) wi hiB₄, hwi_val, hwi_grad,
      TauCeti.W1p.value_restrictL_ae (le_top : B₄ ≤ ⊤) (h i),
      TauCeti.W1p.gradient_restrictL_ae (le_top : B₄ ≤ ⊤) (h i), hh_grad_B4 i]
      with x hlevel h1 h2 h3 h4 h5 hxS j
    have hval_eq : TauCeti.W1p.value wi x = TauCeti.W1p.value hiB₄ x := by
      rw [h1, h3]; exact (hvtilde_coord_eq i hxS).symm
    have hgrad_eq : TauCeti.W1p.gradient wi x = TauCeti.W1p.gradient (h i) x :=
      (hlevel hval_eq).trans h4
    have h2' : _root_.gradient (vtilde_coord i) x = TauCeti.W1p.gradient wi x := h2.symm
    rw [h2', hgrad_eq, h5 j]
  have hG_ae : ∀ᵐ x ∂volume, x ∈ ⋂ i : Fin n, G i := by
    rw [ae_iff]
    have hcompl : (⋂ i : Fin n, G i)ᶜ = ⋃ i : Fin n, (G i)ᶜ := compl_iInter _
    rw [show {a | ¬ a ∈ ⋂ i : Fin n, G i} = (⋂ i : Fin n, G i)ᶜ from rfl, hcompl]
    exact measure_iUnion_null fun i ↦ hG_compl i
  refine ⟨vtilde, hvtilde_lip, ?_⟩
  rw [← hB₄_coe]
  filter_upwards [ae_restrict_mem B₄.isOpen.measurableSet, ae_restrict_of_ae hG_ae,
    ae_restrict_of_ae hvtilde_lip.ae_differentiableAt, ae_all_iff.mpr hcoord_agree]
    with x hxB₄ hxG hdiff hagree hxB
  rw [hB₄_coe] at hxB₄
  ext i j
  have hfd_coord : fderiv ℝ (vtilde_coord i) x =
      (EuclideanSpace.proj i).comp (fderiv ℝ vtilde x) := by
    have hcomp_eq : (⇑(EuclideanSpace.proj i) ∘ vtilde) = vtilde_coord i := rfl
    rw [← hcomp_eq]
    exact ((EuclideanSpace.proj i).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have hgrad_eq : _root_.gradient (vtilde_coord i) x j = fderivMatrix (fderiv ℝ vtilde x) i j := by
    have h1 : _root_.gradient (vtilde_coord i) x j =
        ⟪_root_.gradient (vtilde_coord i) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    rw [h1, _root_.gradient, InnerProductSpace.toDual_symm_apply, hfd_coord]
    simp [fderivMatrix_apply]
  rw [← hgrad_eq, hagree i ⟨hxG, hxB₄, hxB⟩ j]

private theorem exists_lipschitz_approx_of_small_energy (n : ℕ) :
    ∃ (K₀ : ℝ≥0) (C₃ : ℝ), 0 ≤ C₃ ∧
      ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (Dv : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
        MemVectorW12 (ballOpens 0 1) v Dv →
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2) < 1 →
        ∃ vtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          LipschitzWith K₀ vtilde ∧
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
            ‖fderivMatrix (fderiv ℝ vtilde x) - fderivMatrix (Dv x)‖ ^ 2 ≤
              C₃ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
                (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2 := by
  obtain ⟨η, M_η, hη_cd, hη_range, hη_one, hη_cpt, hη_ts, hM_nn, hη_le, hgrad_le⟩ :=
    exists_unitBall_cutoff n
  set V₈ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))).toReal
  set V₂ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))).toReal
  set M_cut : ℝ := V₈⁻¹ * M_η * (2 ^ (n + 1) * (1 / 2 : ℝ) * ((2 * √(n : ℝ) + 1) * V₂ + 1))
  have hM_cut_nn : 0 ≤ M_cut := by positivity
  set Λ₀ : ℝ := 2 * √(n : ℝ) + M_cut + 1
  have hΛ₀_pos : 0 < Λ₀ := by positivity
  set C_max : ℝ := (TauCeti.maximalFunctionConst n 2).toReal
  have hC_max_nn : 0 ≤ C_max := ENNReal.toReal_nonneg
  set C₁ : ℝ := (n : ℝ) * (C_max / Λ₀ ^ 2) * 4
  have hC₁_nn : 0 ≤ C₁ := by positivity
  set C₂ : ℝ := 4 * (n : ℝ) * C₁ + 4
  have hC₂_nn : 0 ≤ C₂ := by positivity
  set K₀ : ℝ≥0 := Real.toNNReal (√(n : ℝ)) *
    (4 * Sobolev.sobolevMaximalOscConst n * Real.toNNReal Λ₀)
  set C₃ : ℝ := 2 * ((n : ℝ) * (K₀ : ℝ) ^ 2) * C₁ + 2 * C₂
  refine ⟨K₀, C₃, by positivity, fun v Dv hv hE_lt ↦ ?_⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := ballOpens 0 1
  let B₂ : Opens (EuclideanSpace ℝ (Fin n)) := ballOpens 0 (1 / 2)
  let B₄ : Opens (EuclideanSpace ℝ (Fin n)) := ballOpens 0 (1 / 4)
  have hB₁_coe : (B₁ : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 1 := coe_ballOpens _ _
  have hB₂_coe : (B₂ : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 (1 / 2) := coe_ballOpens _ _
  have hB₄_coe : (B₄ : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 (1 / 4) := coe_ballOpens _ _
  have hbdd₁ : IsBounded (B₁ : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hB₁_coe]; exact Metric.isBounded_ball
  have hB₂_fin : IsFiniteMeasure (volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ, hB₂_coe]; exact measure_ball_lt_top⟩
  have hB₂₁ : B₂ ≤ B₁ := by
    change (B₂ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (B₁ : Set (EuclideanSpace ℝ (Fin n)))
    rw [hB₂_coe, hB₁_coe]; exact Metric.ball_subset_ball (by norm_num)
  have hB₄₂ : B₄ ≤ B₂ := by
    change (B₄ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (B₂ : Set (EuclideanSpace ℝ (Fin n)))
    rw [hB₄_coe, hB₂_coe]; exact Metric.ball_subset_ball (by norm_num)
  set E : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  have hdist_int : IntegrableOn (fun x ↦ (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
    rw [← hB₁_coe]; exact hv.integrableOn_distSpecialOrthogonal_sq hbdd₁
  obtain ⟨g, _, hg_grad⟩ := exists_w1p_coords_of_memVectorW12 hv
  let c_avg : Fin n → ℝ := fun i ↦
    ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), TauCeti.W1p.value (g i) y
  let gtilde : Fin n → TauCeti.W1p volume B₂ 2 := fun i ↦
    TauCeti.W1p.restrictL hB₂₁ (g i) - TauCeti.W1p.const (c_avg i)
  have hgtilde_val (i : Fin n) : ∀ᵐ x ∂volume.restrict (B₂ : Set _),
      TauCeti.W1p.value (gtilde i) x = TauCeti.W1p.value (g i) x - c_avg i :=
    w1p_restrict_sub_const_value_ae hB₂₁ (g i) (c_avg i)
  have hgtilde_grad (i : Fin n) : ∀ᵐ x ∂volume.restrict (B₂ : Set _),
      ∀ j : Fin n, TauCeti.W1p.gradient (gtilde i) x j = fderivMatrix (Dv x) i j := by
    have hres_ae := w1p_restrict_sub_const_gradient_ae hB₂₁ (g i) (c_avg i)
    filter_upwards [hres_ae, ae_restrict_of_ae_restrict_of_subset hB₂₁ (hg_grad i)] with x hx1 hx2 j
    rw [hx1, hx2 j]
  have hη_mem_w1p0 (i : Fin n) :
      TauCeti.W1p.contDiffSMul η hη_cd hM_nn (fun x _ ↦ hη_le x) (fun x _ ↦ hgrad_le x)
        (gtilde i) ∈ TauCeti.w1p0Submodule volume B₂ 2 :=
    TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by norm_num) hη_cd hM_nn
      (fun x _ ↦ hη_le x) (fun x _ ↦ hgrad_le x) hη_cpt (by rw [hB₂_coe]; exact hη_ts) (gtilde i)
  let h : Fin n → TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 := fun i ↦
    (TauCeti.W1p0.extendByZeroL (le_top : B₂ ≤ ⊤)
      ⟨_, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 (hη_mem_w1p0 i)⟩).val
  have hh_grad (i : Fin n) : ∀ᵐ x ∂volume,
      TauCeti.W1p.gradient (h i) x =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).indicator
          (fun y ↦ η y • TauCeti.W1p.gradient (gtilde i) y +
            TauCeti.W1p.value (gtilde i) y • _root_.gradient η y) x := by
    have h1 := TauCeti.W1p.gradient_extendByZeroL_contDiffSMul_ae (le_top : B₂ ≤ ⊤) hη_cd hM_nn
      (fun x _ ↦ hη_le x) (fun x _ ↦ hgrad_le x) (gtilde i) (hη_mem_w1p0 i)
    simpa only [Opens.coe_top, Measure.restrict_univ, hB₂_coe] using h1
  let Dv_row (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j ↦ fderivMatrix (Dv x) i j
  let A_small (i : Fin n) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).indicator
      (fun x ↦ if ‖fderivMatrix (Dv x)‖ ≤ 2 * √(n : ℝ) then η x • Dv_row i x else 0)
  let A_big (i : Fin n) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).indicator
      (fun x ↦ if 2 * √(n : ℝ) < ‖fderivMatrix (Dv x)‖ then η x • Dv_row i x else 0)
  let A_cut (i : Fin n) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).indicator
      (fun y ↦ TauCeti.W1p.value (gtilde i) y • _root_.gradient η y)
  have hDv_row_le (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
      ‖Dv_row i x‖ ≤ ‖fderivMatrix (Dv x)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum_sq]
    calc ∑ j : Fin n, ‖Dv_row i x j‖ ^ 2
        = ∑ j : Fin n, (fderivMatrix (Dv x) i j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by simp [Dv_row]
      _ ≤ ∑ r : Fin n, ∑ j : Fin n, (fderivMatrix (Dv x) r j) ^ 2 :=
          Finset.single_le_sum (f := fun r ↦ ∑ j : Fin n, (fderivMatrix (Dv x) r j) ^ 2)
            (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hDv_B₂_meas : AEStronglyMeasurable (fun x ↦ fderivMatrix (Dv x))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))) := by
    have h1 := hv.memLp_fderivMatrix.aestronglyMeasurable; rw [hB₁_coe] at h1
    exact h1.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (by norm_num)) le_rfl)
  have hDv_row_meas (i : Fin n) : AEStronglyMeasurable (Dv_row i)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))) := by
    let rowLin : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun A ↦ WithLp.toLp 2 fun j ↦ A i j
        map_add' := fun _ _ ↦ by ext j; simp
        map_smul' := fun (_ : ℝ) _ ↦ by ext j; simp }
    exact rowLin.continuous_of_finiteDimensional.comp_aestronglyMeasurable hDv_B₂_meas
  have hAsmall_meas (i : Fin n) : AEStronglyMeasurable (A_small i) volume := by
    rw [aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet]
    have hpred := hDv_B₂_meas.norm.aemeasurable.nullMeasurable measurableSet_Iic
      (s := Set.Iic (2 * √(n : ℝ)))
    exact ((hη_cd.continuous.aestronglyMeasurable.smul (hDv_row_meas i)).indicator₀ hpred).congr
      (Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : ‖fderivMatrix (Dv x)‖ ≤ 2 * √(n : ℝ) <;> simp [indicator, hx])
  have hAbig_meas (i : Fin n) : AEStronglyMeasurable (A_big i) volume := by
    rw [aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet]
    have hpred := hDv_B₂_meas.norm.aemeasurable.nullMeasurable measurableSet_Ioi
      (s := Set.Ioi (2 * √(n : ℝ)))
    exact ((hη_cd.continuous.aestronglyMeasurable.smul (hDv_row_meas i)).indicator₀ hpred).congr
      (Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : 2 * √(n : ℝ) < ‖fderivMatrix (Dv x)‖ <;> simp [indicator, hx])
  have hgrad_decomp (i : Fin n) : ∀ᵐ x ∂volume,
      TauCeti.W1p.gradient (h i) x = A_small i x + A_big i x + A_cut i x := by
    have hgt' : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) →
        TauCeti.W1p.gradient (gtilde i) x = Dv_row i x := by
      have h1 := (ae_restrict_iff' B₂.isOpen.measurableSet).mp (hgtilde_grad i)
      exact h1.mono fun x hx hxB ↦ PiLp.ext fun j ↦ hx (hB₂_coe.symm ▸ hxB) j
    filter_upwards [hh_grad i, hgt'] with x hxh hxgt
    rw [hxh]
    by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
    · simp only [A_small, A_big, A_cut, indicator_of_mem hxB, hxgt hxB]
      by_cases hle : ‖fderivMatrix (Dv x)‖ ≤ 2 * √(n : ℝ)
      · simp [hle, not_lt.mpr hle]
      · simp [hle, not_le.mp hle]
    · simp only [A_small, A_big, A_cut, indicator_of_notMem hxB, add_zero]
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ∩
      ⋃ i : Fin n, {x | ENNReal.ofReal (2 * Λ₀) <
        TauCeti.maximalFunction volume (TauCeti.W1p.gradient (h i)) x}
  have hB_meas : MeasurableSet B :=
    Metric.isOpen_ball.measurableSet.inter (MeasurableSet.iUnion fun i ↦
      measurableSet_lt measurable_const (TauCeti.measurable_maximalFunction volume _))
  have hB_sub_B4 : B ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := inter_subset_left
  have hB_sub_B1 : B ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    hB_sub_B4.trans (Metric.ball_subset_ball (by norm_num))
  have hB_sub_big : B ⊆ ⋃ i : Fin n,
      {x | ENNReal.ofReal Λ₀ < TauCeti.maximalFunction volume (A_big i) x} := by
    intro x ⟨hxB4, hxU⟩
    rcases mem_iUnion.mp hxU with ⟨i, hxi⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change ENNReal.ofReal Λ₀ < TauCeti.maximalFunction volume (A_big i) x
    have hM_small :
        TauCeti.maximalFunction volume (A_small i) x ≤ ENNReal.ofReal (2 * √(n : ℝ)) := by
      refine TauCeti.maximalFunction_le fun r hr ↦ ?_
      have hpt : ∀ y, ‖A_small i y‖ₑ ≤ ENNReal.ofReal (2 * √(n : ℝ)) := fun y ↦ by
        rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
        by_cases hyB : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
        · simp only [A_small, indicator_of_mem hyB]
          split_ifs with hle
          · rw [norm_smul, Real.norm_of_nonneg (hη_range y).1]
            exact (mul_le_mul_of_nonneg_right (hη_range y).2 (norm_nonneg _)).trans
              ((one_mul _).le.trans ((hDv_row_le i y).trans hle))
          · rw [norm_zero]; positivity
        · simp only [A_small, indicator_of_notMem hyB, norm_zero]; positivity
      rw [setLAverage_eq]
      calc (∫⁻ y in Metric.ball x r, ‖A_small i y‖ₑ ∂volume) / volume (Metric.ball x r)
          ≤ (∫⁻ _ in Metric.ball x r, ENNReal.ofReal (2 * √(n : ℝ)) ∂volume) /
              volume (Metric.ball x r) :=
            ENNReal.div_le_div_right (lintegral_mono hpt) _
        _ = ENNReal.ofReal (2 * √(n : ℝ)) := by
            rw [lintegral_const, Measure.restrict_apply_univ,
              ENNReal.mul_div_cancel_right (Metric.measure_ball_pos volume x hr).ne'
                measure_ball_lt_top.ne]
    have hM_cut : TauCeti.maximalFunction volume (A_cut i) x ≤ ENNReal.ofReal M_cut :=
      maximalFunction_cutoff_term_le hη_one hM_nn hgrad_le hv hE_lt (hg_grad i) (hgtilde_val i)
        x hxB4
    have hM_le : TauCeti.maximalFunction volume (TauCeti.W1p.gradient (h i)) x ≤
        ENNReal.ofReal Λ₀ + TauCeti.maximalFunction volume (A_big i) x := by
      rw [TauCeti.maximalFunction_congr_ae ((hgrad_decomp i).mono fun y hy ↦ by rw [hy])]
      have h1 := TauCeti.maximalFunction_add_le (f := fun y ↦ A_small i y + A_big i y)
        (g := A_cut i) ((hAsmall_meas i).add (hAbig_meas i)).eNorm x
      have h2 := TauCeti.maximalFunction_add_le (f := A_small i) (g := A_big i)
        (hAsmall_meas i).eNorm x
      have h3 : ENNReal.ofReal (2 * √(n : ℝ)) + ENNReal.ofReal M_cut ≤ ENNReal.ofReal Λ₀ := by
        rw [← ENNReal.ofReal_add (by positivity) hM_cut_nn]
        exact ENNReal.ofReal_le_ofReal (by dsimp [Λ₀]; linarith)
      calc TauCeti.maximalFunction volume (fun y ↦ A_small i y + A_big i y + A_cut i y) x
          ≤ (TauCeti.maximalFunction volume (A_small i) x +
              TauCeti.maximalFunction volume (A_big i) x) +
              TauCeti.maximalFunction volume (A_cut i) x := h1.trans (add_le_add_left h2 _)
        _ ≤ (ENNReal.ofReal (2 * √(n : ℝ)) + ENNReal.ofReal M_cut) +
              TauCeti.maximalFunction volume (A_big i) x :=
            (add_le_add (add_le_add_left hM_small _) hM_cut).trans_eq (by ac_rfl)
        _ ≤ ENNReal.ofReal Λ₀ + TauCeti.maximalFunction volume (A_big i) x :=
            add_le_add_left h3 _
    have h2Λ : ENNReal.ofReal (2 * Λ₀) = ENNReal.ofReal Λ₀ + ENNReal.ofReal Λ₀ := by
      rw [← ENNReal.ofReal_add hΛ₀_pos.le hΛ₀_pos.le, two_mul]
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp ((h2Λ ▸ hxi).trans_le hM_le)
  have hvol_B : (volume B).toReal ≤ C₁ * E := by
    have hBi_bound (i : Fin n) :
        volume {x | ENNReal.ofReal Λ₀ < TauCeti.maximalFunction volume (A_big i) x} ≤
          TauCeti.maximalFunctionConst n 2 / ENNReal.ofReal (Λ₀ ^ 2) * ENNReal.ofReal (4 * E) := by
      let S_i : Set (EuclideanSpace ℝ (Fin n)) :=
        {x | ENNReal.ofReal Λ₀ < TauCeti.maximalFunction volume (A_big i) x}
      have hS_meas : MeasurableSet S_i :=
        measurableSet_lt measurable_const (TauCeti.measurable_maximalFunction volume _)
      have hmarkov : ENNReal.ofReal (Λ₀ ^ 2) * volume S_i ≤
          ∫⁻ x, (TauCeti.maximalFunction volume (A_big i) x) ^ (2 : ℝ) ∂volume := by
        rw [← setLIntegral_const, ← lintegral_indicator hS_meas]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ S_i
        · rw [indicator_of_mem hx]
          have h2 := ENNReal.rpow_le_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2)
          rwa [ENNReal.rpow_two, ← ENNReal.ofReal_pow hΛ₀_pos.le 2] at h2
        · simp [indicator_of_notMem hx]
      have hHL : ∫⁻ x, (TauCeti.maximalFunction volume (A_big i) x) ^ (2 : ℝ) ∂volume ≤
          TauCeti.maximalFunctionConst n 2 * ∫⁻ x, ‖A_big i x‖ₑ ^ (2 : ℝ) ∂volume := by
        simpa only [finrank_euclideanSpace_fin] using
          TauCeti.lintegral_rpow_maximalFunction_le volume (hAbig_meas i).eNorm (p :=
            2) (by norm_num)
      have hAbig_L2 : ∫⁻ x, ‖A_big i x‖ₑ ^ (2 : ℝ) ∂volume ≤ ENNReal.ofReal (4 * E) := by
        have hpt : ∀ x, ‖A_big i x‖ₑ ^ (2 : ℝ) ≤
            (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
              (fun y ↦ ENNReal.ofReal (4 * (fderivMatrix (Dv y)).distSpecialOrthogonal ^ 2)) x := by
          intro x
          by_cases hxB₂ : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
          · rw [indicator_of_mem (Metric.ball_subset_ball (by norm_num) hxB₂)]
            simp only [A_big, indicator_of_mem hxB₂]
            split_ifs with hgt
            · have hnorm : ‖η x • Dv_row i x‖ ≤
                  2 * (fderivMatrix (Dv x)).distSpecialOrthogonal := by
                rw [norm_smul, Real.norm_of_nonneg (hη_range x).1]
                exact (mul_le_mul_of_nonneg_right (hη_range x).2 (norm_nonneg _)).trans
                  ((one_mul _).le.trans ((hDv_row_le i x).trans
                    (norm_le_two_mul_distSpecialOrthogonal_of_le hgt.le)))
              rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
              refine ENNReal.ofReal_le_ofReal ?_
              have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2; linarith
            · simp
          · simp only [A_big, indicator_of_notMem hxB₂, eNorm_zero,
              ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), zero_le]
        calc ∫⁻ x, ‖A_big i x‖ₑ ^ (2 : ℝ) ∂volume
            ≤ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
                ENNReal.ofReal (4 * (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2) ∂volume := by
              rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]; exact lintegral_mono hpt
          _ = ENNReal.ofReal (4 * E) := by
              rw [← integral_const_mul]
              exact (ofReal_integral_eq_lintegral_ofReal (hdist_int.const_mul 4)
                (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
      have hcomb : volume S_i * ENNReal.ofReal (Λ₀ ^ 2) ≤
          TauCeti.maximalFunctionConst n 2 * ENNReal.ofReal (4 * E) := by
        rw [mul_comm]; exact hmarkov.trans (hHL.trans (mul_le_mul_right hAbig_L2 _))
      have h3 := (ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hΛ₀_pos)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr hcomb
      rwa [ENNReal.mul_div_right_comm] at h3
    have hB_enn : volume B ≤
        (n : ℝ≥0∞) * (TauCeti.maximalFunctionConst n 2 / ENNReal.ofReal (Λ₀ ^ 2) *
          ENNReal.ofReal (4 * E)) :=
      (measure_mono hB_sub_big).trans ((measure_iUnion_fintype_le volume _).trans
        ((Finset.sum_le_sum fun i _ ↦ hBi_bound i).trans_eq (by simp)))
    have hfin_rhs : (n : ℝ≥0∞) * (TauCeti.maximalFunctionConst n 2 / ENNReal.ofReal (Λ₀ ^ 2) *
        ENNReal.ofReal (4 * E)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
        (ENNReal.mul_ne_top (ENNReal.div_ne_top (TauCeti.maximalFunctionConst_ne_top n 2)
          (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hΛ₀_pos)).ne') ENNReal.ofReal_ne_top)
    have htoReal := ENNReal.toReal_mono hfin_rhs hB_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (sq_nonneg Λ₀), ENNReal.toReal_ofReal (by positivity)] at htoReal
    exact htoReal.trans_eq (by dsimp [C₁, C_max]; ring)
  have hB_fin : volume B ≠ ⊤ := ((measure_mono hB_sub_B4).trans_lt measure_ball_lt_top).ne
  have hDv_int_B : IntegrableOn (fun x ↦ ‖fderivMatrix (Dv x)‖ ^ 2) B volume := by
    have h1 : IntegrableOn (fun x ↦ ‖fderivMatrix (Dv x)‖ ^ 2) (B₁ : Set _) volume :=
      hv.memLp_fderivMatrix.norm.integrable_sq
    rw [hB₁_coe] at h1; exact h1.mono_set hB_sub_B1
  have hDv_B : ∫ x in B, ‖fderivMatrix (Dv x)‖ ^ 2 ≤ C₂ * E := by
    have hdist_B := hdist_int.mono_set hB_sub_B1
    have hmono := integral_mono hDv_int_B ((integrableOn_const hB_fin).add (hdist_B.const_mul 4))
      fun x ↦ norm_sq_le_four_dim_add_four_dist_sq (fderivMatrix (Dv x))
    simp only [Pi.add_apply] at hmono
    rw [integral_add (integrableOn_const hB_fin) (hdist_B.const_mul 4), setIntegral_const,
      smul_eq_mul, Measure.real_def, integral_const_mul] at hmono
    have hEB_le : ∫ x in B, (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2 ≤ E :=
      setIntegral_mono_set hdist_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hB_sub_B1, measure_empty]))
    have h1 : (volume B).toReal * (4 * (n : ℝ)) ≤ (C₁ * E) * (4 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hvol_B (by positivity)
    dsimp [C₂]; linarith
  have hh_grad_B4 (i : Fin n) : ∀ᵐ x ∂volume.restrict (B₄ : Set _),
      ∀ j : Fin n, TauCeti.W1p.gradient (h i) x j = fderivMatrix (Dv x) i j := by
    filter_upwards [ae_restrict_mem B₄.isOpen.measurableSet, ae_restrict_of_ae (hh_grad i),
      ae_restrict_of_ae_restrict_of_subset hB₄₂ (hgtilde_grad i)] with x hxB₄ h1x h2x j
    rw [hB₄_coe] at hxB₄
    have hx38 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8) :=
      Metric.ball_subset_ball (by norm_num) hxB₄
    have hxB₂ : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
      Metric.ball_subset_ball (by norm_num) hxB₄
    rw [h1x, indicator_of_mem hxB₂, (hη_one x hx38).1, (hη_one x hx38).2, one_smul, smul_zero,
      add_zero, h2x j]
  obtain ⟨vtilde, hvtilde_lip, hagree⟩ :=
    exists_lipschitz_extension_agree_ae hΛ₀_pos h hh_grad_B4
  refine ⟨vtilde, hvtilde_lip, ?_⟩
  have hB₄_bdd : IsBounded (B₄ : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hB₄_coe]; exact Metric.isBounded_ball
  have hvtilde_w12 : MemVectorW12 B₄ vtilde (fderiv ℝ vtilde) :=
    memVectorW12_of_lipschitzOnWith hB₄_bdd hvtilde_lip.lipschitzOnWith
  have hdiff_int_B₄ : IntegrableOn
      (fun x ↦ ‖fderivMatrix (fderiv ℝ vtilde x) - fderivMatrix (Dv x)‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) volume := by
    have hDv_B₄ : MemLp (fun x ↦ fderivMatrix (Dv x)) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))) := by
      have h1 := hv.memLp_fderivMatrix; rw [hB₁_coe] at h1
      exact h1.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (by norm_num)) le_rfl)
    have hvtilde_B₄ : MemLp (fun x ↦ fderivMatrix (fderiv ℝ vtilde x)) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))) := by
      rw [← hB₄_coe]; exact hvtilde_w12.memLp_fderivMatrix
    exact (hvtilde_B₄.sub hDv_B₄).norm.integrable_sq
  have hB₄_le_B : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
      ‖fderivMatrix (fderiv ℝ vtilde x) - fderivMatrix (Dv x)‖ ^ 2 ≤
      ∫ x in B, ‖fderivMatrix (fderiv ℝ vtilde x) - fderivMatrix (Dv x)‖ ^ 2 := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_indicator hB_meas]
    refine integral_mono_ae (hdiff_int_B₄.integrable_indicator Metric.isOpen_ball.measurableSet)
      ((hdiff_int_B₄.mono_set hB_sub_B4).integrable_indicator hB_meas) ?_
    filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hagree] with x hag
    by_cases hxB₄ : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)
    · by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB₄, indicator_of_mem hxB]
      · rw [indicator_of_mem hxB₄, indicator_of_notMem hxB, hag hxB₄ hxB, sub_self, norm_zero,
          zero_pow two_ne_zero]
    · rw [indicator_of_notMem hxB₄]; exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
  have hB_bound : ∫ x in B, ‖fderivMatrix (fderiv ℝ vtilde x) - fderivMatrix (Dv x)‖ ^ 2 ≤
      2 * ((n : ℝ) * (K₀ : ℝ) ^ 2) * (volume B).toReal +
        2 * ∫ x in B, ‖fderivMatrix (Dv x)‖ ^ 2 := by
    have hpt : ∀ x, ‖fderivMatrix (fderiv ℝ vtilde x) - fderivMatrix (Dv x)‖ ^ 2 ≤
        2 * ((n : ℝ) * (K₀ : ℝ) ^ 2) + 2 * ‖fderivMatrix (Dv x)‖ ^ 2 := fun x ↦ by
      have h1 : ‖fderivMatrix (fderiv ℝ vtilde x)‖ ≤ √(n : ℝ) * (K₀ : ℝ) :=
        (norm_fderivMatrix_le _).trans (mul_le_mul_of_nonneg_left
          (norm_fderiv_le_of_lipschitz ℝ hvtilde_lip) (Real.sqrt_nonneg _))
      have h2 : ‖fderivMatrix (fderiv ℝ vtilde x)‖ ^ 2 ≤ (n : ℝ) * (K₀ : ℝ) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)])
      have htri : ‖fderivMatrix (fderiv ℝ vtilde x) - fderivMatrix (Dv x)‖ ^ 2 ≤
          2 * ‖fderivMatrix (fderiv ℝ vtilde x)‖ ^ 2 + 2 * ‖fderivMatrix (Dv x)‖ ^ 2 := by
        simpa only [sub_zero, zero_sub, norm_neg, add_comm] using
          norm_sub_sq_le_two_add_two (fderivMatrix (fderiv ℝ vtilde x)) 0 (fderivMatrix (Dv x))
      linarith
    have hmono := integral_mono (hdiff_int_B₄.mono_set hB_sub_B4)
      ((integrableOn_const hB_fin).add (hDv_int_B.const_mul 2)) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add (integrableOn_const hB_fin) (hDv_int_B.const_mul 2), setIntegral_const,
      smul_eq_mul, Measure.real_def, integral_const_mul] at hmono
    exact hmono.trans_eq (by rw [mul_comm (volume B).toReal])
  have h1 : 2 * ((n : ℝ) * (K₀ : ℝ) ^ 2) * (volume B).toReal ≤
      2 * ((n : ℝ) * (K₀ : ℝ) ^ 2) * (C₁ * E) :=
    mul_le_mul_of_nonneg_left hvol_B (by positivity)
  calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
        ‖fderivMatrix (fderiv ℝ vtilde x) - fderivMatrix (Dv x)‖ ^ 2
      ≤ 2 * ((n : ℝ) * (K₀ : ℝ) ^ 2) * (volume B).toReal +
          2 * ∫ x in B, ‖fderivMatrix (Dv x)‖ ^ 2 := hB₄_le_B.trans hB_bound
    _ ≤ C₃ * E := by dsimp [C₃]; linarith

/-- **Interior $L^2$ geometric rigidity on the unit ball**: for every dimension `n ≥ 2`, there
exists `C > 0` depending only on `n` such that every `(v, Dv) ∈ W^{1,2}(B(0, 1), ℝⁿ)` admits a
rotation `R ∈ SO(n)` satisfying
`∫_{B(0, 1/32)} ‖Dv - R‖² ≤ C * ∫_{B(0, 1)} dist(Dv, SO(n))²`. -/
theorem exists_interior_ball_rigidity_unitBall {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (Dv : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
        MemVectorW12 (ballOpens 0 1) v Dv →
        ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32),
            ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
              C * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
                (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2 := by
  obtain ⟨K₀, C₃, hC₃_nn, happrox⟩ := exists_lipschitz_approx_of_small_energy n
  obtain ⟨C_Lip, hCLip_pos, hCLip⟩ := exists_lipschitz_interior_rigidity_unitBall hn K₀
  set V₃₂ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32))).toReal
  set C_large : ℝ := 2 + 8 * (n : ℝ) * V₃₂
  set C_small : ℝ := 2 * C_Lip * (2 + 2 * C₃) + 2 * C₃
  set C : ℝ := max C_large C_small + 1
  have hC_pos : 0 < C := by
    have hV_nn : 0 ≤ V₃₂ := ENNReal.toReal_nonneg
    have hCl_nn : 0 ≤ C_large := by positivity
    linarith [le_max_left C_large C_small]
  refine ⟨C, hC_pos, fun v Dv hv ↦ ?_⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := ballOpens 0 1
  have hB₁_coe : (B₁ : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 1 := coe_ballOpens _ _
  have hbdd₁ : IsBounded (B₁ : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hB₁_coe]; exact Metric.isBounded_ball
  set E : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  have hdist_int : IntegrableOn (fun x ↦ (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
    rw [← hB₁_coe]; exact hv.integrableOn_distSpecialOrthogonal_sq hbdd₁
  by_cases hE_large : 1 ≤ E
  · refine ⟨1, Submonoid.one_mem _, ?_⟩
    have hnorm1 : IntegrableOn (fun x ↦ ‖fderivMatrix (Dv x) - 1‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
      rw [← hB₁_coe]; exact hv.integrableOn_norm_sub_sq hbdd₁ 1
    have hle := large_energy_rigidity_ball (by norm_num : (1 / 32 : ℝ) ≤ 1)
      (hnorm1.mono_set (Metric.ball_subset_ball (by norm_num))) hdist_int hE_large
    have hCC : C_large ≤ C := by dsimp [C]; linarith [le_max_left C_large C_small]
    exact hle.trans (mul_le_mul_of_nonneg_right hCC hE_nn)
  · push Not at hE_large
    obtain ⟨vtilde, hvtilde_lip, hdiff_bound⟩ := happrox v Dv hv hE_large
    let v_sc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ (4 : ℝ) • vtilde ((1 / 4 : ℝ) • y)
    have hv_sc_lip : LipschitzWith K₀ v_sc := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
      have h1 : dist (v_sc x) (v_sc y) =
          4 * dist (vtilde ((1 / 4 : ℝ) • x)) (vtilde ((1 / 4 : ℝ) • y)) := by
        simp only [v_sc, dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have h2 : dist ((1 / 4 : ℝ) • x) ((1 / 4 : ℝ) • y) = (1 / 4 : ℝ) * dist x y := by
        simp only [dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      rw [h1]
      calc 4 * dist (vtilde ((1 / 4 : ℝ) • x)) (vtilde ((1 / 4 : ℝ) • y))
          ≤ 4 * ((K₀ : ℝ) * dist ((1 / 4 : ℝ) • x) ((1 / 4 : ℝ) • y)) :=
            mul_le_mul_of_nonneg_left (hvtilde_lip.dist_le_mul _ _) (by norm_num)
        _ = (K₀ : ℝ) * dist x y := by rw [h2]; ring
    obtain ⟨R, hR, hR_sc⟩ := hCLip v_sc hv_sc_lip.lipschitzOnWith
    have hfderiv_sc : ∀ᵐ y ∂volume, fderiv ℝ v_sc y = fderiv ℝ vtilde ((1 / 4 : ℝ) • y) := by
      let T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
        ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 4 : ℝ) (by norm_num))
      have hdiff_ae : ∀ᵐ y ∂volume, DifferentiableAt ℝ vtilde (T y) := by
        have hnull : volume {x | ¬ DifferentiableAt ℝ vtilde x} = 0 :=
          ae_iff.mp hvtilde_lip.ae_differentiableAt
        rw [ae_iff]
        have h1 := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure
          (EuclideanSpace ℝ (Fin n)))) T.toLinearEquiv {x | ¬ DifferentiableAt ℝ vtilde x}
        simpa [hnull] using h1
      filter_upwards [hdiff_ae] with y hy
      have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) • z)
          ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
        (hasFDerivAt_id y).const_smul (1 / 4 : ℝ)
      have hcomp : HasFDerivAt v_sc
          ((4 : ℝ) • ((fderiv ℝ vtilde ((1 / 4 : ℝ) • y)).comp
            ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y :=
        (hy.hasFDerivAt.comp y hlin).const_smul (4 : ℝ)
      rw [hcomp.fderiv]; ext z; simp [smul_smul]
    have hR_vtilde : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32),
        ‖fderivMatrix (fderiv ℝ vtilde x) - R‖ ^ 2 ≤
        C_Lip * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
          (fderivMatrix (fderiv ℝ vtilde x)).distSpecialOrthogonal ^ 2 := by
      have hlhs : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
          ‖fderivMatrix (fderiv ℝ v_sc y) - R‖ ^ 2 =
          ((1 / 4 : ℝ) ^ n)⁻¹ *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32),
              ‖fderivMatrix (fderiv ℝ vtilde x) - R‖ ^ 2 := by
        calc ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
              ‖fderivMatrix (fderiv ℝ v_sc y) - R‖ ^ 2
            = ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
                ‖fderivMatrix (fderiv ℝ vtilde ((1 / 4 : ℝ) • y + 0)) - R‖ ^ 2 :=
              integral_congr_ae ((ae_restrict_of_ae hfderiv_sc).mono fun y hy ↦ by
                dsimp only; rw [add_zero, hy])
          _ = ((1 / 4 : ℝ) ^ n)⁻¹ *
                ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32),
                  ‖fderivMatrix (fderiv ℝ vtilde x) - R‖ ^ 2 := by
              have hrad : (1 / 4 : ℝ) * (1 / 8) = 1 / 32 := by norm_num
              have hcv := setIntegral_ball_comp_smul_add (0 : EuclideanSpace ℝ (Fin n))
                (by norm_num : (0 : ℝ) < 1 / 4) (ρ := 1 / 8)
                (fun x ↦ ‖fderivMatrix (fderiv ℝ vtilde x) - R‖ ^ 2)
              rwa [hrad] at hcv
      have hrhs : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          (fderivMatrix (fderiv ℝ v_sc y)).distSpecialOrthogonal ^ 2 =
          ((1 / 4 : ℝ) ^ n)⁻¹ *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
              (fderivMatrix (fderiv ℝ vtilde x)).distSpecialOrthogonal ^ 2 := by
        calc ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
              (fderivMatrix (fderiv ℝ v_sc y)).distSpecialOrthogonal ^ 2
            = ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
                (fderivMatrix (fderiv ℝ vtilde ((1 / 4 : ℝ) • y + 0))).distSpecialOrthogonal ^ 2 :=
              integral_congr_ae ((ae_restrict_of_ae hfderiv_sc).mono fun y hy ↦ by
                dsimp only; rw [add_zero, hy])
          _ = ((1 / 4 : ℝ) ^ n)⁻¹ *
                ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
                  (fderivMatrix (fderiv ℝ vtilde x)).distSpecialOrthogonal ^ 2 := by
              have hcv := setIntegral_ball_comp_smul_add (0 : EuclideanSpace ℝ (Fin n))
                (by norm_num : (0 : ℝ) < 1 / 4) (ρ := 1)
                (fun x ↦ (fderivMatrix (fderiv ℝ vtilde x)).distSpecialOrthogonal ^ 2)
              rwa [mul_one] at hcv
      rw [hlhs, hrhs, mul_left_comm] at hR_sc
      have hfac_pos : 0 < ((1 / 4 : ℝ) ^ n)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) n)
      exact le_of_mul_le_mul_left hR_sc hfac_pos
    let B₄ : Opens (EuclideanSpace ℝ (Fin n)) := ballOpens 0 (1 / 4)
    have hB₄_coe : (B₄ : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 (1 / 4) :=
      coe_ballOpens _ _
    have hB₄_bdd : IsBounded (B₄ : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [hB₄_coe]; exact Metric.isBounded_ball
    have hvtilde_w12 : MemVectorW12 B₄ vtilde (fderiv ℝ vtilde) :=
      memVectorW12_of_lipschitzOnWith hB₄_bdd hvtilde_lip.lipschitzOnWith
    have hdist_vtilde_int : IntegrableOn
        (fun x ↦ (fderivMatrix (fderiv ℝ vtilde x)).distSpecialOrthogonal ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) volume := by
      rw [← hB₄_coe]; exact hvtilde_w12.integrableOn_distSpecialOrthogonal_sq hB₄_bdd
    have hdist_v_B₄ := hdist_int.mono_set (Metric.ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1))
    have hdiff_int_B₄ : IntegrableOn
        (fun x ↦ ‖fderivMatrix (fderiv ℝ vtilde x) - fderivMatrix (Dv x)‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) volume := by
      have hDv_B₄ : MemLp (fun x ↦ fderivMatrix (Dv x)) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))) := by
        have h1 := hv.memLp_fderivMatrix; rw [hB₁_coe] at h1
        exact h1.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (by norm_num)) le_rfl)
      have hvtilde_B₄ : MemLp (fun x ↦ fderivMatrix (fderiv ℝ vtilde x)) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))) := by
        rw [← hB₄_coe]; exact hvtilde_w12.memLp_fderivMatrix
      exact (hvtilde_B₄.sub hDv_B₄).norm.integrable_sq
    have hEvtilde_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
        (fderivMatrix (fderiv ℝ vtilde x)).distSpecialOrthogonal ^ 2 ≤ (2 + 2 * C₃) * E := by
      have hmono := integral_mono hdist_vtilde_int
        ((hdist_v_B₄.const_mul 2).add (hdiff_int_B₄.const_mul 2))
        fun x ↦ dist_sq_le_two_add_two_sub (fderivMatrix (fderiv ℝ vtilde x)) (fderivMatrix (Dv x))
      simp only [Pi.add_apply] at hmono
      rw [integral_add (hdist_v_B₄.const_mul 2) (hdiff_int_B₄.const_mul 2),
        integral_const_mul, integral_const_mul] at hmono
      have hEB₄_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
          (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2 ≤ E :=
        setIntegral_mono_set hdist_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (MeasureTheory.ae_subset.mpr (by
            rw [Set.sdiff_eq_empty.mpr (Metric.ball_subset_ball (by norm_num)), measure_empty]))
      linarith
    refine ⟨R, hR, ?_⟩
    have hsub32_4 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := Metric.ball_subset_ball (by norm_num)
    have hvR_1 : IntegrableOn (fun x ↦ ‖fderivMatrix (Dv x) - R‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
      rw [← hB₁_coe]; exact hv.integrableOn_norm_sub_sq hbdd₁ R
    have hvtildeR_4 : IntegrableOn (fun x ↦ ‖fderivMatrix (fderiv ℝ vtilde x) - R‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) volume := by
      rw [← hB₄_coe]; exact hvtilde_w12.integrableOn_norm_sub_sq hB₄_bdd R
    have hmonoR := integral_mono (hvR_1.mono_set (Metric.ball_subset_ball (by norm_num)))
      (((hvtildeR_4.mono_set hsub32_4).const_mul 2).add
        ((hdiff_int_B₄.mono_set hsub32_4).const_mul 2))
      fun x ↦ by
        dsimp only [Pi.add_apply]
        rw [norm_sub_rev (fderivMatrix (fderiv ℝ vtilde x)) (fderivMatrix (Dv x))]
        exact norm_sub_sq_le_two_add_two (fderivMatrix (Dv x))
          (fderivMatrix (fderiv ℝ vtilde x)) R
    simp only [Pi.add_apply] at hmonoR
    rw [integral_add ((hvtildeR_4.mono_set hsub32_4).const_mul 2)
      ((hdiff_int_B₄.mono_set hsub32_4).const_mul 2),
      integral_const_mul, integral_const_mul] at hmonoR
    have hdiff32_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32),
        ‖fderivMatrix (fderiv ℝ vtilde x) - fderivMatrix (Dv x)‖ ^ 2 ≤ C₃ * E :=
      (setIntegral_mono_set hdiff_int_B₄ (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub32_4, measure_empty]))
        ).trans hdiff_bound
    have hR_vtilde_bound : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32),
        ‖fderivMatrix (fderiv ℝ vtilde x) - R‖ ^ 2 ≤ C_Lip * ((2 + 2 * C₃) * E) :=
      hR_vtilde.trans (mul_le_mul_of_nonneg_left hEvtilde_le hCLip_pos.le)
    have hCs_le : C_small ≤ C := by dsimp [C]; linarith [le_max_right C_large C_small]
    have hfinal : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32),
        ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤ C_small * E := by dsimp [C_small]; linarith
    exact hfinal.trans (mul_le_mul_of_nonneg_right hCs_le hE_nn)

end UnitBallRigidity

/-! ### 3. Scale- and Translation-Invariant Interior Ball Rigidity -/

section GeneralBallRigidity

/-- **Scale- and translation-invariant interior ball $L^2$ geometric rigidity**: for every
dimension `n ≥ 2`, there exists `C > 0` depending only on `n` such that for every center `x₀`,
every radius `r > 0`, and every `(v, Dv) ∈ W^{1,2}(B(x₀, r), ℝⁿ)`, there exists a rotation
`R ∈ SO(n)` satisfying
`∫_{B(x₀, r/32)} ‖Dv - R‖² ≤ C * ∫_{B(x₀, r)} dist(Dv, SO(n))²`. -/
theorem exists_interior_ball_rigidity {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (Dv : EuclideanSpace ℝ (Fin n) →
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
          MemVectorW12 (ballOpens x₀ r) v Dv →
          ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
            ∫ x in Metric.ball x₀ ((1 / 32 : ℝ) * r), ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
              C * ∫ x in Metric.ball x₀ r,
                (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2 := by
  obtain ⟨C, hC_pos, hunit⟩ := exists_interior_ball_rigidity_unitBall hn
  refine ⟨C, hC_pos, fun x₀ r hr v Dv hv ↦ ?_⟩
  have hball_eq : ballOpens x₀ r = Opens.vadd x₀ (Opens.smulPos hr (ballOpens 0 1)) := by
    apply Opens.ext
    ext y
    change y ∈ ballOpens x₀ r ↔ y ∈ Opens.vadd x₀ (Opens.smulPos hr (ballOpens 0 1))
    rw [mem_ballOpens, Opens.mem_vadd, Opens.mem_smulPos hr, mem_ballOpens, Metric.mem_ball,
      Metric.mem_ball, dist_eq_norm, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
  rw [hball_eq] at hv
  have hv_pull : MemVectorW12 (ballOpens 0 1)
      (fun y ↦ r⁻¹ • v (r • y + x₀)) (fun y ↦ Dv (r • y + x₀)) :=
    (hv.vadd_pullback x₀).smulPos_pullback hr
  obtain ⟨R, hR, hR_unit⟩ := hunit _ _ hv_pull
  refine ⟨R, hR, ?_⟩
  have hlhs := setIntegral_ball_comp_smul_add x₀ hr (ρ := 1 / 32)
    (fun x ↦ ‖fderivMatrix (Dv x) - R‖ ^ 2)
  have hrhs := setIntegral_ball_comp_smul_add x₀ hr (ρ := 1)
    (fun x ↦ (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2)
  rw [hlhs, hrhs, mul_one, mul_comm r (1 / 32 : ℝ), mul_left_comm] at hR_unit
  have hfac_pos : 0 < (r ^ n)⁻¹ := inv_pos.mpr (pow_pos hr n)
  exact le_of_mul_le_mul_left hR_unit hfac_pos

end GeneralBallRigidity

end PaperLib.GeometricRigidity
