module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brezzi–Rappaz–Raviart Nonsingular Approximation Theory

This module formalizes the abstract Banach-space approximation theory of Brezzi, Rappaz, and
Raviart (1980) and Girault and Raviart (1986, Chapter IV, Theorem 3.3) for nonsingular solutions
of nonlinear operator equations $u + T(G(u)) = 0$ by discrete problems $u_h + T_h(G(u_h)) = 0$.

All results are stated universe-polymorphically over real Banach spaces and proved under standard
Lean axioms.

## Main declarations

* `FiniteElement.tendsto_opNorm_comp_of_isCompactOperator`,
  `FiniteElement.tendsto_opNorm_comp_of_isCompactOperator_nat`: operator-norm convergence of
  `S i ∘L ι_emb` to `0` from pointwise convergence and uniform bounds (or Banach–Steinhaus on
  sequences) against a compact operator `ι_emb`.
* `FiniteElement.neumannPerturbEquiv`,
  `FiniteElement.neumannPerturbEquiv_toContinuousLinearMap`,
  `FiniteElement.neumannPerturbEquiv_apply`,
  `FiniteElement.norm_neumannPerturbEquiv_symm_le`,
  `FiniteElement.continuousLinearEquiv_of_norm_sub_mul_lt_one`,
  `FiniteElement.exists_cle_of_norm_sub_mul_le_half`: Neumann-series invertibility and explicit
  inverse-norm bounds for perturbations of continuous linear isomorphisms.
* `FiniteElement.lipschitzOnWith_fderiv_of_norm_fderiv2_le`,
  `FiniteElement.lipschitzOnWith_nnreal_fderiv_of_norm_fderiv2_le`: local Lipschitz continuity of
  the Fréchet derivative of a `C²` map with bounded second Fréchet derivative on a closed ball.
* `FiniteElement.existsUnique_approx_zero_of_nonsingular_equiv`,
  `FiniteElement.existsUnique_approx_zero_of_nonsingular`,
  `FiniteElement.existsUnique_approx_zero_of_contDiff_compact`,
  `FiniteElement.existsUnique_approx_zero_of_contDiff_compact_nat`: the Brezzi–Rappaz–Raviart /
  Girault–Raviart nonsingular approximation theorem establishing local existence, uniqueness on
  every shrinking ball, optimal a priori error bounds, and convergence of discrete solutions.

## References

* Matthias Chung, Justin Krueger, Honghu Liu, *Least-Squares Finite Element Method for Ordinary
  Differential Equations*, arXiv:2109.15133 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace FiniteElement

/-! ### 1. Compact-Operator Norm Convergence from Pointwise Convergence -/

section CompactNormConvergence

variable {X Y Z ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Pointwise convergence to zero of an eventually uniformly bounded family of continuous linear
maps `S i : Y →L[ℝ] X` upgrades to operator-norm convergence of `(S i).comp ι_emb` whenever
`ι_emb : Z →L[ℝ] Y` is a compact operator. -/
theorem tendsto_opNorm_comp_of_isCompactOperator {l : Filter ι}
    {ι_emb : Z →L[ℝ] Y} {S : ι → Y →L[ℝ] X}
    (hcomp : IsCompactOperator ι_emb)
    (hbound : ∃ M : ℝ, ∀ᶠ i in l, ‖S i‖ ≤ M)
    (hpt : ∀ y : Y, Tendsto (fun i ↦ S i y) l (𝓝 0)) :
    Tendsto (fun i ↦ ‖(S i).comp ι_emb‖) l (𝓝 0) := by
  classical
  obtain ⟨K, hK, hsub⟩ :=
    (show IsCompactOperator ι_emb.toLinearMap from hcomp).image_closedBall_subset_compact 1
  obtain ⟨M, hM⟩ := hbound
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M' : ℝ := max M 0 + 1 with hM'_def
  have hM'_pos : 0 < M' := by positivity
  have hM_le : M ≤ M' := by linarith [le_max_left M 0]
  set δ : ℝ := ε / (4 * M') with hδ_def
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded δ hδ_pos
  have hpt_t : ∀ y ∈ ht_fin.toFinset, ∀ᶠ i in l, ‖S i y‖ < ε / 4 := by
    intro y _
    have hy := Metric.tendsto_nhds.mp (hpt y) (ε / 4) (by positivity)
    filter_upwards [hy] with i hi
    simpa [dist_zero_right] using hi
  have hall_t : ∀ᶠ i in l, ∀ y ∈ ht_fin.toFinset, ‖S i y‖ < ε / 4 :=
    (Filter.eventually_all_finset ht_fin.toFinset).mpr hpt_t
  filter_upwards [hM, hall_t] with i hiM hit
  have hnorm_le : ‖(S i).comp ι_emb‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    by_cases hz : z = 0
    · simp [hz]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      set z₀ : Z := (‖z‖⁻¹ : ℝ) • z
      have hz₀_norm : ‖z₀‖ = 1 := by
        simp [z₀, norm_smul, inv_mul_cancel₀ hz_pos.ne']
      have hz₀_mem : ι_emb z₀ ∈ K :=
        hsub ⟨z₀, by simp [Metric.mem_closedBall, dist_zero_right, hz₀_norm], rfl⟩
      obtain ⟨y, hy_t, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hz₀_mem)
      have hy_dist : ‖ι_emb z₀ - y‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      have hy_Si : ‖S i y‖ < ε / 4 := hit y (ht_fin.mem_toFinset.mpr hy_t)
      have hSi_le : ‖S i‖ ≤ M' := hiM.trans hM_le
      have hunit : ‖S i (ι_emb z₀)‖ ≤ ε / 2 := by
        calc
          ‖S i (ι_emb z₀)‖ = ‖S i (ι_emb z₀ - y) + S i y‖ := by
            rw [map_sub, sub_add_cancel]
          _ ≤ ‖S i (ι_emb z₀ - y)‖ + ‖S i y‖ := norm_add_le _ _
          _ ≤ ‖S i‖ * ‖ι_emb z₀ - y‖ + ‖S i y‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ M' * δ + ε / 4 := by
            have h1 : ‖S i‖ * ‖ι_emb z₀ - y‖ ≤ M' * δ :=
              mul_le_mul hSi_le hy_dist.le (norm_nonneg _) hM'_pos.le
            linarith
          _ = ε / 2 := by
            rw [hδ_def]
            field_simp [hM'_pos.ne']
            ring
      have hz_eq : z = ‖z‖ • z₀ := by
        simp [z₀, smul_smul, mul_inv_cancel₀ hz_pos.ne']
      calc
        ‖((S i).comp ι_emb) z‖ = ‖‖z‖ • S i (ι_emb z₀)‖ := by
          conv_lhs => rw [hz_eq]
          simp [ContinuousLinearMap.comp_apply, map_smul]
        _ = ‖z‖ * ‖S i (ι_emb z₀)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hz_pos]
        _ ≤ ‖z‖ * (ε / 2) := mul_le_mul_of_nonneg_left hunit hz_pos.le
        _ = ε / 2 * ‖z‖ := mul_comm _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

/-- Sequence specialization of `tendsto_opNorm_comp_of_isCompactOperator` on a real Banach space
`Y`: pointwise convergence to zero of `S n : Y →L[ℝ] X` yields uniform boundedness by the
Banach–Steinhaus theorem and hence operator-norm convergence of `(S n).comp ι_emb` to zero. -/
theorem tendsto_opNorm_comp_of_isCompactOperator_nat [CompleteSpace Y]
    {ι_emb : Z →L[ℝ] Y} {S : ℕ → Y →L[ℝ] X}
    (hcomp : IsCompactOperator ι_emb)
    (hpt : ∀ y : Y, Tendsto (fun n ↦ S n y) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(S n).comp ι_emb‖) atTop (𝓝 0) := by
  have hpt_bdd : ∀ y : Y, ∃ C : ℝ, ∀ n : ℕ, ‖S n y‖ ≤ C := by
    intro y
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpt y) 1 zero_lt_one
    refine ⟨1 + ∑ k ∈ Finset.range N, ‖S k y‖, fun n ↦ ?_⟩
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ‖S k y‖ :=
      Finset.sum_nonneg fun k _ ↦ norm_nonneg _
    by_cases hn : n < N
    · have hle : ‖S n y‖ ≤ ∑ k ∈ Finset.range N, ‖S k y‖ :=
        Finset.single_le_sum (f := fun k ↦ ‖S k y‖) (fun k _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hn)
      linarith
    · have hlt : ‖S n y‖ < 1 := by
        simpa [dist_zero_right] using hN n (not_lt.mp hn)
      linarith
  obtain ⟨M, hM⟩ := banach_steinhaus hpt_bdd
  exact tendsto_opNorm_comp_of_isCompactOperator hcomp ⟨M, Eventually.of_forall hM⟩ hpt

end CompactNormConvergence

/-! ### 2. Neumann Perturbation of Continuous Linear Isomorphisms -/

section NeumannPerturbation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma norm_symm_comp_sub_lt_one (A : X ≃L[ℝ] X) (B : X →L[ℝ] X)
    (h : ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ < 1) :
    ‖A.symm.toContinuousLinearMap.comp (A.toContinuousLinearMap - B)‖ < 1 := by
  calc
    ‖A.symm.toContinuousLinearMap.comp (A.toContinuousLinearMap - B)‖
      ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A.toContinuousLinearMap - B‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ := by
        rw [norm_sub_rev, mul_comm]
    _ < 1 := h

/-- Continuous linear equivalence constructed by Neumann-series perturbation of `A : X ≃L[ℝ] X`
to `B : X →L[ℝ] X` whenever `‖B - A‖ * ‖A⁻¹‖ < 1`. -/
noncomputable def neumannPerturbEquiv (A : X ≃L[ℝ] X) (B : X →L[ℝ] X)
    (h : ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ < 1) : X ≃L[ℝ] X :=
  (ContinuousLinearEquiv.unitsEquiv ℝ X
    (Units.oneSub (A.symm.toContinuousLinearMap.comp (A.toContinuousLinearMap - B))
      (norm_symm_comp_sub_lt_one A B h))).trans A

/-- The underlying continuous linear map of `neumannPerturbEquiv A B h` equals `B`. -/
@[simp]
theorem neumannPerturbEquiv_toContinuousLinearMap (A : X ≃L[ℝ] X) (B : X →L[ℝ] X)
    (h : ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ < 1) :
    (neumannPerturbEquiv A B h).toContinuousLinearMap = B := by
  ext x
  simp [neumannPerturbEquiv, ContinuousLinearEquiv.unitsEquiv_apply, Units.oneSub]

/-- Pointwise evaluation of `neumannPerturbEquiv A B h` equals `B`. -/
@[simp]
theorem neumannPerturbEquiv_apply (A : X ≃L[ℝ] X) (B : X →L[ℝ] X)
    (h : ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ < 1) (x : X) :
    neumannPerturbEquiv A B h x = B x := by
  change (neumannPerturbEquiv A B h).toContinuousLinearMap x = B x
  rw [neumannPerturbEquiv_toContinuousLinearMap]

/-- Inverse-norm bound for the Neumann-perturbed equivalence `neumannPerturbEquiv A B h`. -/
theorem norm_neumannPerturbEquiv_symm_le (A : X ≃L[ℝ] X) (B : X →L[ℝ] X)
    (h : ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ < 1) :
    ‖(neumannPerturbEquiv A B h).symm.toContinuousLinearMap‖ ≤
      ‖A.symm.toContinuousLinearMap‖ /
        (1 - ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) := by
  have hden : 0 < 1 - ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ :=
    sub_pos.mpr h
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (norm_nonneg _) hden.le) fun y ↦ ?_
  set e := neumannPerturbEquiv A B h
  set x : X := e.symm y
  have hBx : B x = y := (neumannPerturbEquiv_apply A B h x).symm.trans (e.apply_symm_apply y)
  have hx_eq : x = A.symm y - A.symm ((B - A.toContinuousLinearMap) x) := by
    have hAx : A x = y - (B - A.toContinuousLinearMap) x := by
      simp [hBx]
    calc
      x = A.symm (A x) := (A.symm_apply_apply x).symm
      _ = A.symm (y - (B - A.toContinuousLinearMap) x) := by rw [hAx]
      _ = A.symm y - A.symm ((B - A.toContinuousLinearMap) x) := map_sub _ _ _
  have hx_le :
      ‖x‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖y‖ +
        (‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) * ‖x‖ := by
    calc
      ‖x‖ = ‖A.symm y - A.symm ((B - A.toContinuousLinearMap) x)‖ := by conv_lhs => rw [hx_eq]
      _ ≤ ‖A.symm y‖ + ‖A.symm ((B - A.toContinuousLinearMap) x)‖ := norm_sub_le _ _
      _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖y‖ +
            ‖A.symm.toContinuousLinearMap‖ * ‖(B - A.toContinuousLinearMap) x‖ := by
          gcongr
          · exact ContinuousLinearMap.le_opNorm A.symm.toContinuousLinearMap y
          · exact ContinuousLinearMap.le_opNorm A.symm.toContinuousLinearMap _
      _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖y‖ +
            ‖A.symm.toContinuousLinearMap‖ * (‖B - A.toContinuousLinearMap‖ * ‖x‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm (B - A.toContinuousLinearMap) x
      _ = ‖A.symm.toContinuousLinearMap‖ * ‖y‖ +
            (‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) * ‖x‖ := by
          ring
  have hmul :
      (1 - ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) * ‖x‖ ≤
        ‖A.symm.toContinuousLinearMap‖ * ‖y‖ := by
    linarith
  calc
    ‖e.symm.toContinuousLinearMap y‖ = ‖x‖ := rfl
    _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖y‖ /
          (1 - ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) :=
        (le_div_iff₀' hden).mpr hmul
    _ = ‖A.symm.toContinuousLinearMap‖ /
          (1 - ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) * ‖y‖ := by
        rw [div_mul_eq_mul_div]

/-- Existence form of Neumann perturbation: if `A : X ≃L[ℝ] X` and `B : X →L[ℝ] X` satisfy
`‖B - A‖ * ‖A⁻¹‖ < 1`, then `B` underlies a continuous linear equivalence `B_equiv : X ≃L[ℝ] X`
with `‖B_equiv⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖B - A‖ * ‖A⁻¹‖)`. -/
theorem continuousLinearEquiv_of_norm_sub_mul_lt_one (A : X ≃L[ℝ] X) (B : X →L[ℝ] X)
    (h : ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ < 1) :
    ∃ B_equiv : X ≃L[ℝ] X,
      B_equiv.toContinuousLinearMap = B ∧
      ‖B_equiv.symm.toContinuousLinearMap‖ ≤
        ‖A.symm.toContinuousLinearMap‖ /
          (1 - ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) :=
  ⟨neumannPerturbEquiv A B h,
    neumannPerturbEquiv_toContinuousLinearMap A B h,
    norm_neumannPerturbEquiv_symm_le A B h⟩

/-- Half-radius specialization of Neumann perturbation: if `‖B - A‖ * ‖A⁻¹‖ ≤ 1 / 2`, then `B`
underlies a continuous linear equivalence `B_equiv : X ≃L[ℝ] X` with
`‖B_equiv⁻¹‖ ≤ 2 * ‖A⁻¹‖`. -/
theorem exists_cle_of_norm_sub_mul_le_half (A : X ≃L[ℝ] X) (B : X →L[ℝ] X)
    (h : ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ ≤ 1 / 2) :
    ∃ B_equiv : X ≃L[ℝ] X,
      B_equiv.toContinuousLinearMap = B ∧
      ‖B_equiv.symm.toContinuousLinearMap‖ ≤ 2 * ‖A.symm.toContinuousLinearMap‖ := by
  have hlt : ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ < 1 := by linarith
  obtain ⟨B_equiv, hB, hnorm⟩ := continuousLinearEquiv_of_norm_sub_mul_lt_one A B hlt
  refine ⟨B_equiv, hB, hnorm.trans ?_⟩
  have hden : (1 / 2 : ℝ) ≤ 1 - ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ := by
    linarith
  have hdiv :
      ‖A.symm.toContinuousLinearMap‖ /
          (1 - ‖B - A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) ≤
        ‖A.symm.toContinuousLinearMap‖ / (1 / 2 : ℝ) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
  linarith

end NeumannPerturbation

/-! ### 3. Lipschitz Fréchet Derivative from `C²` Regularity -/

section SecondDerivativeLipschitz

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `G : X → Y` is `C²` and `‖D²G(x)‖ ≤ L` on `Metric.closedBall u₀ R`, then `fderiv ℝ G` is
`L`-Lipschitz on `Metric.closedBall u₀ R`. -/
theorem lipschitzOnWith_fderiv_of_norm_fderiv2_le {G : X → Y} {u₀ : X} {R L : ℝ}
    (hG : ContDiff ℝ 2 G)
    (hbound : ∀ x ∈ Metric.closedBall u₀ R, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ L) :
    ∀ x ∈ Metric.closedBall u₀ R, ∀ y ∈ Metric.closedBall u₀ R,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ L * ‖x - y‖ := by
  have hdiff : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiable_one
  intro x hx y hy
  simpa only [norm_sub_rev] using
    (convex_closedBall u₀ R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hdiff z) hbound hy hx

/-- Bundled `LipschitzOnWith` form of `lipschitzOnWith_fderiv_of_norm_fderiv2_le` for nonnegative
bound `L`. -/
theorem lipschitzOnWith_nnreal_fderiv_of_norm_fderiv2_le {G : X → Y} {u₀ : X} {R L : ℝ}
    (hL : 0 ≤ L) (hG : ContDiff ℝ 2 G)
    (hbound : ∀ x ∈ Metric.closedBall u₀ R, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ L) :
    LipschitzOnWith ⟨L, hL⟩ (fderiv ℝ G) (Metric.closedBall u₀ R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact lipschitzOnWith_fderiv_of_norm_fderiv2_le hG hbound x hx y hy

end SecondDerivativeLipschitz

/-! ### 4. Brezzi–Rappaz–Raviart / Girault–Raviart Nonsingular Approximation Theorem -/

section NonsingularApprox

variable {X Y Z ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [CompleteSpace X] in
private lemma approxMap_isFixedPt_iff (T_h_op : Y →L[ℝ] X) (G : X → Y) (A_h : X ≃L[ℝ] X)
    (v : X) :
    v - A_h.symm (v + T_h_op (G v)) = v ↔ v + T_h_op (G v) = 0 := by
  constructor
  · intro h
    have hzero : A_h.symm (v + T_h_op (G v)) = 0 := sub_eq_self.mp h
    exact A_h.symm.injective (hzero.trans (map_zero A_h.symm).symm)
  · intro h
    simp [h]

omit [CompleteSpace X] in
private lemma approxMap_hasFDerivAt (T_h_op : Y →L[ℝ] X) (G : X → Y) (uStar : X)
    (A_h : X ≃L[ℝ] X)
    (hA_h : A_h.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ X + T_h_op.comp (fderiv ℝ G uStar))
    {x : X} (hx_diff : DifferentiableAt ℝ G x) :
    HasFDerivAt (fun v ↦ v - A_h.symm (v + T_h_op (G v)))
      (A_h.symm.toContinuousLinearMap.comp
        (T_h_op.comp (fderiv ℝ G uStar - fderiv ℝ G x))) x := by
  have h1 : HasFDerivAt (fun v ↦ v + T_h_op (G v))
      (ContinuousLinearMap.id ℝ X + T_h_op.comp (fderiv ℝ G x)) x :=
    (hasFDerivAt_id x).add (T_h_op.hasFDerivAt.comp x hx_diff.hasFDerivAt)
  have h2 : HasFDerivAt (fun v ↦ A_h.symm (v + T_h_op (G v)))
      (A_h.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ X + T_h_op.comp (fderiv ℝ G x))) x :=
    A_h.symm.toContinuousLinearMap.hasFDerivAt.comp x h1
  have h3 : HasFDerivAt (fun v ↦ v - A_h.symm (v + T_h_op (G v)))
      (ContinuousLinearMap.id ℝ X -
        A_h.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℝ X + T_h_op.comp (fderiv ℝ G x))) x :=
    (hasFDerivAt_id x).sub h2
  suffices heq :
      A_h.symm.toContinuousLinearMap.comp
        (T_h_op.comp (fderiv ℝ G uStar - fderiv ℝ G x)) =
      ContinuousLinearMap.id ℝ X -
        A_h.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℝ X + T_h_op.comp (fderiv ℝ G x)) by
    rwa [heq]
  ext v
  have hAv : A_h v = v + T_h_op (fderiv ℝ G uStar v) := by
    have := ContinuousLinearMap.ext_iff.mp hA_h v
    simpa [add_apply, ContinuousLinearMap.comp_apply] using this
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearEquiv.coe_coe]
  calc
    A_h.symm (T_h_op (fderiv ℝ G uStar v - fderiv ℝ G x v))
      = A_h.symm (A_h v - (v + T_h_op (fderiv ℝ G x v))) := by
          congr 1
          rw [hAv, map_sub]
          abel
    _ = v - A_h.symm (v + T_h_op (fderiv ℝ G x v)) := by
          rw [map_sub, A_h.symm_apply_apply]

omit [CompleteSpace X] in
private lemma approxMap_lipschitz_half {R L r : ℝ} (T_h_op : Y →L[ℝ] X) (G : X → Y) (uStar : X)
    (A_h : X ≃L[ℝ] X)
    (hA_h : A_h.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ X + T_h_op.comp (fderiv ℝ G uStar))
    (hrR : r ≤ R) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hG_diff : ∀ x ∈ Metric.closedBall uStar R, DifferentiableAt ℝ G x)
    (hG_lip : ∀ x ∈ Metric.closedBall uStar R, ∀ y ∈ Metric.closedBall uStar R,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ L * ‖x - y‖)
    (hcontr : ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h_op‖ * L * r ≤ 1 / 2) :
    ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖(x - A_h.symm (x + T_h_op (G x))) - (y - A_h.symm (y + T_h_op (G y)))‖ ≤
        (1 / 2 : ℝ) * ‖x - y‖ := by
  let Φ : X → X := fun v ↦ v - A_h.symm (v + T_h_op (G v))
  have hsub : Metric.closedBall uStar r ⊆ Metric.closedBall uStar R :=
    Metric.closedBall_subset_closedBall hrR
  have huStar_mem : uStar ∈ Metric.closedBall uStar R := Metric.mem_closedBall_self hR
  have hΦ_diff : ∀ x ∈ Metric.closedBall uStar r, DifferentiableAt ℝ Φ x := fun x hx ↦
    (approxMap_hasFDerivAt T_h_op G uStar A_h hA_h (hG_diff x (hsub hx))).differentiableAt
  have hΦ_bound : ∀ x ∈ Metric.closedBall uStar r, ‖fderiv ℝ Φ x‖ ≤ 1 / 2 := by
    intro x hx
    have hfd : fderiv ℝ Φ x =
        A_h.symm.toContinuousLinearMap.comp (T_h_op.comp (fderiv ℝ G uStar - fderiv ℝ G x)) :=
      (approxMap_hasFDerivAt T_h_op G uStar A_h hA_h (hG_diff x (hsub hx))).fderiv
    rw [hfd]
    have hx_dist : ‖uStar - x‖ ≤ r := by
      rw [norm_sub_rev]
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hDG : ‖fderiv ℝ G uStar - fderiv ℝ G x‖ ≤ L * r := by
      calc
        ‖fderiv ℝ G uStar - fderiv ℝ G x‖ ≤ L * ‖uStar - x‖ :=
          hG_lip uStar huStar_mem x (hsub hx)
        _ ≤ L * r := mul_le_mul_of_nonneg_left hx_dist hL
    calc
      ‖A_h.symm.toContinuousLinearMap.comp (T_h_op.comp (fderiv ℝ G uStar - fderiv ℝ G x))‖
        ≤ ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h_op.comp (fderiv ℝ G uStar - fderiv ℝ G x)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A_h.symm.toContinuousLinearMap‖ *
            (‖T_h_op‖ * ‖fderiv ℝ G uStar - fderiv ℝ G x‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A_h.symm.toContinuousLinearMap‖ * (‖T_h_op‖ * (L * r)) := by
          gcongr
      _ = ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h_op‖ * L * r := by ring
      _ ≤ 1 / 2 := hcontr
  intro x hx y hy
  simpa only [Φ, norm_sub_rev] using
    (convex_closedBall uStar r).norm_image_sub_le_of_norm_fderiv_le hΦ_diff hΦ_bound hy hx

omit [CompleteSpace X] in
private lemma approxMap_center_dist (T T_h_op : Y →L[ℝ] X) (G : X → Y) (uStar : X)
    (A_h : X ≃L[ℝ] X) (hsol : uStar + T (G uStar) = 0) :
    ‖(uStar - A_h.symm (uStar + T_h_op (G uStar))) - uStar‖ ≤
      ‖A_h.symm.toContinuousLinearMap‖ * ‖(T - T_h_op) (G uStar)‖ := by
  have hres : uStar + T_h_op (G uStar) = -(T - T_h_op) (G uStar) := by
    calc
      uStar + T_h_op (G uStar) = (uStar + T (G uStar)) - (T (G uStar) - T_h_op (G uStar)) := by
        abel
      _ = -(T - T_h_op) (G uStar) := by
        rw [hsol, zero_sub, sub_apply]
  calc
    ‖(uStar - A_h.symm (uStar + T_h_op (G uStar))) - uStar‖
      = ‖A_h.symm ((T - T_h_op) (G uStar))‖ := by
        rw [sub_sub_cancel_left, hres, map_neg, neg_neg]
    _ ≤ ‖A_h.symm.toContinuousLinearMap‖ * ‖(T - T_h_op) (G uStar)‖ :=
        ContinuousLinearMap.le_opNorm A_h.symm.toContinuousLinearMap _

omit [CompleteSpace X] in
private lemma approxMap_error_bound {R L r : ℝ} (T T_h_op : Y →L[ℝ] X) (G : X → Y) (uStar : X)
    (A_h : X ≃L[ℝ] X) (hsol : uStar + T (G uStar) = 0)
    (hA_h : A_h.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ X + T_h_op.comp (fderiv ℝ G uStar))
    (hr0 : 0 ≤ r) (hrR : r ≤ R) (hL : 0 ≤ L)
    (hG_diff : ∀ x ∈ Metric.closedBall uStar R, DifferentiableAt ℝ G x)
    (hG_lip : ∀ x ∈ Metric.closedBall uStar R, ∀ y ∈ Metric.closedBall uStar R,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ L * ‖x - y‖)
    (hcontr : ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h_op‖ * L * r ≤ 1 / 2)
    {u_h : X} (hu_mem : u_h ∈ Metric.closedBall uStar r) (hu_sol : u_h + T_h_op (G u_h) = 0) :
    ‖u_h - uStar‖ ≤ 2 * ‖A_h.symm.toContinuousLinearMap‖ * ‖(T - T_h_op) (G uStar)‖ := by
  let Φ : X → X := fun v ↦ v - A_h.symm (v + T_h_op (G v))
  have hfix : Φ u_h = u_h := (approxMap_isFixedPt_iff T_h_op G A_h u_h).mpr hu_sol
  have hlip := approxMap_lipschitz_half T_h_op G uStar A_h hA_h hrR (hr0.trans hrR) hL
    hG_diff hG_lip hcontr u_h hu_mem uStar (Metric.mem_closedBall_self hr0)
  have hcenter := approxMap_center_dist T T_h_op G uStar A_h hsol
  have htri : ‖u_h - uStar‖ ≤ ‖Φ u_h - Φ uStar‖ + ‖Φ uStar - uStar‖ := by
    calc
      ‖u_h - uStar‖ = ‖(Φ u_h - Φ uStar) + (Φ uStar - uStar)‖ := by rw [hfix, sub_add_sub_cancel]
      _ ≤ ‖Φ u_h - Φ uStar‖ + ‖Φ uStar - uStar‖ := norm_add_le _ _
  linarith

private lemma existsUnique_approx_zero_of_step {R L r : ℝ} (T T_h_op : Y →L[ℝ] X) (G : X → Y)
    (uStar : X) (A_h : X ≃L[ℝ] X) (hsol : uStar + T (G uStar) = 0)
    (hA_h : A_h.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ X + T_h_op.comp (fderiv ℝ G uStar))
    (hr0 : 0 < r) (hrR : r ≤ R) (hL : 0 ≤ L)
    (hG_diff : ∀ x ∈ Metric.closedBall uStar R, DifferentiableAt ℝ G x)
    (hG_lip : ∀ x ∈ Metric.closedBall uStar R, ∀ y ∈ Metric.closedBall uStar R,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ L * ‖x - y‖)
    (hcontr : ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h_op‖ * L * r ≤ 1 / 2)
    (hres : ‖A_h.symm.toContinuousLinearMap‖ * ‖(T - T_h_op) (G uStar)‖ ≤ r / 2) :
    ∃! u_h, u_h ∈ Metric.closedBall uStar r ∧ u_h + T_h_op (G u_h) = 0 := by
  let s : Set X := Metric.closedBall uStar r
  let Φ : X → X := fun v ↦ v - A_h.symm (v + T_h_op (G v))
  have hlip : ∀ x ∈ s, ∀ y ∈ s, ‖Φ x - Φ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
    approxMap_lipschitz_half T_h_op G uStar A_h hA_h hrR (hr0.le.trans hrR) hL
      hG_diff hG_lip hcontr
  have hcenter : ‖Φ uStar - uStar‖ ≤ r / 2 :=
    (approxMap_center_dist T T_h_op G uStar A_h hsol).trans hres
  have hmaps : Set.MapsTo Φ s s := by
    intro v hv
    have hv_norm : ‖v - uStar‖ ≤ r := by
      simpa [s, Metric.mem_closedBall, dist_eq_norm] using hv
    have htri : ‖Φ v - uStar‖ ≤ ‖Φ v - Φ uStar‖ + ‖Φ uStar - uStar‖ := by
      calc
        ‖Φ v - uStar‖ = ‖(Φ v - Φ uStar) + (Φ uStar - uStar)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖Φ v - Φ uStar‖ + ‖Φ uStar - uStar‖ := norm_add_le _ _
    have hstep := hlip v hv uStar (Metric.mem_closedBall_self hr0.le)
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith
  have hK : ContractingWith (1 / 2 : NNReal) (hmaps.restrict Φ s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have hxy := hlip x.val x.property y.val y.property
    simpa [Subtype.dist_eq, dist_eq_norm] using hxy
  obtain ⟨u_h, hu_mem, hu_fix, _, _⟩ :=
    hK.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
      (Metric.mem_closedBall_self hr0.le) (edist_ne_top _ _)
  refine ⟨u_h, ⟨hu_mem, (approxMap_isFixedPt_iff T_h_op G A_h u_h).mp hu_fix⟩, ?_⟩
  rintro v ⟨hv_mem, hv_sol⟩
  have hv_fix : Φ v = v := (approxMap_isFixedPt_iff T_h_op G A_h v).mpr hv_sol
  have hdiff : ‖v - u_h‖ ≤ (1 / 2 : ℝ) * ‖v - u_h‖ := by
    calc
      ‖v - u_h‖ = ‖Φ v - Φ u_h‖ := by rw [hv_fix, hu_fix]
      _ ≤ (1 / 2 : ℝ) * ‖v - u_h‖ := hlip v hv_mem u_h hu_mem
  have hzero : ‖v - u_h‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Brezzi–Rappaz–Raviart / Girault–Raviart Nonsingular Approximation Theorem** (explicit
equivalence form): given a nonsingular solution `uStar + T (G uStar) = 0` whose linearization
`id + T ∘L fderiv ℝ G uStar` equals an equivalence `A : X ≃L[ℝ] X`, a locally Lipschitz Fréchet
derivative `fderiv ℝ G` factoring at `uStar` through `ι_emb : Z →L[ℝ] Y`, eventually uniformly
bounded approximations `T_h i`, residual convergence `(T - T_h i) (G uStar) → 0`, and operator-norm
convergence `‖(T - T_h i).comp ι_emb‖ → 0`, there exist `α₀ ∈ (0, R]` and `C > 0` such that:

1. for every `r ∈ (0, α₀]`, eventually along `l` there is a unique solution
   `u_h ∈ Metric.closedBall uStar r` to `u_h + T_h i (G u_h) = 0`;
2. eventually along `l`, every solution `u_h ∈ Metric.closedBall uStar α₀` satisfies the optimal
   a priori estimate `‖u_h - uStar‖ ≤ C * ‖(T - T_h i) (G uStar)‖`;
3. every family `u_h : ι → X` eventually lying in `Metric.closedBall uStar α₀` and solving
   `u_h i + T_h i (G (u_h i)) = 0` converges to `uStar` along `l`. -/
theorem existsUnique_approx_zero_of_nonsingular_equiv {l : Filter ι}
    {T : Y →L[ℝ] X} {T_h : ι → Y →L[ℝ] X} {ι_emb : Z →L[ℝ] Y}
    {G : X → Y} {uStar : X} {R L : ℝ} {A : X ≃L[ℝ] X}
    (hR : 0 < R) (hL : 0 ≤ L)
    (hsol : uStar + T (G uStar) = 0)
    (hA : A.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ X + T.comp (fderiv ℝ G uStar))
    (hG_diff : ∀ x ∈ Metric.closedBall uStar R, DifferentiableAt ℝ G x)
    (hG_lip : ∀ x ∈ Metric.closedBall uStar R, ∀ y ∈ Metric.closedBall uStar R,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ L * ‖x - y‖)
    (hC3 : ∃ DGZ : X →L[ℝ] Z, fderiv ℝ G uStar = ι_emb.comp DGZ)
    (hM : ∃ M_T : ℝ, ∀ᶠ i in l, ‖T_h i‖ ≤ M_T)
    (hC4 : Tendsto (fun i ↦ (T - T_h i) (G uStar)) l (𝓝 0))
    (hC5 : Tendsto (fun i ↦ ‖(T - T_h i).comp ι_emb‖) l (𝓝 0)) :
    ∃ α₀ > 0, α₀ ≤ R ∧ ∃ C > 0,
      (∀ r ∈ Set.Ioc 0 α₀,
        ∀ᶠ i in l, ∃! u_h, u_h ∈ Metric.closedBall uStar r ∧ u_h + T_h i (G u_h) = 0) ∧
      (∀ᶠ i in l, ∀ u_h ∈ Metric.closedBall uStar α₀,
        u_h + T_h i (G u_h) = 0 → ‖u_h - uStar‖ ≤ C * ‖(T - T_h i) (G uStar)‖) ∧
      (∀ u_h : ι → X,
        (∀ᶠ i in l, u_h i ∈ Metric.closedBall uStar α₀ ∧ u_h i + T_h i (G (u_h i)) = 0) →
        Tendsto u_h l (𝓝 uStar)) := by
  obtain ⟨DGZ, hDGZ⟩ := hC3
  obtain ⟨M_T, hM_ev⟩ := hM
  set M₀ : ℝ := max M_T 0 with hM₀_def
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M_T 0
  have hM₀_ev : ∀ᶠ i in l, ‖T_h i‖ ≤ M₀ :=
    hM_ev.mono fun i hi ↦ hi.trans (le_max_left M_T 0)
  set γ : ℝ := 2 * ‖A.symm.toContinuousLinearMap‖ with hγ_def
  have hγ_nonneg : 0 ≤ γ := by positivity
  set K : ℝ := γ * M₀ * L with hK_def
  have hK_nonneg : 0 ≤ K := by positivity
  set α₀ : ℝ := min R (1 / (2 * (K + 1))) with hα₀_def
  have hα₀_pos : 0 < α₀ := lt_min hR (by positivity)
  have hα₀_le_R : α₀ ≤ R := min_le_left _ _
  have hKα₀ : K * α₀ ≤ 1 / 2 := by
    have h1 : α₀ ≤ 1 / (2 * (K + 1)) := min_le_right _ _
    have h2 : K * α₀ ≤ K * (1 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK_nonneg
    have h3 : K * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact h2.trans h3
  set C : ℝ := max (2 * γ) 1 with hC_def
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_ge : 2 * γ ≤ C := le_max_left _ _
  -- Eventually `DF_h(uStar)` is invertible via Neumann perturbation with inverse norm ≤ `γ`.
  have hpert_tendsto :
      Tendsto (fun i ↦ ‖(T - T_h i).comp ι_emb‖ * (‖DGZ‖ * ‖A.symm.toContinuousLinearMap‖))
        l (𝓝 0) := by
    simpa using hC5.mul_const (‖DGZ‖ * ‖A.symm.toContinuousLinearMap‖)
  have hpert_ev :
      ∀ᶠ i in l,
        ‖(ContinuousLinearMap.id ℝ X + (T_h i).comp (fderiv ℝ G uStar)) -
            A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ ≤ 1 / 2 := by
    have hsmall :
        ∀ᶠ i in l,
          ‖(T - T_h i).comp ι_emb‖ * (‖DGZ‖ * ‖A.symm.toContinuousLinearMap‖) < 1 / 2 := by
      have h := Metric.tendsto_nhds.mp hpert_tendsto (1 / 2) (by norm_num)
      filter_upwards [h] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hi
      exact hi
    filter_upwards [hsmall] with i hi
    have hdiff_eq :
        (ContinuousLinearMap.id ℝ X + (T_h i).comp (fderiv ℝ G uStar)) - A.toContinuousLinearMap =
          -(((T - T_h i).comp ι_emb).comp DGZ) := by
      rw [hA, hDGZ]
      ext x
      simp [ContinuousLinearMap.comp_apply]
    have hdiff_norm :
        ‖(ContinuousLinearMap.id ℝ X + (T_h i).comp (fderiv ℝ G uStar)) -
            A.toContinuousLinearMap‖ ≤ ‖(T - T_h i).comp ι_emb‖ * ‖DGZ‖ := by
      rw [hdiff_eq, norm_neg]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have hmul := mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg A.symm.toContinuousLinearMap)
    linarith
  have hAh_ev :
      ∀ᶠ i in l, ∃ A_h : X ≃L[ℝ] X,
        A_h.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ X + (T_h i).comp (fderiv ℝ G uStar) ∧
        ‖A_h.symm.toContinuousLinearMap‖ ≤ γ :=
    hpert_ev.mono fun i hi ↦ exists_cle_of_norm_sub_mul_le_half A _ hi
  -- Common error estimate event.
  have herr_ev :
      ∀ᶠ i in l, ∀ u_h ∈ Metric.closedBall uStar α₀,
        u_h + T_h i (G u_h) = 0 → ‖u_h - uStar‖ ≤ C * ‖(T - T_h i) (G uStar)‖ := by
    filter_upwards [hAh_ev, hM₀_ev] with i ⟨A_h, hAh_eq, hAh_norm⟩ hTi_norm u_h hu_mem hu_sol
    have hcontr : ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h i‖ * L * α₀ ≤ 1 / 2 := by
      calc
        ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h i‖ * L * α₀
          ≤ γ * M₀ * L * α₀ := by
            have h1 : ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h i‖ ≤ γ * M₀ :=
              mul_le_mul hAh_norm hTi_norm (norm_nonneg _) hγ_nonneg
            have h2 : ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h i‖ * L ≤ γ * M₀ * L :=
              mul_le_mul_of_nonneg_right h1 hL
            exact mul_le_mul_of_nonneg_right h2 hα₀_pos.le
        _ = K * α₀ := rfl
        _ ≤ 1 / 2 := hKα₀
    have hbound :=
      approxMap_error_bound T (T_h i) G uStar A_h hsol hAh_eq hα₀_pos.le hα₀_le_R hL
        hG_diff hG_lip hcontr hu_mem hu_sol
    have h2 : 2 * ‖A_h.symm.toContinuousLinearMap‖ ≤ C := by linarith
    exact hbound.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  refine ⟨α₀, hα₀_pos, hα₀_le_R, C, hC_pos, ?_, herr_ev, ?_⟩
  · intro r hr
    have hr0 : 0 < r := hr.1
    have hrα : r ≤ α₀ := hr.2
    have hres_tendsto : Tendsto (fun i ↦ γ * ‖(T - T_h i) (G uStar)‖) l (𝓝 0) := by
      simpa using hC4.norm.const_mul γ
    have hres_ev : ∀ᶠ i in l, γ * ‖(T - T_h i) (G uStar)‖ ≤ r / 2 := by
      have h := Metric.tendsto_nhds.mp hres_tendsto (r / 2) (by positivity)
      filter_upwards [h] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hi
      exact hi.le
    filter_upwards [hAh_ev, hM₀_ev, hres_ev] with i ⟨A_h, hAh_eq, hAh_norm⟩ hTi_norm hres_i
    have hcontr : ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h i‖ * L * r ≤ 1 / 2 := by
      calc
        ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h i‖ * L * r
          ≤ γ * M₀ * L * r := by
            have h1 : ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h i‖ ≤ γ * M₀ :=
              mul_le_mul hAh_norm hTi_norm (norm_nonneg _) hγ_nonneg
            have h2 : ‖A_h.symm.toContinuousLinearMap‖ * ‖T_h i‖ * L ≤ γ * M₀ * L :=
              mul_le_mul_of_nonneg_right h1 hL
            exact mul_le_mul_of_nonneg_right h2 hr0.le
        _ ≤ γ * M₀ * L * α₀ := mul_le_mul_of_nonneg_left hrα hK_nonneg
        _ = K * α₀ := rfl
        _ ≤ 1 / 2 := hKα₀
    have hres_step : ‖A_h.symm.toContinuousLinearMap‖ * ‖(T - T_h i) (G uStar)‖ ≤ r / 2 :=
      (mul_le_mul_of_nonneg_right hAh_norm (norm_nonneg _)).trans hres_i
    exact existsUnique_approx_zero_of_step T (T_h i) G uStar A_h hsol hAh_eq
      hr0 (hrα.trans hα₀_le_R) hL hG_diff hG_lip hcontr hres_step
  · intro u_h hu_ev
    have hbound_ev : ∀ᶠ i in l, ‖u_h i - uStar‖ ≤ C * ‖(T - T_h i) (G uStar)‖ := by
      filter_upwards [herr_ev, hu_ev] with i hi ⟨hmem, hsol_i⟩
      exact hi (u_h i) hmem hsol_i
    have hC_tendsto : Tendsto (fun i ↦ C * ‖(T - T_h i) (G uStar)‖) l (𝓝 0) := by
      simpa using hC4.norm.const_mul C
    have hsub_tendsto : Tendsto (fun i ↦ u_h i - uStar) l (𝓝 0) :=
      squeeze_zero_norm' hbound_ev hC_tendsto
    simpa [sub_add_cancel] using hsub_tendsto.add_const uStar

/-- **Brezzi–Rappaz–Raviart / Girault–Raviart Nonsingular Approximation Theorem**
(`ContinuousLinearMap.IsInvertible` form): identical to
`existsUnique_approx_zero_of_nonsingular_equiv`, taking the nonsingularity hypothesis as
`(ContinuousLinearMap.id ℝ X + T.comp (fderiv ℝ G uStar)).IsInvertible`. -/
theorem existsUnique_approx_zero_of_nonsingular {l : Filter ι}
    {T : Y →L[ℝ] X} {T_h : ι → Y →L[ℝ] X} {ι_emb : Z →L[ℝ] Y}
    {G : X → Y} {uStar : X} {R L : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L)
    (hsol : uStar + T (G uStar) = 0)
    (hA : (ContinuousLinearMap.id ℝ X + T.comp (fderiv ℝ G uStar)).IsInvertible)
    (hG_diff : ∀ x ∈ Metric.closedBall uStar R, DifferentiableAt ℝ G x)
    (hG_lip : ∀ x ∈ Metric.closedBall uStar R, ∀ y ∈ Metric.closedBall uStar R,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ L * ‖x - y‖)
    (hC3 : ∃ DGZ : X →L[ℝ] Z, fderiv ℝ G uStar = ι_emb.comp DGZ)
    (hM : ∃ M_T : ℝ, ∀ᶠ i in l, ‖T_h i‖ ≤ M_T)
    (hC4 : Tendsto (fun i ↦ (T - T_h i) (G uStar)) l (𝓝 0))
    (hC5 : Tendsto (fun i ↦ ‖(T - T_h i).comp ι_emb‖) l (𝓝 0)) :
    ∃ α₀ > 0, α₀ ≤ R ∧ ∃ C > 0,
      (∀ r ∈ Set.Ioc 0 α₀,
        ∀ᶠ i in l, ∃! u_h, u_h ∈ Metric.closedBall uStar r ∧ u_h + T_h i (G u_h) = 0) ∧
      (∀ᶠ i in l, ∀ u_h ∈ Metric.closedBall uStar α₀,
        u_h + T_h i (G u_h) = 0 → ‖u_h - uStar‖ ≤ C * ‖(T - T_h i) (G uStar)‖) ∧
      (∀ u_h : ι → X,
        (∀ᶠ i in l, u_h i ∈ Metric.closedBall uStar α₀ ∧ u_h i + T_h i (G (u_h i)) = 0) →
        Tendsto u_h l (𝓝 uStar)) := by
  obtain ⟨A, hA_eq⟩ := hA
  exact existsUnique_approx_zero_of_nonsingular_equiv hR hL hsol hA_eq hG_diff hG_lip
    hC3 hM hC4 hC5

/-- Textbook `C²` + compact-factorization form of the Brezzi–Rappaz–Raviart / Girault–Raviart
nonsingular approximation theorem (Girault–Raviart 1986, Chapter IV, Theorem 3.3). Automatically
derives local Lipschitz continuity of `fderiv ℝ G` from `ContDiff ℝ 2 G` and boundedness of
`D²G` on bounded sets, and derives operator-norm convergence `‖(T - T_h i).comp ι_emb‖ → 0`
from compactness of `ι_emb` and pointwise convergence of `T_h i` to `T`. -/
theorem existsUnique_approx_zero_of_contDiff_compact {l : Filter ι}
    {T : Y →L[ℝ] X} {T_h : ι → Y →L[ℝ] X} {ι_emb : Z →L[ℝ] Y}
    {G : X → Y} {uStar : X}
    (hsol : uStar + T (G uStar) = 0)
    (hC1 : (ContinuousLinearMap.id ℝ X + T.comp (fderiv ℝ G uStar)).IsInvertible)
    (hC2_diff : ContDiff ℝ 2 G)
    (hC2_bdd : ∀ s : Set X, Bornology.IsBounded s →
      Bornology.IsBounded ((fun x ↦ fderiv ℝ (fderiv ℝ G) x) '' s))
    (hC3_comp : IsCompactOperator ι_emb)
    (hC3_fac : ∃ DGZ : X →L[ℝ] Z, fderiv ℝ G uStar = ι_emb.comp DGZ)
    (hC4_bdd : ∃ M_T : ℝ, ∀ᶠ i in l, ‖T_h i‖ ≤ M_T)
    (hC4_pt : ∀ y : Y, Tendsto (fun i ↦ (T - T_h i) y) l (𝓝 0)) :
    ∃ α₀ > 0, ∃ C > 0,
      (∀ r ∈ Set.Ioc 0 α₀,
        ∀ᶠ i in l, ∃! u_h, u_h ∈ Metric.closedBall uStar r ∧ u_h + T_h i (G u_h) = 0) ∧
      (∀ᶠ i in l, ∀ u_h ∈ Metric.closedBall uStar α₀,
        u_h + T_h i (G u_h) = 0 → ‖u_h - uStar‖ ≤ C * ‖(T - T_h i) (G uStar)‖) ∧
      (∀ u_h : ι → X,
        (∀ᶠ i in l, u_h i ∈ Metric.closedBall uStar α₀ ∧ u_h i + T_h i (G (u_h i)) = 0) →
        Tendsto u_h l (𝓝 uStar)) := by
  have hG_diff : ∀ x ∈ Metric.closedBall uStar 1, DifferentiableAt ℝ G x :=
    fun x _ ↦ hC2_diff.differentiable (by norm_num) x
  have hbdd_ball :
      Bornology.IsBounded ((fun x ↦ fderiv ℝ (fderiv ℝ G) x) '' Metric.closedBall uStar 1) :=
    hC2_bdd (Metric.closedBall uStar 1) Metric.isBounded_closedBall
  obtain ⟨L₀, hL₀⟩ := isBounded_iff_forall_norm_le.mp hbdd_ball
  set L : ℝ := max L₀ 0
  have hL_nonneg : 0 ≤ L := le_max_right L₀ 0
  have hD2_le : ∀ x ∈ Metric.closedBall uStar 1, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ L := fun x hx ↦
    (hL₀ _ ⟨x, hx, rfl⟩).trans (le_max_left L₀ 0)
  have hG_lip : ∀ x ∈ Metric.closedBall uStar 1, ∀ y ∈ Metric.closedBall uStar 1,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ L * ‖x - y‖ :=
    lipschitzOnWith_fderiv_of_norm_fderiv2_le hC2_diff hD2_le
  obtain ⟨M_T, hM_T⟩ := hC4_bdd
  have hS_bdd : ∃ M : ℝ, ∀ᶠ i in l, ‖T - T_h i‖ ≤ M := by
    refine ⟨‖T‖ + M_T, hM_T.mono fun i hi ↦ ?_⟩
    calc
      ‖T - T_h i‖ ≤ ‖T‖ + ‖T_h i‖ := norm_sub_le _ _
      _ ≤ ‖T‖ + M_T := by linarith
  have hC5 : Tendsto (fun i ↦ ‖(T - T_h i).comp ι_emb‖) l (𝓝 0) :=
    tendsto_opNorm_comp_of_isCompactOperator hC3_comp hS_bdd hC4_pt
  obtain ⟨α₀, hα₀_pos, _, C, hC_pos, h1, h2, h3⟩ :=
    existsUnique_approx_zero_of_nonsingular zero_lt_one hL_nonneg hsol hC1 hG_diff hG_lip
      hC3_fac ⟨M_T, hM_T⟩ (hC4_pt (G uStar)) hC5
  exact ⟨α₀, hα₀_pos, C, hC_pos, h1, h2, h3⟩

/-- Sequence specialization of `existsUnique_approx_zero_of_contDiff_compact` on a real Banach
space `Y`, deriving the uniform operator bound on `T_h n` automatically from pointwise convergence
via the Banach–Steinhaus theorem. -/
theorem existsUnique_approx_zero_of_contDiff_compact_nat [CompleteSpace Y]
    {T : Y →L[ℝ] X} {T_h : ℕ → Y →L[ℝ] X} {ι_emb : Z →L[ℝ] Y}
    {G : X → Y} {uStar : X}
    (hsol : uStar + T (G uStar) = 0)
    (hC1 : (ContinuousLinearMap.id ℝ X + T.comp (fderiv ℝ G uStar)).IsInvertible)
    (hC2_diff : ContDiff ℝ 2 G)
    (hC2_bdd : ∀ s : Set X, Bornology.IsBounded s →
      Bornology.IsBounded ((fun x ↦ fderiv ℝ (fderiv ℝ G) x) '' s))
    (hC3_comp : IsCompactOperator ι_emb)
    (hC3_fac : ∃ DGZ : X →L[ℝ] Z, fderiv ℝ G uStar = ι_emb.comp DGZ)
    (hC4_pt : ∀ y : Y, Tendsto (fun n ↦ (T - T_h n) y) atTop (𝓝 0)) :
    ∃ α₀ > 0, ∃ C > 0,
      (∀ r ∈ Set.Ioc 0 α₀,
        ∀ᶠ n in atTop, ∃! u_h, u_h ∈ Metric.closedBall uStar r ∧ u_h + T_h n (G u_h) = 0) ∧
      (∀ᶠ n in atTop, ∀ u_h ∈ Metric.closedBall uStar α₀,
        u_h + T_h n (G u_h) = 0 → ‖u_h - uStar‖ ≤ C * ‖(T - T_h n) (G uStar)‖) ∧
      (∀ u_h : ℕ → X,
        (∀ᶠ n in atTop, u_h n ∈ Metric.closedBall uStar α₀ ∧ u_h n + T_h n (G (u_h n)) = 0) →
        Tendsto u_h atTop (𝓝 uStar)) := by
  have hpt_bdd : ∀ y : Y, ∃ C : ℝ, ∀ n : ℕ, ‖(T - T_h n) y‖ ≤ C := by
    intro y
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hC4_pt y) 1 zero_lt_one
    refine ⟨1 + ∑ k ∈ Finset.range N, ‖(T - T_h k) y‖, fun n ↦ ?_⟩
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ‖(T - T_h k) y‖ :=
      Finset.sum_nonneg fun k _ ↦ norm_nonneg _
    by_cases hn : n < N
    · have hle : ‖(T - T_h n) y‖ ≤ ∑ k ∈ Finset.range N, ‖(T - T_h k) y‖ :=
        Finset.single_le_sum (f := fun k ↦ ‖(T - T_h k) y‖) (fun k _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hn)
      linarith
    · have hlt : ‖(T - T_h n) y‖ < 1 := by
        simpa [dist_zero_right] using hN n (not_lt.mp hn)
      linarith
  obtain ⟨M, hM⟩ := banach_steinhaus hpt_bdd
  have hC4_bdd : ∃ M_T : ℝ, ∀ᶠ n in atTop, ‖T_h n‖ ≤ M_T := by
    refine ⟨‖T‖ + M, Eventually.of_forall fun n ↦ ?_⟩
    calc
      ‖T_h n‖ = ‖T - (T - T_h n)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖T‖ + ‖T - T_h n‖ := norm_sub_le _ _
      _ ≤ ‖T‖ + M := by linarith [hM n]
  exact existsUnique_approx_zero_of_contDiff_compact hsol hC1 hC2_diff hC2_bdd
    hC3_comp hC3_fac hC4_bdd hC4_pt

end NonsingularApprox

end FiniteElement
