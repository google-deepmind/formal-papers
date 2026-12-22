/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic

import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.WeylCounting
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Orthant-Ellipsoid and Cube-Cosine Weyl Lattice-Point Counting Asymptotics

Asymptotic lattice-point counting in positive-orthant ellipsoids (for box Dirichlet sine modes) and
nonnegative Euclidean balls (for cube Neumann cosine modes) on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `TauCeti.PDE.tendsto_posOrthantEllipsoid_ncard_div_rpow`: Weyl counting asymptotics
  $\lambda^{-d/2} \#\{m \in \mathbb{N}_{>0}^d : \sum_{i=1}^d (m_i \pi / L_i)^2 \le \lambda\}
  \to \omega_d (\prod_i L_i) / (2\pi)^d$ as $\lambda \to \infty$.
* `TauCeti.PDE.tendsto_nonnegCubeFreq_ncard_div_rpow`: Weyl counting asymptotics
  $\lambda^{-d/2} \#\{m \in \mathbb{N}^d : \pi^2 \sum_{i=1}^d m_i^2 < \lambda r^2\}
  \to \omega_d r^d / (2\pi)^d$ as $\lambda \to \infty$.

## References

* Eldar Sultanow, Andreas Hatziiliou, *Hearing the Sides: Recovering a Planar Rectangle from
  Eigenvalues*, arXiv:2511.23047 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter Function _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise Real Topology

section LatticeAsymptotics

private def orthantSignEquiv {d : ℕ} (σ : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ if σ i then -x i else x i
  have hnorm (x : EuclideanSpace ℝ (Fin d)) : ‖f x‖ ≤ ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by dsimp [f]; split_ifs <;> simp)
  LinearIsometryEquiv.ofBounds
    { toFun := f, invFun := f
      map_add' := fun _ _ ↦ by ext i; dsimp [f]; split_ifs <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; dsimp [f]; split_ifs <;> simp
      left_inv := fun _ ↦ by ext i; dsimp [f]; split_ifs <;> simp
      right_inv := fun _ ↦ by ext i; dsimp [f]; split_ifs <;> simp } hnorm hnorm

private lemma orthantSignEquiv_apply {d : ℕ} (σ : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    orthantSignEquiv σ x i = if σ i then -x i else x i := rfl

private lemma orthantSignEquiv_involutive {d : ℕ} (σ : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthantSignEquiv σ (orthantSignEquiv σ x) = x := by
  ext i; simp only [orthantSignEquiv_apply]; split_ifs <;> simp

private lemma volume_coordHyperplane_eq_zero {d : ℕ} (i : Fin d) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x i = c} = 0 := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | x i = c} =
      {x | ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = c} by
    ext x; simp [EuclideanSpace.inner_single_right]]
  exact Measure.addHaar_setOf_inner_eq volume (by simp : EuclideanSpace.single i (1 : ℝ) ≠ 0) c

private lemma volume_iUnion_coordZero_eq_zero {d : ℕ} :
    volume (⋃ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i = 0}) = 0 :=
  measure_iUnion_null fun i ↦ volume_coordHyperplane_eq_zero i 0

private lemma volume_sphere_eq_zero {d : ℕ} [NeZero d] (r : ℝ) :
    volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r) = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  rw [← Metric.closedBall_sdiff_ball,
    measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne,
    Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]

private lemma isOpen_posOrthant_ball {d : ℕ} (ρ : ℝ) :
    IsOpen {y : EuclideanSpace ℝ (Fin d) | (∀ i, 0 < y i) ∧ y ∈ Metric.ball 0 ρ} := by
  rw [show {y : EuclideanSpace ℝ (Fin d) | (∀ i, 0 < y i) ∧ y ∈ Metric.ball 0 ρ} =
      (⋂ i : Fin d, {y | 0 < y i}) ∩ Metric.ball 0 ρ by ext y; simp]
  exact (isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter Metric.isOpen_ball

private lemma isClosed_nonnegOrthant_closedBall {d : ℕ} (ρ : ℝ) :
    IsClosed {y : EuclideanSpace ℝ (Fin d) | (∀ i, 0 ≤ y i) ∧ y ∈ Metric.closedBall 0 ρ} := by
  rw [show {y : EuclideanSpace ℝ (Fin d) | (∀ i, 0 ≤ y i) ∧ y ∈ Metric.closedBall 0 ρ} =
      (⋂ i : Fin d, {y | 0 ≤ y i}) ∩ Metric.closedBall 0 ρ by ext y; simp]
  exact (isClosed_iInter fun i ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter Metric.isClosed_closedBall

private lemma volume_frontier_orthant_ball_eq_zero {d : ℕ} [NeZero d] {ρ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : {y | (∀ i, 0 < y i) ∧ y ∈ Metric.ball 0 ρ} ⊆ S)
    (hclosed : S ⊆ {y | (∀ i, 0 ≤ y i) ∧ y ∈ Metric.closedBall 0 ρ}) :
    volume (frontier S) = 0 := by
  have hcl := closure_minimal hclosed (isClosed_nonnegOrthant_closedBall ρ)
  have hint := interior_maximal hopen (isOpen_posOrthant_ball ρ)
  have hsub : frontier S ⊆ (⋃ i : Fin d, {y | y i = 0}) ∪ Metric.sphere 0 ρ := fun y hy ↦ by
    have hyc := hcl hy.1
    have hynot : ¬((∀ i, 0 < y i) ∧ y ∈ Metric.ball 0 ρ) := fun h ↦ hy.2 (hint h)
    by_cases hpos : ∀ i, 0 < y i
    · refine Or.inr (Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hyc.2) ?_))
      by_contra hlt; exact hynot ⟨hpos, Metric.mem_ball.mpr (not_le.mp hlt)⟩
    · push Not at hpos; obtain ⟨i, hi⟩ := hpos
      exact Or.inl (mem_iUnion.mpr ⟨i, le_antisymm hi (hyc.1 i)⟩)
  exact measure_mono_null hsub
    (measure_union_null volume_iUnion_coordZero_eq_zero (volume_sphere_eq_zero ρ))

private lemma measure_le_of_sdiff_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (h : μ (A \ B) = 0) : μ A ≤ μ B := by
  classical
  exact (measure_mono fun x hx ↦ if hB : x ∈ B then Or.inl hB else Or.inr ⟨hx, hB⟩).trans
    ((measure_union_le B (A \ B)).trans_eq (by rw [h, add_zero]))

private lemma volume_posOrthant_unitBall {d : ℕ} :
    volume {y : EuclideanSpace ℝ (Fin d) | (∀ i, 0 < y i) ∧ y ∈ Metric.ball 0 1} =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ℝ≥0∞) ^ d := by
  let P : Set (EuclideanSpace ℝ (Fin d)) := {y | (∀ i, 0 < y i) ∧ y ∈ Metric.ball 0 1}
  have hP_open : IsOpen P := isOpen_posOrthant_ball 1
  let S : (Fin d → Bool) → Set (EuclideanSpace ℝ (Fin d)) := fun σ ↦ orthantSignEquiv σ '' P
  have hS_meas : ∀ σ, MeasurableSet (S σ) := fun σ ↦
    ((orthantSignEquiv σ).toHomeomorph.isOpenMap P hP_open).measurableSet
  have hS_vol : ∀ σ, volume (S σ) = volume P := fun σ ↦ by
    have hpre : S σ = (orthantSignEquiv σ) ⁻¹' P := by
      ext z; simp only [S, mem_image, mem_preimage]
      exact ⟨fun ⟨y, hy, hzy⟩ ↦ by rwa [← hzy, orthantSignEquiv_involutive],
        fun hz ↦ ⟨orthantSignEquiv σ z, hz, orthantSignEquiv_involutive σ z⟩⟩
    rw [hpre]
    exact (orthantSignEquiv σ).measurePreserving.measure_preimage
      hP_open.measurableSet.nullMeasurableSet
  have hS_disj : Pairwise (Disjoint on S) := fun σ₁ σ₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩; apply hne; ext i
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) heq
    simp only [orthantSignEquiv_apply] at hcoord
    have hp₁ := hy₁.1 i; have hp₂ := hy₂.1 i
    cases h₁ : σ₁ i <;> cases h₂ : σ₂ i
    · rfl
    · simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hcoord; linarith
    · simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hcoord; linarith
    · rfl
  have hS_sub : (⋃ σ : Fin d → Bool, S σ) ⊆ Metric.ball 0 1 := by
    rintro z ⟨_, ⟨σ, rfl⟩, y, hy, rfl⟩; simpa [Metric.mem_ball, dist_zero_right] using hy.2
  have hdiff_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ (⋃ σ, S σ) ⊆
      ⋃ i : Fin d, {z | z i = 0} := fun z ⟨hzb, hznot⟩ ↦ by
    by_contra hnz; simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnz
    let σ : Fin d → Bool := fun i ↦ decide (z i < 0)
    apply hznot; refine mem_iUnion.mpr ⟨σ, orthantSignEquiv σ z, ⟨fun i ↦ ?_, ?_⟩,
      orthantSignEquiv_involutive σ z⟩
    · simp only [orthantSignEquiv_apply, σ]
      by_cases hlt : z i < 0
      · simp [hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hnz i))
    · simpa [Metric.mem_ball, dist_zero_right] using hzb
  have hball_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      (2 : ℝ≥0∞) ^ d * volume P := by
    have h1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
        volume (⋃ σ : Fin d → Bool, S σ) :=
      le_antisymm
        (measure_le_of_sdiff_null (measure_mono_null hdiff_sub volume_iUnion_coordZero_eq_zero))
        (measure_mono hS_sub)
    rw [h1, measure_iUnion hS_disj hS_meas, tsum_fintype]; simp [hS_vol]
  rw [hball_eq, ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero d two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    one_mul]

private def coordScaleCLM {d : ℕ} (c : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ c i * x i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun r x ↦ by ext i; simp [mul_left_comm] }

private lemma coordScaleCLM_apply {d : ℕ} (c : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : coordScaleCLM c x i = c i * x i := rfl

private def coordScaleCLE {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (coordScaleCLM c) (coordScaleCLM fun i ↦ (c i)⁻¹)
    (by
      ext x i
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, coordScaleCLM_apply,
        ← mul_assoc, mul_inv_cancel₀ (hc i).ne', one_mul])
    (by
      ext x i
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, coordScaleCLM_apply,
        ← mul_assoc, inv_mul_cancel₀ (hc i).ne', one_mul])

private lemma coordScaleCLE_apply {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, 0 < c i)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : coordScaleCLE c hc x i = c i * x i := rfl

private lemma volume_image_coordScaleCLM {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, 0 ≤ c i)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume (coordScaleCLM c '' s) = ENNReal.ofReal (∏ i : Fin d, c i) * volume s := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (coordScaleCLM c).toLinearMap = Matrix.diagonal c := by
    ext i j
    simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply, coordScaleCLM_apply,
      Matrix.diagonal_apply]
  have hdet : (coordScaleCLM c).toLinearMap.det = ∏ i : Fin d, c i := by
    rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  change volume ((coordScaleCLM c).toLinearMap '' s) = _
  rw [Measure.addHaar_image_linearMap, hdet, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hc i)]

private lemma natCastIntMap_injective {d : ℕ} :
    Function.Injective (fun m : Fin d → ℕ ↦ fun i : Fin d ↦ (m i : ℤ)) := fun _ _ h ↦
  funext fun i ↦ Int.ofNat.inj (congrFun h i)

private lemma rpow_neg_sqrt_eq_inv_rpow_div_two {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    (Real.sqrt lam) ^ (-(d : ℝ)) = (lam ^ ((d : ℝ) / 2))⁻¹ := by
  rw [Real.sqrt_eq_rpow lam, ← Real.rpow_mul hlam.le,
    show (1 : ℝ) / 2 * -(d : ℝ) = -((d : ℝ) / 2) by ring, Real.rpow_neg hlam.le]

/-- **Weyl counting asymptotics for positive-orthant box sine frequencies**: for $d \ge 1$ and side
lengths $L_i > 0$, as $\lambda \to \infty$,
$\lambda^{-d/2} \#\{m \in \mathbb{N}_{>0}^d : \sum_{i=1}^d (m_i \pi / L_i)^2 \le \lambda\}
\to \omega_d \bigl(\prod_{i=1}^d L_i\bigr) / (2\pi)^d$, where $\omega_d$ is the Euclidean unit-ball
volume. -/
theorem tendsto_posOrthantEllipsoid_ncard_div_rpow {d : ℕ} [NeZero d] {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) :
    Tendsto
      (fun lam : ℝ ↦
        ({m : Fin d → ℕ |
            (∀ i, 0 < m i) ∧ ∑ i : Fin d, ((m i : ℝ) * Real.pi / L i) ^ 2 ≤ lam}.ncard : ℝ) /
          lam ^ ((d : ℝ) / 2))
      atTop
      (𝓝 ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        (∏ i : Fin d, L i) / (2 * Real.pi) ^ d)) := by
  let c : Fin d → ℝ := fun i ↦ Real.pi / L i
  have hc : ∀ i, 0 < c i := fun i ↦ div_pos Real.pi_pos (hL i)
  let T := coordScaleCLE c hc
  let U₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | (∀ i, 0 < y i) ∧ y ∈ Metric.closedBall 0 1}
  let U : Set (EuclideanSpace ℝ (Fin d)) := T ⁻¹' U₀
  have hpre_eq : ∀ s : Set (EuclideanSpace ℝ (Fin d)),
      T ⁻¹' s = coordScaleCLM (fun i ↦ L i / Real.pi) '' s := fun s ↦ by
    ext x; simp only [mem_preimage, mem_image]
    refine ⟨fun hx ↦ ⟨T x, hx, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · ext i; rw [coordScaleCLM_apply, coordScaleCLE_apply]
      dsimp only [c]; field_simp [(hL i).ne', Real.pi_ne_zero]
    · subst hyx
      have hTy : T (coordScaleCLM (fun i ↦ L i / Real.pi) y) = y := by
        ext i; rw [coordScaleCLE_apply, coordScaleCLM_apply]
        dsimp only [c]; field_simp [(hL i).ne', Real.pi_ne_zero]
      rwa [hTy]
  have hU_bdd : IsBounded U := by
    rw [show U = coordScaleCLM (fun i ↦ L i / Real.pi) '' U₀ from hpre_eq U₀,
      Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨‖coordScaleCLM (fun i ↦ L i / Real.pi)‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
    exact ((coordScaleCLM _).le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) hy1)
  have hfrU₀ : volume (frontier U₀) = 0 :=
    volume_frontier_orthant_ball_eq_zero (fun _ hy ↦ ⟨hy.1, Metric.ball_subset_closedBall hy.2⟩)
      (fun _ hy ↦ ⟨fun i ↦ (hy.1 i).le, hy.2⟩)
  have hfrU : volume (frontier U) = 0 := by
    have hfr_eq : frontier U = T ⁻¹' frontier U₀ := (T.toHomeomorph.preimage_frontier U₀).symm
    rw [hfr_eq, hpre_eq (frontier U₀),
      volume_image_coordScaleCLM _ (fun i ↦ div_nonneg (hL i).le Real.pi_pos.le), hfrU₀, mul_zero]
  have hvolU₀ : volume U₀ =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ℝ≥0∞) ^ d := by
    let P : Set (EuclideanSpace ℝ (Fin d)) := {y | (∀ i, 0 < y i) ∧ y ∈ Metric.ball 0 1}
    have hPU₀ : volume U₀ = volume P :=
      le_antisymm
        (measure_le_of_sdiff_null (measure_mono_null (fun y ⟨hy, hynot⟩ ↦
          Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hy.2)
            (not_lt.mp fun hlt ↦ hynot ⟨hy.1, Metric.mem_ball.mpr hlt⟩)))
          (volume_sphere_eq_zero 1)))
        (measure_mono fun _ hy ↦ ⟨hy.1, Metric.ball_subset_closedBall hy.2⟩)
    rw [hPU₀, volume_posOrthant_unitBall]
  have hvolU : (volume U).toReal =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        (∏ i : Fin d, L i) / (2 * Real.pi) ^ d := by
    rw [show U = coordScaleCLM (fun i ↦ L i / Real.pi) '' U₀ from hpre_eq U₀,
      volume_image_coordScaleCLM _ (fun i ↦ div_nonneg (hL i).le Real.pi_pos.le),
      hvolU₀, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ div_nonneg (hL i).le Real.pi_pos.le),
      ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    field_simp [Real.pi_ne_zero]
  have hweyl := (tendsto_rpow_neg_mul_ncard_intLatticePoint_smul hU_bdd hfrU).comp
    Real.tendsto_sqrt_atTop
  rw [hvolU] at hweyl
  refine hweyl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  dsimp only [Function.comp_apply]
  set R := Real.sqrt lam
  have hR : 0 < R := Real.sqrt_pos.mpr hlam
  have hR_sq : R ^ 2 = lam := Real.sq_sqrt hlam.le
  let S_nat : Set (Fin d → ℕ) :=
    {m | (∀ i, 0 < m i) ∧ ∑ i : Fin d, ((m i : ℝ) * Real.pi / L i) ^ 2 ≤ lam}
  have himg : {k : Fin d → ℤ | intLatticePoint k ∈ R • U} =
      (fun m : Fin d → ℕ ↦ fun i ↦ (m i : ℤ)) '' S_nat := by
    ext k; simp only [mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ hR.ne', mem_image]
    constructor
    · intro hk
      have hkpos : ∀ i, 0 < k i := fun i ↦ by
        have h1 : 0 < c i * (R⁻¹ * (k i : ℝ)) := by
          have h0 := hk.1 i
          rwa [coordScaleCLE_apply, PiLp.smul_apply, smul_eq_mul, intLatticePoint_apply] at h0
        exact_mod_cast (mul_pos_iff_of_pos_left (inv_pos.mpr hR)).mp
          ((mul_pos_iff_of_pos_left (hc i)).mp h1)
      refine ⟨fun i ↦ (k i).toNat, ⟨fun i ↦ Int.lt_toNat.mpr (hkpos i), ?_⟩,
        funext fun i ↦ Int.toNat_of_nonneg (hkpos i).le⟩
      have hnorm : ‖T (R⁻¹ • intLatticePoint k)‖ ^ 2 ≤ 1 := by
        have hle1 : ‖T (R⁻¹ • intLatticePoint k)‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hk.2
        nlinarith [norm_nonneg (T (R⁻¹ • intLatticePoint k))]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      have hrew : ∑ i : Fin d, ‖T (R⁻¹ • intLatticePoint k) i‖ ^ 2 =
          (R ^ 2)⁻¹ * ∑ i : Fin d, (((k i).toNat : ℝ) * Real.pi / L i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcast : (((k i).toNat : ℕ) : ℝ) = (k i : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (hkpos i).le
        rw [Real.norm_eq_abs, sq_abs, coordScaleCLE_apply, PiLp.smul_apply, smul_eq_mul,
          intLatticePoint_apply, hcast]; dsimp only [c]; ring
      rwa [hrew, hR_sq, inv_mul_le_iff₀ hlam, mul_one] at hnorm
    · rintro ⟨m, ⟨hmpos, hmle⟩, rfl⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [coordScaleCLE_apply, PiLp.smul_apply, smul_eq_mul, intLatticePoint_apply,
          Int.cast_natCast]
        have : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hmpos i)
        have : 0 < c i := hc i
        positivity
      · rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
          EuclideanSpace.norm_sq_eq]
        have hrew : ∑ i : Fin d, ‖T (R⁻¹ • intLatticePoint fun j ↦ (m j : ℤ)) i‖ ^ 2 =
            (R ^ 2)⁻¹ * ∑ i : Fin d, ((m i : ℝ) * Real.pi / L i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, coordScaleCLE_apply, PiLp.smul_apply, smul_eq_mul,
            intLatticePoint_apply, Int.cast_natCast]; dsimp only [c]; ring
        rwa [hrew, hR_sq, inv_mul_le_iff₀ hlam, mul_one]
  rw [himg, Set.ncard_image_of_injective S_nat natCastIntMap_injective,
    rpow_neg_sqrt_eq_inv_rpow_div_two hlam, ← div_eq_inv_mul]

/-- **Weyl counting asymptotics for nonnegative cube cosine frequencies**: for $d \ge 1$ and side
length $r > 0$, as $\lambda \to \infty$,
$\lambda^{-d/2} \#\{m \in \mathbb{N}^d : \pi^2 \sum_{i=1}^d m_i^2 < \lambda r^2\}
\to \omega_d r^d / (2\pi)^d$. -/
theorem tendsto_nonnegCubeFreq_ncard_div_rpow {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r) :
    Tendsto
      (fun lam : ℝ ↦
        ({m : Fin d → ℕ | Real.pi ^ 2 * ∑ i : Fin d, (m i : ℝ) ^ 2 < lam * r ^ 2}.ncard : ℝ) /
          lam ^ ((d : ℝ) / 2))
      atTop
      (𝓝 ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ d /
        (2 * Real.pi) ^ d)) := by
  let ρ : ℝ := r / Real.pi
  have hρ : 0 < ρ := div_pos hr Real.pi_pos
  let W : Set (EuclideanSpace ℝ (Fin d)) := {x | (∀ i, 0 ≤ x i) ∧ x ∈ Metric.ball 0 ρ}
  have hW_bdd : IsBounded W := Metric.isBounded_ball.subset fun _ hx ↦ hx.2
  have hfrW : volume (frontier W) = 0 :=
    volume_frontier_orthant_ball_eq_zero (fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2⟩)
      (fun _ hx ↦ ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩)
  have hvolW : (volume W).toReal =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ d /
        (2 * Real.pi) ^ d := by
    let P₁ : Set (EuclideanSpace ℝ (Fin d)) := {y | (∀ i, 0 < y i) ∧ y ∈ Metric.ball 0 1}
    let Pρ : Set (EuclideanSpace ℝ (Fin d)) := {x | (∀ i, 0 < x i) ∧ x ∈ Metric.ball 0 ρ}
    have hWPρ : volume W = volume Pρ :=
      le_antisymm
        (measure_le_of_sdiff_null (measure_mono_null (fun x ⟨hx, hxnot⟩ ↦ by
          by_contra hnz; simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnz
          exact hxnot ⟨fun i ↦ lt_of_le_of_ne (hx.1 i) (Ne.symm (hnz i)), hx.2⟩)
          volume_iUnion_coordZero_eq_zero))
        (measure_mono fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2⟩)
    have hsmul : Pρ = ρ • P₁ := by
      ext x; simp only [Pρ, P₁, mem_smul_set_iff_inv_smul_mem₀ hρ.ne', mem_ofPred_eq,
        Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      exact ⟨fun ⟨hxpos, hxnorm⟩ ↦ ⟨fun i ↦ mul_pos (inv_pos.mpr hρ) (hxpos i),
          (inv_mul_lt_iff₀ hρ).mpr (by linarith)⟩,
        fun ⟨hypos, hynorm⟩ ↦ ⟨fun i ↦ (mul_pos_iff_of_pos_left (inv_pos.mpr hρ)).mp (hypos i),
          by linarith [(inv_mul_lt_iff₀ hρ).mp hynorm]⟩⟩
    rw [hWPρ, hsmul, Measure.addHaar_smul_of_nonneg volume hρ.le, finrank_euclideanSpace_fin,
      volume_posOrthant_unitBall, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.le d),
      ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    dsimp only [ρ]; rw [div_pow, mul_pow]; field_simp [Real.pi_ne_zero]
  have hweyl := (tendsto_rpow_neg_mul_ncard_intLatticePoint_smul hW_bdd hfrW).comp
    Real.tendsto_sqrt_atTop
  rw [hvolW] at hweyl
  refine hweyl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  dsimp only [Function.comp_apply]
  set R := Real.sqrt lam
  have hR : 0 < R := Real.sqrt_pos.mpr hlam
  have hR_sq : R ^ 2 = lam := Real.sq_sqrt hlam.le
  let S_nat : Set (Fin d → ℕ) :=
    {m | Real.pi ^ 2 * ∑ i : Fin d, (m i : ℝ) ^ 2 < lam * r ^ 2}
  have himg : {k : Fin d → ℤ | intLatticePoint k ∈ R • W} =
      (fun m : Fin d → ℕ ↦ fun i ↦ (m i : ℤ)) '' S_nat := by
    ext k; simp only [mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ hR.ne', mem_image]
    constructor
    · intro hk
      have hknn : ∀ i, 0 ≤ k i := fun i ↦ by
        have h1 : 0 ≤ R⁻¹ * (k i : ℝ) := by simpa [intLatticePoint_apply] using hk.1 i
        exact_mod_cast nonneg_of_mul_nonneg_right h1 (inv_pos.mpr hR)
      refine ⟨fun i ↦ (k i).toNat, ?_, funext fun i ↦ Int.toNat_of_nonneg (hknn i)⟩
      have hnorm : ‖R⁻¹ • intLatticePoint k‖ < ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hk.2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_lt_iff₀ hR] at hnorm
      have hsq : ‖intLatticePoint k‖ ^ 2 < (R * ρ) ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) (mul_pos hR hρ).le).mpr hnorm
      rw [EuclideanSpace.norm_sq_eq, mul_pow, hR_sq] at hsq
      have hsum : ∑ i : Fin d, ((k i).toNat : ℝ) ^ 2 < lam * (r / Real.pi) ^ 2 := by
        refine (le_of_eq ?_).trans_lt hsq; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcast : (((k i).toNat : ℕ) : ℝ) = (k i : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (hknn i)
        rw [Real.norm_eq_abs, sq_abs, intLatticePoint_apply, hcast]
      have hm := mul_lt_mul_of_pos_left hsum (sq_pos_of_pos Real.pi_pos)
      rwa [div_pow, show Real.pi ^ 2 * (lam * (r ^ 2 / Real.pi ^ 2)) = lam * r ^ 2 by
        field_simp [Real.pi_ne_zero]] at hm
    · rintro ⟨m, hm, rfl⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [PiLp.smul_apply, smul_eq_mul, intLatticePoint_apply, Int.cast_natCast]; positivity
      · rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_lt_iff₀ hR,
          ← sq_lt_sq₀ (norm_nonneg _) (mul_pos hR hρ).le, EuclideanSpace.norm_sq_eq,
          mul_pow, hR_sq]
        have hsum : ∑ i : Fin d, ‖intLatticePoint (fun j ↦ (m j : ℤ)) i‖ ^ 2 =
            ∑ i : Fin d, (m i : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs, intLatticePoint_apply, Int.cast_natCast]
        rw [hsum]; dsimp only [ρ]
        rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
        linarith [mem_ofPred_eq.mp hm]
  rw [himg, Set.ncard_image_of_injective S_nat natCastIntMap_injective,
    rpow_neg_sqrt_eq_inv_rpow_div_two hlam, ← div_eq_inv_mul]

end LatticeAsymptotics

end TauCeti.PDE
