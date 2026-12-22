/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Preimage Normal Cone Chain Rules and Second-Order Subdifferential of the Nonpositive Indicator

First-order preimage normal-cone chain rules for $C^1$ mappings in Hilbert and finite-dimensional
inner product spaces, exact normal cones to the complementarity graph of
$\partial \delta_{(-\infty, 0]}$, and the exact Mordukhovich second-order subdifferential of
$\delta_{(-\infty, 0]}$:

1. **Preimage Fréchet and limiting normal cone calculus**: Hilbert-space lower inclusion, local
   diffeomorphism exactness, finite-dimensional submersion exactness, and the Rockafellar–Wets
   preimage chain rule under the adjoint qualification condition.
2. **Complementarity graph and second-order subdifferential of `charIndicator (Set.Iic 0)`**:
   graph closedness, exact Fréchet and limiting normal cones across `t < 0`, `y > 0`, and `(0, 0)`,
   and exact formulas for `innerSecondOrderSubdiff (charIndicator (Set.Iic (0 : ℝ)))`.
3. **Non-vacuity and sharpness witnesses**: failure of the limiting preimage inclusion without the
   qualification condition for `Φ(z) = z ^ 2` and `S = Set.Iic 0`, and positive submersion witness
   on the closed Euclidean unit disk in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `VariationalAnalysis.adjoint_mem_innerFrechetNormalCone_preimage_of_hasFDerivAt`,
  `VariationalAnalysis.mem_innerFrechetNormalCone_preimage_iff_of_hasStrictFDerivAt_bijective`,
  `VariationalAnalysis.innerFrechetNormalCone_preimage_eq_of_contDiffAt_surjective`,
  `VariationalAnalysis.innerLimitingNormalCone_preimage_subset_of_contDiffAt`,
  `VariationalAnalysis.innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective`.
- `VariationalAnalysis.mem_innerLimitingSubdiff_charIndicator_Iic_zero_iff`,
  `VariationalAnalysis.graph_innerLimitingSubdiff_charIndicator_Iic_zero`,
  `VariationalAnalysis.isClosed_graph_innerLimitingSubdiff_charIndicator_Iic_zero`,
  `VariationalAnalysis.mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_lt`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_graph_subdiff_Iic_zero_of_lt`,
  `VariationalAnalysis.mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_pos`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_graph_subdiff_Iic_zero_of_pos`,
  `VariationalAnalysis.mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_zero`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_graph_subdiff_Iic_zero_zero`.
- `VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_of_lt`,
  `VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_of_pos`,
  `VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_zero_eq_zero`,
  `VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_zero_of_pos`,
  `VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_zero_of_neg`.
- `VariationalAnalysis.preimage_normal_cone_cq_sharpness_real`,
  `VariationalAnalysis.innerLimitingNormalCone_unitDisk_e0_eucl2`.

## References

* Duong Thi Kim Huyen, Jen-Chih Yao, Nguyen Dong Yen, *Sensitivity Analysis of a Stationary
  Point Set Map under Total Perturbations. Part 1: Lipschitzian Stability*, arXiv:1811.05144
  (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma innerSL_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun _ _ hxy ↦
  ext_inner_right ℝ fun v ↦ DFunLike.congr_fun hxy v

private lemma withLp_prod_eq_iff {A B : Type*} {x y : WithLp 2 (A × B)} :
    x = y ↔ x.fst = y.fst ∧ x.snd = y.snd :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ WithLp.ofLp_injective 2 (Prod.ext h1 h2)⟩

private lemma tendsto_clm_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℕ → E →L[ℝ] F} {L : E →L[ℝ] F}
    {x : ℕ → E} {v : E} (hA : Tendsto A atTop (𝓝 L)) (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n ↦ A n (x n)) atTop (𝓝 (L v)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (L, v)).comp (hA.prodMk_nhds hx)

private lemma innerFrechetNormalCone_eq_of_inter_nhds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S₁ S₂ U : Set H} {x : H} (hU : U ∈ 𝓝 x) (hEq : S₁ ∩ U = S₂ ∩ U) :
    innerFrechetNormalCone S₁ x = innerFrechetNormalCone S₂ x := by
  have hx_iff : x ∈ S₁ ↔ x ∈ S₂ := by
    simpa [mem_inter_iff, mem_of_mem_nhds hU] using congrArg (x ∈ ·) hEq
  have hnhds : 𝓝[S₁] x = 𝓝[S₂] x := by
    rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hU), hEq,
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hU)]
  ext v; simp only [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_iff, hx_iff, hnhds]

private lemma innerLimitingNormalCone_eq_of_inter_nhds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S₁ S₂ U : Set H} {x : H} (hU : U ∈ 𝓝 x)
    (hEq : S₁ ∩ U = S₂ ∩ U) :
    innerLimitingNormalCone S₁ x = innerLimitingNormalCone S₂ x := by
  suffices hsub : ∀ {A B : Set H}, A ∩ U = B ∩ U →
      innerLimitingNormalCone A x ⊆ innerLimitingNormalCone B x from
    Subset.antisymm (hsub hEq) (hsub hEq.symm)
  intro A B hAB v hv; rw [mem_innerLimitingNormalCone_iff_exists_seq] at hv ⊢
  rcases hv with ⟨u, w, huA, hu, hw, hmem⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (interior_mem_nhds.2 hU))
  refine ⟨fun n ↦ u (n + N), fun n ↦ w (n + N), fun n ↦ ?_,
    hu.comp (tendsto_add_atTop_nat N), hw.comp (tendsto_add_atTop_nat N), fun n ↦ ?_⟩
  · exact (hAB ▸ ⟨huA (n + N), interior_subset (hN _ (Nat.le_add_left N n))⟩ : u (n + N) ∈ B ∩ U).1
  · have hUn : U ∈ 𝓝 (u (n + N)) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds (hN _ (Nat.le_add_left N n))) interior_subset
    rw [← innerFrechetNormalCone_eq_of_inter_nhds hUn hAB]; exact hmem (n + N)

private lemma hasFDerivAt_hyperboloid {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    HasFDerivAt (fun z : H ↦ Real.sqrt (‖z - x₀‖ ^ 2 + β ^ 2))
      (innerSL ℝ ((Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀))) z₀ := by
  refine ((Real.hasDerivAt_sqrt (by positivity : ‖z₀ - x₀‖ ^ 2 + β ^ 2 ≠ 0)).comp_hasFDerivAt z₀
    (((hasStrictFDerivAt_norm_sq (z₀ - x₀)).hasFDerivAt.comp z₀
      ((hasFDerivAt_id z₀).sub_const x₀)).add_const (β ^ 2))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring

private lemma norm_hyperboloid_grad_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    ‖(Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀)‖ ≤ 1 := by
  have hθ : 0 < Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hθ.le), inv_mul_le_iff₀ hθ, mul_one]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))

private lemma exists_subseq_unit_tendsto_of_unbounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {η : ℕ → H}
    (hunb : ∀ M : ℝ, ∃ m, M < ‖η m‖) :
    ∃ (φ : ℕ → ℕ) (η₀ : H), StrictMono φ ∧ (∀ j, 0 < ‖η (φ j)‖) ∧ ‖η₀‖ = 1 ∧
      Tendsto (fun j ↦ (‖η (φ j)‖)⁻¹ • η (φ j)) atTop (𝓝 η₀) ∧
      Tendsto (fun j ↦ (‖η (φ j)‖)⁻¹) atTop (𝓝 0) := by
  have hex (N : ℕ) (B : ℝ) : ∃ m > N, B < ‖η m‖ := by
    let M : ℝ := max B ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
      fun i ↦ ‖η i‖)
    obtain ⟨m, hm⟩ := hunb M; refine ⟨m, ?_, (le_max_left _ _).trans_lt hm⟩
    by_contra hle; push Not at hle
    exact absurd ((Finset.le_sup' (fun i ↦ ‖η i‖)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))).trans (le_max_right _ _)) (not_le_of_gt hm)
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 1)) fun j prev ↦
    Classical.choose (hex prev ((j + 2 : ℕ) : ℝ))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦
    (Classical.choose_spec (hex (ψ j) ((j + 2 : ℕ) : ℝ))).1
  have hψ_gt : ∀ j : ℕ, ((j : ℝ) + 1) < ‖η (ψ j)‖ := fun j ↦ by
    cases j with
    | zero => simpa [ψ] using (Classical.choose_spec (hex 0 1)).2
    | succ j =>
      have h : ((j + 2 : ℕ) : ℝ) < ‖η (ψ (j + 1))‖ :=
        (Classical.choose_spec (hex (ψ j) ((j + 2 : ℕ) : ℝ))).2
      exact (show ((j + 1 : ℕ) : ℝ) + 1 = ((j + 2 : ℕ) : ℝ) by push_cast; ring) ▸ h
  have hpos_ψ : ∀ j, 0 < ‖η (ψ j)‖ := fun j ↦ lt_trans (by positivity) (hψ_gt j)
  have hunit_mem : ∀ j, (‖η (ψ j)‖)⁻¹ • η (ψ j) ∈ Metric.sphere (0 : H) 1 := fun j ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (hpos_ψ j).le), inv_mul_cancel₀ (hpos_ψ j).ne']
  obtain ⟨η₀, hη₀_sph, τ, hτ_mono, hτ_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hunit_mem
  have hinv_lim : Tendsto (fun j ↦ (‖η (ψ (τ j))‖)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ inv_nonneg.2 (hpos_ψ (τ j)).le) (fun j ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [one_div]; refine inv_anti₀ (by positivity) ?_
    exact (by exact_mod_cast Nat.add_le_add_right (hτ_mono.id_le j) 1 :
      ((j : ℝ) + 1) ≤ ((τ j : ℝ) + 1)).trans (hψ_gt (τ j)).le
  exact ⟨ψ ∘ τ, η₀, hψ_mono.comp hτ_mono, fun j ↦ hpos_ψ (τ j),
    by simpa [Metric.mem_sphere, dist_zero_right] using hη₀_sph, hτ_lim, hinv_lim⟩

/-! ### Part 1: Preimage Normal Cone Chain Rules -/

section PreimageFrechet

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Fréchet normal cone preimage lower inclusion**: if `Φ : H₁ → H₂` has Fréchet derivative `L`
at `p` and `η ∈ innerFrechetNormalCone S (Φ p)`, then
`ContinuousLinearMap.adjoint L η ∈ innerFrechetNormalCone (Φ ⁻¹' S) p`. -/
theorem adjoint_mem_innerFrechetNormalCone_preimage_of_hasFDerivAt
    {Φ : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {S : Set H₂} {p : H₁} {η : H₂}
    (hΦ : HasFDerivAt Φ L p) (hη : η ∈ innerFrechetNormalCone S (Φ p)) :
    ContinuousLinearMap.adjoint L η ∈ innerFrechetNormalCone (Φ ⁻¹' S) p := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hη ⊢; refine ⟨hη.1, fun ε hε ↦ ?_⟩
  let M := ‖L‖ + 1; let ε₁ := ε / (2 * (M + 1)); let ε₂ := min 1 (ε / (2 * (‖η‖ + 1)))
  have hM : 0 < M := by positivity
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨δ₁, hδ₁, hcone⟩ := hη.2 ε₁ hε₁
  obtain ⟨δ₂, hδ₂, hdiff⟩ := Metric.mem_nhds_iff.1 (hΦ.isLittleO.bound hε₂)
  refine ⟨min δ₂ (δ₁ / (M + 1)), lt_min hδ₂ (div_pos hδ₁ (by positivity)), fun z hz hznorm ↦ ?_⟩
  have herr : ‖Φ z - Φ p - L (z - p)‖ ≤ ε₂ * ‖z - p‖ :=
    hdiff (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hznorm.trans_le (min_le_left _ _)))
  have hΦ_bd : ‖Φ z - Φ p‖ ≤ (M + 1) * ‖z - p‖ := by
    have htri : ‖Φ z - Φ p‖ ≤ ‖Φ z - Φ p - L (z - p)‖ + ‖L (z - p)‖ := by
      simpa [sub_add_cancel] using norm_add_le (Φ z - Φ p - L (z - p)) (L (z - p))
    have hε₂_le : ε₂ ≤ 1 := min_le_left _ _; have hL_le := L.le_opNorm (z - p)
    have hM_eq : M = ‖L‖ + 1 := rfl; nlinarith [norm_nonneg (z - p)]
  have hΦ_lt : ‖Φ z - Φ p‖ < δ₁ :=
    (hΦ_bd.trans_lt (mul_lt_mul_of_pos_left (hznorm.trans_le (min_le_right _ _))
      (by positivity))).trans_eq (mul_div_cancel₀ δ₁ (by positivity))
  have hη_cone := hcone (Φ z) hz hΦ_lt
  have hη_err : -⟪η, Φ z - Φ p - L (z - p)⟫_ℝ ≤ (ε / 2) * ‖z - p‖ := by
    have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm η (Φ z - Φ p - L (z - p)))
    have hmul : ‖η‖ * ε₂ ≤ ε / 2 := calc
      ‖η‖ * ε₂ ≤ ‖η‖ * (ε / (2 * (‖η‖ + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg η)
      _ ≤ (‖η‖ + 1) * (ε / (2 * (‖η‖ + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp
    calc -⟪η, Φ z - Φ p - L (z - p)⟫_ℝ
        ≤ ‖η‖ * (ε₂ * ‖z - p‖) := hcs.trans (mul_le_mul_of_nonneg_left herr (norm_nonneg η))
      _ = (‖η‖ * ε₂) * ‖z - p‖ := by ring
      _ ≤ (ε / 2) * ‖z - p‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  have hcone_bd : ε₁ * ‖Φ z - Φ p‖ ≤ (ε / 2) * ‖z - p‖ := calc
    ε₁ * ‖Φ z - Φ p‖ ≤ ε₁ * ((M + 1) * ‖z - p‖) := mul_le_mul_of_nonneg_left hΦ_bd hε₁.le
    _ = (ε / 2) * ‖z - p‖ := by change (ε / (2 * (M + 1))) * ((M + 1) * ‖z - p‖) = _; field_simp
  have hsplit : ⟪ContinuousLinearMap.adjoint L η, z - p⟫_ℝ =
      ⟪η, Φ z - Φ p⟫_ℝ - ⟪η, Φ z - Φ p - L (z - p)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, ← inner_sub_right, sub_sub_cancel]
  linarith

/-- **Local diffeomorphism exactness for Fréchet normal cones**: if `Φ : H₁ → H₂` has bijective
strict Fréchet derivative `L` at `p`, then
`ξ ∈ innerFrechetNormalCone (Φ ⁻¹' S) p ↔ ∃ η ∈ innerFrechetNormalCone S (Φ p), L† η = ξ`. -/
theorem mem_innerFrechetNormalCone_preimage_iff_of_hasStrictFDerivAt_bijective
    {Φ : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {S : Set H₂} {p : H₁} {ξ : H₁}
    (hΦ : HasStrictFDerivAt Φ L p) (hbij : Function.Bijective L) :
    ξ ∈ innerFrechetNormalCone (Φ ⁻¹' S) p ↔
      ∃ η ∈ innerFrechetNormalCone S (Φ p), ContinuousLinearMap.adjoint L η = ξ := by
  constructor
  · intro hξ
    let e :=
      (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquivOfContinuous L.continuous
    have heL : (e : H₁ →L[ℝ] H₂) = L := by ext v; rfl
    have hΦe : HasStrictFDerivAt Φ (e : H₁ →L[ℝ] H₂) p := heL ▸ hΦ
    let ψ := hΦe.localInverse Φ e p
    have hmem_pre : ContinuousLinearMap.adjoint (e.symm : H₂ →L[ℝ] H₁) ξ ∈
        innerFrechetNormalCone (ψ ⁻¹' (Φ ⁻¹' S)) (Φ p) :=
      adjoint_mem_innerFrechetNormalCone_preimage_of_hasFDerivAt hΦe.to_localInverse.hasFDerivAt
        (by change ξ ∈ innerFrechetNormalCone (Φ ⁻¹' S) (hΦe.localInverse Φ e p (Φ p))
            rw [hΦe.localInverse_apply_image]; exact hξ)
    obtain ⟨U, hU_eq, hU_open, hΦp_U⟩ := eventually_nhds_iff.1 hΦe.eventually_right_inverse
    have hinter : (ψ ⁻¹' (Φ ⁻¹' S)) ∩ U = S ∩ U := by
      ext y; simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨hyS, hyU⟩ ↦ ⟨(hU_eq y hyU) ▸ hyS, hyU⟩,
        fun ⟨hyS, hyU⟩ ↦ ⟨(hU_eq y hyU).symm ▸ hyS, hyU⟩⟩
    rw [innerFrechetNormalCone_eq_of_inter_nhds (hU_open.mem_nhds hΦp_U) hinter] at hmem_pre
    refine ⟨ContinuousLinearMap.adjoint (e.symm : H₂ →L[ℝ] H₁) ξ, hmem_pre,
      ext_inner_right ℝ fun v ↦ ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, ← heL]
    change ⟪ξ, e.symm (e v)⟫_ℝ = ⟪ξ, v⟫_ℝ; rw [e.symm_apply_apply]
  · rintro ⟨η, hη, rfl⟩
    exact adjoint_mem_innerFrechetNormalCone_preimage_of_hasFDerivAt hΦ.hasFDerivAt hη

end PreimageFrechet

section PreimageFiniteDim

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

omit [FiniteDimensional ℝ H₂] in
private lemma bijective_submersion_aug (L : H₁ →L[ℝ] H₂) (hsurj : Function.Surjective L) :
    Function.Bijective
      (((WithLp.prodContinuousLinearEquiv 2 ℝ H₂ (LinearMap.ker L.toLinearMap)).symm :
          (H₂ × LinearMap.ker L.toLinearMap) →L[ℝ]
            WithLp 2 (H₂ × LinearMap.ker L.toLinearMap)).comp
        (L.prod (LinearMap.ker L.toLinearMap).orthogonalProjectionOnto)) := by
  let K := LinearMap.ker L.toLinearMap; let P := K.orthogonalProjectionOnto
  constructor
  · intro x₁ x₂ hx
    have hprod : (L x₁, P x₁) = (L x₂, P x₂) := by simpa using congrArg WithLp.ofLp hx
    have hmemK : x₁ - x₂ ∈ K := by
      change L (x₁ - x₂) = 0; rw [map_sub, sub_eq_zero]; exact congrArg Prod.fst hprod
    have hP_eq : P (x₁ - x₂) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Prod.snd hprod
    have hself : ((P (x₁ - x₂) : K) : H₁) = x₁ - x₂ := Submodule.starProjection_eq_self_iff.2 hmemK
    rw [hP_eq, Submodule.coe_zero] at hself; exact sub_eq_zero.1 hself.symm
  · intro w; obtain ⟨y, hy⟩ := hsurj w.fst
    let k₀ : H₁ := (w.snd : H₁) - (P y : H₁)
    have hk₀ : k₀ ∈ K := K.sub_mem w.snd.property (P y).property
    refine ⟨y + k₀, withLp_prod_eq_iff.2 ⟨?_, ?_⟩⟩
    · change L (y + k₀) = w.fst; have hLk₀ : L k₀ = 0 := hk₀; rw [map_add, hLk₀, add_zero, hy]
    · change P (y + k₀) = w.snd; apply Subtype.ext; change K.starProjection (y + k₀) = (w.snd : H₁)
      rw [map_add, Submodule.starProjection_eq_self_iff.2 hk₀]
      change (P y : H₁) + ((w.snd : H₁) - (P y : H₁)) = (w.snd : H₁); abel

/-- **Submersion exactness for Fréchet normal cones**: if `Φ : H₁ → H₂` is `C¹` at `p` and
`fderiv ℝ Φ p` is surjective, then
`innerFrechetNormalCone (Φ ⁻¹' S) p = (fderiv ℝ Φ p)† '' innerFrechetNormalCone S (Φ p)`. -/
theorem innerFrechetNormalCone_preimage_eq_of_contDiffAt_surjective
    {Φ : H₁ → H₂} {S : Set H₂} {p : H₁}
    (hΦ : ContDiffAt ℝ 1 Φ p) (hsurj : Function.Surjective (fderiv ℝ Φ p)) :
    innerFrechetNormalCone (Φ ⁻¹' S) p =
      ContinuousLinearMap.adjoint (fderiv ℝ Φ p) '' innerFrechetNormalCone S (Φ p) := by
  let L := fderiv ℝ Φ p; let K := LinearMap.ker L.toLinearMap; let P := K.orthogonalProjectionOnto
  let eLp := (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ K).symm
  let Ψ : H₁ → WithLp 2 (H₂ × K) := fun z ↦ WithLp.toLp 2 (Φ z, P z)
  let M : H₁ →L[ℝ] WithLp 2 (H₂ × K) := (eLp : (H₂ × K) →L[ℝ] WithLp 2 (H₂ × K)).comp (L.prod P)
  have hΨ_strict : HasStrictFDerivAt Ψ M p :=
    (eLp : (H₂ × K) →L[ℝ] WithLp 2 (H₂ × K)).hasStrictFDerivAt.comp p
      ((hΦ.hasStrictFDerivAt_fderiv one_ne_zero).prodMk P.hasStrictFDerivAt)
  have hpre_eq : Φ ⁻¹' S = Ψ ⁻¹' (WithLp.ofLp ⁻¹' (S ×ˢ (Set.univ : Set K))) := by ext z; simp [Ψ]
  ext ξ; rw [hpre_eq, mem_innerFrechetNormalCone_preimage_iff_of_hasStrictFDerivAt_bijective
    hΨ_strict (bijective_submersion_aug L hsurj)]
  constructor
  · rintro ⟨η, hη, rfl⟩
    rw [mem_innerFrechetNormalCone_prodLp_iff, innerFrechetNormalCone_univ, mem_singleton_iff] at hη
    refine ⟨η.fst, hη.1, ext_inner_right ℝ fun v ↦ ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    change ⟪η.fst, L v⟫_ℝ = ⟪η, WithLp.toLp 2 (L v, P v)⟫_ℝ
    rw [WithLp.prod_inner_apply]
    change ⟪η.fst, L v⟫_ℝ = ⟪η.fst, L v⟫_ℝ + ⟪η.snd, P v⟫_ℝ; rw [hη.2, inner_zero_left, add_zero]
  · rintro ⟨η₁, hη₁, rfl⟩
    refine ⟨WithLp.toLp 2 (η₁, (0 : K)), ?_, ext_inner_right ℝ fun v ↦ ?_⟩
    · rw [mem_innerFrechetNormalCone_prodLp_iff, innerFrechetNormalCone_univ, mem_singleton_iff]
      exact ⟨hη₁, rfl⟩
    · rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      change ⟪WithLp.toLp 2 (η₁, (0 : K)), WithLp.toLp 2 (L v, P v)⟫_ℝ = ⟪η₁, L v⟫_ℝ
      rw [WithLp.prod_inner_apply, inner_zero_left, add_zero]

private lemma penalty_innerFrechetNormalCone_min {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S : Set H} {y b : H} {R c : ℝ}
    (hc : 0 < c) (hbS : b ∈ S) (hb_ball : b ∈ Metric.ball y R) {z : H}
    (hmin : ∀ q ∈ S ∩ Metric.closedBall y R, c * ‖z - b‖ ^ 2 ≤ c * ‖z - q‖ ^ 2) :
    (2 * c) • (z - b) ∈ innerFrechetNormalCone S b := by
  have hnorm_min : ∀ q ∈ S ∩ Metric.closedBall y R, ‖z - b‖ ≤ ‖z - q‖ := fun q hq ↦ by
    have hsq := le_of_mul_le_mul_left (hmin q hq) hc
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _)))
  have hprox : z - b ∈ innerFrechetNormalCone (S ∩ Metric.closedBall y R) b :=
    sub_mem_innerFrechetNormalCone_of_isMinOn_norm ⟨hbS, Metric.ball_subset_closedBall hb_ball⟩
      hnorm_min
  have hloc : innerFrechetNormalCone (S ∩ Metric.closedBall y R) b = innerFrechetNormalCone S b :=
    innerFrechetNormalCone_eq_of_inter_nhds (Metric.closedBall_mem_nhds_of_mem hb_ball)
      (by ext q; simp)
  exact smul_mem_innerFrechetNormalCone (by positivity) (hloc ▸ hprox)

private lemma penalty_first_order_error {Φ : H₁ → H₂} {z₀ ξ₀ a : H₁} {b : H₂} {ε β δ c : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hδ_ε : δ ≤ ε / 2)
    (ha_ball : a ∈ Metric.ball z₀ δ) (hΦ_diff : HasFDerivAt Φ (fderiv ℝ Φ a) a)
    (ha_min : ∀ z ∈ Metric.closedBall z₀ δ,
      -⟪ξ₀, a - z₀⟫_ℝ + ε * Real.sqrt (‖a - z₀‖ ^ 2 + β ^ 2) + (1 / 2 : ℝ) * ‖a - z₀‖ ^ 2 +
        c * ‖Φ a - b‖ ^ 2 ≤
      -⟪ξ₀, z - z₀⟫_ℝ + ε * Real.sqrt (‖z - z₀‖ ^ 2 + β ^ 2) + (1 / 2 : ℝ) * ‖z - z₀‖ ^ 2 +
        c * ‖Φ z - b‖ ^ 2) :
    ‖ContinuousLinearMap.adjoint (fderiv ℝ Φ a) ((2 * c) • (Φ a - b)) - ξ₀‖ ≤ 2 * ε := by
  let θ : H₁ → ℝ := fun z ↦ Real.sqrt (‖z - z₀‖ ^ 2 + β ^ 2)
  let η : H₂ := (2 * c) • (Φ a - b); let gθ : H₁ := (θ a)⁻¹ • (a - z₀)
  let ψa : H₁ → ℝ := fun z ↦
    -⟪ξ₀, z - z₀⟫_ℝ + ε * θ z + (1 / 2 : ℝ) * ‖z - z₀‖ ^ 2 + c * ‖Φ z - b‖ ^ 2
  have ha_loc : IsLocalMin ψa a :=
    IsMinOn.isLocalMin ha_min (Metric.closedBall_mem_nhds_of_mem ha_ball)
  have hd_lin : HasFDerivAt (fun z ↦ -⟪ξ₀, z - z₀⟫_ℝ) (-(innerSL ℝ ξ₀)) a :=
    (((innerSL ℝ ξ₀).hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const z₀)).neg).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hd_reg : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖z - z₀‖ ^ 2) (innerSL ℝ (a - z₀)) a :=
    (((hasStrictFDerivAt_norm_sq (a - z₀)).hasFDerivAt.comp a
      ((hasFDerivAt_id a).sub_const z₀)).const_mul (1 / 2)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hd_pen : HasFDerivAt (fun z ↦ c * ‖Φ z - b‖ ^ 2)
      (innerSL ℝ (ContinuousLinearMap.adjoint (fderiv ℝ Φ a) η)) a := by
    refine (((hasStrictFDerivAt_norm_sq (Φ a - b)).hasFDerivAt.comp a
      (hΦ_diff.sub_const b)).const_mul c).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, η]
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]; ring
  have hd_ψa : HasFDerivAt ψa
      (innerSL ℝ (-ξ₀ + ε • gθ + (a - z₀) + ContinuousLinearMap.adjoint (fderiv ℝ Φ a) η)) a :=
    (((hd_lin.add ((hasFDerivAt_hyperboloid hβ).const_mul ε)).add hd_reg).add hd_pen).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [gθ, θ])
  have hzero : -ξ₀ + ε • gθ + (a - z₀) + ContinuousLinearMap.adjoint (fderiv ℝ Φ a) η = 0 :=
    innerSL_injective (by rw [map_zero, ← hd_ψa.fderiv]; exact ha_loc.fderiv_eq_zero)
  have hdiff_eq : ContinuousLinearMap.adjoint (fderiv ℝ Φ a) η - ξ₀ = -(ε • gθ + (a - z₀)) := by
    rw [← sub_eq_zero]; convert hzero using 1; abel
  have ha_norm : ‖a - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using ha_ball
  have hgθ_le : ‖ε • gθ‖ ≤ ε := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le (norm_hyperboloid_grad_le_one hβ)
  rw [hdiff_eq, norm_neg]; exact (norm_add_le _ _).trans (by linarith)

private lemma preimage_chain_step
    {Φ : H₁ → H₂} {S : Set H₂} {p z₀ ξ₀ : H₁} {r₀ K ε : ℝ}
    (hr₀ : 0 < r₀) (hK : 0 ≤ K) (hε : 0 < ε)
    (hΦ_c1 : ∀ z ∈ Metric.closedBall p r₀, ContDiffAt ℝ 1 Φ z)
    (hΦ_lip : ∀ z₁ ∈ Metric.closedBall p r₀, ∀ z₂ ∈ Metric.closedBall p r₀,
      ‖Φ z₁ - Φ z₂‖ ≤ K * ‖z₁ - z₂‖)
    (hS_cl : IsClosed (S ∩ Metric.closedBall (Φ p) r₀))
    (hz₀_p : ‖z₀ - p‖ < r₀ / 4) (hΦz₀_p : ‖Φ z₀ - Φ p‖ < r₀ / 4)
    (hξ₀ : ξ₀ ∈ innerFrechetNormalCone (Φ ⁻¹' S) z₀) :
    ∃ (a : H₁) (b η : H₂), a ∈ Metric.closedBall p r₀ ∧ b ∈ S ∧
      ‖a - z₀‖ < ε ∧ ‖b - Φ z₀‖ < ε ∧ η ∈ innerFrechetNormalCone S b ∧
      ‖ContinuousLinearMap.adjoint (fderiv ℝ Φ a) η - ξ₀‖ ≤ 2 * ε := by
  let R : ℝ := r₀ / 4; have hR : 0 < R := by positivity
  obtain ⟨hz₀_pre, hcone⟩ := mem_innerFrechetNormalCone_iff_exists_pos.1 hξ₀
  obtain ⟨δf, hδf, hball_f⟩ := hcone ε hε
  let δ := min (min (r₀ / 4) (δf / 2)) (min (ε / 2) ((min R ε) / (2 * (K + 1))))
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (half_pos hδf))
    (lt_min (half_pos hε) (div_pos (lt_min hR hε) (by positivity)))
  have hcb_z : Metric.closedBall z₀ δ ⊆ Metric.closedBall p r₀ := fun z hz ↦
    Metric.mem_closedBall.2 <| by
      have h1 : ‖z - z₀‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hz
      have h2 : δ ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
      rw [dist_eq_norm, show z - p = (z - z₀) + (z₀ - p) by abel]
      exact (norm_add_le _ _).trans (by linarith)
  have hcb_q : Metric.closedBall (Φ z₀) R ⊆ Metric.closedBall (Φ p) r₀ := fun q hq ↦
    Metric.mem_closedBall.2 <| by
      have h1 : ‖q - Φ z₀‖ ≤ R := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hq
      rw [dist_eq_norm, show q - Φ p = (q - Φ z₀) + (Φ z₀ - Φ p) by abel]
      exact (norm_add_le _ _).trans (by dsimp [R] at h1; linarith)
  have hSq_comp : IsCompact (S ∩ Metric.closedBall (Φ z₀) R) := by
    have heq : S ∩ Metric.closedBall (Φ z₀) R =
        (S ∩ Metric.closedBall (Φ p) r₀) ∩ Metric.closedBall (Φ z₀) R := by
      ext q; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hcb_q h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    exact (isCompact_closedBall (Φ z₀) R).of_isClosed_subset
      (heq ▸ hS_cl.inter Metric.isClosed_closedBall) inter_subset_right
  let Kset : Set (H₁ × H₂) := Metric.closedBall z₀ δ ×ˢ (S ∩ Metric.closedBall (Φ z₀) R)
  have hKset_comp : IsCompact Kset := (isCompact_closedBall z₀ δ).prod hSq_comp
  have hKset_base : (z₀, Φ z₀) ∈ Kset :=
    ⟨Metric.mem_closedBall_self hδ.le, hz₀_pre, Metric.mem_closedBall_self hR.le⟩
  let β := min 1 ((δ / 2) ^ 2 / (4 * ε))
  have hβ : 0 < β := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  have h2εβ : 2 * ε * β < (δ / 2) ^ 2 := calc
    2 * ε * β ≤ 2 * ε * ((δ / 2) ^ 2 / (4 * ε)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = (δ / 2) ^ 2 / 2 := by field_simp; ring
    _ < (δ / 2) ^ 2 := half_lt_self (by positivity)
  let θ : H₁ → ℝ := fun z ↦ Real.sqrt (‖z - z₀‖ ^ 2 + β ^ 2)
  let f₀ : H₁ → ℝ := fun z ↦ -⟪ξ₀, z - z₀⟫_ℝ + ε * θ z + (1 / 2 : ℝ) * ‖z - z₀‖ ^ 2
  have hf₀_cont : Continuous f₀ :=
    (((continuous_const.inner (continuous_id.sub continuous_const)).neg).add
      (continuous_const.mul ((((continuous_id.sub continuous_const).norm.pow 2).add
        continuous_const).sqrt))).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  let Ψ : ℕ → H₁ × H₂ → ℝ := fun k w ↦ f₀ w.1 + (((k : ℝ) + 1) / 2) * ‖Φ w.1 - w.2‖ ^ 2
  have hΦ_cont : ContinuousOn Φ (Metric.closedBall z₀ δ) := fun z hz ↦
    (hΦ_c1 z (hcb_z hz)).continuousAt.continuousWithinAt
  have hΨ_cont (k : ℕ) : ContinuousOn (Ψ k) Kset :=
    (hf₀_cont.comp continuous_fst).continuousOn.add <| continuousOn_const.mul
      (((hΦ_cont.comp continuousOn_fst (fun _ (hw : _ ∈ Kset) ↦ hw.1)).sub
        continuousOn_snd).norm.pow 2)
  choose w hw_mem hw_min using fun k : ℕ ↦
    hKset_comp.exists_isMinOn ⟨(z₀, Φ z₀), hKset_base⟩ (hΨ_cont k)
  have hbase_val (k : ℕ) : Ψ k (z₀, Φ z₀) = ε * β := by simp [Ψ, f₀, θ, Real.sqrt_sq hβ.le]
  have hpen_le (k : ℕ) : (((k : ℝ) + 1) / 2) * ‖Φ (w k).1 - (w k).2‖ ^ 2 ≤ ε * β + ‖ξ₀‖ * δ := by
    have hle := isMinOn_iff.1 (hw_min k) (z₀, Φ z₀) hKset_base; rw [hbase_val k] at hle
    have hwz : ‖(w k).1 - z₀‖ ≤ δ := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.1 (hw_mem k).1
    have hcs : ⟪ξ₀, (w k).1 - z₀⟫_ℝ ≤ ‖ξ₀‖ * δ :=
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_left hwz (norm_nonneg _))
    have h2 : 0 ≤ ε * θ (w k).1 + (1 / 2 : ℝ) * ‖(w k).1 - z₀‖ ^ 2 := by
      have hθ0 : 0 ≤ θ (w k).1 := Real.sqrt_nonneg _; positivity
    dsimp [Ψ, f₀] at hle; linarith
  obtain ⟨w_inf, hw_inf_mem, φ, hφ_mono, hφ_lim⟩ := hKset_comp.tendsto_subseq hw_mem
  have hgap_lim : Tendsto (fun k : ℕ ↦ ‖Φ (w k).1 - (w k).2‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ ↦ ‖Φ (w k).1 - (w k).2‖ ^ 2) atTop (𝓝 0) := by
      have hlim :
          Tendsto (fun k : ℕ ↦ (2 * (ε * β + ‖ξ₀‖ * δ)) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (2 * (ε * β + ‖ξ₀‖ * δ))
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hlim
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [← mul_le_mul_iff_right₀ hpos]
      calc ((k : ℝ) + 1) * ‖Φ (w k).1 - (w k).2‖ ^ 2
          = 2 * ((((k : ℝ) + 1) / 2) * ‖Φ (w k).1 - (w k).2‖ ^ 2) := by ring
        _ ≤ 2 * (ε * β + ‖ξ₀‖ * δ) := mul_le_mul_of_nonneg_left (hpen_le k) (by positivity)
        _ = ((k : ℝ) + 1) * (2 * (ε * β + ‖ξ₀‖ * δ) * ((k : ℝ) + 1)⁻¹) := by field_simp
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have hΦ_inf_eq : Φ w_inf.1 = w_inf.2 := by
    have hcont := (hΦ_c1 w_inf.1 (hcb_z hw_inf_mem.1)).continuousAt
    have hlim := ((hcont.tendsto.comp ((continuous_fst.tendsto w_inf).comp hφ_lim)).sub
      ((continuous_snd.tendsto w_inf).comp hφ_lim)).norm
    exact sub_eq_zero.1 (norm_eq_zero.1
      (tendsto_nhds_unique hlim (hgap_lim.comp hφ_mono.tendsto_atTop)))
  have hw_inf_z_lt : ‖w_inf.1 - z₀‖ < δ / 2 := by
    have hpre_inf : w_inf.1 ∈ Φ ⁻¹' S := by
      change Φ w_inf.1 ∈ S; rw [hΦ_inf_eq]; exact hw_inf_mem.2.1
    have hdist_lt : ‖w_inf.1 - z₀‖ < δf :=
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hw_inf_mem.1 :
        ‖w_inf.1 - z₀‖ ≤ δ).trans_lt
        (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδf))
    have hcone_inf := hball_f w_inf.1 hpre_inf hdist_lt
    have hθ_ge : ‖w_inf.1 - z₀‖ ≤ θ w_inf.1 :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))
    have hlim_base : f₀ w_inf.1 ≤ ε * β := by
      refine le_of_tendsto ((hf₀_cont.tendsto w_inf.1).comp
        ((continuous_fst.tendsto w_inf).comp hφ_lim)) (Eventually.of_forall fun j ↦ ?_)
      have hle := isMinOn_iff.1 (hw_min (φ j)) (z₀, Φ z₀) hKset_base; rw [hbase_val (φ j)] at hle
      have hpen_nn : 0 ≤ (((φ j : ℝ) + 1) / 2) * ‖Φ (w (φ j)).1 - (w (φ j)).2‖ ^ 2 := by positivity
      change f₀ (w (φ j)).1 ≤ ε * β; dsimp [Ψ] at hle; linarith
    have hsq_lt : ‖w_inf.1 - z₀‖ ^ 2 < (δ / 2) ^ 2 := by
      have hεθ := mul_le_mul_of_nonneg_left hθ_ge hε.le; dsimp [f₀] at hlim_base; linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 hsq_lt
  have hw_inf_q_lt : ‖w_inf.2 - Φ z₀‖ < min R ε / 2 := by
    rw [← hΦ_inf_eq]
    have hlip := hΦ_lip w_inf.1 (hcb_z hw_inf_mem.1) z₀ (hcb_z (Metric.mem_closedBall_self hδ.le))
    have hδ_le : δ ≤ min R ε / (2 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc ‖Φ w_inf.1 - Φ z₀‖ ≤ K * ‖w_inf.1 - z₀‖ := hlip
      _ ≤ (K + 1) * ‖w_inf.1 - z₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (K + 1) * (δ / 2) := mul_lt_mul_of_pos_left hw_inf_z_lt (by positivity)
      _ ≤ (K + 1) * ((min R ε / (2 * (K + 1))) / 2) := by gcongr
      _ = min R ε / 4 := by field_simp; ring
      _ < min R ε / 2 := by linarith [lt_min hR hε]
  have hball_fst : Metric.ball z₀ δ ∈ 𝓝 w_inf.1 := Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 <|
    by rw [dist_eq_norm]; exact hw_inf_z_lt.trans (half_lt_self hδ))
  have hball_snd : Metric.ball (Φ z₀) (min R ε) ∈ 𝓝 w_inf.2 := Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact hw_inf_q_lt.trans (half_lt_self (lt_min hR hε)))
  obtain ⟨j, hj1, hj2⟩ := ((((continuous_fst.tendsto w_inf).comp hφ_lim).eventually hball_fst).and
    (((continuous_snd.tendsto w_inf).comp hφ_lim).eventually hball_snd)).exists
  let k : ℕ := φ j; let a : H₁ := (w k).1; let b : H₂ := (w k).2
  let c : ℝ := ((k : ℝ) + 1) / 2; have hc : 0 < c := by positivity
  let η : H₂ := (2 * c) • (Φ a - b)
  have ha_norm : ‖a - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hj1
  have hb_min : ‖b - Φ z₀‖ < min R ε := by simpa [Metric.mem_ball, dist_eq_norm] using hj2
  have hη_normal : η ∈ innerFrechetNormalCone S b :=
    penalty_innerFrechetNormalCone_min hc (hw_mem k).2.1
      (Metric.mem_ball.2 <| by rw [dist_eq_norm]; exact hb_min.trans_le (min_le_left _ _))
      fun q hq ↦ by have hle := isMinOn_iff.1 (hw_min k) (a, q) ⟨(hw_mem k).1, hq⟩
                    dsimp [Ψ, a, b, c] at hle ⊢; linarith
  have hδ_ε : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have herr_le : ‖ContinuousLinearMap.adjoint (fderiv ℝ Φ a) η - ξ₀‖ ≤ 2 * ε :=
    penalty_first_order_error hε hβ hδ_ε hj1
      (((hΦ_c1 a (hcb_z (hw_mem k).1)).differentiableAt one_ne_zero).hasFDerivAt)
      fun z hz ↦ isMinOn_iff.1 (hw_min k) (z, b) ⟨hz, (hw_mem k).2⟩
  exact ⟨a, b, η, hcb_z (hw_mem k).1, (hw_mem k).2.1, ha_norm.trans_le (by linarith),
    hb_min.trans_le (min_le_right _ _), hη_normal, herr_le⟩

/-- **General finite-dimensional preimage chain rule** (Rockafellar–Wets, Theorem 6.14):
if `Φ : H₁ → H₂` is `C¹` at `p`, `Φ p ∈ S`, `S` is locally closed at `Φ p`, and the adjoint
constraint qualification `∀ η ∈ innerLimitingNormalCone S (Φ p), (fderiv ℝ Φ p)† η = 0 → η = 0`
holds, then
`innerLimitingNormalCone (Φ ⁻¹' S) p ⊆ (fderiv ℝ Φ p)† '' innerLimitingNormalCone S (Φ p)`. -/
theorem innerLimitingNormalCone_preimage_subset_of_contDiffAt
    {Φ : H₁ → H₂} {S : Set H₂} {p : H₁}
    (hΦ : ContDiffAt ℝ 1 Φ p) (hpS : Φ p ∈ S)
    (hS_closed : ∃ W ∈ 𝓝 (Φ p), IsClosed (S ∩ W))
    (hCQ : ∀ η ∈ innerLimitingNormalCone S (Φ p),
      ContinuousLinearMap.adjoint (fderiv ℝ Φ p) η = 0 → η = 0) :
    innerLimitingNormalCone (Φ ⁻¹' S) p ⊆
      ContinuousLinearMap.adjoint (fderiv ℝ Φ p) '' innerLimitingNormalCone S (Φ p) := by
  have _ := hpS
  obtain ⟨W, hW_nhds, hSW_cl⟩ := hS_closed
  obtain ⟨rW, hrW, hballW⟩ := Metric.mem_nhds_iff.1 hW_nhds
  obtain ⟨rC, hrC, hballC⟩ := Metric.mem_nhds_iff.1 (hΦ.eventually (by decide))
  obtain ⟨K_nn, U_lip, hU_lip, hLip_U⟩ := hΦ.exists_lipschitzOnWith
  obtain ⟨rL, hrL, hballL⟩ := Metric.mem_nhds_iff.1 hU_lip
  let r₀ := min (min (rW / 2) (rC / 2)) (rL / 2)
  have hr₀ : 0 < r₀ := lt_min (lt_min (half_pos hrW) (half_pos hrC)) (half_pos hrL)
  have hΦ_c1 : ∀ z ∈ Metric.closedBall p r₀, ContDiffAt ℝ 1 Φ z := fun z hz ↦
    hballC (Metric.mem_ball.2 <| (Metric.mem_closedBall.1 hz).trans_lt <|
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hrC))
  have hΦ_lip : ∀ z₁ ∈ Metric.closedBall p r₀, ∀ z₂ ∈ Metric.closedBall p r₀,
      ‖Φ z₁ - Φ z₂‖ ≤ (K_nn : ℝ) * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦ by
    have h1 := hballL (Metric.mem_ball.2 <| (Metric.mem_closedBall.1 hz₁).trans_lt <|
      (min_le_right _ _).trans_lt (half_lt_self hrL))
    have h2 := hballL (Metric.mem_ball.2 <| (Metric.mem_closedBall.1 hz₂).trans_lt <|
      (min_le_right _ _).trans_lt (half_lt_self hrL))
    simpa [dist_eq_norm] using hLip_U.dist_le_mul z₁ h1 z₂ h2
  have hS_cl : IsClosed (S ∩ Metric.closedBall (Φ p) r₀) := by
    have hcbW : Metric.closedBall (Φ p) r₀ ⊆ W := fun q hq ↦
      hballW (Metric.mem_ball.2 <| (Metric.mem_closedBall.1 hq).trans_lt <|
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrW))
    have heq : S ∩ Metric.closedBall (Φ p) r₀ = (S ∩ W) ∩ Metric.closedBall (Φ p) r₀ := by
      ext q; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hcbW h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    exact heq ▸ hSW_cl.inter Metric.isClosed_closedBall
  intro ξ hξ; rw [mem_innerLimitingNormalCone_iff_exists_seq] at hξ
  rcases hξ with ⟨u, ζ, _, hu, hζ, hmem⟩
  have hΦu : Tendsto (fun n ↦ Φ (u n)) atTop (𝓝 (Φ p)) := hΦ.continuousAt.tendsto.comp hu
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds p (by positivity : 0 < r₀ / 4)))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.1 (hΦu.eventually (Metric.ball_mem_nhds (Φ p) (by positivity : 0 < r₀ / 4)))
  let N := max N₁ N₂
  have hstep (m : ℕ) : ∃ (a : H₁) (b η : H₂), a ∈ Metric.closedBall p r₀ ∧ b ∈ S ∧
      ‖a - u (m + N)‖ < (1 : ℝ) / ((m : ℝ) + 1) ∧
      ‖b - Φ (u (m + N))‖ < (1 : ℝ) / ((m : ℝ) + 1) ∧ η ∈ innerFrechetNormalCone S b ∧
      ‖ContinuousLinearMap.adjoint (fderiv ℝ Φ a) η - ζ (m + N)‖ ≤
        2 * ((1 : ℝ) / ((m : ℝ) + 1)) :=
    preimage_chain_step hr₀ K_nn.coe_nonneg (by positivity) hΦ_c1 hΦ_lip hS_cl
      (by simpa [Metric.mem_ball, dist_eq_norm] using
        hN₁ (m + N) ((le_max_left _ _).trans (Nat.le_add_left N m)))
      (by simpa [Metric.mem_ball, dist_eq_norm] using
        hN₂ (m + N) ((le_max_right _ _).trans (Nat.le_add_left N m)))
      (hmem (m + N))
  choose a b η _ hbS ha_u hb_Φu hη_fre hη_err using hstep
  have hinv_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have huN := hu.comp (tendsto_add_atTop_nat N)
  have hΦuN := hΦu.comp (tendsto_add_atTop_nat N)
  have hζN := hζ.comp (tendsto_add_atTop_nat N)
  have ha_lim : Tendsto a atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      (by simpa only [zero_add] using hinv_lim.add (tendsto_iff_dist_tendsto_zero.1 huN))
    calc dist (a m) p ≤ dist (a m) (u (m + N)) + dist (u (m + N)) p := dist_triangle _ _ _
      _ ≤ (1 : ℝ) / ((m : ℝ) + 1) + dist (u (m + N)) p := by
        rw [dist_eq_norm (a m)]; linarith [ha_u m]
  have hb_lim : Tendsto b atTop (𝓝 (Φ p)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      (by simpa only [zero_add] using hinv_lim.add (tendsto_iff_dist_tendsto_zero.1 hΦuN))
    calc dist (b m) (Φ p) ≤ dist (b m) (Φ (u (m + N))) + dist (Φ (u (m + N))) (Φ p) :=
          dist_triangle _ _ _
      _ ≤ (1 : ℝ) / ((m : ℝ) + 1) + dist (Φ (u (m + N))) (Φ p) := by
        rw [dist_eq_norm (b m)]; linarith [hb_Φu m]
  have hadj_lim : Tendsto (fun m ↦ ContinuousLinearMap.adjoint (fderiv ℝ Φ (a m))) atTop
      (𝓝 (ContinuousLinearMap.adjoint (fderiv ℝ Φ p))) :=
    (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.continuousAt.comp
      (hΦ.continuousAt_fderiv one_ne_zero)).tendsto).comp ha_lim
  have hres_lim : Tendsto (fun m ↦ ContinuousLinearMap.adjoint (fderiv ℝ Φ (a m)) (η m)) atTop
      (𝓝 ξ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      (by simpa only [mul_zero, zero_add] using
        (hinv_lim.const_mul 2).add (tendsto_iff_dist_tendsto_zero.1 hζN))
    calc dist (ContinuousLinearMap.adjoint (fderiv ℝ Φ (a m)) (η m)) ξ
        ≤ dist (ContinuousLinearMap.adjoint (fderiv ℝ Φ (a m)) (η m)) (ζ (m + N)) +
            dist (ζ (m + N)) ξ := dist_triangle _ _ _
      _ ≤ 2 * ((1 : ℝ) / ((m : ℝ) + 1)) + dist (ζ (m + N)) ξ := by
        rw [dist_eq_norm (ContinuousLinearMap.adjoint _ _)]; linarith [hη_err m]
  have hη_bdd : ∃ M : ℝ, ∀ m, ‖η m‖ ≤ M := by
    by_contra hunb; push Not at hunb
    obtain ⟨φ, η₀, hφ_mono, hφ_pos, hη₀_norm, hunit_lim, hinv_η⟩ :=
      exists_subseq_unit_tendsto_of_unbounded hunb
    have hη₀_mem : η₀ ∈ innerLimitingNormalCone S (Φ p) :=
      mem_innerLimitingNormalCone_iff_exists_seq.2
        ⟨b ∘ φ, fun j ↦ (‖η (φ j)‖)⁻¹ • η (φ j), fun j ↦ hbS (φ j),
          hb_lim.comp hφ_mono.tendsto_atTop, hunit_lim,
          fun j ↦ smul_mem_innerFrechetNormalCone (inv_nonneg.2 (hφ_pos j).le) (hη_fre (φ j))⟩
    have hprod_lim := tendsto_clm_eval (hadj_lim.comp hφ_mono.tendsto_atTop) hunit_lim
    have hzero_lim :
        Tendsto (fun j ↦ ContinuousLinearMap.adjoint (fderiv ℝ Φ (a (φ j)))
            ((‖η (φ j)‖)⁻¹ • η (φ j))) atTop (𝓝 0) := by
      have h := hinv_η.smul (hres_lim.comp hφ_mono.tendsto_atTop)
      rw [zero_smul] at h; exact h.congr fun j ↦ (map_smul _ _ _).symm
    have hη₀_eq : η₀ = 0 := hCQ η₀ hη₀_mem (tendsto_nhds_unique hprod_lim hzero_lim)
    rw [hη₀_eq, norm_zero] at hη₀_norm; norm_num at hη₀_norm
  rcases hη_bdd with ⟨M, hM⟩
  obtain ⟨η₀, _, φ, hφ_mono, hη₀_lim⟩ := (isCompact_closedBall (0 : H₂) (max M 0)).tendsto_subseq
    fun m ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact (hM m).trans (le_max_left _ _)
  have hη₀_mem : η₀ ∈ innerLimitingNormalCone S (Φ p) :=
    mem_innerLimitingNormalCone_iff_exists_seq.2
      ⟨b ∘ φ, η ∘ φ, fun j ↦ hbS (φ j), hb_lim.comp hφ_mono.tendsto_atTop,
        hη₀_lim, fun j ↦ hη_fre (φ j)⟩
  have hprod_lim := tendsto_clm_eval (hadj_lim.comp hφ_mono.tendsto_atTop) hη₀_lim
  exact ⟨η₀, hη₀_mem, tendsto_nhds_unique hprod_lim (hres_lim.comp hφ_mono.tendsto_atTop)⟩

/-- **Submersion exactness for limiting normal cones**: if `Φ : H₁ → H₂` is `C¹` at `p`,
`Φ p ∈ S`, `S` is locally closed at `Φ p`, and `fderiv ℝ Φ p` is surjective, then
`innerLimitingNormalCone (Φ ⁻¹' S) p = (fderiv ℝ Φ p)† '' innerLimitingNormalCone S (Φ p)`. -/
theorem innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective
    {Φ : H₁ → H₂} {S : Set H₂} {p : H₁}
    (hΦ : ContDiffAt ℝ 1 Φ p) (hpS : Φ p ∈ S)
    (hS_closed : ∃ W ∈ 𝓝 (Φ p), IsClosed (S ∩ W))
    (hsurj : Function.Surjective (fderiv ℝ Φ p)) :
    innerLimitingNormalCone (Φ ⁻¹' S) p =
      ContinuousLinearMap.adjoint (fderiv ℝ Φ p) '' innerLimitingNormalCone S (Φ p) := by
  have hCQ : ∀ η ∈ innerLimitingNormalCone S (Φ p),
      ContinuousLinearMap.adjoint (fderiv ℝ Φ p) η = 0 → η = 0 := fun η _ hzero ↦
    ext_inner_right ℝ fun y ↦ by
      obtain ⟨v, rfl⟩ := hsurj y
      rw [← ContinuousLinearMap.adjoint_inner_left, hzero, inner_zero_left, inner_zero_left]
  refine Subset.antisymm
    (innerLimitingNormalCone_preimage_subset_of_contDiffAt hΦ hpS hS_closed hCQ) ?_
  rintro _ ⟨η, hη, rfl⟩
  let L := fderiv ℝ Φ p; let K := LinearMap.ker L.toLinearMap; let P := K.orthogonalProjectionOnto
  let eLp := (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ K).symm
  let Ψ : H₁ → WithLp 2 (H₂ × K) := fun z ↦ WithLp.toLp 2 (Φ z, P z)
  let M : H₁ →L[ℝ] WithLp 2 (H₂ × K) := (eLp : (H₂ × K) →L[ℝ] WithLp 2 (H₂ × K)).comp (L.prod P)
  have hΨ_strict : HasStrictFDerivAt Ψ M p :=
    (eLp : (H₂ × K) →L[ℝ] WithLp 2 (H₂ × K)).hasStrictFDerivAt.comp p
      ((hΦ.hasStrictFDerivAt_fderiv one_ne_zero).prodMk P.hasStrictFDerivAt)
  let e : H₁ ≃L[ℝ] WithLp 2 (H₂ × K) :=
    (LinearEquiv.ofBijective M.toLinearMap
      (bijective_submersion_aug L hsurj)).toContinuousLinearEquivOfContinuous M.continuous
  have hΨe : HasStrictFDerivAt Ψ (e : H₁ →L[ℝ] WithLp 2 (H₂ × K)) p :=
    (show (e : H₁ →L[ℝ] WithLp 2 (H₂ × K)) = M from ContinuousLinearMap.ext fun _ ↦ rfl) ▸
      hΨ_strict
  let χ := hΨe.localInverse Ψ e p
  rw [mem_innerLimitingNormalCone_iff_exists_seq] at hη ⊢
  rcases hη with ⟨y, w, hyS, hy, hw, hmem⟩
  let q : ℕ → WithLp 2 (H₂ × K) := fun n ↦ WithLp.toLp 2 (y n, P p)
  have hq_lim : Tendsto q atTop (𝓝 (Ψ p)) :=
    (eLp.continuous.tendsto (Φ p, P p)).comp (hy.prodMk_nhds tendsto_const_nhds)
  have hχq_lim : Tendsto (fun n ↦ χ (q n)) atTop (𝓝 p) := hΨe.localInverse_tendsto.comp hq_lim
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hq_lim.eventually hΨe.eventually_right_inverse)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hχq_lim.eventually (hΦ.eventually (by decide)))
  let N := max N₁ N₂
  have hΦ_eq (n : ℕ) : Φ (χ (q (n + N))) = y (n + N) := by
    have hright := hN₁ (n + N) ((le_max_left _ _).trans (Nat.le_add_left N n))
    simpa [Ψ, q] using congrArg (fun u : WithLp 2 (H₂ × K) ↦ u.fst) hright
  have hadj_lim : Tendsto (fun n ↦ ContinuousLinearMap.adjoint (fderiv ℝ Φ (χ (q (n + N)))))
      atTop (𝓝 (ContinuousLinearMap.adjoint (fderiv ℝ Φ p))) :=
    (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.continuousAt.comp
      (hΦ.continuousAt_fderiv one_ne_zero)).tendsto).comp
        (hχq_lim.comp (tendsto_add_atTop_nat N))
  refine ⟨fun n ↦ χ (q (n + N)),
    fun n ↦ ContinuousLinearMap.adjoint (fderiv ℝ Φ (χ (q (n + N)))) (w (n + N)),
    fun n ↦ by change Φ (χ (q (n + N))) ∈ S; rw [hΦ_eq n]; exact hyS (n + N),
    hχq_lim.comp (tendsto_add_atTop_nat N),
    tendsto_clm_eval hadj_lim (hw.comp (tendsto_add_atTop_nat N)), fun n ↦ ?_⟩
  have hdiff_n : HasFDerivAt Φ (fderiv ℝ Φ (χ (q (n + N)))) (χ (q (n + N))) :=
    ((hN₂ (n + N) ((le_max_right _ _).trans (Nat.le_add_left N n))).differentiableAt
      one_ne_zero).hasFDerivAt
  exact adjoint_mem_innerFrechetNormalCone_preimage_of_hasFDerivAt hdiff_n
    (by rw [hΦ_eq n]; exact hmem (n + N))

end PreimageFiniteDim

/-! ### Part 2: Complementarity Graph Normals and Second-Order Subdifferential of `δ_{(-∞, 0]}` -/

section ComplementarityIicZero

private noncomputable abbrev iicZeroSubdiffGraph : Set (WithLp 2 (ℝ × ℝ)) :=
  WithLp.ofLp ⁻¹' SetValuedMap.graph (innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ))))

/-- Exact characterization of `innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ)))`:
`y ∈ ∂δ_{(-∞, 0]}(t)` iff `t ≤ 0`, `0 ≤ y`, and `t < 0 → y = 0`. -/
theorem mem_innerLimitingSubdiff_charIndicator_Iic_zero_iff {t y : ℝ} :
    y ∈ innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ))) t ↔
      t ≤ 0 ∧ 0 ≤ y ∧ (t < 0 → y = 0) := by
  rw [mem_innerLimitingSubdiff_iff,
    mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed isClosed_Iic,
    ← mem_innerLimitingNormalCone_iff, mem_innerLimitingNormalCone_Iic_iff]

/-- Exact formula for the graph of `innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ)))` as the
complementarity union `((-∞, 0] × {0}) ∪ ({0} × [0, ∞))`. -/
theorem graph_innerLimitingSubdiff_charIndicator_Iic_zero :
    SetValuedMap.graph (innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ)))) =
      (Set.Iic (0 : ℝ) ×ˢ {(0 : ℝ)}) ∪ ({(0 : ℝ)} ×ˢ Set.Ici (0 : ℝ)) := by
  ext ⟨t, y⟩
  simp only [SetValuedMap.mem_graph_iff, mem_innerLimitingSubdiff_charIndicator_Iic_zero_iff,
    mem_union, mem_prod, mem_Iic, mem_Ici, mem_singleton_iff]
  constructor
  · rintro ⟨ht, hy, hlt⟩
    rcases eq_or_lt_of_le ht with rfl | hstrict
    · exact Or.inr ⟨rfl, hy⟩
    · exact Or.inl ⟨ht, hlt hstrict⟩
  · rintro (⟨ht, rfl⟩ | ⟨rfl, hy⟩)
    · exact ⟨ht, le_rfl, fun _ ↦ rfl⟩
    · exact ⟨le_rfl, hy, fun h ↦ absurd h (lt_irrefl 0)⟩

/-- The graph of `innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ)))` is closed in `ℝ × ℝ`. -/
theorem isClosed_graph_innerLimitingSubdiff_charIndicator_Iic_zero :
    IsClosed (SetValuedMap.graph (innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ))))) := by
  rw [graph_innerLimitingSubdiff_charIndicator_Iic_zero]
  exact (isClosed_Iic.prod isClosed_singleton).union (isClosed_singleton.prod isClosed_Ici)

private lemma iicZeroSubdiffGraph_inter_fst_neg :
    iicZeroSubdiffGraph ∩ {p : WithLp 2 (ℝ × ℝ) | p.fst < 0} =
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ {(0 : ℝ)})) ∩ {p : WithLp 2 (ℝ × ℝ) | p.fst < 0} := by
  ext p
  simp only [iicZeroSubdiffGraph, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq,
    graph_innerLimitingSubdiff_charIndicator_Iic_zero, mem_union, mem_prod, mem_Iic, mem_Ici,
    mem_singleton_iff, mem_univ, true_and]
  change (((p.fst ≤ 0 ∧ p.snd = 0) ∨ (p.fst = 0 ∧ 0 ≤ p.snd)) ∧ p.fst < 0) ↔
    (p.snd = 0 ∧ p.fst < 0)
  exact ⟨fun ⟨h, hn⟩ ↦ ⟨h.elim (·.2) fun h0 ↦ absurd h0.1 hn.ne, hn⟩,
    fun ⟨h0, hn⟩ ↦ ⟨Or.inl ⟨hn.le, h0⟩, hn⟩⟩

private lemma iicZeroSubdiffGraph_inter_snd_pos :
    iicZeroSubdiffGraph ∩ {p : WithLp 2 (ℝ × ℝ) | 0 < p.snd} =
      (WithLp.ofLp ⁻¹' ({(0 : ℝ)} ×ˢ Set.univ)) ∩ {p : WithLp 2 (ℝ × ℝ) | 0 < p.snd} := by
  ext p
  simp only [iicZeroSubdiffGraph, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq,
    graph_innerLimitingSubdiff_charIndicator_Iic_zero, mem_union, mem_prod, mem_Iic, mem_Ici,
    mem_singleton_iff, mem_univ, and_true]
  change (((p.fst ≤ 0 ∧ p.snd = 0) ∨ (p.fst = 0 ∧ 0 ≤ p.snd)) ∧ 0 < p.snd) ↔
    (p.fst = 0 ∧ 0 < p.snd)
  exact ⟨fun ⟨h, hp⟩ ↦ ⟨h.elim (fun h0 ↦ absurd h0.2 hp.ne') (·.1), hp⟩,
    fun ⟨h0, hp⟩ ↦ ⟨Or.inr ⟨h0, hp.le⟩, hp⟩⟩

private lemma open_fst_lt_zero : IsOpen {p : WithLp 2 (ℝ × ℝ) | p.fst < 0} :=
  isOpen_lt (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous)
    continuous_const

private lemma open_snd_pos : IsOpen {p : WithLp 2 (ℝ × ℝ) | 0 < p.snd} :=
  isOpen_lt continuous_const
    (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous)

/-- Exact Fréchet normal cone to the complementarity graph at `(t, 0)` for `t < 0`. -/
theorem mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_lt {t : ℝ} (ht : t < 0)
    (v : WithLp 2 (ℝ × ℝ)) :
    v ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹'
          SetValuedMap.graph (innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ)))))
        (WithLp.toLp 2 (t, 0)) ↔ v.fst = 0 := by
  rw [innerFrechetNormalCone_eq_of_inter_nhds (open_fst_lt_zero.mem_nhds ht)
    iicZeroSubdiffGraph_inter_fst_neg, mem_innerFrechetNormalCone_prodLp_iff]; simp

/-- Exact limiting normal cone to the complementarity graph at `(t, 0)` for `t < 0`. -/
theorem mem_innerLimitingNormalCone_graph_subdiff_Iic_zero_of_lt {t : ℝ} (ht : t < 0)
    (v : WithLp 2 (ℝ × ℝ)) :
    v ∈ innerLimitingNormalCone
        (WithLp.ofLp ⁻¹'
          SetValuedMap.graph (innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ)))))
        (WithLp.toLp 2 (t, 0)) ↔ v.fst = 0 := by
  rw [innerLimitingNormalCone_eq_of_inter_nhds (open_fst_lt_zero.mem_nhds ht)
    iicZeroSubdiffGraph_inter_fst_neg, mem_innerLimitingNormalCone_prodLp_iff]; simp

/-- Exact Fréchet normal cone to the complementarity graph at `(0, y)` for `y > 0`. -/
theorem mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_pos {y : ℝ} (hy : 0 < y)
    (v : WithLp 2 (ℝ × ℝ)) :
    v ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹'
          SetValuedMap.graph (innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ)))))
        (WithLp.toLp 2 (0, y)) ↔ v.snd = 0 := by
  rw [innerFrechetNormalCone_eq_of_inter_nhds (open_snd_pos.mem_nhds hy)
    iicZeroSubdiffGraph_inter_snd_pos, mem_innerFrechetNormalCone_prodLp_iff]; simp

/-- Exact limiting normal cone to the complementarity graph at `(0, y)` for `y > 0`. -/
theorem mem_innerLimitingNormalCone_graph_subdiff_Iic_zero_of_pos {y : ℝ} (hy : 0 < y)
    (v : WithLp 2 (ℝ × ℝ)) :
    v ∈ innerLimitingNormalCone
        (WithLp.ofLp ⁻¹'
          SetValuedMap.graph (innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ)))))
        (WithLp.toLp 2 (0, y)) ↔ v.snd = 0 := by
  rw [innerLimitingNormalCone_eq_of_inter_nhds (open_snd_pos.mem_nhds hy)
    iicZeroSubdiffGraph_inter_snd_pos, mem_innerLimitingNormalCone_prodLp_iff]; simp

private lemma prodLp_real_inner_sub_zero (v q : WithLp 2 (ℝ × ℝ)) :
    ⟪v, q - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))⟫_ℝ = q.fst * v.fst + q.snd * v.snd := by
  rw [show q - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = q from sub_zero q, WithLp.prod_inner_apply]; rfl

/-- Exact Fréchet normal cone to the complementarity graph at the corner `(0, 0)`. -/
theorem mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_zero (v : WithLp 2 (ℝ × ℝ)) :
    v ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹'
          SetValuedMap.graph (innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ)))))
        (WithLp.toLp 2 (0, 0)) ↔ 0 ≤ v.fst ∧ v.snd ≤ 0 := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos]
  have hzero_mem : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ iicZeroSubdiffGraph := by
    simp [iicZeroSubdiffGraph, graph_innerLimitingSubdiff_charIndicator_Iic_zero]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    · obtain ⟨δ, hδ, hball⟩ := h ε hε; let t : ℝ := δ / 2; have ht : 0 < t := half_pos hδ
      let q : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (-t, 0)
      have hq_mem : q ∈ iicZeroSubdiffGraph := by
        simp [q, iicZeroSubdiffGraph, graph_innerLimitingSubdiff_charIndicator_Iic_zero, ht.le]
      have hq_norm : ‖q - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ = t := by
        rw [WithLp.prod_norm_eq_of_L2]; simp [q, Real.sqrt_sq ht.le]
      have hineq := hball q hq_mem (hq_norm.symm ▸ half_lt_self hδ)
      rw [hq_norm, prodLp_real_inner_sub_zero] at hineq
      have hle' : -t * v.fst + 0 * v.snd ≤ ε * t := hineq
      linarith [le_of_mul_le_mul_left (show t * (-v.fst) ≤ t * ε by linarith) ht]
    · obtain ⟨δ, hδ, hball⟩ := h ε hε; let t : ℝ := δ / 2; have ht : 0 < t := half_pos hδ
      let q : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, t)
      have hq_mem : q ∈ iicZeroSubdiffGraph := by
        simp [q, iicZeroSubdiffGraph, graph_innerLimitingSubdiff_charIndicator_Iic_zero, ht.le]
      have hq_norm : ‖q - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ = t := by
        rw [WithLp.prod_norm_eq_of_L2]; simp [q, Real.sqrt_sq ht.le]
      have hineq := hball q hq_mem (hq_norm.symm ▸ half_lt_self hδ)
      rw [hq_norm, prodLp_real_inner_sub_zero] at hineq
      have hle' : 0 * v.fst + t * v.snd ≤ ε * t := hineq
      linarith [le_of_mul_le_mul_left (show t * v.snd ≤ t * ε by linarith) ht]
  · rintro ⟨hv1, hv2⟩; refine ⟨hzero_mem, fun ε hε ↦ ⟨1, zero_lt_one, fun q hq _ ↦ ?_⟩⟩
    have hq' : (q.fst ≤ 0 ∧ q.snd = 0) ∨ (q.fst = 0 ∧ 0 ≤ q.snd) := by
      simpa [iicZeroSubdiffGraph, graph_innerLimitingSubdiff_charIndicator_Iic_zero] using hq
    have hnn : 0 ≤ ε * ‖q - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ := by positivity
    rw [prodLp_real_inner_sub_zero]
    rcases hq' with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · rw [hq2, zero_mul, add_zero]; exact (mul_nonpos_of_nonpos_of_nonneg hq1 hv1).trans hnn
    · rw [hq1, zero_mul, zero_add]; exact (mul_nonpos_of_nonneg_of_nonpos hq2 hv2).trans hnn

/-- Exact limiting normal cone to the complementarity graph at the corner `(0, 0)`. -/
theorem mem_innerLimitingNormalCone_graph_subdiff_Iic_zero_zero (v : WithLp 2 (ℝ × ℝ)) :
    v ∈ innerLimitingNormalCone
        (WithLp.ofLp ⁻¹'
          SetValuedMap.graph (innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ)))))
        (WithLp.toLp 2 (0, 0)) ↔ v.fst = 0 ∨ v.snd = 0 ∨ (0 ≤ v.fst ∧ v.snd ≤ 0) := by
  constructor
  · intro hv; rw [mem_innerLimitingNormalCone_iff_exists_seq] at hv
    rcases hv with ⟨u, w, huG, _, hw, hmem⟩
    have hwn_cases (n : ℕ) : (w n).fst = 0 ∨ (w n).snd = 0 ∨ (0 ≤ (w n).fst ∧ (w n).snd ≤ 0) := by
      have hun : ((u n).fst ≤ 0 ∧ (u n).snd = 0) ∨ ((u n).fst = 0 ∧ 0 ≤ (u n).snd) := by
        simpa [iicZeroSubdiffGraph, graph_innerLimitingSubdiff_charIndicator_Iic_zero] using huG n
      have hmn := hmem n
      rcases hun with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases eq_or_lt_of_le h1 with h10 | h1lt
        · have hu_eq : u n = WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) := withLp_prod_eq_iff.2 ⟨h10, h2⟩
          rw [hu_eq, mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_zero] at hmn
          exact Or.inr (Or.inr hmn)
        · have hu_eq : u n = WithLp.toLp 2 ((u n).fst, (0 : ℝ)) := withLp_prod_eq_iff.2 ⟨rfl, h2⟩
          rw [hu_eq, mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_lt h1lt] at hmn
          exact Or.inl hmn
      · rcases eq_or_lt_of_le h2 with h20 | h2pos
        · have hu_eq : u n = WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) :=
            withLp_prod_eq_iff.2 ⟨h1, h20.symm⟩
          rw [hu_eq, mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_zero] at hmn
          exact Or.inr (Or.inr hmn)
        · have hu_eq : u n = WithLp.toLp 2 ((0 : ℝ), (u n).snd) := withLp_prod_eq_iff.2 ⟨h1, rfl⟩
          rw [hu_eq, mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_pos h2pos] at hmn
          exact Or.inr (Or.inl hmn)
    let C : Set (WithLp 2 (ℝ × ℝ)) :=
      {z | z.fst = 0} ∪ {z | z.snd = 0} ∪ {z | 0 ≤ z.fst ∧ z.snd ≤ 0}
    have hC_closed : IsClosed C := by
      have hfst : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst) :=
        continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
      have hsnd : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ z.snd) :=
        continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
      exact ((isClosed_eq hfst continuous_const).union (isClosed_eq hsnd continuous_const)).union
        ((isClosed_le continuous_const hfst).inter (isClosed_le hsnd continuous_const))
    have hvC : v ∈ C := hC_closed.mem_of_tendsto hw (Eventually.of_forall fun n ↦ by
      rcases hwn_cases n with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h)
    rcases hvC with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (hv1 | hv2 | hv3)
    · rw [mem_innerLimitingNormalCone_iff_exists_seq]
      refine ⟨fun n ↦ WithLp.toLp 2 (-((1 : ℝ) / ((n : ℝ) + 1)), 0), fun _ ↦ v,
        fun n ↦ ?_, ?_, tendsto_const_nhds, fun n ↦ ?_⟩
      · have hneg : -((1 : ℝ) / ((n : ℝ) + 1)) ≤ 0 := by
          have : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
          linarith
        change (-((1 : ℝ) / ((n : ℝ) + 1)), (0 : ℝ)) ∈
          SetValuedMap.graph (innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ))))
        rw [graph_innerLimitingSubdiff_charIndicator_Iic_zero]; exact Or.inl ⟨hneg, rfl⟩
      · have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg; rw [neg_zero] at hlim
        exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto (0, 0)).comp
          (hlim.prodMk_nhds tendsto_const_nhds)
      · have hlt : -((1 : ℝ) / ((n : ℝ) + 1)) < 0 := by
          have : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
          linarith
        exact (mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_lt hlt v).2 hv1
    · rw [mem_innerLimitingNormalCone_iff_exists_seq]
      refine ⟨fun n ↦ WithLp.toLp 2 (0, (1 : ℝ) / ((n : ℝ) + 1)), fun _ ↦ v,
        fun n ↦ ?_, ?_, tendsto_const_nhds, fun n ↦ ?_⟩
      · have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        change ((0 : ℝ), (1 : ℝ) / ((n : ℝ) + 1)) ∈
          SetValuedMap.graph (innerLimitingSubdiff (charIndicator (Set.Iic (0 : ℝ))))
        rw [graph_innerLimitingSubdiff_charIndicator_Iic_zero]; exact Or.inr ⟨rfl, hpos⟩
      · exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto (0, 0)).comp
          (tendsto_const_nhds.prodMk_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      · have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        exact (mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_pos hpos v).2 hv2
    · exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
        ((mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_zero v).2 hv3)

private lemma mem_innerSecondOrderSubdiff_iff_mem_innerLimitingNormalCone_graph
    {f : ℝ → EReal} {t y u v : ℝ} :
    v ∈ innerSecondOrderSubdiff f t y u ↔
      WithLp.toLp 2 (v, -u) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' SetValuedMap.graph (innerLimitingSubdiff f))
          (WithLp.toLp 2 (t, y)) := by
  rw [mem_innerSecondOrderSubdiff_iff, mem_innerLimitingCoderivative_iff,
    mem_limitingCoderivative_iff, mem_innerLimitingNormalCone_iff]
  change (innerSL ℝ v).comp (.fst ℝ ℝ ℝ) - (innerSL ℝ u).comp (.snd ℝ ℝ ℝ) ∈
      limitingNormalCone (SetValuedMap.graph (innerLimitingSubdiff f)) (t, y) ↔
    innerSL ℝ (WithLp.toLp 2 (v, -u)) ∈
      limitingNormalCone
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) ⁻¹'
          SetValuedMap.graph (innerLimitingSubdiff f))
        (WithLp.toLp 2 (t, y))
  rw [mem_limitingNormalCone_preimage_iff (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)]
  have hclm : (innerSL ℝ (WithLp.toLp 2 (v, -u))).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm : (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)) =
      (innerSL ℝ v).comp (.fst ℝ ℝ ℝ) - (innerSL ℝ u).comp (.snd ℝ ℝ ℝ) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, sub_apply, innerSL_apply_apply,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      WithLp.prod_inner_apply]
    change p.1 * v + p.2 * (-u) = p.1 * v - p.2 * u; ring
  rw [hclm]; rfl

/-- Exact second-order subdifferential of `charIndicator (Set.Iic (0 : ℝ))` at `(t, 0)` for `t < 0`:
`∂²δ_{(-∞, 0]}(t, 0)(u) = {0}`. -/
theorem innerSecondOrderSubdiff_charIndicator_Iic_zero_of_lt {t : ℝ} (ht : t < 0) (u : ℝ) :
    innerSecondOrderSubdiff (charIndicator (Set.Iic (0 : ℝ))) t 0 u = {0} := by
  ext v
  rw [mem_innerSecondOrderSubdiff_iff_mem_innerLimitingNormalCone_graph,
    mem_innerLimitingNormalCone_graph_subdiff_Iic_zero_of_lt ht, mem_singleton_iff]; rfl

/-- Exact second-order subdifferential of `charIndicator (Set.Iic (0 : ℝ))` at `(0, y)` for `y > 0`:
`∂²δ_{(-∞, 0]}(0, y)(u) = Set.univ` if `u = 0`, and `∅` otherwise. -/
theorem innerSecondOrderSubdiff_charIndicator_Iic_zero_of_pos {y : ℝ} (hy : 0 < y) (u : ℝ) :
    innerSecondOrderSubdiff (charIndicator (Set.Iic (0 : ℝ))) 0 y u =
      if u = 0 then Set.univ else ∅ := by
  ext v
  rw [mem_innerSecondOrderSubdiff_iff_mem_innerLimitingNormalCone_graph,
    mem_innerLimitingNormalCone_graph_subdiff_Iic_zero_of_pos hy]
  change -u = 0 ↔ _; by_cases hu : u = 0 <;> simp [hu]

/-- Exact second-order subdifferential of `charIndicator (Set.Iic (0 : ℝ))` at `(0, 0)` in direction
`u = 0`: `∂²δ_{(-∞, 0]}(0, 0)(0) = Set.univ`. -/
theorem innerSecondOrderSubdiff_charIndicator_Iic_zero_zero_eq_zero :
    innerSecondOrderSubdiff (charIndicator (Set.Iic (0 : ℝ))) 0 0 0 = Set.univ := by
  ext v
  rw [mem_innerSecondOrderSubdiff_iff_mem_innerLimitingNormalCone_graph,
    mem_innerLimitingNormalCone_graph_subdiff_Iic_zero_zero]; simp

/-- Exact second-order subdifferential of `charIndicator (Set.Iic (0 : ℝ))` at `(0, 0)` in direction
`u > 0`: `∂²δ_{(-∞, 0]}(0, 0)(u) = Set.Ici 0`. -/
theorem innerSecondOrderSubdiff_charIndicator_Iic_zero_zero_of_pos {u : ℝ} (hu : 0 < u) :
    innerSecondOrderSubdiff (charIndicator (Set.Iic (0 : ℝ))) 0 0 u = Set.Ici 0 := by
  ext v
  rw [mem_innerSecondOrderSubdiff_iff_mem_innerLimitingNormalCone_graph,
    mem_innerLimitingNormalCone_graph_subdiff_Iic_zero_zero, mem_Ici]
  change v = 0 ∨ -u = 0 ∨ (0 ≤ v ∧ -u ≤ 0) ↔ 0 ≤ v
  exact ⟨fun h ↦ h.elim (·.ge) fun h ↦ h.elim (fun h0 ↦ absurd h0 (by linarith)) (·.1),
    fun hv ↦ Or.inr (Or.inr ⟨hv, by linarith⟩)⟩

/-- Exact second-order subdifferential of `charIndicator (Set.Iic (0 : ℝ))` at `(0, 0)` in direction
`u < 0`: `∂²δ_{(-∞, 0]}(0, 0)(u) = {0}`. -/
theorem innerSecondOrderSubdiff_charIndicator_Iic_zero_zero_of_neg {u : ℝ} (hu : u < 0) :
    innerSecondOrderSubdiff (charIndicator (Set.Iic (0 : ℝ))) 0 0 u = {0} := by
  ext v
  rw [mem_innerSecondOrderSubdiff_iff_mem_innerLimitingNormalCone_graph,
    mem_innerLimitingNormalCone_graph_subdiff_Iic_zero_zero, mem_singleton_iff]
  change v = 0 ∨ -u = 0 ∨ (0 ≤ v ∧ -u ≤ 0) ↔ v = 0
  exact ⟨fun h ↦ h.elim id fun h ↦ h.elim (fun h0 ↦ absurd h0 (by linarith))
    fun hle ↦ absurd hle.2 (by linarith), Or.inl⟩

end ComplementarityIicZero

/-! ### Part 3: Non-Vacuity and Qualification Sharpness Witnesses -/

section Witnesses

/-- **Qualification sharpness witness**: for `Φ(z) = z ^ 2` and `S = Set.Iic (0 : ℝ)`,
`Φ ⁻¹' S = {0}` has `1 ∈ innerLimitingNormalCone (Φ ⁻¹' S) 0`, whereas `fderiv ℝ Φ 0 = 0` so
`1 ∉ (fderiv ℝ Φ 0)† '' innerLimitingNormalCone S 0`. -/
theorem preimage_normal_cone_cq_sharpness_real :
    let Φ : ℝ → ℝ := fun z ↦ z ^ 2
    let S : Set ℝ := Set.Iic 0
    (1 : ℝ) ∈ innerLimitingNormalCone (Φ ⁻¹' S) 0 ∧
      (1 : ℝ) ∉ ContinuousLinearMap.adjoint (fderiv ℝ Φ 0) '' innerLimitingNormalCone S (Φ 0) := by
  dsimp only
  have hpre : ((fun z : ℝ ↦ z ^ 2) ⁻¹' Set.Iic (0 : ℝ)) = {(0 : ℝ)} := by
    ext z; simp only [mem_preimage, mem_Iic, mem_singleton_iff]
    exact ⟨fun h ↦ sq_eq_zero_iff.1 (le_antisymm h (sq_nonneg z)), fun h ↦ by simp [h]⟩
  have hfderiv : fderiv ℝ (fun z : ℝ ↦ z ^ 2) 0 = 0 := by
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa [pow_one] using hasDerivAt_pow 2 (0 : ℝ)
    have hfd : HasFDerivAt (fun z : ℝ ↦ z ^ 2) ((2 * (0 : ℝ)) • ContinuousLinearMap.id ℝ ℝ) 0 := by
      simpa using hd.hasFDerivAt
    rw [hfd.fderiv]; simp
  constructor
  · rw [hpre, innerLimitingNormalCone_singleton_self]; trivial
  · rw [hfderiv, map_zero]; rintro ⟨η, _, hη⟩; simp at hη

/-- **Positive submersion witness on `EuclideanSpace ℝ (Fin 2)`**: for the closed unit disk
`{x | ‖x‖ ^ 2 - 1 ≤ 0}` at `e₀ = EuclideanSpace.single 0 1`, the limiting normal cone equals the
outward ray `{c • e₀ | 0 ≤ c}`. -/
theorem innerLimitingNormalCone_unitDisk_e0_eucl2 :
    innerLimitingNormalCone
        {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 - 1 ≤ 0}
        (EuclideanSpace.single 0 1) =
      {v : EuclideanSpace ℝ (Fin 2) |
        ∃ c : ℝ, 0 ≤ c ∧ v = c • EuclideanSpace.single 0 1} := by
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hset : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 - 1 ≤ 0} = Φ ⁻¹' Set.Iic (0 : ℝ) := rfl
  have hΦ_c1 : ContDiffAt ℝ 1 Φ e₀ := by
    have hsq : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, x⟫_ℝ) :=
      (contDiff_id.inner ℝ contDiff_id).of_le le_top
    have heq : Φ = fun x ↦ ⟪x, x⟫_ℝ - 1 := by ext x; simp [Φ]
    rw [heq]; exact (hsq.sub contDiff_const).contDiffAt
  have hΦ_fderiv : HasFDerivAt Φ (2 • innerSL ℝ e₀) e₀ := by
    refine ((hasStrictFDerivAt_norm_sq e₀).hasFDerivAt.sub_const (1 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [two_mul])
  have hfderiv_eq : fderiv ℝ Φ e₀ = 2 • innerSL ℝ e₀ := hΦ_fderiv.fderiv
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hΦ_e0 : Φ e₀ = 0 := by simp [Φ, he₀_norm]
  have hsurj : Function.Surjective (fderiv ℝ Φ e₀) := by
    rw [hfderiv_eq]; intro r; refine ⟨(r / 2) • e₀, ?_⟩; simp [he₀_norm]
  have hclosed : ∃ W ∈ 𝓝 (Φ e₀), IsClosed (Set.Iic (0 : ℝ) ∩ W) :=
    ⟨Set.univ, univ_mem, by simpa using isClosed_Iic⟩
  have heq_cone := innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective
    hΦ_c1 (by simp [hΦ_e0]) hclosed hsurj
  rw [hset, heq_cone, hfderiv_eq, hΦ_e0]
  have hadj (t : ℝ) : ContinuousLinearMap.adjoint (2 • innerSL ℝ e₀) t = (2 * t) • e₀ := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left,
      RCLike.inner_apply, conj_trivial, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  ext v
  simp only [mem_image, mem_innerLimitingNormalCone_Iic_iff, le_refl, lt_self_iff_false,
    IsEmpty.forall_iff, and_true, true_and, Set.mem_ofPred_eq, hadj]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨2 * t, by linarith, h.symm⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨c / 2, by linarith, by rw [h, show 2 * (c / 2) = c by ring]⟩⟩

end Witnesses

end VariationalAnalysis
