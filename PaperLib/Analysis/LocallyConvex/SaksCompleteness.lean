module

public import PaperLib.Analysis.LocallyConvex.MixedTopology
public import PaperLib.Analysis.LocallyConvex.SemiReflexive
public import PaperLib.Analysis.LocallyConvex.SubmixedTopology
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Sequences

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Completeness, Strong Dual Equivalence, Semi-Reflexivity, and Mazur Spaces on Saks Spaces

For a Saks space `S = (X, ‖·‖, τ)` over `𝕜` (`[RCLike 𝕜]`) with mixed topology `S.mixedTopology`
(`γ[‖·‖, τ]`), we formalize:

* **Cooper's completeness and sequential completeness criteria**: `S.Mixed` is complete (resp.
  sequentially complete) iff `Metric.closedBall (0 : X) 1` is complete (resp. sequentially
  complete) in `S.Coarse`; in particular, `τ`-compactness of the closed unit ball implies
  `CompleteSpace S.Mixed`.
* **Strong dual norm equivalence (Cooper I.1.18)**: `StrongDualB 𝕜 S.Mixed` is topologically
  `𝕜`-linearly isomorphic to `StrongDual 𝕜 S.Mixed` and to the closed subspace
  `LinearMap.range S.mixedDualToNormDual.toLinearMap` of `StrongDual 𝕜 X`, so
  `StrongDual 𝕜 S.Mixed` is complete.
* **Cooper's semi-reflexivity and C-sequentiality criteria**: `S.Mixed` is semi-reflexive iff the
  closed unit ball is weakly compact in `S.Mixed` (equivalently in `S.Coarse`), and `S.Mixed` is
  C-sequential whenever `𝓝 0` restricted to the closed unit ball in `S.coarseTopology` is
  countably generated (in particular whenever `S.Coarse` is first-countable).
* **Wilansky–Cooper Mazur characterization (`X°`) and barrelled collapse**: defining
  `S.seqContDual : Submodule 𝕜 (StrongDual 𝕜 X)` of norm-continuous functionals sequentially
  `τ`-continuous on norm-bounded sets, `IsMazurSpace 𝕜 S.Mixed` holds iff
  `LinearMap.range S.mixedDualToNormDual.toLinearMap = S.seqContDual`; moreover, barrelledness of
  `S.Mixed` (or `S.Coarse`) collapses the corresponding topology to the Banach norm topology.
* **Non-degenerate `ℓ^∞` benchmark witnesses**: verifying all positive and negative separation
  phenomena on `ellInftyPointwiseSaks`.

All results are proved under standard Lean axioms.

## Main declarations

* `LocallyConvex.SaksSpace.completeSpace_mixed_iff_isComplete_closedBall`,
  `LocallyConvex.SaksSpace.isSeqComplete_mixed_iff_isSeqCompleteSet_closedBall`,
  `LocallyConvex.SaksSpace.completeSpace_mixed_of_isCompact_closedBall_coarse`.
* `LocallyConvex.SaksSpace.boundedPolarSeminorm_closedBall_eq_norm_mixedDualToNormDual`,
  `LocallyConvex.SaksSpace.strongDualBMixedToNormDual`,
  `LocallyConvex.SaksSpace.strongDualBMixedEquivRange`,
  `LocallyConvex.SaksSpace.strongDualMixedEquivRange`,
  `LocallyConvex.SaksSpace.strongDualMixedEquivStrongDualB`,
  `LocallyConvex.SaksSpace.strongDualB_mixed_topology_eq_induced_norm`,
  `LocallyConvex.SaksSpace.completeSpace_strongDual_mixed`.
* `LocallyConvex.SaksSpace.isSemiReflexive_mixed_iff_weak_compact_closedBall`,
  `LocallyConvex.SaksSpace.isSemiReflexive_mixed_iff_weakCoarse_compact_closedBall`,
  `LocallyConvex.SaksSpace.isCSequential_mixed_of_isCountablyGenerated_nhds_zero_closedBall`,
  `LocallyConvex.SaksSpace.seqContDual`,
  `LocallyConvex.SaksSpace.isMazurSpace_mixed_iff_range_eq_seqContDual`,
  `LocallyConvex.SaksSpace.mixedTopology_eq_norm_of_barrelledSpace`.
* `LocallyConvex.ellInftyPointwiseSaks`, `LocallyConvex.ellInftyPointwiseSaks_witnesses`,
  `LocallyConvex.ellInftyPointwiseSaks_dual_witnesses`.

## References

* Karsten Kruse, Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous
  semigroups*, arXiv:2206.00887 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped ComplexOrder ENNReal NNReal Pointwise Uniformity

namespace LocallyConvex

universe u v

namespace SaksSpace

/-! ### 1. Cooper Criteria for Completeness and Sequential Completeness -/

section CompletenessCriteria

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] (S : SaksSpace 𝕜 X)

private lemma isClosed_mixed_closedBall_img (r : ℝ) :
    IsClosed (toWithLinTop 𝕜 S.mixedTopology '' Metric.closedBall (0 : X) r) := by
  have hcl : @IsClosed X S.mixedTopology (Metric.closedBall 0 r) :=
    S.isNormingSeminormSystem_mixedCanonicalSeminorms.isClosed_closedBall r
  rwa [(toWithLinTop 𝕜 S.mixedTopology).image_eq_preimage_symm]

private lemma coarse_nhds_of_mixed_nhds {r : ℝ} {x₀ : X} (hx₀ : x₀ ∈ Metric.closedBall (0 : X) r)
    {V : Set S.Mixed} (hV : V ∈ 𝓝 (toWithLinTop 𝕜 S.mixedTopology x₀)) :
    ∃ W ∈ @nhds X S.coarseTopology x₀,
      ∀ x ∈ Metric.closedBall (0 : X) r, x ∈ W → toWithLinTop 𝕜 S.mixedTopology x ∈ V := by
  let B : Set X := Metric.closedBall 0 r
  let z₀ : B := ⟨x₀, hx₀⟩
  have hV_ind : Subtype.val ⁻¹' (toWithLinTop 𝕜 S.mixedTopology ⁻¹' V) ∈
      @nhds B (TopologicalSpace.induced Subtype.val S.mixedTopology) z₀ := by
    rw [@nhds_induced X B S.mixedTopology Subtype.val z₀]; exact ⟨_, hV, Subset.rfl⟩
  rw [S.induced_mixedTopology_eq_coarse_of_isBounded Metric.isBounded_closedBall,
    @nhds_induced X B S.coarseTopology Subtype.val z₀] at hV_ind
  obtain ⟨W, hW, hWV⟩ := mem_comap.mp hV_ind
  exact ⟨W, hW, fun x hx hxW ↦ hWV (a := ⟨x, hx⟩) hxW⟩

private lemma isComplete_closedBall_coarse_of_unit
    (hcomp : IsComplete (toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1))
    {R : ℝ} (hR : 0 < R) :
    IsComplete (toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) R) := by
  have hRne : (R : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hR.ne'
  have hB : Metric.closedBall (0 : X) R = (R : 𝕜) • Metric.closedBall (0 : X) 1 := by
    ext x; simp only [Metric.mem_closedBall, dist_zero_right, mem_smul_set_iff_inv_smul_mem₀ hRne,
      norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hR, inv_mul_le_one₀ hR]
  have himg : toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) R =
      (R : 𝕜) • (toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1) := by
    rw [hB]; ext z; simp only [mem_image, mem_smul_set]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, ((toWithLinTop 𝕜 S.coarseTopology).map_smul _ _).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, (toWithLinTop 𝕜 S.coarseTopology).map_smul _ _⟩
  rw [himg]
  let smulR : S.Coarse →+ S.Coarse :=
    ⟨⟨fun x ↦ (R : 𝕜) • x, smul_zero _⟩, fun _ _ ↦ smul_add _ _ _⟩
  let invR : S.Coarse →+ S.Coarse :=
    ⟨⟨fun x ↦ (R : 𝕜)⁻¹ • x, smul_zero _⟩, fun _ _ ↦ smul_add _ _ _⟩
  have huc : UniformContinuous smulR := AddMonoidHom.uniformContinuous_of_continuousAt_zero smulR
    ((continuous_const_smul (R : 𝕜) : Continuous smulR).continuousAt)
  have huc_inv : UniformContinuous invR := AddMonoidHom.uniformContinuous_of_continuousAt_zero invR
    ((continuous_const_smul (R : 𝕜)⁻¹ : Continuous invR).continuousAt)
  intro ℱ hℱ_cauchy hℱ_le
  have hpush_le : Filter.map invR ℱ ≤
      Filter.principal (toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.mem_of_superset (Filter.le_principal_iff.mp hℱ_le) ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by dsimp [invR]; rw [smul_smul, inv_mul_cancel₀ hRne, one_smul]⟩
  obtain ⟨z₀, hz₀_mem, hz₀_lim⟩ := hcomp _ (hℱ_cauchy.map huc_inv) hpush_le
  refine ⟨(R : 𝕜) • z₀, smul_mem_smul_set hz₀_mem, ?_⟩
  have hlim : Filter.map (smulR ∘ invR) ℱ ≤ 𝓝 (smulR z₀) := by
    rw [← Filter.map_map]; exact (huc.continuous.tendsto z₀).comp hz₀_lim
  have hcomp_eq : smulR ∘ invR = id := by
    ext x; dsimp [smulR, invR]; rw [smul_smul, mul_inv_cancel₀ hRne, one_smul]
  rwa [hcomp_eq, Filter.map_id] at hlim

private lemma cauchy_mixed_exists_norm_bound (ℱ : Filter S.Mixed) [hℱ_ne : ℱ.NeBot]
    (hℱ : Cauchy ℱ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ U ∈ 𝓝 (0 : S.Mixed),
      ((toWithLinTop 𝕜 S.mixedTopology '' Metric.closedBall (0 : X) R) + U) ∈ ℱ := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let _ : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  let Lfun (φ : StrongDual 𝕜 S.Mixed) : 𝕜 :=
    Classical.choose (cauchy_iff_exists_le_nhds.mp (hℱ.map φ.uniformContinuous))
  have hLfun (φ : StrongDual 𝕜 S.Mixed) : Filter.map φ ℱ ≤ 𝓝 (Lfun φ) :=
    Classical.choose_spec (cauchy_iff_exists_le_nhds.mp (hℱ.map φ.uniformContinuous))
  have hbdd_dual : ∃ R : ℝ, 0 ≤ R ∧
      ∀ φ : StrongDual 𝕜 S.Mixed, ‖S.mixedDualToNormDual φ‖ ≤ 1 → ‖Lfun φ‖ ≤ R := by
    by_contra hnot; push Not at hnot
    choose φ hφ_norm hφ_gt using fun n : ℕ ↦ hnot (((n : ℝ) + 1) * (2 : ℝ) ^ n) (by positivity)
    let ψ : ℕ → StrongDual 𝕜 S.Mixed := fun n ↦ ((2⁻¹ : ℝ) ^ n : 𝕜) • φ n
    have hψ_opNorm (n : ℕ) (x : X) :
        ‖S.mixedDualToNormDual (ψ n) x‖ ≤ (2⁻¹ : ℝ) ^ n * ‖x‖ := by
      rw [S.mixedDualToNormDual_apply, smul_apply, smul_eq_mul, norm_mul, norm_pow,
        RCLike.norm_ofReal, abs_of_nonneg (by positivity), ← S.mixedDualToNormDual_apply]
      exact mul_le_mul_of_nonneg_left ((S.mixedDualToNormDual (φ n)).le_opNorm x |>.trans
        ((mul_le_mul_of_nonneg_right (hφ_norm n) (norm_nonneg x)).trans_eq (one_mul _)))
        (by positivity)
    have hterm_bdd (x : X) :
        BddAbove (Set.range fun n : ℕ ↦ ‖S.mixedDualToNormDual (ψ n) x‖) := ⟨‖x‖, by
      rintro _ ⟨n, rfl⟩
      exact (hψ_opNorm n x).trans ((mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg x)).trans_eq (one_mul _))⟩
    let q : Seminorm 𝕜 X := Seminorm.ofSMulLE (𝕜 := 𝕜)
      (fun x ↦ ⨆ n : ℕ, ‖S.mixedDualToNormDual (ψ n) x‖) (by simp)
      (fun x y ↦ ciSup_le fun n ↦ by
        rw [map_add]; exact (norm_add_le _ _).trans
          (add_le_add (le_ciSup (hterm_bdd x) n) (le_ciSup (hterm_bdd y) n)))
      (fun c x ↦ ciSup_le fun n ↦ by
        rw [map_smul, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (le_ciSup (hterm_bdd x) n) (norm_nonneg c))
    have hq_mem : q ∈ mixedSeminorms 𝕜 S.mixedTopology := by
      rw [mem_mixedSeminorms_iff]; intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
      let P : Seminorm 𝕜 X := (Finset.range N).sup fun n ↦
        (normSeminorm 𝕜 𝕜).comp (S.mixedDualToNormDual (ψ n)).toLinearMap
      have hP_cont : @Continuous X ℝ S.mixedTopology _ P := by
        let _ : TopologicalSpace X := S.mixedTopology
        have _ : IsTopologicalAddGroup X := S.isHausdorffLCS_mixed.toIsTopologicalAddGroup
        refine Seminorm.continuous_finsetSup fun n _ ↦ ?_
        have heq : (fun z : S.Mixed ↦ ‖S.mixedDualToNormDual (ψ n)
            ((toWithLinTop 𝕜 S.mixedTopology).symm z)‖) = fun z ↦ ‖ψ n z‖ :=
          funext fun z ↦ by simp [S.mixedDualToNormDual_apply]
        change Continuous (fun z : S.Mixed ↦
          ‖S.mixedDualToNormDual (ψ n) ((toWithLinTop 𝕜 S.mixedTopology).symm z)‖)
        rw [heq]; exact (ψ n).continuous.norm
      refine ⟨P, hP_cont, fun x ↦ ciSup_le fun n ↦ ?_⟩
      by_cases hn : n < N
      · exact (Seminorm.le_finset_sup_apply
          (p := fun k ↦ (normSeminorm 𝕜 𝕜).comp (S.mixedDualToNormDual (ψ k)).toLinearMap)
          (Finset.mem_range.mpr hn) : ‖S.mixedDualToNormDual (ψ n) x‖ ≤ P x).trans
          (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg x)))
      · push Not at hn
        have hpow : (2⁻¹ : ℝ) ^ n ≤ ε :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN.le
        exact ((hψ_opNorm n x).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg x))).trans
          (le_add_of_nonneg_left (apply_nonneg P x))
    have hq_cont : @Continuous X ℝ S.mixedTopology _ q := by
      have h1 : @Continuous X ℝ (LocallyConvex.mixedTopology 𝕜 S.mixedTopology) _ q :=
        (continuous_seminorm_mixedTopology_iff (τ := S.mixedTopology)).mpr hq_mem
      rwa [S.mixedTopology_mixedTopology] at h1
    have hW_mem : {p : S.Mixed × S.Mixed |
        q ((toWithLinTop 𝕜 S.mixedTopology).symm (p.2 - p.1)) < 1} ∈ 𝓤 S.Mixed := by
      rw [uniformity_eq_comap_nhds_zero S.Mixed, Filter.mem_comap]
      exact ⟨{z : S.Mixed | q ((toWithLinTop 𝕜 S.mixedTopology).symm z) < 1},
        (@isOpen_lt ℝ S.Mixed _ _ _ _ _ _
          (show @Continuous S.Mixed ℝ _ _ (fun z ↦ q ((toWithLinTop 𝕜 S.mixedTopology).symm z))
            from hq_cont)
          (@continuous_const S.Mixed ℝ _ _ 1)).mem_nhds (by simp), fun _ h ↦ h⟩
    obtain ⟨A, hA_mem, hAA⟩ := _root_.cauchy_iff.mp hℱ |>.2 _ hW_mem
    obtain ⟨x₀, hx₀⟩ := hℱ_ne.nonempty_of_mem hA_mem
    have hL_bound (n : ℕ) :
        ‖Lfun (ψ n)‖ ≤ ‖(toWithLinTop 𝕜 S.mixedTopology).symm x₀‖ + 1 := by
      have hA_le : ∀ x ∈ A, ‖(ψ n) x‖ ≤ ‖(toWithLinTop 𝕜 S.mixedTopology).symm x₀‖ + 1 := by
        intro x hx
        have hsub : ‖(ψ n) (x - x₀)‖ ≤ 1 := by
          have hle1 : ‖S.mixedDualToNormDual (ψ n)
              ((toWithLinTop 𝕜 S.mixedTopology).symm (x - x₀))‖ ≤ 1 :=
            (le_ciSup (hterm_bdd ((toWithLinTop 𝕜 S.mixedTopology).symm (x - x₀))) n).trans
              (hAA (Set.mk_mem_prod hx₀ hx)).le
          rwa [S.mixedDualToNormDual_apply, toWithLinTop_apply_symm] at hle1
        have htri : ‖(ψ n) x‖ ≤ ‖(ψ n) x₀‖ + ‖(ψ n) (x - x₀)‖ := by
          calc ‖(ψ n) x‖ = ‖(ψ n) x₀ + (ψ n) (x - x₀)‖ := by rw [← map_add, add_sub_cancel]
            _ ≤ ‖(ψ n) x₀‖ + ‖(ψ n) (x - x₀)‖ := norm_add_le _ _
        have hx₀_bd : ‖(ψ n) x₀‖ ≤ ‖(toWithLinTop 𝕜 S.mixedTopology).symm x₀‖ := by
          have h1 := (hψ_opNorm n ((toWithLinTop 𝕜 S.mixedTopology).symm x₀)).trans
            ((mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num))
              (norm_nonneg _)).trans_eq (one_mul _))
          rwa [S.mixedDualToNormDual_apply, toWithLinTop_apply_symm] at h1
        linarith
      have hlim_mem := (Metric.isClosed_closedBall (x := (0 : 𝕜))
        (ε := ‖(toWithLinTop 𝕜 S.mixedTopology).symm x₀‖ + 1)).mem_of_tendsto (hLfun (ψ n))
        (Filter.eventually_map.mpr (Filter.mem_of_superset hA_mem fun x hx ↦ by
          rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]; exact hA_le x hx))
      simpa [Metric.mem_closedBall, dist_zero_right] using hlim_mem
    have hL_mul (n : ℕ) : Lfun (ψ n) = ((2⁻¹ : ℝ) ^ n : 𝕜) * Lfun (φ n) :=
      tendsto_nhds_unique (hLfun (ψ n)) ((tendsto_const_nhds.mul (hLfun (φ n))).congr fun x ↦ by
        simp [ψ, smul_apply, smul_eq_mul])
    obtain ⟨n, hn⟩ := exists_nat_gt (‖(toWithLinTop 𝕜 S.mixedTopology).symm x₀‖ + 1)
    have h1 := hL_bound n
    rw [hL_mul n, norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (by norm_num)] at h1
    have hgt : (n : ℝ) + 1 < (2⁻¹ : ℝ) ^ n * ‖Lfun (φ n)‖ := by
      have h2 := mul_lt_mul_of_pos_left (hφ_gt n) (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ n)
      rwa [mul_left_comm, ← mul_pow, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_pow, mul_one] at h2
    linarith
  obtain ⟨R, _, hR_bd⟩ := hbdd_dual
  let R₁ : ℝ := R + 1
  have hR₁_pos : 0 < R₁ := by linarith
  refine ⟨R₁, hR₁_pos.le, fun U hU ↦ ?_⟩
  obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 S.Mixed).mem_iff.mp hU
  let V : Set S.Mixed := p.ball 0 1
  have hV_open : IsOpen V := isOpen_lt (hp_cont.comp (continuous_id.sub continuous_const))
    continuous_const
  have hV_bal : Balanced 𝕜 V := p.balanced_ball_zero 1
  have hV_convR : Convex ℝ V := p.convex_ball 0 1
  let V₄ : Set S.Mixed := (4⁻¹ : ℝ) • V
  let V₂ : Set S.Mixed := (2⁻¹ : ℝ) • V
  have hV₄_zero : (0 : S.Mixed) ∈ V₄ := ⟨0, by simp [V], smul_zero _⟩
  have hW_mem : {p : S.Mixed × S.Mixed | p.2 - p.1 ∈ V₄} ∈ 𝓤 S.Mixed := by
    rw [uniformity_eq_comap_nhds_zero S.Mixed, Filter.mem_comap]
    exact ⟨V₄, (hV_open.smul₀ (by norm_num : (4⁻¹ : ℝ) ≠ 0)).mem_nhds hV₄_zero, fun _ h ↦ h⟩
  obtain ⟨A, hA_mem, hAA⟩ := _root_.cauchy_iff.mp hℱ |>.2 _ hW_mem
  obtain ⟨y, hyA⟩ := hℱ_ne.nonempty_of_mem hA_mem
  let B₁ : Set S.Mixed := toWithLinTop 𝕜 S.mixedTopology '' Metric.closedBall (0 : X) R₁
  have hB₁_conv : Convex ℝ B₁ := (convex_closedBall (0 : X) R₁).linear_image
    ((toWithLinTop 𝕜 S.mixedTopology).toLinearMap.restrictScalars ℝ)
  have hB₁_balK : Balanced 𝕜 B₁ := fun c hc ↦ by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨c • x, ?_, (toWithLinTop 𝕜 S.mixedTopology).map_smul c x⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢; rw [norm_smul]
    exact (mul_le_mul hc hx (norm_nonneg x) zero_le_one).trans (by linarith)
  have hreal_coe (r : ℝ) (z : S.Mixed) : r • z = (r : 𝕜) • z :=
    (toWithLinTop 𝕜 S.mixedTopology).symm.injective (by
      change r • (toWithLinTop 𝕜 S.mixedTopology).symm z =
        (r : 𝕜) • (toWithLinTop 𝕜 S.mixedTopology).symm z
      rw [← algebraMap_smul 𝕜 r _, RCLike.algebraMap_eq_ofReal])
  by_cases hy : y ∈ B₁ + V₂
  · refine Filter.mem_of_superset hA_mem fun x hx ↦ ?_
    rcases hy with ⟨b, hb, _, ⟨v, hv, rfl⟩, rfl⟩
    rcases hAA (Set.mk_mem_prod hyA hx) with ⟨w, hw, hweq⟩
    have h2w : (2⁻¹ : ℝ) • w ∈ V :=
      (hreal_coe (2⁻¹) w).symm ▸
        hV_bal ((2⁻¹ : ℝ) : 𝕜) (by norm_num [RCLike.norm_ofReal]) (smul_mem_smul_set hw)
    have hsum_v : (2⁻¹ : ℝ) • v + (4⁻¹ : ℝ) • w ∈ V := by
      have hcv := convex_iff_add_mem.mp hV_convR hv h2w (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
      rwa [smul_smul, show (2⁻¹ : ℝ) * 2⁻¹ = 4⁻¹ by norm_num] at hcv
    have hx_eq : x = b + ((2⁻¹ : ℝ) • v + (4⁻¹ : ℝ) • w) := by
      have hsub : (4⁻¹ : ℝ) • w = x - (b + (2⁻¹ : ℝ) • v) := hweq
      rw [← add_assoc, hsub, add_sub_cancel]
    exact ⟨b, hb, (2⁻¹ : ℝ) • v + (4⁻¹ : ℝ) • w, hp_sub hsum_v, hx_eq.symm⟩
  · exfalso
    let S₀ : Set S.Mixed := B₁ + V₄
    let T₀ : Set S.Mixed := y +ᵥ V₄
    have hdisj : Disjoint S₀ T₀ := Set.disjoint_left.mpr fun z hzS hzT ↦ by
      rcases hzS with ⟨b, hb, u₁, ⟨v₁, hv₁, rfl⟩, rfl⟩
      rcases hzT with ⟨u₂, ⟨v₂, hv₂, rfl⟩, hzeq⟩
      have hv₂' : (-1 : ℝ) • v₂ ∈ V := by
        have hneg : (-1 : ℝ) • v₂ = (-1 : 𝕜) • v₂ := by simp
        rw [hneg]
        exact hV_bal (-1 : 𝕜) (by simp) (smul_mem_smul_set (a := (-1 : 𝕜)) hv₂)
      have hcomb : (2⁻¹ : ℝ) • v₁ + (2⁻¹ : ℝ) • ((-1 : ℝ) • v₂) ∈ V :=
        convex_iff_add_mem.mp hV_convR hv₁ hv₂' (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
      have hu₁₂ : (4⁻¹ : ℝ) • v₁ - (4⁻¹ : ℝ) • v₂ ∈ V₂ := by
        refine ⟨(2⁻¹ : ℝ) • v₁ + (2⁻¹ : ℝ) • ((-1 : ℝ) • v₂), hcomb, ?_⟩
        simp only [smul_add, smul_smul]; norm_num; rw [sub_eq_add_neg]
      have hy_eq : b + ((4⁻¹ : ℝ) • v₁ - (4⁻¹ : ℝ) • v₂) = y := by
        have h1 : y + (4⁻¹ : ℝ) • v₂ = b + (4⁻¹ : ℝ) • v₁ := by simpa [vadd_eq_add] using hzeq
        rw [sub_eq_add_neg, ← add_assoc, ← h1]; abel
      exact hy ⟨b, hb, _, hu₁₂, hy_eq⟩
    obtain ⟨f, u, hfS, huT⟩ := RCLike.geometric_hahn_banach_open_open (𝕜 := 𝕜)
      (hB₁_conv.add (hV_convR.smul (4⁻¹ : ℝ)))
      (hV_open.smul₀ (by norm_num : (4⁻¹ : ℝ) ≠ 0)).add_left
      ((hV_convR.smul (4⁻¹ : ℝ)).vadd y)
      ((hV_open.smul₀ (by norm_num : (4⁻¹ : ℝ) ≠ 0)).vadd y) hdisj
    have h0S₀ : (0 : S.Mixed) ∈ S₀ :=
      ⟨0, ⟨0, Metric.mem_closedBall_self hR₁_pos.le, map_zero _⟩, 0, hV₄_zero, add_zero _⟩
    have hu_pos : 0 < u := by simpa using hfS 0 h0S₀
    let φ : StrongDual 𝕜 S.Mixed := (u : 𝕜)⁻¹ • f
    have hφ_S₀ : ∀ w ∈ S₀, ‖φ w‖ ≤ 1 := fun w hw ↦ by
      by_cases hc : f w = 0
      · simp [φ, hc]
      · have hS₀_balK : Balanced 𝕜 S₀ := hB₁_balK.add fun c hc ↦ by
          rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨c • v, hV_bal c hc (smul_mem_smul_set hv), smul_comm _ _ _⟩
        let α : 𝕜 := (‖f w‖ : 𝕜) / f w
        have hαw : α • w ∈ S₀ := hS₀_balK α (by simp [α, norm_div, hc]) (smul_mem_smul_set hw)
        have hre : RCLike.re (f (α • w)) = ‖f w‖ := by
          simp [α, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc]
        have hle : ‖f w‖ ≤ u := hre ▸ (hfS _ hαw).le
        change ‖(u : 𝕜)⁻¹ * f w‖ ≤ 1
        rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu_pos]
        exact (inv_mul_le_one₀ hu_pos).mpr hle
    have hφ_opNorm : ‖S.mixedDualToNormDual φ‖ ≤ R₁⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR₁_pos.le) fun x ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hyB₁ : toWithLinTop 𝕜 S.mixedTopology ((R₁ : 𝕜) • ((‖x‖ : 𝕜)⁻¹ • x)) ∈ B₁ := by
          refine ⟨(R₁ : 𝕜) • ((‖x‖ : 𝕜)⁻¹ • x), ?_, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_smul, norm_inv,
            RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos hR₁_pos, abs_of_pos hx_pos,
            inv_mul_cancel₀ hx_pos.ne', mul_one]
        have hφy := hφ_S₀ _ ⟨_, hyB₁, 0, hV₄_zero, add_zero _⟩
        rw [(toWithLinTop 𝕜 S.mixedTopology).map_smul, (toWithLinTop 𝕜 S.mixedTopology).map_smul,
          map_smul, map_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_inv,
          RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos hR₁_pos, abs_of_pos hx_pos,
          ← S.mixedDualToNormDual_apply] at hφy
        calc ‖S.mixedDualToNormDual φ x‖
            = (R₁⁻¹ * ‖x‖) * (R₁ * (‖x‖⁻¹ * ‖S.mixedDualToNormDual φ x‖)) := by
              field_simp [hR₁_pos.ne', hx_pos.ne']
          _ ≤ (R₁⁻¹ * ‖x‖) * 1 := mul_le_mul_of_nonneg_left hφy (by positivity)
          _ = R₁⁻¹ * ‖x‖ := mul_one _
    have hφ_A : ∀ z ∈ A, 1 < RCLike.re (φ z) := fun z hz ↦ by
      have hfz := huT z ⟨z - y, hAA (Set.mk_mem_prod hyA hz), by simp⟩
      change 1 < RCLike.re ((u : 𝕜)⁻¹ * f z)
      rw [← RCLike.ofReal_inv, RCLike.re_ofReal_mul]
      exact (lt_inv_mul_iff₀ hu_pos).mpr (by simpa using hfz)
    have hL_ge : 1 ≤ RCLike.re (Lfun φ) :=
      (isClosed_Ici.preimage RCLike.continuous_re).mem_of_tendsto (hLfun φ)
        (Filter.eventually_map.mpr (Filter.mem_of_superset hA_mem fun z hz ↦ (hφ_A z hz).le))
    have hL_le : ‖Lfun φ‖ ≤ R * R₁⁻¹ := by
      let φ₁ : StrongDual 𝕜 S.Mixed := (R₁ : 𝕜) • φ
      have hφ₁_norm : ‖S.mixedDualToNormDual φ₁‖ ≤ 1 := by
        have h1 : S.mixedDualToNormDual φ₁ = (R₁ : 𝕜) • S.mixedDualToNormDual φ := by
          ext z; simp [φ₁, S.mixedDualToNormDual_apply, smul_apply]
        rw [h1, norm_smul, RCLike.norm_ofReal, abs_of_pos hR₁_pos]
        exact (mul_le_mul_of_nonneg_left hφ_opNorm hR₁_pos.le).trans_eq
          (mul_inv_cancel₀ hR₁_pos.ne')
      have hL_eq : Lfun φ₁ = (R₁ : 𝕜) * Lfun φ :=
        tendsto_nhds_unique (hLfun φ₁) ((tendsto_const_nhds.mul (hLfun φ)).congr fun z ↦ by
          simp only [φ₁, smul_apply, smul_eq_mul])
      have hbd1 := hR_bd φ₁ hφ₁_norm
      rw [hL_eq, norm_mul, RCLike.norm_ofReal, abs_of_pos hR₁_pos] at hbd1
      exact (le_mul_inv_iff₀ hR₁_pos).mpr (by linarith)
    have hRlt : R * R₁⁻¹ < 1 := by rw [mul_inv_lt_iff₀ hR₁_pos, one_mul]; dsimp [R₁]; linarith
    linarith [RCLike.re_le_norm (Lfun φ)]

private lemma cauchy_mixed_comap_to_coarse (ℱ : Filter S.Coarse) (hℱ_cauchy : Cauchy ℱ)
    (hℱ_B : toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1 ∈ ℱ) :
    Cauchy (Filter.comap S.mixedToCoarseCLM ℱ) := by
  have : ℱ.NeBot := hℱ_cauchy.1
  let e := S.mixedToCoarseCLM
  let 𝒢 : Filter S.Mixed := Filter.comap e ℱ
  have h𝒢_ne : 𝒢.NeBot := Filter.comap_neBot fun t ht ↦ by
    obtain ⟨_, hzt, x, _, rfl⟩ := Filter.nonempty_of_mem (Filter.inter_mem ht hℱ_B)
    exact ⟨toWithLinTop 𝕜 S.mixedTopology x, by simpa [e, S.mixedToCoarseCLM_apply] using hzt⟩
  have h𝒢_B₁ : toWithLinTop 𝕜 S.mixedTopology '' Metric.closedBall (0 : X) 1 ∈ 𝒢 :=
    Filter.mem_comap.mpr ⟨_, hℱ_B, fun z ⟨x, hx, hzx⟩ ↦ by
      rw [S.mixedToCoarseCLM_apply] at hzx
      exact ⟨x, hx, by
        rw [(toWithLinTop 𝕜 S.coarseTopology).injective hzx, toWithLinTop_apply_symm]⟩⟩
  refine _root_.cauchy_iff.mpr ⟨h𝒢_ne, fun U hU ↦ ?_⟩
  rw [uniformity_eq_comap_nhds_zero S.Mixed, Filter.mem_comap] at hU
  obtain ⟨V, hV_nhds, hVU⟩ := hU
  obtain ⟨W, hW_nhds, hWV⟩ :=
    S.coarse_nhds_of_mixed_nhds (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)) hV_nhds
  let W' : Set S.Coarse := {p : S.Coarse | (toWithLinTop 𝕜 S.coarseTopology).symm p ∈ W}
  have hE_mem : {p : S.Coarse × S.Coarse | p.2 - p.1 ∈ W'} ∈ 𝓤 S.Coarse := by
    rw [uniformity_eq_comap_nhds_zero S.Coarse, Filter.mem_comap]
    exact ⟨W', hW_nhds, fun _ h ↦ h⟩
  obtain ⟨A, hA_mem, hAA⟩ := _root_.cauchy_iff.mp hℱ_cauchy |>.2 _ hE_mem
  refine ⟨(toWithLinTop 𝕜 S.mixedTopology '' Metric.closedBall (0 : X) 1) ∩ e ⁻¹' A,
    Filter.inter_mem h𝒢_B₁ (Filter.mem_comap.mpr ⟨A, hA_mem, Subset.rfl⟩), ?_⟩
  rintro ⟨a, b⟩ ⟨⟨⟨xa, hxa, rfl⟩, haA⟩, ⟨⟨xb, hxb, rfl⟩, hbA⟩⟩
  apply hVU
  have hdiff_B₂ : xb - xa ∈ Metric.closedBall (0 : X) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hxa hxb ⊢
    exact (norm_sub_le _ _).trans (by linarith)
  exact hWV (xb - xa) hdiff_B₂
    (by simpa [W', e, S.mixedToCoarseCLM_apply] using hAA (Set.mk_mem_prod haA hbA))

/-- **Cooper's Completeness Criterion**: `S.Mixed` is complete iff
`toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1` is complete in `S.Coarse`. -/
theorem completeSpace_mixed_iff_isComplete_closedBall :
    CompleteSpace S.Mixed ↔
      IsComplete (toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1) := by
  constructor
  · intro _ ℱ hℱ_cauchy hℱ_le
    let e := S.mixedToCoarseCLM
    let 𝒢 : Filter S.Mixed := Filter.comap e ℱ
    have hℱ_B : toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1 ∈ ℱ :=
      Filter.le_principal_iff.mp hℱ_le
    have h𝒢_cauchy := S.cauchy_mixed_comap_to_coarse ℱ hℱ_cauchy hℱ_B
    have : 𝒢.NeBot := h𝒢_cauchy.1
    have h𝒢_B₁ : toWithLinTop 𝕜 S.mixedTopology '' Metric.closedBall (0 : X) 1 ∈ 𝒢 :=
      Filter.mem_comap.mpr ⟨_, hℱ_B, fun z ⟨x, hx, hzx⟩ ↦ by
        rw [S.mixedToCoarseCLM_apply] at hzx
        exact ⟨x, hx, by
          rw [(toWithLinTop 𝕜 S.coarseTopology).injective hzx, toWithLinTop_apply_symm]⟩⟩
    obtain ⟨z₀, hz₀_lim⟩ := cauchy_iff_exists_le_nhds.mp h𝒢_cauchy
    obtain ⟨x₀, hx₀B, rfl⟩ := (S.isClosed_mixed_closedBall_img 1).mem_of_tendsto
      (show Tendsto id 𝒢 (𝓝 z₀) from hz₀_lim) h𝒢_B₁
    refine ⟨toWithLinTop 𝕜 S.coarseTopology x₀, ⟨x₀, hx₀B, rfl⟩, fun U hU ↦ ?_⟩
    have hpre_U : e ⁻¹' U ∈ 𝓝 (toWithLinTop 𝕜 S.mixedTopology x₀) :=
      (e.continuous.continuousAt (x := toWithLinTop 𝕜 S.mixedTopology x₀)).preimage_mem_nhds
        (by simpa [e, S.mixedToCoarseCLM_apply] using hU)
    obtain ⟨t, htF, hte⟩ := Filter.mem_comap.mp (hz₀_lim hpre_U)
    refine Filter.mem_of_superset (Filter.inter_mem htF hℱ_B) fun y ⟨hyt, x, _, hxy⟩ ↦ ?_
    have hy_eq : e (toWithLinTop 𝕜 S.mixedTopology x) = y := by
      rw [S.mixedToCoarseCLM_apply, toWithLinTop_symm_apply, hxy]
    have hy' : e (toWithLinTop 𝕜 S.mixedTopology x) ∈ t := hy_eq.symm ▸ hyt
    exact hy_eq ▸ hte hy'
  · intro hcomp; rw [completeSpace_iff_isComplete_univ]; intro ℱ hℱ_cauchy _
    rcases Filter.eq_or_neBot ℱ with rfl | hℱ_ne
    · exact ⟨0, mem_univ _, bot_le⟩
    · obtain ⟨R, _, hR_mem⟩ := S.cauchy_mixed_exists_norm_bound ℱ hℱ_cauchy
      let R₁ : ℝ := max R 1
      have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      have hR₁_mem : ∀ U ∈ 𝓝 (0 : S.Mixed),
          ((toWithLinTop 𝕜 S.mixedTopology '' Metric.closedBall (0 : X) R₁) + U) ∈ ℱ := fun U hU ↦
        Filter.mem_of_superset (hR_mem U hU) (Set.add_subset_add_right
          (image_mono (Metric.closedBall_subset_closedBall (le_max_left R 1))))
      let B_M : Set S.Mixed := toWithLinTop 𝕜 S.mixedTopology '' Metric.closedBall (0 : X) R₁
      let B_C : Set S.Coarse := toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) R₁
      let 𝒢 : Filter S.Mixed :=
        { sets := {T : Set S.Mixed | ∃ A ∈ ℱ, ∃ U ∈ 𝓝 (0 : S.Mixed), B_M ∩ (A + U) ⊆ T}
          univ_sets := ⟨univ, univ_mem, univ, univ_mem, subset_univ _⟩
          sets_of_superset := fun ⟨A, hA, U, hU, hsub⟩ hst ↦ ⟨A, hA, U, hU, hsub.trans hst⟩
          inter_sets := fun ⟨A₁, hA₁, U₁, hU₁, hsub₁⟩ ⟨A₂, hA₂, U₂, hU₂, hsub₂⟩ ↦
            ⟨A₁ ∩ A₂, Filter.inter_mem hA₁ hA₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
              fun z ⟨hzB, a, ⟨ha₁, ha₂⟩, u, ⟨hu₁, hu₂⟩, hzu⟩ ↦
                ⟨hsub₁ ⟨hzB, a, ha₁, u, hu₁, hzu⟩, hsub₂ ⟨hzB, a, ha₂, u, hu₂, hzu⟩⟩⟩ }
      have h𝒢_ne : 𝒢.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
        obtain ⟨A, hA, U, hU, hsub⟩ := (Filter.empty_mem_iff_bot.mpr hbot : ∅ ∈ 𝒢)
        obtain ⟨a, haA, b, hbB, u, ⟨_, hu_neg⟩, hba⟩ := hℱ_ne.nonempty_of_mem
          (Filter.inter_mem hA (hR₁_mem (U ∩ (-U)) (Filter.inter_mem hU (neg_mem_nhds_zero _ hU))))
        exact hsub ⟨hbB, a, haA, -u, by simpa using hu_neg, by
          change a + -u = b; rw [← hba]; change (b + u) + -u = b; exact add_neg_cancel_right b u⟩
      have h𝒢_cauchy : Cauchy 𝒢 := by
        refine _root_.cauchy_iff.mpr ⟨h𝒢_ne, fun W hW ↦ ?_⟩
        rw [uniformity_eq_comap_nhds_zero S.Mixed, Filter.mem_comap] at hW
        obtain ⟨V, hV_nhds, hVW⟩ := hW
        obtain ⟨U₁, hU₁_open, hU₁_zero, hU₁_add⟩ := exists_open_nhds_zero_add_subset hV_nhds
        obtain ⟨U₂, hU₂_open, hU₂_zero, hU₂_add⟩ :=
          exists_open_nhds_zero_add_subset (hU₁_open.mem_nhds hU₁_zero)
        let U : Set S.Mixed := U₂ ∩ (-U₂)
        have hU₂_nhds : U₂ ∈ 𝓝 (0 : S.Mixed) := hU₂_open.mem_nhds hU₂_zero
        have hU_nhds : U ∈ 𝓝 (0 : S.Mixed) :=
          Filter.inter_mem hU₂_nhds (neg_mem_nhds_zero S.Mixed hU₂_nhds)
        have hE_mem : {p : S.Mixed × S.Mixed | p.2 - p.1 ∈ U₂} ∈ 𝓤 S.Mixed := by
          rw [uniformity_eq_comap_nhds_zero S.Mixed, Filter.mem_comap]
          exact ⟨U₂, hU₂_nhds, fun _ h ↦ h⟩
        obtain ⟨A, hA_mem, hAA⟩ := _root_.cauchy_iff.mp hℱ_cauchy |>.2 _ hE_mem
        refine ⟨B_M ∩ (A + U), ⟨A, hA_mem, U, hU_nhds, Subset.rfl⟩, ?_⟩
        rintro ⟨b₁, b₂⟩ ⟨⟨_, a₁, ha₁, u₁, hu₁, rfl⟩, ⟨_, a₂, ha₂, u₂, hu₂, rfl⟩⟩
        apply hVW
        have hu_diff : u₂ - u₁ ∈ U₁ :=
          hU₂_add ⟨u₂, hu₂.1, -u₁, by simpa using hu₁.2, (sub_eq_add_neg u₂ u₁).symm⟩
        have ha₁₂ : a₂ - a₁ ∈ U₁ :=
          hU₂_add ⟨a₂ - a₁, hAA (Set.mk_mem_prod ha₁ ha₂), 0, hU₂_zero, add_zero _⟩
        simpa [add_sub_add_comm] using hU₁_add ⟨_, ha₁₂, _, hu_diff, rfl⟩
      have h𝒢_B : B_M ∈ 𝒢 := ⟨univ, univ_mem, univ, univ_mem, Set.inter_subset_left⟩
      have h𝒢_C_le : Filter.map S.mixedToCoarseCLM 𝒢 ≤ Filter.principal B_C := by
        rw [Filter.le_principal_iff, Filter.mem_map]
        refine Filter.mem_of_superset h𝒢_B ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hx, (S.mixedToCoarseCLM_apply _).symm⟩
      obtain ⟨z_C, ⟨x₀, hx₀B, rfl⟩, hz_C_lim⟩ := S.isComplete_closedBall_coarse_of_unit
        hcomp hR₁_pos _ (h𝒢_cauchy.map S.mixedToCoarseCLM.uniformContinuous) h𝒢_C_le
      let x₀_M : S.Mixed := toWithLinTop 𝕜 S.mixedTopology x₀
      have h𝒢_lim : 𝒢 ≤ 𝓝 x₀_M := fun W hW ↦ by
        obtain ⟨W_C, hW_C_nhds, hW_C_sub⟩ := S.coarse_nhds_of_mixed_nhds hx₀B hW
        have hW_C_img : toWithLinTop 𝕜 S.coarseTopology '' W_C ∈
            𝓝 (toWithLinTop 𝕜 S.coarseTopology x₀) := by
          rwa [(toWithLinTop 𝕜 S.coarseTopology).image_eq_preimage_symm]
        have hpre := hz_C_lim hW_C_img
        rw [Filter.mem_map] at hpre
        refine Filter.mem_of_superset (Filter.inter_mem h𝒢_B hpre) ?_
        rintro _ ⟨⟨x, hx, rfl⟩, hx_WC⟩
        exact hW_C_sub x hx (by simpa [S.mixedToCoarseCLM_apply] using hx_WC)
      refine ⟨x₀_M, mem_univ _, fun W hW ↦ ?_⟩
      have hW_shift : (fun z : S.Mixed ↦ x₀_M + z) ⁻¹' W ∈ 𝓝 (0 : S.Mixed) :=
        (continuous_const_add x₀_M).continuousAt.preimage_mem_nhds (by simpa using hW)
      obtain ⟨U, hU_open, hU_zero, hU_add⟩ := exists_open_nhds_zero_add_subset hW_shift
      have hU_nhds : U ∈ 𝓝 (0 : S.Mixed) := hU_open.mem_nhds hU_zero
      have hU_sub : {z : S.Mixed | z - x₀_M ∈ U} ∈ 𝓝 x₀_M :=
        (continuous_sub_right x₀_M).continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
      obtain ⟨A, hA_mem, V₀, hV₀_nhds, hsub⟩ := h𝒢_lim hU_sub
      let U'' : Set S.Mixed := (U ∩ V₀) ∩ -(U ∩ V₀)
      have hU''_nhds := Filter.inter_mem (Filter.inter_mem hU_nhds hV₀_nhds)
        (neg_mem_nhds_zero S.Mixed (Filter.inter_mem hU_nhds hV₀_nhds))
      refine Filter.mem_of_superset (Filter.inter_mem hA_mem (hR₁_mem U'' hU''_nhds)) ?_
      rintro a ⟨haA, b, hbB, u, hu, hba⟩
      have hbU : b - x₀_M ∈ U :=
        hsub ⟨hbB, a, haA, -u, by simpa using hu.2.2, by
          change a + -u = b; rw [← hba]; change (b + u) + -u = b; exact add_neg_cancel_right b u⟩
      have ha_eq : a = x₀_M + ((b - x₀_M) + u) := by rw [← hba]; abel_nf
      simpa [Set.mem_preimage, ← ha_eq] using hU_add ⟨b - x₀_M, hbU, u, hu.1.1, rfl⟩

/-- **Cooper's Sequential Completeness Criterion**: `S.Mixed` is sequentially complete iff
`toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1` is sequentially complete in
`S.Coarse`. -/
theorem isSeqComplete_mixed_iff_isSeqCompleteSet_closedBall :
    IsSeqComplete S.Mixed ↔
      IsSeqCompleteSet (toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1) := by
  rw [isSeqCompleteSet_iff]
  constructor
  · intro hseq u hu huc
    let v : ℕ → S.Mixed := fun n ↦ toWithLinTop 𝕜 S.mixedTopology
      ((toWithLinTop 𝕜 S.coarseTopology).symm (u n))
    have hv_cauchy : CauchySeq v := by
      rw [cauchySeq_iff]; intro V hV
      rw [uniformity_eq_comap_nhds_zero S.Mixed, Filter.mem_comap] at hV
      obtain ⟨U, hU_nhds, hUV⟩ := hV
      obtain ⟨W, hW_nhds, hWU⟩ :=
        S.coarse_nhds_of_mixed_nhds (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)) hU_nhds
      let W' : Set (S.Coarse × S.Coarse) :=
        {p : S.Coarse × S.Coarse | (toWithLinTop 𝕜 S.coarseTopology).symm (p.2 - p.1) ∈ W}
      have hW'_mem : W' ∈ 𝓤 S.Coarse := by
        rw [uniformity_eq_comap_nhds_zero S.Coarse, Filter.mem_comap]
        exact ⟨{z : S.Coarse | (toWithLinTop 𝕜 S.coarseTopology).symm z ∈ W}, hW_nhds, fun _ h ↦ h⟩
      obtain ⟨N, hN⟩ := cauchySeq_iff.mp huc W' hW'_mem
      refine ⟨N, fun k hk l hl ↦ hUV ?_⟩
      rcases hu k with ⟨xk, hxk, hxk_eq⟩; rcases hu l with ⟨xl, hxl, hxl_eq⟩
      have hdiff_B₂ : xl - xk ∈ Metric.closedBall (0 : X) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hxk hxl ⊢
        exact (norm_sub_le _ _).trans (by linarith)
      have hW_mem : xl - xk ∈ W := by simpa [W', ← hxk_eq, ← hxl_eq] using hN k hk l hl
      simpa [v, ← hxk_eq, ← hxl_eq] using hWU (xl - xk) hdiff_B₂ hW_mem
    obtain ⟨x_M, hx_lim⟩ := hseq.cauchySeq_tendsto v hv_cauchy
    have hx_mem : (toWithLinTop 𝕜 S.mixedTopology).symm x_M ∈ Metric.closedBall (0 : X) 1 := by
      have hm := (S.isClosed_mixed_closedBall_img 1).mem_of_tendsto hx_lim
        (Eventually.of_forall fun n ↦ by rcases hu n with ⟨x, hx, hxu⟩; exact ⟨x, hx, by
          simp [v, ← hxu]⟩)
      rcases hm with ⟨x, hx, hxx⟩; rw [← hxx, toWithLinTop_symm_apply]; exact hx
    refine ⟨toWithLinTop 𝕜 S.coarseTopology ((toWithLinTop 𝕜 S.mixedTopology).symm x_M),
      ⟨_, hx_mem, rfl⟩, ?_⟩
    have hlim := (S.mixedToCoarseCLM.continuous.tendsto x_M).comp hx_lim
    rw [S.mixedToCoarseCLM_apply] at hlim
    exact hlim.congr fun n ↦ by simp [S.mixedToCoarseCLM_apply, v]
  · intro hseq; refine ⟨fun u hu ↦ ?_⟩
    have hbdd : Bornology.IsBounded ((toWithLinTop 𝕜 S.mixedTopology).symm '' Set.range u) :=
      S.isVonNBounded_mixed_iff_isBounded.mp
        (by simpa [Set.image_image] using hu.totallyBounded_range.isVonNBounded 𝕜)
    obtain ⟨R, hR⟩ := hbdd.exists_norm_le
    let C : ℝ := max R 1
    have hC_pos : 0 < C := by positivity
    have hC (n : ℕ) : ‖(toWithLinTop 𝕜 S.mixedTopology).symm (u n)‖ ≤ C :=
      (hR _ (mem_image_of_mem _ (mem_range_self n))).trans (le_max_left R 1)
    let w : ℕ → S.Coarse := fun n ↦ toWithLinTop 𝕜 S.coarseTopology
      (((C : 𝕜)⁻¹) • (toWithLinTop 𝕜 S.mixedTopology).symm (u n))
    have hw_mem (n : ℕ) : w n ∈ toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1 := by
      refine ⟨((C : 𝕜)⁻¹) • (toWithLinTop 𝕜 S.mixedTopology).symm (u n), ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hC_pos, inv_mul_le_one₀ hC_pos]; exact hC n
    have hw_cauchy : CauchySeq w := by
      let f : S.Mixed →+ S.Coarse :=
        ⟨⟨fun z ↦ ((C : 𝕜)⁻¹) • S.mixedToCoarseCLM z, by simp⟩, fun a b ↦ by simp [smul_add]⟩
      have huc : UniformContinuous f := AddMonoidHom.uniformContinuous_of_continuousAt_zero f
        (((continuous_const_smul ((C : 𝕜)⁻¹)).comp S.mixedToCoarseCLM.continuous).continuousAt)
      have hw_eq : w = f ∘ u := by
        ext n; change toWithLinTop 𝕜 S.coarseTopology _ = ((C : 𝕜)⁻¹) • S.mixedToCoarseCLM (u n)
        rw [S.mixedToCoarseCLM_apply, ← (toWithLinTop 𝕜 S.coarseTopology).map_smul]
      rw [hw_eq]; exact huc.comp_cauchySeq hu
    obtain ⟨_, ⟨x₀, _, rfl⟩, hz_C_lim⟩ := hseq w hw_mem hw_cauchy
    refine ⟨toWithLinTop 𝕜 S.mixedTopology ((C : 𝕜) • x₀), S.tendsto_mixedTopology_iff.mpr
      ⟨isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩, ?_⟩⟩
    have hlim := ((continuous_const_smul (C : 𝕜) :
      Continuous (fun z : S.Coarse ↦ (C : 𝕜) • z)).tendsto
        (toWithLinTop 𝕜 S.coarseTopology x₀)).comp hz_C_lim
    exact hlim.congr fun n ↦ by
      change (C : 𝕜) • toWithLinTop 𝕜 S.coarseTopology
        (((C : 𝕜)⁻¹) • (toWithLinTop 𝕜 S.mixedTopology).symm (u n)) =
          toWithLinTop 𝕜 S.coarseTopology ((toWithLinTop 𝕜 S.mixedTopology).symm (u n))
      rw [← (toWithLinTop 𝕜 S.coarseTopology).map_smul, smul_smul,
        mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hC_pos.ne'), one_smul]

/-- Compactness of `Metric.closedBall (0 : X) 1` in `S.coarseTopology` implies completeness of
`S.Mixed`. -/
theorem completeSpace_mixed_of_isCompact_closedBall_coarse
    (hcpt : @IsCompact X S.coarseTopology (Metric.closedBall (0 : X) 1)) :
    CompleteSpace S.Mixed := by
  refine S.completeSpace_mixed_iff_isComplete_closedBall.mpr ?_
  have hcpt_C : IsCompact (toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1) := by
    rwa [(toWithLinTop 𝕜 S.coarseTopology).image_eq_preimage_symm]
  exact hcpt_C.isComplete

end CompletenessCriteria

/-! ### 2. Strong Dual Norm Equivalence (Cooper I.1.18) -/

section StrongDualNorm

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] (S : SaksSpace 𝕜 X)

/-- On the image of the closed unit ball in `S.Mixed`, the bounded-polar seminorm of
`StrongDualB 𝕜 S.Mixed` equals the Banach operator norm of `S.mixedDualToNormDual φ`. -/
theorem boundedPolarSeminorm_closedBall_eq_norm_mixedDualToNormDual
    (φ : StrongDual 𝕜 S.Mixed) :
    boundedPolarSeminorm 𝕜 (S.isVonNBounded_mixed_iff_isBounded.mpr
      (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : X) 1))) φ =
      ‖S.mixedDualToNormDual φ‖ := by
  let hB₁ := S.isVonNBounded_mixed_iff_isBounded.mpr
    (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : X) 1))
  refine le_antisymm ?_ ?_
  · refine (boundedPolarSeminorm_le_iff hB₁ (norm_nonneg _)).mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [← S.mixedDualToNormDual_apply]
    exact ((S.mixedDualToNormDual φ).le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx)
  · refine ContinuousLinearMap.opNorm_le_bound _ (apply_nonneg _ _) fun x ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hunit : (‖x‖ : 𝕜)⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
      have hbd := norm_apply_le_boundedPolarSeminorm hB₁ φ (mem_image_of_mem _ hunit)
      rw [(toWithLinTop 𝕜 S.mixedTopology).map_smul, map_smul, smul_eq_mul, norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos hx_pos, ← S.mixedDualToNormDual_apply] at hbd
      exact ((inv_mul_le_iff₀ hx_pos).mp hbd).trans_eq (mul_comm _ _)

/-- Canonical pullback embedding `StrongDualB 𝕜 S.Mixed →L[𝕜] StrongDual 𝕜 X`. -/
def strongDualBMixedToNormDual : StrongDualB 𝕜 S.Mixed →L[𝕜] StrongDual 𝕜 X where
  toLinearMap := S.mixedDualToNormDual.toLinearMap.comp (toStrongDualB 𝕜 S.Mixed).symm.toLinearMap
  cont := WithSeminorms.continuous_of_isBounded (StrongDualB.withSeminorms 𝕜 S.Mixed)
    (norm_withSeminorms 𝕜 (StrongDual 𝕜 X))
    (S.mixedDualToNormDual.toLinearMap.comp (toStrongDualB 𝕜 S.Mixed).symm.toLinearMap) <|
      Seminorm.IsBounded.of_real fun _ ↦ by
        let B₁ : {B : Set S.Mixed // Bornology.IsVonNBounded 𝕜 B} :=
          ⟨toWithLinTop 𝕜 S.mixedTopology '' Metric.closedBall (0 : X) 1,
            S.isVonNBounded_mixed_iff_isBounded.mpr Metric.isBounded_closedBall⟩
        refine ⟨{B₁}, 1, fun φ ↦ ?_⟩
        simp only [Finset.sup_singleton, StrongDualB.seminormFamily_apply, coe_normSeminorm,
          LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, one_mul,
          ContinuousLinearMap.coe_coe]
        exact (S.boundedPolarSeminorm_closedBall_eq_norm_mixedDualToNormDual
          ((toStrongDualB 𝕜 S.Mixed).symm φ)).ge

theorem strongDualBMixedToNormDual_def :
    (S.strongDualBMixedToNormDual : StrongDualB 𝕜 S.Mixed →ₗ[𝕜] StrongDual 𝕜 X) =
      S.mixedDualToNormDual.toLinearMap.comp (toStrongDualB 𝕜 S.Mixed).symm.toLinearMap := by rfl

@[simp, grind =]
theorem strongDualBMixedToNormDual_apply (φ : StrongDualB 𝕜 S.Mixed) (x : X) :
    S.strongDualBMixedToNormDual φ x =
      (toStrongDualB 𝕜 S.Mixed).symm φ (toWithLinTop 𝕜 S.mixedTopology x) := by
  change S.mixedDualToNormDual ((toStrongDualB 𝕜 S.Mixed).symm φ) x = _
  rw [S.mixedDualToNormDual_apply]

theorem injective_strongDualBMixedToNormDual : Injective S.strongDualBMixedToNormDual :=
  S.injective_mixedDualToNormDual.comp (toStrongDualB 𝕜 S.Mixed).symm.injective

/-- Topological `𝕜`-linear isomorphism between `StrongDualB 𝕜 S.Mixed` and the closed subspace
`LinearMap.range S.mixedDualToNormDual.toLinearMap` of `StrongDual 𝕜 X`. -/
def strongDualBMixedEquivRange :
    StrongDualB 𝕜 S.Mixed ≃L[𝕜] LinearMap.range S.mixedDualToNormDual.toLinearMap :=
  let e : StrongDualB 𝕜 S.Mixed ≃ₗ[𝕜] LinearMap.range S.mixedDualToNormDual.toLinearMap :=
    (toStrongDualB 𝕜 S.Mixed).symm.trans
      (LinearEquiv.ofInjective S.mixedDualToNormDual.toLinearMap S.injective_mixedDualToNormDual)
  { e with
    continuous_toFun := S.strongDualBMixedToNormDual.continuous.subtype_mk _
    continuous_invFun := WithSeminorms.continuous_of_isBounded
      (norm_withSeminorms 𝕜 (LinearMap.range S.mixedDualToNormDual.toLinearMap))
      (StrongDualB.withSeminorms 𝕜 S.Mixed) e.symm.toLinearMap <|
      Seminorm.IsBounded.of_real fun B ↦ by
        have hB_bdd : Bornology.IsBounded ((toWithLinTop 𝕜 S.mixedTopology).symm '' B.val) :=
          S.isVonNBounded_mixed_iff_isBounded.mp (by simpa [Set.image_image] using B.property)
        obtain ⟨r, hr⟩ := hB_bdd.exists_norm_le
        refine ⟨{()}, max r 0, fun f ↦ ?_⟩
        simp only [Finset.sup_singleton, coe_normSeminorm, StrongDualB.seminormFamily_apply,
          LinearEquiv.coe_toLinearMap]
        let φ : StrongDual 𝕜 S.Mixed := (toStrongDualB 𝕜 S.Mixed).symm (e.symm f)
        have hφ_eq : S.mixedDualToNormDual φ = f.val := by
          have hf : ((LinearEquiv.ofInjective S.mixedDualToNormDual.toLinearMap
              S.injective_mixedDualToNormDual) φ) = f := by
            simp [e, φ]
          exact congr_arg Subtype.val hf
        change boundedPolarSeminorm 𝕜 B.property φ ≤ max r 0 * ‖f‖
        refine (boundedPolarSeminorm_le_iff B.property (by positivity)).mpr fun y hy ↦ ?_
        have hy_norm : ‖(toWithLinTop 𝕜 S.mixedTopology).symm y‖ ≤ max r 0 :=
          (hr _ (mem_image_of_mem _ hy)).trans (le_max_left r 0)
        have hy_val : φ y = f.val ((toWithLinTop 𝕜 S.mixedTopology).symm y) := by
          rw [← hφ_eq, S.mixedDualToNormDual_apply, toWithLinTop_apply_symm]
        rw [hy_val]
        exact (f.val.le_opNorm _).trans <| (mul_le_mul_of_nonneg_left hy_norm
          (norm_nonneg (f.val : StrongDual 𝕜 X))).trans_eq (mul_comm _ _) }

@[simp, grind =]
theorem strongDualBMixedEquivRange_apply (φ : StrongDualB 𝕜 S.Mixed) :
    (S.strongDualBMixedEquivRange φ : StrongDual 𝕜 X) = S.strongDualBMixedToNormDual φ := by rfl

@[simp, grind =]
theorem strongDualBMixedEquivRange_symm_val
    (f : LinearMap.range S.mixedDualToNormDual.toLinearMap) (x : X) :
    ((toStrongDualB 𝕜 S.Mixed).symm (S.strongDualBMixedEquivRange.symm f))
      (toWithLinTop 𝕜 S.mixedTopology x) = f.val x := by
  have hf := congr_arg Subtype.val (S.strongDualBMixedEquivRange.apply_symm_apply f)
  rw [← S.strongDualBMixedToNormDual_apply, ← S.strongDualBMixedEquivRange_apply]
  exact DFunLike.congr_fun hf x

/-- Topological `𝕜`-linear isomorphism between `StrongDual 𝕜 S.Mixed` and
`LinearMap.range S.mixedDualToNormDual.toLinearMap` with its induced operator-norm topology. -/
def strongDualMixedEquivRange :
    StrongDual 𝕜 S.Mixed ≃L[𝕜] LinearMap.range S.mixedDualToNormDual.toLinearMap :=
  let e : StrongDual 𝕜 S.Mixed ≃ₗ[𝕜] LinearMap.range S.mixedDualToNormDual.toLinearMap :=
    LinearEquiv.ofInjective S.mixedDualToNormDual.toLinearMap S.injective_mixedDualToNormDual
  { e with
    continuous_toFun := S.mixedDualToNormDual.continuous.subtype_mk _
    continuous_invFun := S.isEmbedding_mixedDualToNormDual.continuous_iff.mpr <| by
      have hcomp : S.mixedDualToNormDual ∘ e.symm = Subtype.val := by
        ext f x; exact DFunLike.congr_fun (congr_arg Subtype.val (e.apply_symm_apply f)) x
      simpa [hcomp] using continuous_subtypeVal }

@[simp, grind =]
theorem strongDualMixedEquivRange_apply (φ : StrongDual 𝕜 S.Mixed) :
    (S.strongDualMixedEquivRange φ : StrongDual 𝕜 X) = S.mixedDualToNormDual φ := by rfl

@[simp, grind =]
theorem strongDualMixedEquivRange_symm_val
    (f : LinearMap.range S.mixedDualToNormDual.toLinearMap) (x : X) :
    S.strongDualMixedEquivRange.symm f (toWithLinTop 𝕜 S.mixedTopology x) = f.val x := by
  have hf := congr_arg Subtype.val (S.strongDualMixedEquivRange.apply_symm_apply f)
  rw [← S.mixedDualToNormDual_apply, ← S.strongDualMixedEquivRange_apply]
  exact DFunLike.congr_fun hf x

/-- Topological `𝕜`-linear equivalence identifying the bounded-convergence strong dual
`StrongDual 𝕜 S.Mixed` with `StrongDualB 𝕜 S.Mixed`. -/
def strongDualMixedEquivStrongDualB : StrongDual 𝕜 S.Mixed ≃L[𝕜] StrongDualB 𝕜 S.Mixed :=
  S.strongDualMixedEquivRange.trans S.strongDualBMixedEquivRange.symm

@[simp, grind =]
theorem strongDualMixedEquivStrongDualB_apply (φ : StrongDual 𝕜 S.Mixed) :
    S.strongDualMixedEquivStrongDualB φ = toStrongDualB 𝕜 S.Mixed φ := by
  apply (toStrongDualB 𝕜 S.Mixed).symm.injective
  ext z
  have hz : z = toWithLinTop 𝕜 S.mixedTopology ((toWithLinTop 𝕜 S.mixedTopology).symm z) := rfl
  rw [hz]
  change ((toStrongDualB 𝕜 S.Mixed).symm
    (S.strongDualBMixedEquivRange.symm (S.strongDualMixedEquivRange φ)))
    (toWithLinTop 𝕜 S.mixedTopology ((toWithLinTop 𝕜 S.mixedTopology).symm z)) = _
  rw [S.strongDualBMixedEquivRange_symm_val, S.strongDualMixedEquivRange_apply,
    S.mixedDualToNormDual_apply, toWithLinTop_apply_symm, LinearEquiv.symm_apply_apply]

/-- The strong dual topology `β(S.Mixed', S.Mixed)` on `StrongDualB 𝕜 S.Mixed` equals the
operator-norm topology induced from `StrongDual 𝕜 X`. -/
theorem strongDualB_mixed_topology_eq_induced_norm :
    StrongDualB.instTopologicalSpace 𝕜 S.Mixed =
      TopologicalSpace.induced
        (S.mixedDualToNormDual ∘ (toStrongDualB 𝕜 S.Mixed).symm) inferInstance := by
  have hemb : Topology.IsEmbedding
      (S.mixedDualToNormDual ∘ (toStrongDualB 𝕜 S.Mixed).symm) := by
    have heq : (S.mixedDualToNormDual ∘ (toStrongDualB 𝕜 S.Mixed).symm) =
        Subtype.val ∘ S.strongDualBMixedEquivRange := by
      ext φ x; rfl
    rw [heq]
    exact Topology.IsEmbedding.subtypeVal.comp S.strongDualBMixedEquivRange.toHomeomorph.isEmbedding
  exact hemb.isInducing.eq_induced

/-- The topology of `StrongDual 𝕜 S.Mixed` equals the operator-norm topology induced from
`StrongDual 𝕜 X` via `S.mixedDualToNormDual`. -/
theorem strongDual_mixed_topology_eq_induced_norm :
    (UniformSpace.toTopologicalSpace : TopologicalSpace (StrongDual 𝕜 S.Mixed)) =
      TopologicalSpace.induced S.mixedDualToNormDual inferInstance :=
  S.isEmbedding_mixedDualToNormDual.isInducing.eq_induced

/-- The closed subspace `LinearMap.range S.mixedDualToNormDual.toLinearMap` is complete. -/
theorem completeSpace_range_mixedDualToNormDual :
    CompleteSpace (LinearMap.range S.mixedDualToNormDual.toLinearMap) :=
  S.isClosed_range_mixedDualToNormDual.completeSpace_coe

/-- The strong dual `StrongDual 𝕜 S.Mixed` of a Saks space is complete. -/
theorem completeSpace_strongDual_mixed : CompleteSpace (StrongDual 𝕜 S.Mixed) := by
  have _ : CompleteSpace (LinearMap.range S.mixedDualToNormDual.toLinearMap) :=
    S.completeSpace_range_mixedDualToNormDual
  rw [completeSpace_iff_isComplete_univ]
  intro ℱ hℱ _
  let e := S.strongDualMixedEquivRange
  have he_uc : UniformContinuous e := by
    convert AddMonoidHom.uniformContinuous_of_continuousAt_zero
      e.toLinearMap.toAddMonoidHom e.continuous.continuousAt
    ext; rfl
  obtain ⟨y, _, hy⟩ := @isComplete_univ (LinearMap.range S.mixedDualToNormDual.toLinearMap) _
    S.completeSpace_range_mixedDualToNormDual (Filter.map e ℱ) (hℱ.map he_uc)
    (Filter.le_principal_iff.mpr Filter.univ_mem)
  refine ⟨e.symm y, mem_univ _, ?_⟩
  have hlim : Tendsto id ℱ (𝓝 (e.symm y)) :=
    ((e.symm.continuous.tendsto y).comp hy).congr fun φ ↦ e.symm_apply_apply φ
  simpa only [Tendsto, Filter.map_id] using hlim

end StrongDualNorm

/-! ### 3. Semi-Reflexivity, C-Sequentiality, Mazur Spaces (`X°`), and Barrelled Collapse -/

section SemiReflexiveMazurBarrelled

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] (S : SaksSpace 𝕜 X)

omit [CompleteSpace X] in
private lemma separatingDual_of_t2 [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    {υ : TopologicalSpace X} (hυ : IsHausdorffLCS 𝕜 υ) : SeparatingDual 𝕜 (WithLinTop υ) := by
  have _ : IsTopologicalAddGroup (WithLinTop υ) := hυ.toIsTopologicalAddGroup
  have _ : ContinuousSMul 𝕜 (WithLinTop υ) := hυ.toContinuousSMul
  have _ : ContinuousSMul ℝ (WithLinTop υ) := hυ.toReal.toContinuousSMul
  have _ : T2Space (WithLinTop υ) := hυ.toT2Space
  have _ : LocallyConvexSpace ℝ (WithLinTop υ) :=
    (PolynormableSpace.withSeminorms 𝕜 (WithLinTop υ)).toLocallyConvexSpace
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨fr, hfr⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hx
  exact ⟨fr.extendRCLike, fun h0 ↦ hfr (by
    simpa [StrongDual.extendRCLike_apply] using congr_arg RCLike.re h0)⟩

/-- **Cooper's Semi-Reflexivity Criterion (Mixed Weak Form)**: `S.Mixed` is semi-reflexive iff the
closed unit ball is compact in `WeakSpace 𝕜 S.Mixed`. -/
theorem isSemiReflexive_mixed_iff_weak_compact_closedBall :
    IsSemiReflexive 𝕜 S.Mixed ↔
      IsCompact (toWeakSpace 𝕜 S.Mixed '' (toWithLinTop 𝕜 S.mixedTopology ''
        Metric.closedBall (0 : X) 1)) := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let _ : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  let B₁ : Set S.Mixed := toWithLinTop 𝕜 S.mixedTopology '' Metric.closedBall (0 : X) 1
  constructor
  · intro hSR
    have hcl_cpt := (isSemiReflexive_iff_weakCompact_bounded (𝕜 := 𝕜) (E := S.Mixed)).mp hSR B₁
      (S.isVonNBounded_mixed_iff_isBounded.mpr Metric.isBounded_closedBall)
    have hconv_M : Convex ℝ B₁ := (convex_closedBall (0 : X) 1).linear_image
      ((toWithLinTop 𝕜 S.mixedTopology).toLinearMap.restrictScalars ℝ)
    rwa [← Convex.toWeakSpace_closure 𝕜 hconv_M,
      (S.isClosed_mixed_closedBall_img 1).closure_eq] at hcl_cpt
  · intro hcpt; rw [isSemiReflexive_iff_weakCompact_bounded (𝕜 := 𝕜) (E := S.Mixed)]
    intro B hB
    have hB_norm : Bornology.IsBounded ((toWithLinTop 𝕜 S.mixedTopology).symm '' B) := by
      have h1 : B = toWithLinTop 𝕜 S.mixedTopology ''
          ((toWithLinTop 𝕜 S.mixedTopology).symm '' B) := by simp [Set.image_image]
      rw [h1] at hB; exact S.isVonNBounded_mixed_iff_isBounded.mp hB
    obtain ⟨R, hR⟩ := hB_norm.exists_norm_le
    let R₁ : ℝ := max R 1
    have hR₁_pos : 0 < R₁ := by positivity
    have hsub : B ⊆ (R₁ : 𝕜) • B₁ := fun z hz ↦ by
      refine ⟨(R₁ : 𝕜)⁻¹ • z, ⟨(R₁ : 𝕜)⁻¹ • (toWithLinTop 𝕜 S.mixedTopology).symm z, ?_,
        (toWithLinTop 𝕜 S.mixedTopology).map_smul _ _⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos hR₁_pos, inv_mul_le_one₀ hR₁_pos]
        exact (hR _ (mem_image_of_mem _ hz)).trans (le_max_left R 1)
      · dsimp only
        rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hR₁_pos.ne'), one_smul]
    have hbig_cpt : IsCompact (toWeakSpace 𝕜 S.Mixed '' ((R₁ : 𝕜) • B₁)) := by
      have hcomm : (toWeakSpace 𝕜 S.Mixed ∘ fun x : S.Mixed ↦ (R₁ : 𝕜) • x) =
          (fun w : WeakSpace 𝕜 S.Mixed ↦ (R₁ : 𝕜) • w) ∘ toWeakSpace 𝕜 S.Mixed := by
        ext x; exact (toWeakSpace 𝕜 S.Mixed).map_smul (R₁ : 𝕜) x
      rw [← Set.image_smul (t := B₁), ← Set.image_comp, hcomm, Set.image_comp, Set.image_smul]
      exact hcpt.smul (R₁ : 𝕜)
    have _ : SeparatingDual 𝕜 S.Mixed := separatingDual_of_t2 S.isHausdorffLCS_mixed
    exact hbig_cpt.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono hsub) hbig_cpt.isClosed)

/-- **Cooper's Semi-Reflexivity Criterion (Coarse Weak Form)**: `S.Mixed` is semi-reflexive iff the
closed unit ball is compact in `WeakSpace 𝕜 S.Coarse`. -/
theorem isSemiReflexive_mixed_iff_weakCoarse_compact_closedBall :
    IsSemiReflexive 𝕜 S.Mixed ↔
      IsCompact (toWeakSpace 𝕜 S.Coarse '' (toWithLinTop 𝕜 S.coarseTopology ''
        Metric.closedBall (0 : X) 1)) := by
  classical
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let _ : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  rw [S.isSemiReflexive_mixed_iff_weak_compact_closedBall]
  let B := Metric.closedBall (0 : X) 1
  let B_M : Set (WeakSpace 𝕜 S.Mixed) :=
    toWeakSpace 𝕜 S.Mixed '' (toWithLinTop 𝕜 S.mixedTopology '' B)
  let B_C : Set (WeakSpace 𝕜 S.Coarse) :=
    toWeakSpace 𝕜 S.Coarse '' (toWithLinTop 𝕜 S.coarseTopology '' B)
  let f : WeakSpace 𝕜 S.Mixed → WeakSpace 𝕜 S.Coarse :=
    toWeakSpace 𝕜 S.Coarse ∘ S.mixedToCoarseCLM ∘ (toWeakSpace 𝕜 S.Mixed).symm
  let g : WeakSpace 𝕜 S.Coarse → WeakSpace 𝕜 S.Mixed :=
    toWeakSpace 𝕜 S.Mixed ∘ (toWithLinTop 𝕜 S.mixedTopology).toLinearMap ∘
      (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap ∘ (toWeakSpace 𝕜 S.Coarse).symm
  have hf_cont : Continuous f := WeakBilin.continuous_of_continuous_eval _ fun ψ ↦
    LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing 𝕜 S.Mixed).flip)
      (ψ.comp S.mixedToCoarseCLM)
  have hf_img : f '' B_M = B_C := by ext y; simp [B_M, B_C, f, S.mixedToCoarseCLM_apply]
  have hg_img : g '' B_C = B_M := by ext y; simp [B_M, B_C, g]
  constructor
  · intro hcpt; change IsCompact B_C; rw [← hf_img]; exact hcpt.image hf_cont
  · intro hcpt; change IsCompact B_M; rw [← hg_img]; refine hcpt.image_of_continuousOn ?_
    rw [continuousOn_iff]
    rintro w ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩ T hT hgwT
    let q_M : StrongDual 𝕜 S.Mixed → Seminorm 𝕜 (WeakSpace 𝕜 S.Mixed) :=
      (WeakSpace.pairing 𝕜 S.Mixed).toSeminormFamily
    have hws_M : WithSeminorms q_M :=
      LinearMap.IsWeak.withSeminorms (WeakSpace.pairing 𝕜 S.Mixed)
    obtain ⟨s, ε, hε_pos, hsT⟩ := (hws_M.mem_nhds_iff
      (g (toWeakSpace 𝕜 S.Coarse (toWithLinTop 𝕜 S.coarseTopology x₀))) T).mp
        (hT.mem_nhds hgwT)
    have happrox (φ : StrongDual 𝕜 S.Mixed) : ∃ ψ : StrongDual 𝕜 S.Coarse,
        ‖S.mixedDualToNormDual φ - S.coarseDualToNormDual ψ‖ < ε / 4 := by
      have hmem : S.mixedDualToNormDual φ ∈ closure (Set.range S.coarseDualToNormDual) := by
        rw [← S.range_mixedDualToNormDual_eq_closure]; exact ⟨φ, rfl⟩
      obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 4) (by linarith)
      exact ⟨ψ, by simpa [dist_eq_norm] using hdist⟩
    choose ψ_of hψ_of using happrox
    let s_C : Finset (StrongDual 𝕜 S.Coarse) := s.image ψ_of
    let U : Set (WeakSpace 𝕜 S.Coarse) := ⋂ ψ : s_C,
      {w' : WeakSpace 𝕜 S.Coarse | ‖ψ.val ((toWeakSpace 𝕜 S.Coarse).symm w' -
        toWithLinTop 𝕜 S.coarseTopology x₀)‖ < ε / 2}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun ψ ↦ by
      have heq : {w' : WeakSpace 𝕜 S.Coarse | ‖ψ.val ((toWeakSpace 𝕜 S.Coarse).symm w' -
          toWithLinTop 𝕜 S.coarseTopology x₀)‖ < ε / 2} =
          {w' : WeakSpace 𝕜 S.Coarse | ‖(topDualPairing 𝕜 S.Coarse).flip w' ψ.val -
            ψ.val (toWithLinTop 𝕜 S.coarseTopology x₀)‖ < ε / 2} := by
        ext w'; rw [mem_ofPred_eq, mem_ofPred_eq, map_sub]
        exact iff_of_eq (congr_arg
          (fun z ↦ ‖z - ψ.val (toWithLinTop 𝕜 S.coarseTopology x₀)‖ < ε / 2)
          (show ψ.val ((toWeakSpace 𝕜 S.Coarse).symm w') =
            (topDualPairing 𝕜 S.Coarse).flip w' ψ.val from rfl))
      rw [heq]
      exact isOpen_lt ((LinearMap.IsWeak.continuous_eval
        (WeakBilin.pairing (topDualPairing 𝕜 S.Coarse).flip) ψ.val).sub
        continuous_const).norm continuous_const
    refine ⟨U, hU_open, by simp [U, half_pos hε_pos], ?_⟩
    rintro w' ⟨hw'U, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩
    refine hsT ?_
    change g (toWeakSpace 𝕜 S.Coarse (toWithLinTop 𝕜 S.coarseTopology x)) ∈
      (s.sup q_M).ball (g (toWeakSpace 𝕜 S.Coarse (toWithLinTop 𝕜 S.coarseTopology x₀))) ε
    rw [Seminorm.mem_ball]
    refine Seminorm.finset_sup_apply_lt hε_pos fun φ hφs ↦ ?_
    have hx_norm : ‖x - x₀‖ ≤ 2 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx hx₀
      exact (norm_sub_le x x₀).trans (by linarith)
    have hψ_lt : ‖S.coarseDualToNormDual (ψ_of φ) (x - x₀)‖ < ε / 2 := by
      have hmem := mem_iInter.mp hw'U ⟨ψ_of φ, Finset.mem_image_of_mem _ hφs⟩
      simpa [S.coarseDualToNormDual_apply, map_sub] using hmem
    have hφ_eq : q_M φ
        (g (toWeakSpace 𝕜 S.Coarse (toWithLinTop 𝕜 S.coarseTopology x)) -
          g (toWeakSpace 𝕜 S.Coarse (toWithLinTop 𝕜 S.coarseTopology x₀))) =
        ‖S.mixedDualToNormDual φ (x - x₀)‖ := by
      simp [q_M, g, ← map_sub]
    have hdiff_le : ‖S.mixedDualToNormDual φ (x - x₀) -
        S.coarseDualToNormDual (ψ_of φ) (x - x₀)‖ < ε / 2 := by
      calc ‖S.mixedDualToNormDual φ (x - x₀) - S.coarseDualToNormDual (ψ_of φ) (x - x₀)‖
          ≤ ‖S.mixedDualToNormDual φ - S.coarseDualToNormDual (ψ_of φ)‖ * ‖x - x₀‖ :=
            (S.mixedDualToNormDual φ - S.coarseDualToNormDual (ψ_of φ)).le_opNorm (x - x₀)
        _ ≤ ‖S.mixedDualToNormDual φ - S.coarseDualToNormDual (ψ_of φ)‖ * 2 :=
            mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
        _ < (ε / 4) * 2 := mul_lt_mul_of_pos_right (hψ_of φ) zero_lt_two
        _ = ε / 2 := by ring
    rw [hφ_eq]
    have htri : ‖S.mixedDualToNormDual φ (x - x₀)‖ ≤
        ‖S.coarseDualToNormDual (ψ_of φ) (x - x₀)‖ +
          ‖S.mixedDualToNormDual φ (x - x₀) - S.coarseDualToNormDual (ψ_of φ) (x - x₀)‖ := by
      simpa [add_sub_cancel] using norm_add_le (S.coarseDualToNormDual (ψ_of φ) (x - x₀))
        (S.mixedDualToNormDual φ (x - x₀) - S.coarseDualToNormDual (ψ_of φ) (x - x₀))
    linarith

/-- Compactness of `Metric.closedBall (0 : X) 1` in `S.coarseTopology` implies semi-reflexivity of
`S.Mixed`. -/
theorem isSemiReflexive_mixed_of_isCompact_closedBall_coarse
    (hcpt : @IsCompact X S.coarseTopology (Metric.closedBall (0 : X) 1)) :
    IsSemiReflexive 𝕜 S.Mixed := by
  refine S.isSemiReflexive_mixed_iff_weakCoarse_compact_closedBall.mpr ?_
  have hcpt_C : IsCompact (toWithLinTop 𝕜 S.coarseTopology '' Metric.closedBall (0 : X) 1) := by
    rwa [(toWithLinTop 𝕜 S.coarseTopology).image_eq_preimage_symm]
  exact hcpt_C.image (toWeakSpaceCLM 𝕜 S.Coarse).continuous

/-- **C-Sequentiality on Saks Spaces**: if the `S.coarseTopology`-neighborhood filter of `0`
restricted to `Metric.closedBall (0 : X) 1` is countably generated, then `S.Mixed` is C-sequential.
-/
theorem isCSequential_mixed_of_isCountablyGenerated_nhds_zero_closedBall [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X]
    (hcg : (@nhds (Metric.closedBall (0 : X) 1)
      (TopologicalSpace.induced Subtype.val S.coarseTopology)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩).IsCountablyGenerated) :
    IsCSequential S.Mixed := by
  rw [isCSequential_iff_forall_seminorm 𝕜 S.Mixed]; intro q hq_seq
  let q₀ : Seminorm 𝕜 X := q.comp (toWithLinTop 𝕜 S.mixedTopology).toLinearMap
  have hq₀_cont : @Continuous X ℝ S.mixedTopology _ q₀ := by
    rw [S.continuous_seminorm_mixedTopology_iff_continuousAt_zero_closedBall]
    let B₁ := Metric.closedBall (0 : X) 1
    let z₀ : B₁ := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    change @Tendsto B₁ ℝ (fun x ↦ q₀ x.val)
      (@nhds B₁ (TopologicalSpace.induced Subtype.val S.coarseTopology) z₀) (𝓝 (q₀ z₀.val))
    rw [@Filter.tendsto_iff_seq_tendsto B₁ ℝ _ _ _ hcg]
    intro u hu
    have hu_coarse : Tendsto (fun n ↦ (u n).val) atTop (@nhds X S.coarseTopology 0) := by
      rwa [@nhds_induced X B₁ S.coarseTopology Subtype.val z₀, Filter.tendsto_comap_iff] at hu
    have hu_mixed : Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology (u n).val) atTop
        (𝓝 (0 : S.Mixed)) := S.tendsto_mixedTopology_iff.mpr
      ⟨Metric.isBounded_closedBall.subset (Set.range_subset_iff.mpr fun n ↦
          (u n).property), hu_coarse⟩
    rw [isSeqContinuous_iff_seqContinuous] at hq_seq
    exact (hq_seq hu_mixed).congr fun n ↦ rfl
  exact hq₀_cont

/-- If `S.Coarse` is first-countable, then `S.Mixed` is C-sequential. -/
theorem isCSequential_mixed_of_firstCountable_coarse [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [FirstCountableTopology S.Coarse] : IsCSequential S.Mixed := by
  refine S.isCSequential_mixed_of_isCountablyGenerated_nhds_zero_closedBall ?_
  rw [@nhds_induced X (Metric.closedBall (0 : X) 1) S.coarseTopology Subtype.val
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩]
  let _ : TopologicalSpace X := S.coarseTopology
  have _ : (𝓝 (0 : X)).IsCountablyGenerated :=
    (inferInstance : FirstCountableTopology S.Coarse).nhds_generated_countable 0
  exact Filter.comap.isCountablyGenerated _ _

/-- The subspace `X°` of `StrongDual 𝕜 X` consisting of norm-continuous `𝕜`-linear functionals
that are sequentially `S.coarseTopology`-continuous on norm-bounded sets. -/
def seqContDual : Submodule 𝕜 (StrongDual 𝕜 X) where
  carrier := {f : StrongDual 𝕜 X |
    ∀ u : ℕ → X, Bornology.IsBounded (Set.range u) →
      ∀ x : X, Tendsto u atTop (@nhds X S.coarseTopology x) → Tendsto (f ∘ u) atTop (𝓝 (f x))}
  add_mem' {f g} hf hg u hu x hx := by
    simpa [Function.comp_def] using (hf u hu x hx).add (hg u hu x hx)
  zero_mem' u _ x _ := by simp [Function.comp_def]
  smul_mem' c {f} hf u hu x hx := by
    simpa [Function.comp_def] using (hf u hu x hx).const_smul c

theorem seqContDual_def : (S.seqContDual : Set (StrongDual 𝕜 X)) =
    {f : StrongDual 𝕜 X |
      ∀ u : ℕ → X, Bornology.IsBounded (Set.range u) →
        ∀ x : X, Tendsto u atTop (@nhds X S.coarseTopology x) →
          Tendsto (f ∘ u) atTop (𝓝 (f x))} := by rfl

@[simp, grind =]
theorem mem_seqContDual_iff {f : StrongDual 𝕜 X} :
    f ∈ S.seqContDual ↔
      ∀ u : ℕ → X, Bornology.IsBounded (Set.range u) →
        ∀ x : X, Tendsto u atTop (@nhds X S.coarseTopology x) →
          Tendsto (f ∘ u) atTop (𝓝 (f x)) := by rfl

/-- `f ∈ S.seqContDual` iff `f` is sequentially continuous as a linear functional on `S.Mixed`. -/
theorem mem_seqContDual_iff_isSeqContinuous_mixed {f : StrongDual 𝕜 X} :
    f ∈ S.seqContDual ↔
      IsSeqContinuous (f.toLinearMap.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap) := by
  rw [S.mem_seqContDual_iff, isSeqContinuous_def]
  constructor
  · intro hf u x hu
    obtain ⟨hbdd, hcoarse⟩ := S.tendsto_mixedTopology_iff.mp hu
    exact hf (fun n ↦ (toWithLinTop 𝕜 S.mixedTopology).symm (u n))
      hbdd ((toWithLinTop 𝕜 S.mixedTopology).symm x) hcoarse
  · intro hf u hu x hx
    exact hf (S.tendsto_mixedTopology_iff.mpr ⟨hu, hx⟩)

/-- `f ∈ S.seqContDual` iff `f` sends `S.coarseTopology`-null sequences in the closed unit ball to
`0`. -/
theorem mem_seqContDual_iff_tendsto_zero_closedBall {f : StrongDual 𝕜 X} :
    f ∈ S.seqContDual ↔
      ∀ u : ℕ → X, (∀ n : ℕ, u n ∈ Metric.closedBall (0 : X) 1) →
        Tendsto u atTop (@nhds X S.coarseTopology 0) → Tendsto (f ∘ u) atTop (𝓝 0) := by
  constructor
  · intro hf u hu_ball hu_coarse
    have hbdd : Bornology.IsBounded (Set.range u) :=
      Metric.isBounded_closedBall.subset (Set.range_subset_iff.mpr hu_ball)
    simpa using (S.mem_seqContDual_iff.mp hf) u hbdd 0 hu_coarse
  · intro h0; rw [S.mem_seqContDual_iff]; intro u hu_bdd x hx_coarse
    let w : ℕ → X := fun n ↦ u n - x
    have hw_bdd : Bornology.IsBounded (Set.range w) := by
      obtain ⟨R, hR⟩ := hu_bdd.exists_norm_le
      refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖x‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      linarith [norm_sub_le (u n) x, hR (u n) (mem_range_self n)]
    obtain ⟨R, hR⟩ := hw_bdd.exists_norm_le
    let C : ℝ := max R 1
    have hC_pos : 0 < C := by positivity
    let v : ℕ → X := fun n ↦ ((C : 𝕜)⁻¹) • w n
    have hv_ball (n : ℕ) : v n ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hC_pos, inv_mul_le_one₀ hC_pos]
      exact (hR _ (mem_range_self n)).trans (le_max_left R 1)
    have hv_coarse : Tendsto v atTop (@nhds X S.coarseTopology 0) := by
      let _ : TopologicalSpace X := S.coarseTopology
      have _ : IsTopologicalAddGroup X := S.isHausdorffLCS_coarse.toIsTopologicalAddGroup
      have _ : ContinuousConstSMul 𝕜 X :=
        S.isHausdorffLCS_coarse.toContinuousSMul.continuousConstSMul
      simpa [v, w] using (hx_coarse.sub_const x).const_smul ((C : 𝕜)⁻¹)
    have hfv := (h0 v hv_ball hv_coarse).const_smul (C : 𝕜)
    have hfw_eq : (fun n ↦ f (w n)) = fun n ↦ (C : 𝕜) * (f ∘ v) n := funext fun n ↦ by
      simp [v, map_smul, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (RCLike.ofReal_ne_zero (K := 𝕜).mpr hC_pos.ne')]
    have hfw : Tendsto (fun n ↦ f (w n)) atTop (𝓝 0) := by
      rw [hfw_eq]; simpa using hfv
    simpa [Function.comp_def, w, map_sub] using (tendsto_const_nhds (x := f x)).add hfw

/-- Every `S.Mixed`-continuous dual functional belongs to `S.seqContDual`. -/
theorem range_mixedDualToNormDual_le_seqContDual :
    LinearMap.range S.mixedDualToNormDual.toLinearMap ≤ S.seqContDual := by
  rintro _ ⟨φ, rfl⟩
  rw [S.mem_seqContDual_iff_isSeqContinuous_mixed, isSeqContinuous_def]
  intro u x hu
  simpa [Function.comp_def, S.mixedDualToNormDual_apply] using
    (φ.continuous.tendsto x).comp hu

/-- `S.seqContDual` is operator-norm closed in `StrongDual 𝕜 X`. -/
theorem isClosed_seqContDual : IsClosed (S.seqContDual : Set (StrongDual 𝕜 X)) := by
  rw [← closure_subset_iff_isClosed]; intro f hf
  change f ∈ S.seqContDual
  rw [S.mem_seqContDual_iff_tendsto_zero_closedBall]
  intro u hu_ball hu_coarse
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨g, hg_mem, hdist⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hdist
  have hg_lim := Metric.tendsto_nhds.mp
    ((S.mem_seqContDual_iff_tendsto_zero_closedBall.mp hg_mem) u hu_ball hu_coarse)
    (ε / 2) (half_pos hε)
  filter_upwards [hg_lim] with n hn
  rw [Function.comp_apply, dist_zero_right] at hn ⊢
  have hu_le : ‖u n‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball n
  have hdiff : ‖f (u n) - g (u n)‖ ≤ ε / 2 := by
    calc ‖f (u n) - g (u n)‖ ≤ ‖f - g‖ * ‖u n‖ := (f - g).le_opNorm (u n)
      _ ≤ (ε / 2) * 1 := mul_le_mul hdist.le hu_le (norm_nonneg _) (by positivity)
      _ = ε / 2 := mul_one _
  calc ‖f (u n)‖ ≤ ‖f (u n) - g (u n)‖ + ‖g (u n)‖ := norm_le_norm_sub_add _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiff hn
    _ = ε := add_halves ε

/-- **Cooper–Wilansky Mazur Characterization**: `S.Mixed` is a Mazur space iff every norm-continuous
functional sequentially `τ`-continuous on norm-bounded sets is `S.mixedTopology`-continuous. -/
theorem isMazurSpace_mixed_iff_range_eq_seqContDual :
    IsMazurSpace 𝕜 S.Mixed ↔ LinearMap.range S.mixedDualToNormDual.toLinearMap = S.seqContDual := by
  rw [isMazurSpace_iff]
  constructor
  · intro hmaz
    refine le_antisymm S.range_mixedDualToNormDual_le_seqContDual fun f hf ↦ ?_
    let g : S.Mixed →ₗ[𝕜] 𝕜 := f.toLinearMap.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap
    have hg_cont : Continuous g := hmaz g (S.mem_seqContDual_iff_isSeqContinuous_mixed.mp hf)
    exact ⟨⟨g, hg_cont⟩, by ext x; simp [S.mixedDualToNormDual_apply, g]⟩
  · intro heq g hg_seq
    let f_lin : X →ₗ[𝕜] 𝕜 := g.comp (toWithLinTop 𝕜 S.mixedTopology).toLinearMap
    have hf_cont : Continuous f_lin := continuous_of_isSeqContinuous (by
      rw [isSeqContinuous_def]; intro u x hu
      have hu_mixed : Tendsto (toWithLinTop 𝕜 S.mixedTopology ∘ u) atTop
          (𝓝 (toWithLinTop 𝕜 S.mixedTopology x)) := by
        simpa [Function.comp_def, S.toMixedCLM_apply] using
          (S.toMixedCLM.continuous.tendsto x).comp hu
      rw [isSeqContinuous_def] at hg_seq
      exact hg_seq hu_mixed)
    let f : StrongDual 𝕜 X := ⟨f_lin, hf_cont⟩
    have hf_seq : f ∈ S.seqContDual := S.mem_seqContDual_iff_isSeqContinuous_mixed.mpr (by
      convert hg_seq using 1; ext z; simp [f, f_lin])
    rw [← heq] at hf_seq
    obtain ⟨φ, hφ⟩ := hf_seq
    have hgf : g = φ.toLinearMap := by
      ext z
      have h := DFunLike.congr_fun hφ ((toWithLinTop 𝕜 S.mixedTopology).symm z)
      simpa [f, f_lin, S.mixedDualToNormDual_apply] using h.symm
    exact hgf ▸ φ.continuous

omit [CompleteSpace X] in
private lemma eq_norm_of_barrelled_isClosed_closedBall {υ : TopologicalSpace X}
    [IsTopologicalAddGroup (WithLinTop υ)]
    (hle : UniformSpace.toTopologicalSpace ≤ υ) (hbar : BarrelledSpace 𝕜 (WithLinTop υ))
    (hcl : ∀ r : ℝ, @IsClosed X υ (Metric.closedBall 0 r)) :
    υ = UniformSpace.toTopologicalSpace := by
  refine le_antisymm ?_ hle
  let q : Seminorm 𝕜 (WithLinTop υ) := (normSeminorm 𝕜 X).comp (toWithLinTop 𝕜 υ).symm.toLinearMap
  have hq_lsc : LowerSemicontinuous q := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro r
    have heq : q ⁻¹' Iic r = toWithLinTop 𝕜 υ '' Metric.closedBall (0 : X) r := by
      ext z
      simp only [q, mem_preimage, mem_Iic, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap,
        coe_normSeminorm, mem_image, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun hz ↦ ⟨(toWithLinTop 𝕜 υ).symm z, hz, toWithLinTop_apply_symm _ _ _⟩,
        fun ⟨x, hx, hxz⟩ ↦ by simpa [← hxz] using hx⟩
    rw [heq]; exact ((toWithLinTop 𝕜 υ).image_eq_preimage_symm _).symm ▸ hcl r
  have hq_cont : Continuous q := q.continuous_of_lowerSemicontinuous hq_lsc
  refine (@continuous_id_iff_le X υ UniformSpace.toTopologicalSpace).mp ?_
  rw [@continuous_iff_continuousAt X X υ UniformSpace.toTopologicalSpace]; intro x
  change Tendsto id (@nhds X υ x) (@nhds X UniformSpace.toTopologicalSpace x)
  rw [Metric.tendsto_nhds]; intro ε hε
  have h0_mem : toWithLinTop 𝕜 υ x - toWithLinTop 𝕜 υ x ∈ {z : WithLinTop υ | q z < ε} := by
    rw [mem_ofPred_eq, sub_self, map_zero]; exact hε
  have hshift : (toWithLinTop 𝕜 υ) ⁻¹' {y : WithLinTop υ | q (y - toWithLinTop 𝕜 υ x) < ε} ∈
      @nhds X υ x :=
    (continuous_sub_right (toWithLinTop 𝕜 υ x)).continuousAt.preimage_mem_nhds
      ((isOpen_lt hq_cont continuous_const).mem_nhds h0_mem)
  filter_upwards [hshift] with y hy
  simpa [q, dist_eq_norm] using hy

/-- **Cooper's Barrelled Collapse (Mixed Form)**: if `S.Mixed` is barrelled, then
`S.mixedTopology` equals the Banach norm topology on `X`. -/
theorem mixedTopology_eq_norm_of_barrelledSpace [hbar : BarrelledSpace 𝕜 S.Mixed] :
    S.mixedTopology = UniformSpace.toTopologicalSpace := by
  have _ : IsTopologicalAddGroup (WithLinTop S.mixedTopology) :=
    S.isHausdorffLCS_mixed.toIsTopologicalAddGroup
  exact eq_norm_of_barrelled_isClosed_closedBall S.norm_le_mixed hbar fun r ↦
    S.isNormingSeminormSystem_mixedCanonicalSeminorms.isClosed_closedBall r

/-- **Cooper's Barrelled Collapse (Coarse Form)**: if `S.Coarse` is barrelled, then
`S.coarseTopology` equals the Banach norm topology on `X`. -/
theorem coarseTopology_eq_norm_of_barrelledSpace [hbar : BarrelledSpace 𝕜 S.Coarse] :
    S.coarseTopology = UniformSpace.toTopologicalSpace := by
  have _ : IsTopologicalAddGroup (WithLinTop S.coarseTopology) :=
    S.isHausdorffLCS_coarse.toIsTopologicalAddGroup
  exact eq_norm_of_barrelled_isClosed_closedBall S.norm_le_coarse hbar S.isClosed_closedBall_coarse

end SemiReflexiveMazurBarrelled
end SaksSpace

/-! ### 4. Non-Degenerate `ℓ^∞` Benchmark Witnesses -/

section EllInftyWitness

private def ellCoordLinear (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ[ℝ] ℝ :=
  { toFun := fun f ↦ (f : ℕ → ℝ) n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private lemma ellCoordLinear_apply (n : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) ∞) :
    ellCoordLinear n f = (f : ℕ → ℝ) n := rfl

private def ellCoordSeminorm (n : ℕ) : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  (normSeminorm ℝ ℝ).comp (ellCoordLinear n)

private def ellFinsetSeminorms : Set (Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :=
  Set.range fun s : Finset ℕ ↦ s.sup ellCoordSeminorm

@[instance_reducible]
private def ellPointwiseTop : TopologicalSpace (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  (SeminormFamily.moduleFilterBasis (𝕜 := ℝ)
    (Subtype.val : ellFinsetSeminorms → Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))).topology

private lemma isNormingSeminormSystem_ellFinsetSeminorms :
    IsNormingSeminormSystem ℝ ellPointwiseTop ellFinsetSeminorms := by
  have hws : WithSeminorms (fun p : ellFinsetSeminorms ↦
      p.val.comp (toWithLinTop ℝ ellPointwiseTop).symm.toLinearMap) := WithSeminorms.mk rfl
  have hsys : IsSeminormSystem ℝ ellPointwiseTop ellFinsetSeminorms :=
    isSeminormSystem_iff.mpr ⟨⟨ellCoordSeminorm 0, {0}, by simp⟩, by
      rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
      exact ⟨(s₁ ∪ s₂).sup ellCoordSeminorm, ⟨s₁ ∪ s₂, rfl⟩,
        Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩, hws⟩
  have hle : ∀ p ∈ ellFinsetSeminorms, ∀ f : lp (fun _ : ℕ ↦ ℝ) ∞, p f ≤ ‖f‖ := by
    rintro _ ⟨s, rfl⟩ f
    exact Seminorm.finset_sup_apply_le (norm_nonneg f) fun n _ ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero f n
  refine isNormingSeminormSystem_iff.mpr ⟨hsys, hle, fun f ↦ le_antisymm
    (csSup_le (hsys.nonempty.image _) <| by rintro _ ⟨p, hp, rfl⟩; exact hle p hp f) ?_⟩
  rw [lp.norm_eq_ciSup]
  refine ciSup_le fun n ↦ le_csSup ⟨‖f‖, by rintro _ ⟨p, hp, rfl⟩; exact hle p hp f⟩ ?_
  refine ⟨({n} : Finset ℕ).sup ellCoordSeminorm, ⟨{n}, rfl⟩, ?_⟩
  simp [ellCoordSeminorm]

/-- The canonical Saks space on `ℓ^∞ = lp (fun _ : ℕ ↦ ℝ) ∞` with the `‖·‖_∞` norm and
coordinatewise topology generated by finite coordinate-supremum seminorms. -/
def ellInftyPointwiseSaks : SaksSpace ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  ⟨ellPointwiseTop, isNormingSeminormSystem_ellFinsetSeminorms.isHausdorffLCS,
    isNormingSeminormSystem_ellFinsetSeminorms.norm_le,
    ⟨ellFinsetSeminorms, isNormingSeminormSystem_ellFinsetSeminorms⟩⟩

private lemma isInducing_ellPointwiseTop :
    @Topology.IsInducing (lp (fun _ : ℕ ↦ ℝ) ∞) (ℕ → ℝ)
      ellPointwiseTop Pi.topologicalSpace (fun f n ↦ (f : ℕ → ℝ) n) := by
  let _ : TopologicalSpace (lp (fun _ : ℕ ↦ ℝ) ∞) := ellPointwiseTop
  let φ : lp (fun _ : ℕ ↦ ℝ) ∞ → (ℕ → ℝ) := fun f n ↦ (f : ℕ → ℝ) n
  have hws := isNormingSeminormSystem_ellFinsetSeminorms.isSeminormSystem.withSeminorms
  rw [Topology.isInducing_iff_nhds]; intro f; refine le_antisymm ?_ ?_
  · rw [← Filter.tendsto_iff_comap, tendsto_pi_nhds]; intro i
    rw [Metric.tendsto_nhds]; intro ε hε
    let p₀ : ellFinsetSeminorms := ⟨({i} : Finset ℕ).sup ellCoordSeminorm, ⟨{i}, rfl⟩⟩
    let ball₀ : Set (WithLinTop ellPointwiseTop) :=
      (({p₀} : Finset ellFinsetSeminorms).sup
        (fun p ↦ p.val.comp (toWithLinTop ℝ ellPointwiseTop).symm.toLinearMap)).ball
        (toWithLinTop ℝ ellPointwiseTop f) ε
    have hball : (toWithLinTop ℝ ellPointwiseTop) ⁻¹' ball₀ ∈ @nhds _ ellPointwiseTop f :=
      (hws.mem_nhds_iff (toWithLinTop ℝ ellPointwiseTop f) ball₀).mpr ⟨{p₀}, ε, hε, Subset.rfl⟩
    refine Filter.mem_of_superset hball fun g hg ↦ ?_
    change toWithLinTop ℝ ellPointwiseTop g ∈ ball₀ at hg
    dsimp only [ball₀] at hg
    rw [Seminorm.mem_ball] at hg
    simpa [p₀, φ, ellCoordSeminorm, Real.dist_eq] using hg
  · intro U hU
    obtain ⟨t, r, hr, htr⟩ := (hws.mem_nhds_iff (toWithLinTop ℝ ellPointwiseTop f) U).mp hU
    let S : Finset ℕ := t.biUnion fun p ↦ Classical.choose p.property
    refine Filter.mem_comap.mpr
      ⟨(S : Set ℕ).pi fun i ↦ Metric.ball (φ f i) r, ?_, fun g hg ↦ htr ?_⟩
    · rw [nhds_pi, Filter.mem_pi]
      exact ⟨S, S.finite_toSet, fun i ↦ Metric.ball (φ f i) r,
        fun i ↦ Metric.ball_mem_nhds _ hr, Subset.rfl⟩
    · change toWithLinTop ℝ ellPointwiseTop g ∈ _
      rw [Seminorm.mem_ball]
      refine Seminorm.finset_sup_apply_lt hr fun p hp ↦ ?_
      have hpeq : p.val = (Classical.choose p.property).sup ellCoordSeminorm :=
        (Classical.choose_spec p.property).symm
      have hple : p.val (g - f) ≤ (S.sup ellCoordSeminorm) (g - f) := by
        rw [hpeq]
        exact (Finset.sup_mono (f := ellCoordSeminorm) (Finset.subset_biUnion_of_mem
          (fun q : ellFinsetSeminorms ↦ Classical.choose q.property) hp)) (g - f)
      refine hple.trans_lt (Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_)
      simpa [φ, ellCoordSeminorm, Real.dist_eq] using hg i hi

/-- Non-vacuity, equality `γ_s = γ`, completeness, semi-reflexivity, and C-sequentiality on
`ellInftyPointwiseSaks`. -/
theorem ellInftyPointwiseSaks_witnesses :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) ∞) ∧
      ellInftyPointwiseSaks.submixedTopology = ellInftyPointwiseSaks.mixedTopology ∧
      CompleteSpace ellInftyPointwiseSaks.Mixed ∧
      IsSemiReflexive ℝ ellInftyPointwiseSaks.Mixed ∧
      IsCSequential ellInftyPointwiseSaks.Mixed := by
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) ∞) := lpPointwiseSaks_strict_sandwich.1
  let φ : lp (fun _ : ℕ ↦ ℝ) ∞ → (ℕ → ℝ) := fun f n ↦ (f : ℕ → ℝ) n
  have hcpt : @IsCompact (lp (fun _ : ℕ ↦ ℝ) ∞) ellInftyPointwiseSaks.coarseTopology
      (Metric.closedBall 0 1) := by
    let _ : TopologicalSpace (lp (fun _ : ℕ ↦ ℝ) ∞) := ellPointwiseTop
    have hK_eq : (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) =
        φ ⁻¹' (Set.univ.pi fun _ : ℕ ↦ Set.Icc (-1 : ℝ) 1) := by
      ext f; simp only [Metric.mem_closedBall, dist_zero_right, mem_preimage, Set.mem_pi,
        Set.mem_univ, Set.mem_Icc, true_implies, φ]
      exact ⟨fun hf n ↦ abs_le.mp ((lp.norm_apply_le_norm ENNReal.top_ne_zero f n).trans hf),
        fun hf ↦ by rw [lp.norm_eq_ciSup]; exact ciSup_le fun n ↦ abs_le.mpr (hf n)⟩
    rw [show ellInftyPointwiseSaks.coarseTopology = ellPointwiseTop from rfl,
      isInducing_ellPointwiseTop.isCompact_iff]
    have himg : φ '' (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) =
        Set.univ.pi fun _ : ℕ ↦ Set.Icc (-1 : ℝ) 1 := by
      ext x; simp only [mem_image, hK_eq, mem_preimage]
      refine ⟨fun ⟨f, hf, hfx⟩ ↦ hfx ▸ hf, fun hx ↦ ?_⟩
      exact ⟨⟨x, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact abs_le.mpr (hx n trivial)⟩⟩, hx, rfl⟩
    rw [himg]; exact isCompact_univ_pi fun _ ↦ CompactIccSpace.isCompact_Icc
  have hfc : FirstCountableTopology ellInftyPointwiseSaks.Coarse := by
    have hws_fin : WithSeminorms (fun s : Finset ℕ ↦
        (s.sup ellCoordSeminorm).comp
          (toWithLinTop ℝ ellPointwiseTop).symm.toLinearMap) :=
      isNormingSeminormSystem_ellFinsetSeminorms.isSeminormSystem.withSeminorms.congr
        (fun s ↦ ⟨{⟨s.sup ellCoordSeminorm, ⟨s, rfl⟩⟩}, 1, fun _ ↦ by simp⟩)
        fun p ↦ by rcases p.property with ⟨s, hs⟩; exact ⟨{s}, 1, fun _ ↦ by simp [← hs]⟩
    exact hws_fin.firstCountableTopology
  exact ⟨hnt,
    ellInftyPointwiseSaks.submixedTopology_eq_mixedTopology_of_isCompact_closedBall hcpt,
    ellInftyPointwiseSaks.completeSpace_mixed_of_isCompact_closedBall_coarse hcpt,
    ellInftyPointwiseSaks.isSemiReflexive_mixed_of_isCompact_closedBall_coarse hcpt,
    ellInftyPointwiseSaks.isCSequential_mixed_of_firstCountable_coarse⟩

/-- Dual, Mazur (`X°`), completeness, and non-barrelledness witnesses on `ellInftyPointwiseSaks`:
`ellInftyPointwiseSaks.Mixed` is a Mazur space whose continuous dual matches `seqContDual`, its
strong dual is complete, and `ellInftyPointwiseSaks.Mixed` is not barrelled. -/
theorem ellInftyPointwiseSaks_dual_witnesses :
    IsMazurSpace ℝ ellInftyPointwiseSaks.Mixed ∧
      LinearMap.range ellInftyPointwiseSaks.mixedDualToNormDual.toLinearMap =
        ellInftyPointwiseSaks.seqContDual ∧
      CompleteSpace (StrongDual ℝ ellInftyPointwiseSaks.Mixed) ∧
      ¬ BarrelledSpace ℝ ellInftyPointwiseSaks.Mixed := by
  have hCS : IsCSequential ellInftyPointwiseSaks.Mixed := ellInftyPointwiseSaks_witnesses.2.2.2.2
  have hmaz : IsMazurSpace ℝ ellInftyPointwiseSaks.Mixed := IsCSequential.instIsMazurSpace _ _
  refine ⟨hmaz, ellInftyPointwiseSaks.isMazurSpace_mixed_iff_range_eq_seqContDual.mp hmaz,
    ellInftyPointwiseSaks.completeSpace_strongDual_mixed, fun hbar ↦ ?_⟩
  have heq := @SaksSpace.mixedTopology_eq_norm_of_barrelledSpace ℝ _ (lp (fun _ : ℕ ↦ ℝ) ∞) _ _ _
    ellInftyPointwiseSaks hbar
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun k ↦ lp.single ∞ k (1 : ℝ)
  have he_bdd : Bornology.IsBounded (Set.range e) := isBounded_iff_forall_norm_le.mpr
    ⟨1, by rintro _ ⟨k, rfl⟩; simp [e, lp.norm_single ENNReal.zero_lt_top]⟩
  have he_coarse : Tendsto e atTop (@nhds _ ellInftyPointwiseSaks.coarseTopology 0) := by
    let _ : TopologicalSpace (lp (fun _ : ℕ ↦ ℝ) ∞) := ellPointwiseTop
    rw [show ellInftyPointwiseSaks.coarseTopology = ellPointwiseTop from rfl,
      isInducing_ellPointwiseTop.tendsto_nhds_iff, tendsto_pi_nhds]
    intro n
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨n + 1, fun k hk ↦ ?_⟩)
    simp [e, lp.single_apply, Pi.single_eq_of_ne (Nat.ne_of_gt hk).symm]
  have he_mixed : Tendsto e atTop (@nhds _ ellInftyPointwiseSaks.mixedTopology 0) :=
    ellInftyPointwiseSaks.tendsto_mixedTopology_iff.mpr ⟨he_bdd, he_coarse⟩
  have he_norm : Tendsto e atTop (𝓝 0) := heq ▸ he_mixed
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he_norm (1 / 2) (by norm_num)
  have h1 := hN N le_rfl; rw [dist_zero_right, lp.norm_single ENNReal.zero_lt_top] at h1
  norm_num at h1

end EllInftyWitness

end LocallyConvex
