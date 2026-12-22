module

public import PaperLib.Analysis.Noncompactness.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Operator Hausdorff Measure of Noncompactness and Schauder-Basis Tail Estimates

This module develops the operator Hausdorff measure of noncompactness `χ(L)` for bounded linear
operators `L : E →L[𝕜] F`, its characterization of compact operators, the
Goldenštein–Gohberg–Markus / Banaś–Goebel projection remainder inequalities on Banach spaces with
a Schauder basis, and the exact tail limit formula in `C₀(ℕ, 𝕜)`.

## Main declarations

* `ContinuousLinearMap.hausdorffNoncompactness`: operator Hausdorff measure of noncompactness
  `χ(L) = χ(L '' closedBall 0 1)`, its seminorm, ball/sphere equivalences, image/composition
  submultiplicativity, and linear-isometry invariance.
* Compact operator criteria: vanishing on compact operators, compact-perturbation invariance,
  `ContinuousLinearMap.hausdorffNoncompactness_eq_zero_iff`, and sequential characterization
  `ContinuousLinearMap.isCompactOperator_iff_exists_subseq_tendsto`.
* `NormedSpace.projRemainderSup`: projection remainder supremum `sup_{x ∈ Q} ‖x - P x‖` and
  `NormedSpace.projRemainderSup_image_closedBall_eq_opNorm`.
* `SchauderBasis`: Goldenštein–Gohberg–Markus / Banaś–Goebel two-sided inequalities for bounded
  sets and bounded linear operators.
* `ZeroAtInftyContinuousMap`: exact tail limit formula and monotone convergence in `C₀(ℕ, 𝕜)`,
  together with non-degenerate `[Nontrivial]` witnesses on `ℝ` and `C₀(ℕ, ℝ)`.
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped NNReal Pointwise ZeroAtInfty

private lemma hausdorffNoncompactness_biUnion_le {X ι : Type*} [PseudoMetricSpace X]
    {S : Set ι} (hS : S.Finite) {f : ι → Set X} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ i ∈ S, IsBounded (f i)) (hle : ∀ i ∈ S, Metric.hausdorffNoncompactness (f i) ≤ C) :
    Metric.hausdorffNoncompactness (⋃ i ∈ S, f i) ≤ C := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    simpa only [biUnion_empty, Metric.hausdorffNoncompactness_empty] using hC
  | @insert a s _ hs ih =>
    rw [biUnion_insert, Metric.hausdorffNoncompactness_union (hbdd a (mem_insert a s))
      ((isBounded_biUnion hs).mpr fun i hi ↦ hbdd i (mem_insert_of_mem a hi))]
    exact max_le (hle a (mem_insert a s))
      (ih (fun i hi ↦ hbdd i (mem_insert_of_mem a hi)) (fun i hi ↦ hle i (mem_insert_of_mem a hi)))

namespace ContinuousLinearMap

section Basic

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The operator Hausdorff measure of noncompactness `χ(L)` of a continuous linear map
`L : E →L[𝕜] F`, defined as the Hausdorff measure of noncompactness of `L '' closedBall 0 1`. -/
noncomputable def hausdorffNoncompactness (L : E →L[𝕜] F) : ℝ :=
  Metric.hausdorffNoncompactness (L '' Metric.closedBall (0 : E) 1)

/-- Definitional unfolding of `ContinuousLinearMap.hausdorffNoncompactness`. -/
lemma hausdorffNoncompactness_def (L : E →L[𝕜] F) :
    L.hausdorffNoncompactness = Metric.hausdorffNoncompactness (L '' Metric.closedBall (0 : E) 1) :=
  rfl

/-- The operator Hausdorff measure of noncompactness is always nonnegative. -/
theorem hausdorffNoncompactness_nonneg (L : E →L[𝕜] F) : 0 ≤ L.hausdorffNoncompactness :=
  Metric.hausdorffNoncompactness_nonneg _

/-- The operator Hausdorff measure of noncompactness is bounded above by the operator norm. -/
theorem hausdorffNoncompactness_le_opNorm (L : E →L[𝕜] F) : L.hausdorffNoncompactness ≤ ‖L‖ := by
  have hsub : L '' Metric.closedBall (0 : E) 1 ⊆ Metric.closedBall (0 : F) ‖L‖ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (L.le_opNorm x).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (norm_nonneg L))
  exact (Metric.hausdorffNoncompactness_mono hsub Metric.isBounded_closedBall).trans
    (Metric.hausdorffNoncompactness_closedBall_le 0 (norm_nonneg L))

/-- The zero operator has Hausdorff measure of noncompactness `0`. -/
@[simp, grind =]
theorem hausdorffNoncompactness_zero : (0 : E →L[𝕜] F).hausdorffNoncompactness = 0 :=
  le_antisymm ((hausdorffNoncompactness_le_opNorm 0).trans_eq norm_zero)
    (hausdorffNoncompactness_nonneg 0)

/-- Subadditivity of the operator Hausdorff measure of noncompactness. -/
theorem hausdorffNoncompactness_add_le (L₁ L₂ : E →L[𝕜] F) :
    (L₁ + L₂).hausdorffNoncompactness ≤
      L₁.hausdorffNoncompactness + L₂.hausdorffNoncompactness := by
  have hsub : (L₁ + L₂) '' Metric.closedBall (0 : E) 1 ⊆
      L₁ '' Metric.closedBall (0 : E) 1 + L₂ '' Metric.closedBall (0 : E) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨L₁ x, ⟨x, hx, rfl⟩, L₂ x, ⟨x, hx, rfl⟩, rfl⟩
  have h1 : IsBounded (L₁ '' Metric.closedBall (0 : E) 1) :=
    L₁.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  have h2 : IsBounded (L₂ '' Metric.closedBall (0 : E) 1) :=
    L₂.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  exact (Metric.hausdorffNoncompactness_mono hsub (h1.add h2)).trans
    (Metric.hausdorffNoncompactness_add_le h1 h2)

/-- Positive homogeneity of the operator Hausdorff measure of noncompactness under scalar
multiplication. -/
theorem hausdorffNoncompactness_smul (c : 𝕜) (L : E →L[𝕜] F) :
    (c • L).hausdorffNoncompactness = ‖c‖ * L.hausdorffNoncompactness := by
  have himg : (c • L) '' Metric.closedBall (0 : E) 1 =
      c • (L '' Metric.closedBall (0 : E) 1) := by
    ext y
    simp only [mem_image, smul_apply, mem_smul_set]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨L x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
  rw [hausdorffNoncompactness_def, himg,
    Metric.hausdorffNoncompactness_smul c
      (L.lipschitzWith.isBounded_image Metric.isBounded_closedBall),
    hausdorffNoncompactness_def]

/-- Negation invariance of the operator Hausdorff measure of noncompactness. -/
@[simp, grind =]
theorem hausdorffNoncompactness_neg (L : E →L[𝕜] F) :
    (-L).hausdorffNoncompactness = L.hausdorffNoncompactness := by
  rw [← neg_one_smul 𝕜 L, hausdorffNoncompactness_smul, norm_neg, norm_one, one_mul]

/-- Subadditivity of the operator Hausdorff measure of noncompactness for differences. -/
theorem hausdorffNoncompactness_sub_le (L₁ L₂ : E →L[𝕜] F) :
    (L₁ - L₂).hausdorffNoncompactness ≤
      L₁.hausdorffNoncompactness + L₂.hausdorffNoncompactness := by
  rw [sub_eq_add_neg]
  simpa only [hausdorffNoncompactness_neg] using hausdorffNoncompactness_add_le L₁ (-L₂)

/-- Every compact operator has Hausdorff measure of noncompactness `0`. -/
theorem hausdorffNoncompactness_eq_zero_of_isCompactOperator {L : E →L[𝕜] F}
    (hL : IsCompactOperator L) : L.hausdorffNoncompactness = 0 :=
  Metric.hausdorffNoncompactness_eq_zero_of_totallyBounded
    (hL.totallyBounded_image_closedBall (f := (L : E →ₗ[𝕜] F)) 1)

/-- Compact perturbations do not change the operator Hausdorff measure of noncompactness. -/
theorem hausdorffNoncompactness_add_of_isCompactOperator (L : E →L[𝕜] F) {K : E →L[𝕜] F}
    (hK : IsCompactOperator K) :
    (L + K).hausdorffNoncompactness = L.hausdorffNoncompactness := by
  refine le_antisymm ?_ ?_
  · simpa only [hausdorffNoncompactness_eq_zero_of_isCompactOperator hK, add_zero] using
      hausdorffNoncompactness_add_le L K
  · have hKneg : IsCompactOperator (-K) := by
      simpa only [FunLike.coe_neg] using hK.neg
    have h := hausdorffNoncompactness_add_le (L + K) (-K)
    rw [add_neg_cancel_right, hausdorffNoncompactness_eq_zero_of_isCompactOperator hKneg,
      add_zero] at h
    exact h

/-- Subtracting a compact operator does not change the operator Hausdorff measure of
noncompactness. -/
theorem hausdorffNoncompactness_sub_of_isCompactOperator (L : E →L[𝕜] F) {K : E →L[𝕜] F}
    (hK : IsCompactOperator K) :
    (L - K).hausdorffNoncompactness = L.hausdorffNoncompactness := by
  rw [sub_eq_add_neg]
  exact hausdorffNoncompactness_add_of_isCompactOperator L (by
    simpa only [FunLike.coe_neg] using hK.neg)

/-- For a continuous linear map into a complete space, vanishing of the operator Hausdorff measure
of noncompactness is equivalent to compactness. -/
theorem hausdorffNoncompactness_eq_zero_iff [CompleteSpace F] (L : E →L[𝕜] F) :
    L.hausdorffNoncompactness = 0 ↔ IsCompactOperator L := by
  rw [hausdorffNoncompactness_def,
    Metric.hausdorffNoncompactness_eq_zero_iff
      (L.lipschitzWith.isBounded_image Metric.isBounded_closedBall)]
  exact (isCompactOperator_iff_totallyBounded_image_closedBall (L : E →ₗ[𝕜] F) zero_lt_one).symm

/-- Composition on the right with a linear isometry equivalence preserves the operator Hausdorff
measure of noncompactness. -/
theorem hausdorffNoncompactness_comp_linearIsometryEquiv_right {E' : Type*}
    [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] (L : E →L[𝕜] F) (e : E' ≃ₗᵢ[𝕜] E) :
    (L.comp e.toLinearIsometry.toContinuousLinearMap).hausdorffNoncompactness =
      L.hausdorffNoncompactness := by
  have hball : e '' Metric.closedBall (0 : E') 1 = Metric.closedBall (0 : E) 1 := by
    ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      simpa only [mem_closedBall_zero_iff, e.norm_map] using hx'
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      simpa only [mem_closedBall_zero_iff, e.symm.norm_map] using hx
  have himg : (L.comp e.toLinearIsometry.toContinuousLinearMap) '' Metric.closedBall (0 : E') 1 =
      L '' (e '' Metric.closedBall (0 : E') 1) := by
    rw [← Set.image_comp]
    rfl
  rw [hausdorffNoncompactness_def, hausdorffNoncompactness_def, himg, hball]

/-- Composition on the left with a linear isometry equivalence preserves the operator Hausdorff
measure of noncompactness. -/
theorem hausdorffNoncompactness_comp_linearIsometryEquiv_left {F' : Type*}
    [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F'] (e : F ≃ₗᵢ[𝕜] F') (L : E →L[𝕜] F) :
    (e.toLinearIsometry.toContinuousLinearMap.comp L).hausdorffNoncompactness =
      L.hausdorffNoncompactness := by
  rw [hausdorffNoncompactness_def, hausdorffNoncompactness_def,
    show (e.toLinearIsometry.toContinuousLinearMap.comp L) '' Metric.closedBall (0 : E) 1 =
      e.toIsometryEquiv '' (L '' Metric.closedBall (0 : E) 1) by
      ext y; simp [Set.mem_image]]
  exact e.toIsometryEquiv.hausdorffNoncompactness_image _

end Basic

section SequentialCompact

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Sequential characterization of compact continuous linear operators into a normed space: `L` is
compact if and only if the image of every bounded sequence has a convergent subsequence. -/
theorem isCompactOperator_iff_exists_subseq_tendsto (L : E →L[𝕜] F) :
    IsCompactOperator L ↔
      ∀ u : ℕ → E, IsBounded (range u) →
        ∃ (y : F) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k ↦ L (u (φ k))) atTop (𝓝 y) := by
  constructor
  · intro hL u hu
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hu
    exact hL.exists_subseq_tendsto (K := (L : E →ₗ[𝕜] F)) fun n ↦ hR (u n) (mem_range_self n)
  · intro hseq
    rw [show IsCompactOperator L ↔ IsCompactOperator (L : E →ₗ[𝕜] F) from Iff.rfl,
      isCompactOperator_iff_isCompact_closure_image_closedBall (L : E →ₗ[𝕜] F) zero_lt_one,
      isCompact_iff_isSeqCompact]
    intro w hw
    have hex : ∀ n : ℕ, ∃ x ∈ Metric.closedBall (0 : E) 1,
        dist (w n) (L x) < (1 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨y, ⟨x, hx, rfl⟩, hxy⟩ := Metric.mem_closure_iff.mp (hw n) ((1 : ℝ) / ((n : ℝ) + 1))
        (by positivity)
      exact ⟨x, hx, hxy⟩
    choose u hu_ball hu_dist using hex
    have hu_bdd : IsBounded (range u) := Metric.isBounded_closedBall.subset <| by
      rintro _ ⟨n, rfl⟩
      exact hu_ball n
    obtain ⟨y, φ, hφ, hφ_lim⟩ := hseq u hu_bdd
    have hdist_zero : Tendsto (fun k ↦ dist (w (φ k)) (L (u (φ k)))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hu_dist (φ k)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    have hw_lim : Tendsto (w ∘ φ) atTop (𝓝 y) := by
      rw [Metric.tendsto_nhds] at hφ_lim hdist_zero ⊢
      intro ε hε
      filter_upwards [hdist_zero (ε / 2) (half_pos hε),
        hφ_lim (ε / 2) (half_pos hε)] with k hk1 hk2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk1
      exact (dist_triangle (w (φ k)) (L (u (φ k))) y).trans_lt (by linarith)
    exact ⟨y, isClosed_closure.mem_of_tendsto hw_lim (Eventually.of_forall fun k ↦ hw (φ k)),
      φ, hφ, hw_lim⟩

end SequentialCompact

section RCLike

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The operator Hausdorff measure of noncompactness coincides with the Hausdorff measure of
noncompactness of the image of the open unit ball. -/
theorem hausdorffNoncompactness_eq_ball (L : E →L[𝕜] F) :
    L.hausdorffNoncompactness = Metric.hausdorffNoncompactness (L '' Metric.ball (0 : E) 1) := by
  have : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  refine le_antisymm ?_ ?_
  · have hsub : L '' Metric.closedBall (0 : E) 1 ⊆ closure (L '' Metric.ball (0 : E) 1) := by
      rw [← closure_ball (0 : E) one_ne_zero]
      exact image_closure_subset_closure_image L.continuous
    have hbdd : IsBounded (L '' Metric.ball (0 : E) 1) :=
      L.lipschitzWith.isBounded_image Metric.isBounded_ball
    exact (Metric.hausdorffNoncompactness_mono hsub hbdd.closure).trans_eq
      (Metric.hausdorffNoncompactness_closure hbdd)
  · exact Metric.hausdorffNoncompactness_mono
      (image_mono Metric.ball_subset_closedBall)
      (L.lipschitzWith.isBounded_image Metric.isBounded_closedBall)

/-- Image bound: for any bounded set `Q ⊆ E`, `χ(L '' Q) ≤ χ(L) * χ(Q)`. -/
theorem hausdorffNoncompactness_image_le (L : E →L[𝕜] F) {Q : Set E} (hQ : IsBounded Q) :
    Metric.hausdorffNoncompactness (L '' Q) ≤
      L.hausdorffNoncompactness * Metric.hausdorffNoncompactness Q := by
  have hL0 := L.hausdorffNoncompactness_nonneg
  have hbddB : IsBounded (L '' Metric.closedBall (0 : E) 1) :=
    L.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  have hstep : ∀ ε : ℝ, Metric.hausdorffNoncompactness Q < ε →
      Metric.hausdorffNoncompactness (L '' Q) ≤ L.hausdorffNoncompactness * ε := by
    intro ε hε_gt
    have hε_pos : 0 < ε := (Metric.hausdorffNoncompactness_nonneg Q).trans_lt hε_gt
    obtain ⟨S, hS_fin, hS_net⟩ := Metric.hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ hε_gt
    have hε_ne : (ε : 𝕜) ≠ 0 := by exact_mod_cast hε_pos.ne'
    have hsub : L '' Q ⊆ ⋃ s ∈ S, (L s +ᵥ ((ε : 𝕜) • (L '' Metric.closedBall (0 : E) 1))) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hxs⟩ := hS_net x hx
      refine mem_iUnion₂.mpr ⟨s, hs, (ε : 𝕜) • L ((ε : 𝕜)⁻¹ • (x - s)),
        ⟨L ((ε : 𝕜)⁻¹ • (x - s)), ⟨(ε : 𝕜)⁻¹ • (x - s), ?_, rfl⟩, rfl⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hε_pos]
        rw [dist_eq_norm] at hxs
        exact (inv_mul_le_iff₀ hε_pos).mpr (by simpa only [mul_one] using hxs.le)
      · dsimp only
        rw [vadd_eq_add, ← map_smul, smul_inv_smul₀ hε_ne, map_sub, add_sub_cancel]
    have hbdd_piece : ∀ s ∈ S,
        IsBounded (L s +ᵥ ((ε : 𝕜) • (L '' Metric.closedBall (0 : E) 1))) := fun s _ ↦ by
      have hf : LipschitzWith ‖(ε : 𝕜)‖₊ (fun y : F ↦ (ε : 𝕜) • y) :=
        LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
      have hv : LipschitzWith 1 (fun y : F ↦ L s +ᵥ y) :=
        LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by simp [dist_add_left]
      simpa only [Set.image_vadd, Set.image_smul] using
        hv.isBounded_image (hf.isBounded_image hbddB)
    have hchi_piece : ∀ s ∈ S,
        Metric.hausdorffNoncompactness (L s +ᵥ ((ε : 𝕜) • (L '' Metric.closedBall (0 : E) 1))) ≤
          L.hausdorffNoncompactness * ε := fun s _ ↦ by
      rw [Metric.hausdorffNoncompactness_vadd, Metric.hausdorffNoncompactness_smul (ε : 𝕜) hbddB,
        RCLike.norm_ofReal, abs_of_pos hε_pos, mul_comm, hausdorffNoncompactness_def]
    exact (Metric.hausdorffNoncompactness_mono hsub
        ((isBounded_biUnion hS_fin).mpr hbdd_piece)).trans
      (hausdorffNoncompactness_biUnion_le hS_fin (mul_nonneg hL0 hε_pos.le) hbdd_piece hchi_piece)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases hL0.eq_or_lt with h0 | hpos
  · have h := hstep (Metric.hausdorffNoncompactness Q + 1) (by linarith)
    rw [← h0, zero_mul] at h ⊢; linarith
  · have h := hstep (Metric.hausdorffNoncompactness Q + δ / L.hausdorffNoncompactness)
      (by linarith [div_pos hδ hpos])
    exact h.trans_eq (by field_simp [hpos.ne'])

/-- Submultiplicativity of the operator Hausdorff measure of noncompactness under composition. -/
theorem hausdorffNoncompactness_comp_le (M : F →L[𝕜] G) (L : E →L[𝕜] F) :
    (M.comp L).hausdorffNoncompactness ≤ M.hausdorffNoncompactness * L.hausdorffNoncompactness := by
  rw [hausdorffNoncompactness_def,
    show (M.comp L) '' Metric.closedBall (0 : E) 1 = M '' (L '' Metric.closedBall (0 : E) 1) by
      rw [← Set.image_comp]; rfl]
  exact M.hausdorffNoncompactness_image_le
    (L.lipschitzWith.isBounded_image Metric.isBounded_closedBall)

end RCLike

section SphereEquiv

private lemma closedBall_zero_one_subset_convexHull_sphere {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    Metric.closedBall (0 : E) 1 ⊆ convexHull ℝ (Metric.sphere (0 : E) 1) := by
  have unit_mem : ∀ {z : E}, z ≠ 0 →
      (‖z‖⁻¹ : ℝ) • z ∈ Metric.sphere (0 : E) 1 ∧ -((‖z‖⁻¹ : ℝ) • z) ∈ Metric.sphere (0 : E) 1 := by
    intro z hz
    have h1 : (‖z‖⁻¹ : ℝ) • z ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    exact ⟨h1, by simpa only [mem_sphere_zero_iff_norm, norm_neg] using h1⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  rcases eq_or_ne x 0 with rfl | hx_ne
  · obtain ⟨hu, hnu⟩ := unit_mem hv
    simpa only [smul_neg, add_neg_cancel] using
      convex_convexHull ℝ _ (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hnu)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  · obtain ⟨hw, hnw⟩ := unit_mem hx_ne
    have hcomb : x = ((1 + ‖x‖) / 2 : ℝ) • ((‖x‖⁻¹ : ℝ) • x) +
        ((1 - ‖x‖) / 2 : ℝ) • (-((‖x‖⁻¹ : ℝ) • x)) := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul,
        show (1 + ‖x‖) / 2 - (1 - ‖x‖) / 2 = ‖x‖ by ring, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx_ne), one_smul]
    rw [hcomb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hw) (subset_convexHull ℝ _ hnw)
      (by linarith [norm_nonneg x]) (by linarith) (by ring)

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The operator Hausdorff measure of noncompactness coincides with the Hausdorff measure of
noncompactness of the image of the unit sphere. -/
theorem hausdorffNoncompactness_eq_sphere (L : E →L[𝕜] F) :
    L.hausdorffNoncompactness = Metric.hausdorffNoncompactness (L '' Metric.sphere (0 : E) 1) := by
  by_cases hnt : Nontrivial E
  · let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
    let f : E →ₗ[ℝ] F :=
      { toFun := L
        map_add' := map_add L
        map_smul' := fun r x ↦ map_smul L (algebraMap ℝ 𝕜 r) x }
    refine le_antisymm ?_ ?_
    · have hsub : L '' Metric.closedBall (0 : E) 1 ⊆
          convexHull ℝ (L '' Metric.sphere (0 : E) 1) :=
        (image_mono (closedBall_zero_one_subset_convexHull_sphere (E := E))).trans
          (f.image_convexHull (Metric.sphere (0 : E) 1)).subset
      have hbdd : IsBounded (L '' Metric.sphere (0 : E) 1) :=
        L.lipschitzWith.isBounded_image Metric.isBounded_sphere
      exact (Metric.hausdorffNoncompactness_mono hsub (isBounded_convexHull.mpr hbdd)).trans_eq
        (Metric.hausdorffNoncompactness_convexHull hbdd)
    · exact Metric.hausdorffNoncompactness_mono
        (image_mono Metric.sphere_subset_closedBall)
        (L.lipschitzWith.isBounded_image Metric.isBounded_closedBall)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hball : L '' Metric.closedBall (0 : E) 1 = {0} := by
      ext y
      simp only [mem_image, mem_closedBall_zero_iff, mem_singleton_iff]
      exact ⟨fun ⟨x, _, h⟩ ↦ by rw [← h, Subsingleton.elim x 0, map_zero],
        fun h ↦ ⟨0, by simp, by rw [h, map_zero]⟩⟩
    have hsphere : Metric.sphere (0 : E) 1 = ∅ := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [hausdorffNoncompactness_def, hball, hsphere, image_empty,
      Metric.hausdorffNoncompactness_singleton, Metric.hausdorffNoncompactness_empty]

end SphereEquiv

end ContinuousLinearMap

namespace NormedSpace

section ProjRemainderSup

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- The supremum of the projection remainder `‖x - P x‖` over a set `Q`. -/
noncomputable def projRemainderSup (P : E →L[𝕜] E) (Q : Set E) : ℝ :=
  sSup ((fun x ↦ ‖x - P x‖) '' Q)

/-- Definitional unfolding of `NormedSpace.projRemainderSup`. -/
lemma projRemainderSup_def (P : E →L[𝕜] E) (Q : Set E) :
    projRemainderSup P Q = sSup ((fun x ↦ ‖x - P x‖) '' Q) :=
  rfl

/-- The projection remainder supremum is always nonnegative. -/
theorem projRemainderSup_nonneg (P : E →L[𝕜] E) (Q : Set E) : 0 ≤ projRemainderSup P Q :=
  Real.sSup_nonneg <| by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _

/-- The projection remainder supremum over the empty set is `0`. -/
@[simp, grind =]
theorem projRemainderSup_empty (P : E →L[𝕜] E) : projRemainderSup P (∅ : Set E) = 0 := by
  simp [projRemainderSup]

/-- Upper bound for `NormedSpace.projRemainderSup` from a uniform pointwise bound. -/
theorem projRemainderSup_le (P : E →L[𝕜] E) {Q : Set E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Q, ‖x - P x‖ ≤ C) : projRemainderSup P Q ≤ C :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hC

end ProjRemainderSup

section ProjRemainderSupNormed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On any bounded set, the set of projection remainders is bounded above. -/
theorem bddAbove_projRemainderSup (P : E →L[𝕜] E) {Q : Set E} (hQ : IsBounded Q) :
    BddAbove ((fun x ↦ ‖x - P x‖) '' Q) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hQ
  refine ⟨‖ContinuousLinearMap.id 𝕜 E - P‖ * max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc
    ‖x - P x‖ = ‖(ContinuousLinearMap.id 𝕜 E - P) x‖ := rfl
    _ ≤ ‖ContinuousLinearMap.id 𝕜 E - P‖ * ‖x‖ := (ContinuousLinearMap.id 𝕜 E - P).le_opNorm x
    _ ≤ ‖ContinuousLinearMap.id 𝕜 E - P‖ * max R 0 :=
      mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left R 0)) (norm_nonneg _)

/-- Every point of a bounded set has remainder bounded by `NormedSpace.projRemainderSup`. -/
theorem le_projRemainderSup (P : E →L[𝕜] E) {Q : Set E} (hQ : IsBounded Q) {x : E} (hx : x ∈ Q) :
    ‖x - P x‖ ≤ projRemainderSup P Q :=
  le_csSup (bddAbove_projRemainderSup P hQ) ⟨x, hx, rfl⟩

/-- Monotonicity of `NormedSpace.projRemainderSup` on bounded sets. -/
theorem projRemainderSup_mono (P : E →L[𝕜] E) {Q₁ Q₂ : Set E} (hsub : Q₁ ⊆ Q₂)
    (hQ₂ : IsBounded Q₂) : projRemainderSup P Q₁ ≤ projRemainderSup P Q₂ := by
  rcases Q₁.eq_empty_or_nonempty with rfl | hne
  · rw [projRemainderSup_empty]
    exact projRemainderSup_nonneg P Q₂
  · exact csSup_le_csSup (bddAbove_projRemainderSup P hQ₂) (hne.image _) (image_mono hsub)

end ProjRemainderSupNormed

section ProjRemainderSupOpNorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On the image of the closed unit ball under `L : E →L[𝕜] F`, the projection remainder supremum
equals the operator norm `‖(I - P) ∘ L‖`. -/
theorem projRemainderSup_image_closedBall_eq_opNorm (P : F →L[𝕜] F) (L : E →L[𝕜] F) :
    projRemainderSup P (L '' Metric.closedBall (0 : E) 1) =
      ‖(ContinuousLinearMap.id 𝕜 F - P).comp L‖ := by
  refine le_antisymm ?_ ?_
  · refine projRemainderSup_le P (norm_nonneg _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    exact (((ContinuousLinearMap.id 𝕜 F - P).comp L).le_opNorm x).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (projRemainderSup_nonneg _ _) fun x ↦ ?_
    have hbdd := L.lipschitzWith.isBounded_image
      (Metric.isBounded_closedBall (x := (0 : E)) (r := 1))
    rcases (norm_nonneg x).eq_or_lt with hx0 | hx_pos
    · simpa only [← hx0, mul_zero] using ((ContinuousLinearMap.id 𝕜 F - P).comp L).le_opNorm x
    · let y : E := (‖x‖⁻¹ : 𝕜) • x
      have hy_mem : y ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
      have hy_le := le_projRemainderSup P hbdd ⟨y, hy_mem, rfl⟩
      have hne : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast hx_pos.ne'
      have hscale : ((ContinuousLinearMap.id 𝕜 F - P).comp L) x =
          (‖x‖ : 𝕜) • ((ContinuousLinearMap.id 𝕜 F - P).comp L) y := by
        rw [← map_smul, show (‖x‖ : 𝕜) • y = x by
          dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hne, one_smul]]
      rw [hscale, norm_smul, RCLike.norm_ofReal, abs_of_pos hx_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hy_le hx_pos.le

end ProjRemainderSupOpNorm

end NormedSpace

namespace SchauderBasis

section UpperBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (b : SchauderBasis 𝕜 E)

/-- The sequence `n ↦ ‖I - P_n‖` is cobounded above along `atTop`. -/
theorem isCoboundedUnder_norm_id_sub_proj :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖) :=
  isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _

/-- The sequence `n ↦ projRemainderSup (b.proj n) Q` is cobounded above along `atTop`. -/
theorem isCoboundedUnder_projRemainderSup (Q : Set E) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) :=
  isCoboundedUnder_le_of_le atTop fun n ↦ NormedSpace.projRemainderSup_nonneg (b.proj n) Q

/-- The range of `n ↦ projRemainderSup (b.proj n) Q` is bounded below by `0`. -/
theorem bddBelow_range_projRemainderSup (Q : Set E) :
    BddBelow (range fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact NormedSpace.projRemainderSup_nonneg (b.proj n) Q⟩

private lemma isCompactOperator_proj (n : ℕ) : IsCompactOperator (b.proj n) := by
  classical
  have : ProperSpace 𝕜 := FiniteDimensional.proper_real 𝕜
  have hfg : ((b.proj n : E →ₗ[𝕜] E)).HasFiniteRange := by
    change (b.proj n).toLinearMap.range.FG
    rw [b.range_proj_eq_span n]; exact ⟨(Finset.range n).image b, by simp⟩
  exact hfg.isCompactOperator

/-- For every `n`, the Hausdorff measure of noncompactness of a bounded set `Q` is bounded above by
the `n`-th Schauder projection remainder supremum. -/
theorem hausdorffNoncompactness_le_projRemainderSup {Q : Set E} (hQ : IsBounded Q) (n : ℕ) :
    Metric.hausdorffNoncompactness Q ≤ NormedSpace.projRemainderSup (b.proj n) Q := by
  have hsub : Q ⊆ b.proj n '' Q + (ContinuousLinearMap.id 𝕜 E - b.proj n) '' Q := fun x hx ↦
    ⟨b.proj n x, ⟨x, hx, rfl⟩, x - b.proj n x, ⟨x, hx, rfl⟩, add_sub_cancel _ _⟩
  have hb1 := (b.proj n).lipschitzWith.isBounded_image hQ
  have hb2 := (ContinuousLinearMap.id 𝕜 E - b.proj n).lipschitzWith.isBounded_image hQ
  have hchi1 : Metric.hausdorffNoncompactness (b.proj n '' Q) = 0 := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hQ
    exact Metric.hausdorffNoncompactness_eq_zero_of_totallyBounded
      (((b.isCompactOperator_proj n).totallyBounded_image_closedBall
        (f := (b.proj n : E →ₗ[𝕜] E)) R).subset
          (image_mono fun x hx ↦ mem_closedBall_zero_iff.mpr (hR x hx)))
  have hball : (ContinuousLinearMap.id 𝕜 E - b.proj n) '' Q ⊆
      Metric.closedBall (0 : E) (NormedSpace.projRemainderSup (b.proj n) Q) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.mpr (NormedSpace.le_projRemainderSup (b.proj n) hQ hx)
  have hchi2 : Metric.hausdorffNoncompactness ((ContinuousLinearMap.id 𝕜 E - b.proj n) '' Q) ≤
      NormedSpace.projRemainderSup (b.proj n) Q :=
    (Metric.hausdorffNoncompactness_mono hball Metric.isBounded_closedBall).trans
      (Metric.hausdorffNoncompactness_closedBall_le 0 (NormedSpace.projRemainderSup_nonneg _ _))
  have hmono := (Metric.hausdorffNoncompactness_mono hsub (hb1.add hb2)).trans
    (Metric.hausdorffNoncompactness_add_le hb1 hb2)
  linarith

/-- Upper bound by the infimum of the Schauder projection remainder suprema. -/
theorem hausdorffNoncompactness_le_sInf_projRemainderSup {Q : Set E} (hQ : IsBounded Q) :
    Metric.hausdorffNoncompactness Q ≤
      sInf (range fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) :=
  le_csInf (range_nonempty _) <| by
    rintro _ ⟨n, rfl⟩; exact b.hausdorffNoncompactness_le_projRemainderSup hQ n

end UpperBounds

section GGMInequalities

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (b : SchauderBasis 𝕜 E)

/-- In a Banach space with a Schauder basis, the complementary projection norms `‖I - P_n‖` are
uniformly bounded. -/
theorem exists_norm_id_sub_proj_le :
    ∃ C : ℝ, ∀ n : ℕ, ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖ ≤ C := by
  obtain ⟨C, hC⟩ := b.exists_norm_proj_le
  exact ⟨1 + C, fun n ↦ (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hC n))⟩

/-- The sequence `n ↦ ‖I - P_n‖` is bounded above along `atTop`. -/
theorem isBoundedUnder_norm_id_sub_proj :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖) := by
  obtain ⟨C, hC⟩ := b.exists_norm_id_sub_proj_le
  exact ⟨C, eventually_map.mpr (Eventually.of_forall hC)⟩

/-- For a bounded set `Q`, the sequence `n ↦ projRemainderSup (b.proj n) Q` is bounded above along
`atTop`. -/
theorem isBoundedUnder_projRemainderSup {Q : Set E} (hQ : IsBounded Q) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) := by
  obtain ⟨C, hC⟩ := b.exists_norm_id_sub_proj_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hQ
  refine ⟨C * max R 0, eventually_map.mpr (Eventually.of_forall fun n ↦
    NormedSpace.projRemainderSup_le (b.proj n) (mul_nonneg hC0 (le_max_right R 0)) fun x hx ↦
      ((ContinuousLinearMap.id 𝕜 E - b.proj n).le_opNorm x).trans
        (mul_le_mul (hC n) ((hR x hx).trans (le_max_left R 0)) (norm_nonneg x) hC0))⟩

/-- The infimum of the Schauder projection remainder suprema is at most their `limsup`. -/
theorem sInf_projRemainderSup_le_limsup {Q : Set E} (hQ : IsBounded Q) :
    sInf (range fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) ≤
      limsup (fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) atTop :=
  le_limsup_of_frequently_le
    (Eventually.of_forall fun n ↦
      csInf_le (b.bddBelow_range_projRemainderSup Q) (mem_range_self n)).frequently
    (b.isBoundedUnder_projRemainderSup hQ)

/-- Upper bound by the `limsup` of the Schauder projection remainder suprema. -/
theorem hausdorffNoncompactness_le_limsup_projRemainderSup {Q : Set E} (hQ : IsBounded Q) :
    Metric.hausdorffNoncompactness Q ≤
      limsup (fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) atTop :=
  (b.hausdorffNoncompactness_le_sInf_projRemainderSup hQ).trans
    (b.sInf_projRemainderSup_le_limsup hQ)

/-- **Goldenštein–Gohberg–Markus / Banaś–Goebel lower bound**: on a Banach space with a Schauder
basis `b`, `limsup_n sup_{x ∈ Q} ‖x - P_n x‖ ≤ (limsup_n ‖I - P_n‖) * χ(Q)`. -/
theorem limsup_projRemainderSup_le_mul_hausdorffNoncompactness {Q : Set E} (hQ : IsBounded Q) :
    limsup (fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) atTop ≤
      limsup (fun n ↦ ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖) atTop *
        Metric.hausdorffNoncompactness Q := by
  let a := limsup (fun n ↦ ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖) atTop
  have ha0 : 0 ≤ a :=
    le_limsup_of_frequently_le (Eventually.of_forall fun _ ↦ norm_nonneg _).frequently
      b.isBoundedUnder_norm_id_sub_proj
  have hstep : ∀ ε : ℝ, Metric.hausdorffNoncompactness Q < ε →
      limsup (fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) atTop ≤ a * ε := by
    intro ε hε_gt
    have hε_pos : 0 < ε := (Metric.hausdorffNoncompactness_nonneg Q).trans_lt hε_gt
    obtain ⟨S, hS_fin, hS_net⟩ := Metric.hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ hε_gt
    have hdelta : ∀ δ : ℝ, 0 < δ →
        limsup (fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) atTop ≤ (a + δ) * ε + δ := by
      intro δ hδ
      have hnet_ev : ∀ᶠ n in atTop, ∀ s ∈ S, ‖s - b.proj n s‖ < δ := by
        refine (Filter.eventually_all_finite hS_fin).mpr fun s _ ↦ ?_
        have hlim : Tendsto (fun n ↦ ‖s - b.proj n s‖) atTop (𝓝 0) := by
          simpa only [sub_self, norm_zero] using
            ((tendsto_const_nhds (x := s)).sub (b.tendsto_proj s)).norm
        exact (Metric.tendsto_nhds.mp hlim δ hδ).mono fun n hn ↦ by
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hn
      have ha_ev := eventually_lt_of_limsup_lt (lt_add_of_pos_right a hδ)
        b.isBoundedUnder_norm_id_sub_proj
      refine limsup_le_of_le (b.isCoboundedUnder_projRemainderSup Q) ?_
      filter_upwards [hnet_ev, ha_ev] with n hnS hna
      refine NormedSpace.projRemainderSup_le (b.proj n) (by positivity) fun x hx ↦ ?_
      obtain ⟨s, hs, hxs⟩ := hS_net x hx
      rw [dist_eq_norm] at hxs
      have hdecomp : x - b.proj n x =
          (ContinuousLinearMap.id 𝕜 E - b.proj n) (x - s) + (s - b.proj n s) := by
        simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]; abel
      have h1 : ‖(ContinuousLinearMap.id 𝕜 E - b.proj n) (x - s)‖ ≤ (a + δ) * ε :=
        ((ContinuousLinearMap.id 𝕜 E - b.proj n).le_opNorm (x - s)).trans
          (mul_le_mul hna.le hxs.le (norm_nonneg _) (by linarith))
      exact (hdecomp ▸ norm_add_le _ _).trans (by linarith [hnS s hs])
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hε1 : 0 < ε + 1 := by linarith
    have h := hdelta (η / (ε + 1)) (div_pos hη hε1)
    have hcalc : (a + η / (ε + 1)) * ε + η / (ε + 1) = a * ε + η := by field_simp [hε1.ne']; ring
    linarith
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  change limsup (fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) atTop ≤
    a * Metric.hausdorffNoncompactness Q + η
  rcases ha0.eq_or_lt with h0 | ha_pos
  · have h := hstep (Metric.hausdorffNoncompactness Q + 1) (by linarith)
    rw [← h0, zero_mul] at h ⊢; linarith
  · exact (hstep (Metric.hausdorffNoncompactness Q + η / a)
      (by linarith [div_pos hη ha_pos])).trans_eq (by field_simp [ha_pos.ne'])

/-- Divided form of the Goldenštein–Gohberg–Markus lower bound when `0 < limsup_n ‖I - P_n‖`. -/
theorem div_limsup_projRemainderSup_le_hausdorffNoncompactness {Q : Set E} (hQ : IsBounded Q)
    (ha : 0 < limsup (fun n ↦ ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖) atTop) :
    (1 / limsup (fun n ↦ ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖) atTop) *
        limsup (fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) atTop ≤
      Metric.hausdorffNoncompactness Q := by
  rw [one_div, inv_mul_le_iff₀ ha]
  exact b.limsup_projRemainderSup_le_mul_hausdorffNoncompactness hQ

/-- When the complementary projections are contractions (`‖I - P_n‖ ≤ 1`), the Hausdorff measure of
noncompactness equals the `limsup` of the projection remainder suprema. -/
theorem hausdorffNoncompactness_eq_limsup_projRemainderSup_of_norm_id_sub_proj_le_one
    (h1 : ∀ n : ℕ, ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖ ≤ 1) {Q : Set E} (hQ : IsBounded Q) :
    Metric.hausdorffNoncompactness Q =
      limsup (fun n ↦ NormedSpace.projRemainderSup (b.proj n) Q) atTop := by
  have ha_le : limsup (fun n ↦ ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖) atTop ≤ 1 :=
    limsup_le_of_le b.isCoboundedUnder_norm_id_sub_proj (Eventually.of_forall h1)
  refine le_antisymm (b.hausdorffNoncompactness_le_limsup_projRemainderSup hQ) ?_
  exact (b.limsup_projRemainderSup_le_mul_hausdorffNoncompactness hQ).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ha_le (Metric.hausdorffNoncompactness_nonneg Q))

/-- Operator upper bound: for `L : X →L[𝕜] E`, `χ(L) ≤ limsup_n ‖(I - P_n) ∘ L‖`. -/
theorem hausdorffNoncompactness_clm_le_limsup {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X →L[𝕜] E) :
    L.hausdorffNoncompactness ≤
      limsup (fun n ↦ ‖(ContinuousLinearMap.id 𝕜 E - b.proj n).comp L‖) atTop := by
  simpa only [ContinuousLinearMap.hausdorffNoncompactness_def,
    NormedSpace.projRemainderSup_image_closedBall_eq_opNorm] using
    b.hausdorffNoncompactness_le_limsup_projRemainderSup
      (L.lipschitzWith.isBounded_image (Metric.isBounded_closedBall (x := (0 : X)) (r := 1)))

/-- Operator lower bound: for `L : X →L[𝕜] E`,
`limsup_n ‖(I - P_n) ∘ L‖ ≤ (limsup_n ‖I - P_n‖) * χ(L)`. -/
theorem limsup_opNorm_comp_le_mul_hausdorffNoncompactness {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X →L[𝕜] E) :
    limsup (fun n ↦ ‖(ContinuousLinearMap.id 𝕜 E - b.proj n).comp L‖) atTop ≤
      limsup (fun n ↦ ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖) atTop *
        L.hausdorffNoncompactness := by
  simpa only [ContinuousLinearMap.hausdorffNoncompactness_def,
    NormedSpace.projRemainderSup_image_closedBall_eq_opNorm] using
    b.limsup_projRemainderSup_le_mul_hausdorffNoncompactness
      (L.lipschitzWith.isBounded_image (Metric.isBounded_closedBall (x := (0 : X)) (r := 1)))

/-- Operator exact equality when `‖I - P_n‖ ≤ 1`: `χ(L) = limsup_n ‖(I - P_n) ∘ L‖`. -/
theorem hausdorffNoncompactness_clm_eq_limsup_of_norm_id_sub_proj_le_one {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (h1 : ∀ n : ℕ, ‖ContinuousLinearMap.id 𝕜 E - b.proj n‖ ≤ 1) (L : X →L[𝕜] E) :
    L.hausdorffNoncompactness =
      limsup (fun n ↦ ‖(ContinuousLinearMap.id 𝕜 E - b.proj n).comp L‖) atTop := by
  simpa only [ContinuousLinearMap.hausdorffNoncompactness_def,
    NormedSpace.projRemainderSup_image_closedBall_eq_opNorm] using
    b.hausdorffNoncompactness_eq_limsup_projRemainderSup_of_norm_id_sub_proj_le_one h1
      (L.lipschitzWith.isBounded_image (Metric.isBounded_closedBall (x := (0 : X)) (r := 1)))

end GGMInequalities

end SchauderBasis

namespace ZeroAtInftyContinuousMap

section C0Tail

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma id_sub_proj_apply (n : ℕ) (x : C₀(ℕ, 𝕜)) (k : ℕ) :
    ((ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) -
      (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n) x) k =
      if n ≤ k then x k else 0 := by
  rw [_root_.sub_apply, ContinuousLinearMap.id_apply,
    UnconditionalSchauderBasis.toSchauderBasis_proj, FunLike.coe_sub,
    Pi.sub_apply, unconditionalBasis_proj_apply]
  simp only [Finset.mem_range]
  split_ifs with h1 h2
  · omega
  · exact sub_self (x k)
  · exact sub_zero (x k)
  · omega

private lemma norm_id_sub_proj_apply_eq_iSup (n : ℕ) (x : C₀(ℕ, 𝕜)) :
    ‖x - (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n x‖ =
      ⨆ k : {k : ℕ // n ≤ k}, ‖x k‖ := by
  have hbdd : BddAbove (range fun k : {k : ℕ // n ≤ k} ↦ ‖x k‖) :=
    ⟨‖x‖, by rintro _ ⟨k, rfl⟩; exact norm_coe_le_norm x k.val⟩
  refine le_antisymm ?_ ?_
  · have hnonneg : 0 ≤ ⨆ k : {k : ℕ // n ≤ k}, ‖x k‖ :=
      (norm_nonneg (x n)).trans (le_ciSup hbdd ⟨n, le_rfl⟩)
    refine (norm_le hnonneg).mpr fun k ↦ ?_
    change ‖((ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) -
      (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n) x) k‖ ≤ _
    rw [id_sub_proj_apply]
    split_ifs with hk
    · exact le_ciSup hbdd ⟨k, hk⟩
    · simpa only [norm_zero] using hnonneg
  · have : Nonempty {k : ℕ // n ≤ k} := ⟨⟨n, le_rfl⟩⟩
    refine ciSup_le fun k ↦ ?_
    have hval : ‖x k.val‖ = ‖((ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) -
        (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n) x) k.val‖ := by
      rw [id_sub_proj_apply, ite_eq_left k.property]
    rw [hval]
    exact norm_coe_le_norm _ k.val

/-- On `C₀(ℕ, 𝕜)`, every complementary Schauder projection `I - P_n` is a contraction. -/
theorem norm_id_sub_proj_le_one (n : ℕ) :
    ‖ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) -
      (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    refine (norm_le (norm_nonneg x)).mpr fun k ↦ ?_
    rw [id_sub_proj_apply]
    split_ifs
    · exact norm_coe_le_norm x k
    · simp

/-- On `C₀(ℕ, 𝕜)`, every complementary Schauder projection `I - P_n` has operator norm `1`. -/
theorem norm_id_sub_proj_eq_one (n : ℕ) :
    ‖ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) -
      (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n‖ = 1 := by
  refine le_antisymm (norm_id_sub_proj_le_one (𝕜 := 𝕜) n) ?_
  have hsingle : (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) -
      (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n) (single n (1 : 𝕜)) =
      single n (1 : 𝕜) := by
    ext k; rw [id_sub_proj_apply, single_apply]; split_ifs <;> first | rfl | omega
  have hle := (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) -
    (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n).le_opNorm (single n (1 : 𝕜))
  rwa [hsingle, norm_single, norm_one, mul_one] at hle

/-- On `C₀(ℕ, 𝕜)`, the sequence of projection remainder suprema of a bounded set is antitone. -/
theorem antitone_projRemainderSup {Q : Set C₀(ℕ, 𝕜)} (hQ : IsBounded Q) :
    Antitone (fun n ↦ NormedSpace.projRemainderSup
      ((unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n) Q) := fun m n hmn ↦
  NormedSpace.projRemainderSup_le _ (NormedSpace.projRemainderSup_nonneg _ _) fun x hx ↦ by
    have hbdd : BddAbove (range fun k : {k : ℕ // m ≤ k} ↦ ‖x k‖) :=
      ⟨‖x‖, by rintro _ ⟨k, rfl⟩; exact norm_coe_le_norm x k.val⟩
    have hle : ‖x - (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n x‖ ≤
        ‖x - (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj m x‖ := by
      rw [norm_id_sub_proj_apply_eq_iSup, norm_id_sub_proj_apply_eq_iSup]
      have : Nonempty {k : ℕ // n ≤ k} := ⟨⟨n, le_rfl⟩⟩
      exact ciSup_le fun k ↦ le_ciSup hbdd ⟨k.val, hmn.trans k.property⟩
    exact hle.trans (NormedSpace.le_projRemainderSup _ hQ hx)

/-- Exact `limsup` formula for the Hausdorff measure of noncompactness in `C₀(ℕ, 𝕜)`. -/
theorem hausdorffNoncompactness_eq_limsup_projRemainderSup {Q : Set C₀(ℕ, 𝕜)} (hQ : IsBounded Q) :
    Metric.hausdorffNoncompactness Q =
      limsup (fun n ↦ NormedSpace.projRemainderSup
        ((unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n) Q) atTop :=
  (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis
    |>.hausdorffNoncompactness_eq_limsup_projRemainderSup_of_norm_id_sub_proj_le_one
      (norm_id_sub_proj_le_one (𝕜 := 𝕜)) hQ

/-- In `C₀(ℕ, 𝕜)`, the projection remainder suprema of a bounded set converge monotonically to its
Hausdorff measure of noncompactness. -/
theorem tendsto_projRemainderSup_hausdorffNoncompactness {Q : Set C₀(ℕ, 𝕜)} (hQ : IsBounded Q) :
    Tendsto (fun n ↦ NormedSpace.projRemainderSup
        ((unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n) Q)
      atTop (𝓝 (Metric.hausdorffNoncompactness Q)) := by
  let b := (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis
  have hlim := tendsto_atTop_ciInf (antitone_projRemainderSup (𝕜 := 𝕜) hQ)
    (b.bddBelow_range_projRemainderSup Q)
  have heq : (⨅ n, NormedSpace.projRemainderSup (b.proj n) Q) =
      Metric.hausdorffNoncompactness Q :=
    le_antisymm ((b.sInf_projRemainderSup_le_limsup hQ).trans_eq
      (hausdorffNoncompactness_eq_limsup_projRemainderSup hQ).symm)
      (b.hausdorffNoncompactness_le_sInf_projRemainderSup hQ)
  rwa [heq] at hlim

/-- Explicit coordinate-tail formula for the Hausdorff measure of noncompactness in `C₀(ℕ, 𝕜)`. -/
theorem hausdorffNoncompactness_eq_limsup_iSup_tail {Q : Set C₀(ℕ, 𝕜)} (hQ : IsBounded Q) :
    Metric.hausdorffNoncompactness Q =
      limsup (fun n ↦ ⨆ x : Q, ⨆ k : {k : ℕ // n ≤ k}, ‖(x : C₀(ℕ, 𝕜)) k‖) atTop := by
  rw [hausdorffNoncompactness_eq_limsup_projRemainderSup hQ]
  congr 1; funext n
  rw [NormedSpace.projRemainderSup_def, iSup]
  congr 1; ext r
  simp only [mem_image, mem_range, Subtype.exists, exists_prop]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (norm_id_sub_proj_apply_eq_iSup n x).symm.trans h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (norm_id_sub_proj_apply_eq_iSup n x).trans h⟩⟩

/-- Exact `limsup` formula for the Hausdorff measure of noncompactness of an operator into
`C₀(ℕ, 𝕜)`. -/
theorem clm_hausdorffNoncompactness_eq_limsup {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (L : E →L[𝕜] C₀(ℕ, 𝕜)) :
    L.hausdorffNoncompactness =
      limsup (fun n ↦ ‖(ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) -
        (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n).comp L‖) atTop :=
  (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis
    |>.hausdorffNoncompactness_clm_eq_limsup_of_norm_id_sub_proj_le_one
      (norm_id_sub_proj_le_one (𝕜 := 𝕜)) L

/-- For any bounded linear operator `L : E →L[𝕜] C₀(ℕ, 𝕜)`, the tail operator norms
`‖(I - P_n) ∘ L‖` converge monotonically to `L.hausdorffNoncompactness`. -/
theorem tendsto_opNorm_comp_hausdorffNoncompactness {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (L : E →L[𝕜] C₀(ℕ, 𝕜)) :
    Tendsto (fun n ↦ ‖(ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) -
        (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n).comp L‖)
      atTop (𝓝 L.hausdorffNoncompactness) := by
  simpa only [ContinuousLinearMap.hausdorffNoncompactness_def,
    NormedSpace.projRemainderSup_image_closedBall_eq_opNorm] using
    tendsto_projRemainderSup_hausdorffNoncompactness
      (L.lipschitzWith.isBounded_image (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)))

end C0Tail

end ZeroAtInftyContinuousMap

section Witnesses

/-- Infinite-dimensional witness: the identity operator on `C₀(ℕ, ℝ)` has Hausdorff measure of
noncompactness `1`. -/
theorem ContinuousLinearMap.hausdorffNoncompactness_id_zeroAtInfty_nat_real :
    (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).hausdorffNoncompactness = 1 := by
  simpa only [ContinuousLinearMap.hausdorffNoncompactness_def, ContinuousLinearMap.coe_id',
    image_id] using Metric.hausdorffNoncompactness_closedBall_zeroAtInfty_nat_real

/-- Finite-dimensional witness: the identity operator on `ℝ` has Hausdorff measure of
noncompactness `0`. -/
theorem ContinuousLinearMap.hausdorffNoncompactness_id_real :
    (ContinuousLinearMap.id ℝ ℝ).hausdorffNoncompactness = 0 := by
  simpa only [ContinuousLinearMap.hausdorffNoncompactness_def, ContinuousLinearMap.coe_id',
    image_id] using Metric.hausdorffNoncompactness_closedBall_real_eq_zero

/-- Separation witness: the identity operator on `C₀(ℕ, ℝ)` is not compact. -/
theorem ContinuousLinearMap.not_isCompactOperator_id_zeroAtInfty_nat_real :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) := by
  rw [← ContinuousLinearMap.hausdorffNoncompactness_eq_zero_iff,
    ContinuousLinearMap.hausdorffNoncompactness_id_zeroAtInfty_nat_real]
  exact one_ne_zero

/-- Positive witness for `NormedSpace.projRemainderSup` on `C₀(ℕ, ℝ)`: the `0`-th projection
remainder supremum on the closed unit ball is `1`. -/
theorem NormedSpace.projRemainderSup_zero_closedBall_zeroAtInfty_nat_real :
    NormedSpace.projRemainderSup
      ((ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)).toSchauderBasis.proj 0)
      (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) = 1 := by
  have himg : (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) '' Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 =
      Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := by simp
  rw [← himg, NormedSpace.projRemainderSup_image_closedBall_eq_opNorm, ContinuousLinearMap.comp_id]
  exact ZeroAtInftyContinuousMap.norm_id_sub_proj_eq_one 0

/-- Zero witness for `NormedSpace.projRemainderSup` on `ℝ`: the identity projection has zero
remainder supremum on the closed unit ball. -/
theorem NormedSpace.projRemainderSup_id_closedBall_real :
    NormedSpace.projRemainderSup
      (ContinuousLinearMap.id ℝ ℝ) (Metric.closedBall (0 : ℝ) 1) = 0 :=
  le_antisymm (NormedSpace.projRemainderSup_le _ le_rfl fun _ _ ↦ by simp)
    (NormedSpace.projRemainderSup_nonneg _ _)

end Witnesses
