module

public import PaperLib.Analysis.Normed.MStructureExtreme
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# Bidual Distance Formulas and Extreme-Point Attainment for $M$-Ideals

Exact bidual double-annihilator distance identities and compact-operator extreme-point
attainment for $M$-ideals in normed spaces, proved strictly under standard Lean axioms.

## Main declarations

* `Submodule.IsMIdeal.infDist_doubleOrthogonal_eq_norm_precomp_lProjection`,
  `Submodule.IsMIdeal.infDist_bidualMap_doubleOrthogonal_eq`,
  `Submodule.IsMIdeal.iSup_bidual_infDist_doubleOrthogonal_eq`: bidual double-annihilator distance
  formulas for an $M$-ideal `Z` and its dual $L$-projection `hZ.lProjection`.
* `Submodule.IsMIdeal.exists_extremePoint_bidual_infDist_of_isCompactOperator`: for any compact
  operator `T : X →L[ℝ] Y` and $M$-ideal `Z`, the supremum bidual quotient distance is attained at
  an extreme point of the closed bidual unit ball.

## References

* Arpita Mal, *An approximation problem in the space of bounded operators*, arXiv:2203.10266
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Metric Set

namespace Submodule

section BidualDistance

private lemma sphere_nonempty_rclike {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] : (Metric.sphere (0 : E) 1).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, mem_sphere_zero_iff_norm.mpr ?_⟩
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']

private lemma unit_smul_mem_sphere {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {x : E} (hx : x ≠ 0) :
    ((‖x‖⁻¹ : ℝ) : 𝕜) • x ∈ Metric.sphere (0 : E) 1 := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxpos),
    inv_mul_cancel₀ hxpos.ne']

private lemma bddAbove_sphere_infDist {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (Z : Submodule 𝕜 Y) (T : X →L[𝕜] Y) :
    BddAbove (Set.range fun x : Metric.sphere (0 : X) 1 ↦
      Metric.infDist (T x.val) (Z : Set Y)) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc Metric.infDist (T x.val) (Z : Set Y)
      ≤ dist (T x.val) 0 := Metric.infDist_le_dist_of_mem Z.zero_mem
    _ = ‖T x.val‖ := dist_zero_right _
    _ ≤ ‖T‖ * ‖x.val‖ := T.le_opNorm x.val
    _ = ‖T‖ := by rw [mem_sphere_zero_iff_norm.mp x.property, mul_one]

private lemma opNorm_eq_iSup_sphere {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (A : E →L[𝕜] F) :
    ‖A‖ = ⨆ x : Metric.sphere (0 : E) 1, ‖A x.val‖ := by
  have hne : (Metric.sphere (0 : E) 1).Nonempty := sphere_nonempty_rclike (𝕜 := 𝕜)
  have : Nonempty (Metric.sphere (0 : E) 1) := hne.to_subtype
  have hbdd : BddAbove (Set.range fun x : Metric.sphere (0 : E) 1 ↦ ‖A x.val‖) := by
    refine ⟨‖A‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa [mem_sphere_zero_iff_norm.mp x.property] using A.le_opNorm x.val
  refine le_antisymm ?_ (ciSup_le fun x ↦ ?_)
  · refine A.opNorm_le_bound (le_ciSup_of_le hbdd ⟨hne.some, hne.some_mem⟩ (norm_nonneg _))
      fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hxu : x = (‖x‖ : 𝕜) • u := by
        simp only [u, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hxpos.ne',
          RCLike.ofReal_one, one_smul]
      calc ‖A x‖ = ‖x‖ * ‖A u‖ := by
            conv_lhs => rw [hxu, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hxpos.le]
        _ ≤ ‖x‖ * ⨆ y : Metric.sphere (0 : E) 1, ‖A y.val‖ :=
          mul_le_mul_of_nonneg_left (le_ciSup hbdd ⟨u, unit_smul_mem_sphere hx⟩) hxpos.le
        _ = (⨆ y : Metric.sphere (0 : E) 1, ‖A y.val‖) * ‖x‖ := mul_comm _ _
  · simpa [mem_sphere_zero_iff_norm.mp x.property] using A.le_opNorm x.val

private lemma opNorm_precomp_lProjection_le_one {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    ‖(ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact hZ.isMProjection_precomp_lProjection.norm_smul_le u

private lemma precomp_lProjection_eq_zero_of_mem_doubleOrthogonal {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    {w : StrongDual 𝕜 (StrongDual 𝕜 Y)} (hw : w ∈ Z.doubleOrthogonal) :
    (ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) w = 0 := by
  ext f
  exact (Z.mem_doubleOrthogonal_iff w).mp hw (hZ.lProjection f) fun _ hy ↦
    hZ.lProjection_apply_mem f hy

private lemma isCompact_closure_image_closedBall {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {K : E →L[𝕜] F} (hK : IsCompactOperator K) :
    IsCompact (closure (K '' Metric.closedBall 0 1)) := by
  obtain ⟨M, hM_compact, hM_sub⟩ := hK.image_closedBall_subset_compact 1
  exact hM_compact.of_isClosed_subset isClosed_closure (closure_minimal hM_sub hM_compact.isClosed)

section RCLikeBidual

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- For an $M$-ideal `Z` of `Y`, the distance from any bidual element `u : Y**` to the double
annihilator `Z.doubleOrthogonal` equals `‖(ContinuousLinearMap.precomp 𝕜 hZ.lProjection) u‖`. -/
theorem IsMIdeal.infDist_doubleOrthogonal_eq_norm_precomp_lProjection
    {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) (u : StrongDual 𝕜 (StrongDual 𝕜 Y)) :
    Metric.infDist u (Z.doubleOrthogonal : Set (StrongDual 𝕜 (StrongDual 𝕜 Y))) =
      ‖(ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
          StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) u‖ := by
  let P₂ : StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    ContinuousLinearMap.precomp 𝕜 hZ.lProjection
  refine le_antisymm ?_ ?_
  · have hmem : (1 - P₂) u ∈ Z.doubleOrthogonal := by
      rw [← hZ.range_one_sub_precomp_lProjection]; exact ⟨u, rfl⟩
    calc Metric.infDist u (Z.doubleOrthogonal : Set (StrongDual 𝕜 (StrongDual 𝕜 Y)))
        ≤ dist u ((1 - P₂) u) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖u - (u - P₂ u)‖ := dist_eq_norm _ _
      _ = ‖P₂ u‖ := by rw [sub_sub_cancel]
  · refine (Metric.le_infDist Z.doubleOrthogonal.nonempty).mpr fun w hw ↦ ?_
    have hw0 : P₂ w = 0 := precomp_lProjection_eq_zero_of_mem_doubleOrthogonal hZ hw
    rw [show P₂ u = P₂ (u - w) by rw [map_sub, hw0, sub_zero], dist_eq_norm]
    exact hZ.isMProjection_precomp_lProjection.norm_smul_le (u - w)

/-- Operator-norm distance from the bidual transpose `T**` to operators `X** →L Y**` taking
values in `Z.doubleOrthogonal`. -/
theorem IsMIdeal.infDist_bidualMap_doubleOrthogonal_eq
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (T : X →L[𝕜] Y) :
    Metric.infDist
        (ContinuousLinearMap.precomp 𝕜
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) :
          StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))
        {B : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) |
          ∀ xStar2, B xStar2 ∈ Z.doubleOrthogonal} =
      ‖(ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
          StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)).comp
        (ContinuousLinearMap.precomp 𝕜
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X))‖ := by
  let T₂ : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    ContinuousLinearMap.precomp 𝕜
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X)
  let P₂ : StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    ContinuousLinearMap.precomp 𝕜 hZ.lProjection
  let S : Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) :=
    {B | ∀ xStar2, B xStar2 ∈ Z.doubleOrthogonal}
  refine le_antisymm ?_ ?_
  · have hmem : (1 - P₂).comp T₂ ∈ S := fun xStar2 ↦ by
      rw [← hZ.range_one_sub_precomp_lProjection]; exact ⟨T₂ xStar2, rfl⟩
    calc Metric.infDist T₂ S
        ≤ dist T₂ ((1 - P₂).comp T₂) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖T₂ - (1 - P₂).comp T₂‖ := dist_eq_norm _ _
      _ = ‖P₂.comp T₂‖ := by congr 1; ext xStar2 f; simp [P₂]
  · refine (Metric.le_infDist ⟨0, fun _ ↦ Z.doubleOrthogonal.zero_mem⟩).mpr fun B hB ↦ ?_
    have hPB : P₂.comp B = 0 := by
      ext xStar2 f
      exact DFunLike.congr_fun
        (precomp_lProjection_eq_zero_of_mem_doubleOrthogonal hZ (hB xStar2)) f
    rw [show P₂.comp T₂ = P₂.comp (T₂ - B) by rw [ContinuousLinearMap.comp_sub, hPB, sub_zero],
      dist_eq_norm]
    exact (P₂.opNorm_comp_le (T₂ - B)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (opNorm_precomp_lProjection_le_one hZ))

private lemma opNorm_precomp_lProjection_comp_bidual_eq
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] {Z : Submodule 𝕜 Y}
    (hZ : Z.IsMIdeal) (T : X →L[𝕜] Y) :
    ‖(ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)).comp
      (ContinuousLinearMap.precomp 𝕜
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X))‖ =
      ⨆ x : Metric.sphere (0 : X) 1, Metric.infDist (T x.val) (Z : Set Y) := by
  let T₂ : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    ContinuousLinearMap.precomp 𝕜
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X)
  let P₂ : StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    ContinuousLinearMap.precomp 𝕜 hZ.lProjection
  let K_op : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X :=
    (ContinuousLinearMap.precomp 𝕜 T).comp hZ.lProjection
  have hPT_eq : P₂.comp T₂ = ContinuousLinearMap.precomp 𝕜 K_op := by ext xStar2 f; rfl
  have hne : (Metric.sphere (0 : X) 1).Nonempty := sphere_nonempty_rclike (𝕜 := 𝕜)
  have : Nonempty (Metric.sphere (0 : X) 1) := hne.to_subtype
  have hbdd := bddAbove_sphere_infDist Z T
  refine le_antisymm ?_ (ciSup_le fun x ↦ ?_)
  · rw [hPT_eq, ContinuousLinearMap.norm_precomp]
    refine K_op.opNorm_le_bound (le_ciSup_of_le hbdd ⟨hne.some, hne.some_mem⟩
      Metric.infDist_nonneg) fun f ↦ ?_
    rw [opNorm_eq_iSup_sphere (K_op f)]
    refine ciSup_le fun x ↦ ?_
    calc ‖(K_op f) x.val‖
        = ‖(P₂ (NormedSpace.inclusionInDoubleDual 𝕜 Y (T x.val))) f‖ := rfl
      _ ≤ ‖P₂ (NormedSpace.inclusionInDoubleDual 𝕜 Y (T x.val))‖ * ‖f‖ :=
        (P₂ (NormedSpace.inclusionInDoubleDual 𝕜 Y (T x.val))).le_opNorm f
      _ = Metric.infDist (T x.val) (Z : Set Y) * ‖f‖ := by
        rw [hZ.norm_precomp_lProjection_inclusionInDoubleDual (T x.val)]
      _ ≤ (⨆ u : Metric.sphere (0 : X) 1, Metric.infDist (T u.val) (Z : Set Y)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (le_ciSup hbdd x) (norm_nonneg f)
  · have hJx : ‖NormedSpace.inclusionInDoubleDual 𝕜 X x.val‖ = 1 :=
      ((NormedSpace.inclusionInDoubleDualLi (E := X) 𝕜).norm_map x.val).trans
        (mem_sphere_zero_iff_norm.mp x.property)
    have hnat : T₂ (NormedSpace.inclusionInDoubleDual 𝕜 X x.val) =
        NormedSpace.inclusionInDoubleDual 𝕜 Y (T x.val) := by ext f; rfl
    calc Metric.infDist (T x.val) (Z : Set Y)
        = ‖P₂ (NormedSpace.inclusionInDoubleDual 𝕜 Y (T x.val))‖ :=
          (hZ.norm_precomp_lProjection_inclusionInDoubleDual (T x.val)).symm
      _ = ‖(P₂.comp T₂) (NormedSpace.inclusionInDoubleDual 𝕜 X x.val)‖ := by rw [← hnat]; rfl
      _ ≤ ‖P₂.comp T₂‖ * ‖NormedSpace.inclusionInDoubleDual 𝕜 X x.val‖ := (P₂.comp T₂).le_opNorm _
      _ = ‖P₂.comp T₂‖ := by rw [hJx, mul_one]

/-- Bidual minimax distance identities for a bounded operator `T : X →L[𝕜] Y` and an $M$-ideal
`Z` of `Y` when `X` is nontrivial: the operator-norm distance from `T**` to `Z⊥⊥`-valued
operators, the norm `‖(precomp 𝕜 hZ.lProjection).comp T**‖`, the supremum bidual unit-sphere
distance `⨆ xStar2 ∈ S_{X**}, dist(T** xStar2, Z⊥⊥)`, and the supremum unit-sphere distance
`⨆ x ∈ S_X, dist(T x, Z)` all coincide. -/
theorem IsMIdeal.iSup_bidual_infDist_doubleOrthogonal_eq
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) (T : X →L[𝕜] Y) :
    Metric.infDist
        (ContinuousLinearMap.precomp 𝕜
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) :
          StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))
        {B : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) |
          ∀ xStar2, B xStar2 ∈ Z.doubleOrthogonal} =
      ‖(ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
          StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)).comp
        (ContinuousLinearMap.precomp 𝕜
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X))‖ ∧
    ‖(ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
          StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)).comp
        (ContinuousLinearMap.precomp 𝕜
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X))‖ =
      ⨆ xStar2 : Metric.sphere (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1,
        Metric.infDist
          ((ContinuousLinearMap.precomp 𝕜
            (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) :
            StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) xStar2.val)
          (Z.doubleOrthogonal : Set _) ∧
    (⨆ xStar2 : Metric.sphere (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1,
        Metric.infDist
          ((ContinuousLinearMap.precomp 𝕜
            (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) :
            StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) xStar2.val)
          (Z.doubleOrthogonal : Set _)) =
      ⨆ x : Metric.sphere (0 : X) 1, Metric.infDist (T x.val) (Z : Set Y) := by
  have h1 := hZ.infDist_bidualMap_doubleOrthogonal_eq T
  have h3 := opNorm_precomp_lProjection_comp_bidual_eq hZ T
  have h_sphere :
      ‖(ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
          StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)).comp
        (ContinuousLinearMap.precomp 𝕜
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X))‖ =
      ⨆ xStar2 : Metric.sphere (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1,
        Metric.infDist
          ((ContinuousLinearMap.precomp 𝕜
            (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) :
            StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) xStar2.val)
          (Z.doubleOrthogonal : Set _) := by
    rw [opNorm_eq_iSup_sphere ((ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)).comp
      (ContinuousLinearMap.precomp 𝕜
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X)))]
    exact iSup_congr fun _ ↦ (hZ.infDist_doubleOrthogonal_eq_norm_precomp_lProjection _).symm
  exact ⟨h1, h_sphere, h_sphere.symm.trans h3⟩

end RCLikeBidual

section CompactExtreme

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma exists_extremePoint_norm_comp_eq_of_isCompactOperator
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : E →L[ℝ] F) (hK : IsCompactOperator K) :
    ∃ u₀ ∈ (Metric.closedBall (0 : StrongDual ℝ F) 1).extremePoints ℝ, ‖u₀.comp K‖ = ‖K‖ := by
  have hC_compact : IsCompact (closure (K '' Metric.closedBall 0 1)) :=
    isCompact_closure_image_closedBall hK
  have h0C : (0 : F) ∈ closure (K '' Metric.closedBall 0 1) :=
    subset_closure ⟨0, Metric.mem_closedBall_self zero_le_one, map_zero K⟩
  obtain ⟨f₀, hf₀C, hf₀_max⟩ := hC_compact.exists_isMaxOn ⟨0, h0C⟩ continuous_norm.continuousOn
  have hf₀_norm : ‖f₀‖ = ‖K‖ := by
    refine le_antisymm ?_ ?_
    · have hle_ball : K '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 ‖K‖ := by
        rintro _ ⟨φ, hφ, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hφ ⊢
        exact (K.le_opNorm φ).trans (mul_le_of_le_one_right (norm_nonneg K) hφ)
      simpa [Metric.mem_closedBall, dist_zero_right] using
        closure_minimal hle_ball Metric.isClosed_closedBall hf₀C
    · refine K.opNorm_le_bound (norm_nonneg f₀) fun φ ↦ ?_
      by_cases hφ : φ = 0
      · simp [hφ]
      · have hφpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
        have hu : ‖φ‖⁻¹ • φ ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hφpos), inv_mul_cancel₀ hφpos.ne']
        have hKu : ‖K (‖φ‖⁻¹ • φ)‖ ≤ ‖f₀‖ := hf₀_max (subset_closure ⟨‖φ‖⁻¹ • φ, hu, rfl⟩)
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hφpos),
          inv_mul_le_iff₀ hφpos] at hKu
        linarith
  let B_strong : Set (StrongDual ℝ F) := Metric.closedBall 0 1
  let B_weak : Set (WeakDual ℝ F) := WeakDual.toStrongDual ⁻¹' B_strong
  have hBw_compact : IsCompact B_weak := WeakDual.isCompact_closedBall 0 1
  have h0Bw : (0 : WeakDual ℝ F) ∈ B_weak := by
    change WeakDual.toStrongDual (0 : WeakDual ℝ F) ∈ B_strong; simp [B_strong]
  let ell : StrongDual ℝ (WeakDual ℝ F) :=
    { toFun := fun u ↦ (WeakDual.toStrongDual u) f₀
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp
      cont := WeakDual.continuous_eval continuous_id f₀ }
  obtain ⟨u_max, hu_max, hu_max_on⟩ :=
    hBw_compact.exists_isMaxOn ⟨0, h0Bw⟩ ell.continuous.continuousOn
  have hF_exposed : IsExposed ℝ B_weak (ell.toExposed B_weak) :=
    ContinuousLinearMap.toExposed.isExposed
  have : LocallyConvexSpace ℝ (WeakDual ℝ F) := WeakBilin.locallyConvexSpace
  obtain ⟨w₀, hw₀F⟩ := (hF_exposed.isCompact hBw_compact).extremePoints_nonempty
    ⟨u_max, hu_max, hu_max_on⟩
  let u₀ : StrongDual ℝ F := WeakDual.toStrongDual w₀
  have hu₀_extr : u₀ ∈ B_strong.extremePoints ℝ := by
    have h_img : WeakDual.toStrongDual '' B_weak = B_strong :=
      WeakDual.toStrongDual.image_preimage B_strong
    rw [← h_img, ← image_extremePoints WeakDual.toStrongDual B_weak]
    exact ⟨w₀, hF_exposed.isExtreme.extremePoints_subset_extremePoints hw₀F, rfl⟩
  have hu₀_norm_le : ‖u₀‖ ≤ 1 := by
    simpa [B_strong, Metric.mem_closedBall, dist_zero_right] using extremePoints_subset hu₀_extr
  obtain ⟨u_hb, hu_hb_norm, hu_hb_eval⟩ := exists_dual_vector'' ℝ f₀
  have hu_hb_weak : StrongDual.toWeakDual u_hb ∈ B_weak := by
    change u_hb ∈ B_strong
    simpa [B_strong, Metric.mem_closedBall, dist_zero_right] using hu_hb_norm
  have hw₀_ge : ‖f₀‖ ≤ u₀ f₀ := by
    simpa [ell, u₀, hu_hb_eval] using hw₀F.1.2 (StrongDual.toWeakDual u_hb) hu_hb_weak
  refine ⟨u₀, hu₀_extr, le_antisymm ?_ ?_⟩
  · exact (u₀.opNorm_comp_le K).trans (mul_le_of_le_one_left (norm_nonneg K) hu₀_norm_le)
  · have hclosed_bd : IsClosed {f : F | ‖u₀ f‖ ≤ ‖u₀.comp K‖} :=
      isClosed_le u₀.continuous.norm continuous_const
    have hsub_bd : K '' Metric.closedBall 0 1 ⊆ {f : F | ‖u₀ f‖ ≤ ‖u₀.comp K‖} := by
      rintro _ ⟨φ, hφ, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hφ
      exact ((u₀.comp K).le_opNorm φ).trans (mul_le_of_le_one_right (norm_nonneg _) hφ)
    have hf₀_bd := closure_minimal hsub_bd hclosed_bd hf₀C
    rw [← hf₀_norm]
    exact (hw₀_ge.trans (le_abs_self (u₀ f₀))).trans hf₀_bd

/-- For a compact operator `T : X →L[ℝ] Y` and an $M$-ideal `Z` of `Y`, the bidual quotient
distance norm `‖(precomp ℝ hZ.lProjection).comp T**‖` is attained at an extreme point
`x₀Star2` of the closed unit ball of `X**`. -/
theorem IsMIdeal.exists_extremePoint_bidual_infDist_of_isCompactOperator
    {Z : Submodule ℝ Y} (hZ : Z.IsMIdeal) (T : X →L[ℝ] Y) (hT : IsCompactOperator T) :
    ∃ x₀Star2 ∈ (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
      Metric.infDist
          ((ContinuousLinearMap.precomp ℝ
            (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X) :
            StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y)) x₀Star2)
          (Z.doubleOrthogonal : Set (StrongDual ℝ (StrongDual ℝ Y))) =
        ‖(ContinuousLinearMap.precomp ℝ hZ.lProjection :
            StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y)).comp
          (ContinuousLinearMap.precomp ℝ
            (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X))‖ := by
  let T₂ : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    ContinuousLinearMap.precomp ℝ
      (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X)
  let P₂ : StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    ContinuousLinearMap.precomp ℝ hZ.lProjection
  let K_op : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X :=
    (ContinuousLinearMap.precomp ℝ T).comp hZ.lProjection
  obtain ⟨x₀Star2, hx₀_extr, hx₀_eq⟩ :=
    exists_extremePoint_norm_comp_eq_of_isCompactOperator K_op
      (hT.precomp.comp_clm hZ.lProjection)
  have hPT_eq : P₂.comp T₂ = ContinuousLinearMap.precomp ℝ K_op := by ext u f; rfl
  refine ⟨x₀Star2, hx₀_extr, ?_⟩
  rw [hZ.infDist_doubleOrthogonal_eq_norm_precomp_lProjection (T₂ x₀Star2)]
  change ‖(P₂.comp T₂) x₀Star2‖ = ‖P₂.comp T₂‖
  rw [hPT_eq, ContinuousLinearMap.norm_precomp]
  exact hx₀_eq

end CompactExtreme

end BidualDistance

end Submodule
