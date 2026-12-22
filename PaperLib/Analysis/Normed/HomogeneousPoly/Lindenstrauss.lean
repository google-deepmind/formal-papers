module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Functoriality

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Lindenstrauss's Theorem on Norm-Attaining Second Adjoints

This module defines the second adjoint `PaperLib.ContinuousLinearMap.secondAdjoint` of a continuous
linear map, the norm-attainment predicate `PaperLib.ContinuousLinearMap.IsNormAttaining`, and proves
Lindenstrauss's theorem (1963): for any normed space `X` and Banach space `Y` over `ℝ` or `ℂ`,
the continuous linear maps `T : X →L[𝕜] Y` whose second adjoint `T**` attains its operator norm
on the closed unit ball of `X**` are norm-dense in `X →L[𝕜] Y`.

## Main declarations

* `PaperLib.ContinuousLinearMap.secondAdjoint`, `PaperLib.ContinuousLinearMap.secondAdjoint_def`,
  `PaperLib.ContinuousLinearMap.secondAdjoint_apply`,
  `PaperLib.ContinuousLinearMap.norm_secondAdjoint`,
  `PaperLib.ContinuousLinearMap.secondAdjoint_zero`,
  `PaperLib.ContinuousLinearMap.secondAdjoint_add`,
  `PaperLib.ContinuousLinearMap.secondAdjoint_smul`,
  `PaperLib.ContinuousLinearMap.secondAdjoint_inclusionInDoubleDual`: the second adjoint `T**` and
  its API.
* `PaperLib.ContinuousLinearMap.IsNormAttaining`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_def`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_iff`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_iff_mem_sphere`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_zero`,
  `PaperLib.ContinuousLinearMap.IsNormAttaining.smul`: norm-attaining bounded linear operators.
* `PaperLib.ContinuousLinearMap.exists_norm_sub_lt_and_isNormAttaining_secondAdjoint`,
  `PaperLib.ContinuousLinearMap.dense_setOf_isNormAttaining_secondAdjoint`: quantitative and
  topological forms of Lindenstrauss's theorem.
* `PaperLib.ContinuousLinearMap.isNormAttaining_id_real`,
  `PaperLib.ContinuousLinearMap.nonNormAttainingEllOneFunctional`,
  `PaperLib.ContinuousLinearMap.nonNormAttainingEllOneFunctional_apply`,
  `PaperLib.ContinuousLinearMap.norm_nonNormAttainingEllOneFunctional`,
  `PaperLib.ContinuousLinearMap.not_isNormAttaining_nonNormAttainingEllOneFunctional`: positive and
  negative `Nontrivial` witnesses for `PaperLib.ContinuousLinearMap.IsNormAttaining`.
-/

public section
open Filter Metric Topology _root_.ContinuousLinearMap
open scoped ENNReal
namespace PaperLib.ContinuousLinearMap

/-! ### Second adjoint -/

section SecondAdjointAlgebraic
variable {𝕜 X Y : Type*} [NormedField 𝕜]
  [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [AddCommGroup Y] [TopologicalSpace Y] [Module 𝕜 Y]

/-- The second adjoint (biadjoint) `T** : X** →L[𝕜] Y**` of a continuous linear map `T : X →L[𝕜] Y`,
defined as `precomp 𝕜 (precomp 𝕜 T)`. -/
def secondAdjoint (T : X →L[𝕜] Y) :
    StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
  precomp 𝕜 (precomp 𝕜 T)

theorem secondAdjoint_def (T : X →L[𝕜] Y) : secondAdjoint T = precomp 𝕜 (precomp 𝕜 T) := by rfl

@[simp, grind =]
theorem secondAdjoint_apply (T : X →L[𝕜] Y) (z : StrongDual 𝕜 (StrongDual 𝕜 X))
    (y' : StrongDual 𝕜 Y) : secondAdjoint T z y' = z (y'.comp T) := by rfl

@[simp] theorem secondAdjoint_zero : secondAdjoint (0 : X →L[𝕜] Y) = 0 := by ext z y'; simp

@[simp] theorem secondAdjoint_add [IsTopologicalAddGroup Y] (T S : X →L[𝕜] Y) :
    secondAdjoint (T + S) = secondAdjoint T + secondAdjoint S := by ext z y'; simp [comp_add]

@[simp] theorem secondAdjoint_smul [ContinuousConstSMul 𝕜 Y] (c : 𝕜) (T : X →L[𝕜] Y) :
    secondAdjoint (c • T) = c • secondAdjoint T := by ext z y'; simp
end SecondAdjointAlgebraic

section SecondAdjointNormed
variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Naturality of the canonical bidual embedding under `secondAdjoint`. -/
@[simp] theorem secondAdjoint_inclusionInDoubleDual (T : X →L[𝕜] Y) (x : X) :
    secondAdjoint T (NormedSpace.inclusionInDoubleDual 𝕜 X x) =
      NormedSpace.inclusionInDoubleDual 𝕜 Y (T x) :=
  precomp_precomp_inclusionInDoubleDual T x

/-- Over `ℝ` or `ℂ`, the second adjoint preserves the operator norm. -/
@[simp, grind =]
theorem norm_secondAdjoint [IsRCLikeNormedField 𝕜] (T : X →L[𝕜] Y) : ‖secondAdjoint T‖ = ‖T‖ := by
  rw [secondAdjoint_def, norm_precomp, norm_precomp]
end SecondAdjointNormed

/-! ### Norm-attaining operators -/

section IsNormAttaining
variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A continuous linear map `T : X →L[𝕜] Y` is norm-attaining if there exists `x` in the closed
unit ball of `X` with `‖T x‖ = ‖T‖`. -/
def IsNormAttaining (T : X →L[𝕜] Y) : Prop :=
  ∃ x ∈ Metric.closedBall (0 : X) 1, ‖T x‖ = ‖T‖

theorem isNormAttaining_def (T : X →L[𝕜] Y) :
    IsNormAttaining T ↔ ∃ x ∈ Metric.closedBall (0 : X) 1, ‖T x‖ = ‖T‖ := by rfl

@[grind =] theorem isNormAttaining_iff (T : X →L[𝕜] Y) :
    IsNormAttaining T ↔ ∃ x : X, ‖x‖ ≤ 1 ∧ ‖T x‖ = ‖T‖ := by simp [isNormAttaining_def]

@[simp] theorem isNormAttaining_zero : IsNormAttaining (0 : X →L[𝕜] Y) := ⟨0, by simp, by simp⟩

/-- Scalar multiples of a norm-attaining continuous linear map are norm-attaining. -/
theorem IsNormAttaining.smul {T : X →L[𝕜] Y} (hT : IsNormAttaining T) (c : 𝕜) :
    IsNormAttaining (c • T) := by
  obtain ⟨x, hx, hTx⟩ := hT; exact ⟨x, hx, by simp [norm_smul, hTx]⟩
end IsNormAttaining

section IsNormAttainingSphere
variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- On a nontrivial normed space over `ℝ` or `ℂ`, a continuous linear map is norm-attaining
iff it attains its operator norm on the unit sphere `Metric.sphere (0 : X) 1`. -/
theorem isNormAttaining_iff_mem_sphere (T : X →L[𝕜] Y) :
    IsNormAttaining T ↔ ∃ x ∈ Metric.sphere (0 : X) 1, ‖T x‖ = ‖T‖ := by
  rw [isNormAttaining_iff]
  refine ⟨fun ⟨x, hx_le, hTx⟩ ↦ ?_, fun ⟨x, hx, hTx⟩ ↦
    ⟨x, (mem_sphere_zero_iff_norm.mp hx).le, hTx⟩⟩
  by_cases hT : ‖T‖ = 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, ?_, ?_⟩
    · simp [norm_smul, inv_mul_cancel₀ hv_pos.ne']
    · rw [hT]
      exact le_antisymm (by simpa [hT] using T.le_opNorm (((‖v‖⁻¹ : ℝ) : 𝕜) • v))
        (norm_nonneg _)
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
    have h1 : ‖T‖ * 1 ≤ ‖T‖ * ‖x‖ := by
      calc ‖T‖ * 1 = ‖T x‖ := by rw [mul_one, hTx]
        _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    exact ⟨x, mem_sphere_zero_iff_norm.mpr
      (le_antisymm hx_le (le_of_mul_le_mul_left h1 hTpos)), hTx⟩

end IsNormAttainingSphere

/-! ### Lindenstrauss's theorem -/

section Lindenstrauss
variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma exists_norm_eq_one_and_sub_le_norm_apply
    (L : X →L[𝕜] Y) (hL : 0 < ‖L‖) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : X, ‖x‖ = 1 ∧ ‖L‖ - δ ≤ ‖L x‖ := by
  by_contra h; push Not at h
  have hle : ‖L‖ ≤ max (‖L‖ - δ) 0 := L.opNorm_le_bound (le_max_right _ _) fun y ↦ by
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      set x : X := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
      have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ hy_pos.ne']
      have hLx : ‖y‖⁻¹ * ‖L y‖ ≤ max (‖L‖ - δ) 0 := by
        simpa [x, map_smul, norm_smul] using (h x hx).le.trans (le_max_left _ _)
      rwa [inv_mul_le_iff₀ hy_pos, mul_comm] at hLx
  rcases le_max_iff.mp hle with h1 | h2 <;> linarith

private lemma lindenstrauss_step
    (L : X →L[𝕜] Y) {r : ℝ} (hL : 1 ≤ ‖L‖) (hr_pos : 0 < r) (hr_le : r ≤ 1 / 16) :
    ∃ p : X × StrongDual 𝕜 Y × (X →L[𝕜] Y),
      ‖p.1‖ = 1 ∧ ‖p.2.1‖ = 1 ∧ ‖L‖ - r ^ 3 ≤ ‖L p.1‖ ∧ ‖p.2.2 - L‖ ≤ r * ‖L‖ ∧
      ‖p.2.2‖ ≤ (1 + r) * ‖L‖ ∧ (1 + r) * (‖L‖ - r ^ 3) ≤ ‖p.2.2‖ ∧ ‖L‖ ≤ ‖p.2.2‖ ∧
      ∀ u : X, ‖p.2.2 u‖ ≤ ‖L u‖ + r * ‖p.2.1 (L u)‖ := by
  obtain ⟨x, hx, hLx⟩ := exists_norm_eq_one_and_sub_le_norm_apply L (by linarith) (pow_pos hr_pos 3)
  have hLx_pos : 0 < ‖L x‖ := by linarith [pow_le_pow_left₀ hr_pos.le hr_le 3]
  obtain ⟨y', hy', hy'x⟩ := exists_dual_vector 𝕜 (L x) hLx_pos.ne'
  set w : Y := ((‖L x‖⁻¹ : ℝ) : 𝕜) • L x
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hLx_pos.ne']
  set L' : X →L[𝕜] Y := L + (r : 𝕜) • (y'.comp L).smulRight w
  have hdiff_u : ∀ u : X, ‖(L' - L) u‖ = r * ‖y' (L u)‖ := fun u ↦ by
    simp [L', norm_smul, hw, abs_of_pos hr_pos]
  have hdiff_norm : ‖L' - L‖ ≤ r * ‖L‖ := opNorm_le_bound _ (by positivity) fun u ↦ by
    rw [hdiff_u u]
    calc r * ‖y' (L u)‖ ≤ r * (‖y'‖ * ‖L u‖) := by gcongr; exact y'.le_opNorm _
      _ ≤ r * (1 * (‖L‖ * ‖u‖)) := by rw [hy']; gcongr; exact L.le_opNorm _
      _ = r * ‖L‖ * ‖u‖ := by ring
  have hL'_le : ‖L'‖ ≤ (1 + r) * ‖L‖ := by
    have := norm_add_le L (L' - L); rw [add_sub_cancel] at this; linarith
  have hL'x : L' x = ((1 + r : ℝ) : 𝕜) • L x := by
    have h1 : y' (L x) • w = L x := by
      rw [hy'x]; simp only [w, smul_smul]
      rw [show ((‖L x‖ : 𝕜) * ((‖L x‖⁻¹ : ℝ) : 𝕜)) = 1 by
        norm_cast; exact mul_inv_cancel₀ hLx_pos.ne', one_smul]
    simp only [L', add_apply, smul_apply, smulRight_apply, comp_apply, h1]
    rw [RCLike.ofReal_add, RCLike.ofReal_one, add_smul, one_smul]
  have hL'_ge : (1 + r) * (‖L‖ - r ^ 3) ≤ ‖L'‖ := by
    have h1 : ‖L' x‖ ≤ ‖L'‖ := by simpa [hx] using L'.le_opNorm x
    have h2 : ‖L' x‖ = (1 + r) * ‖L x‖ := by
      rw [hL'x, norm_smul, RCLike.norm_ofReal, abs_of_pos (by linarith)]
    exact ((mul_le_mul_of_nonneg_left hLx (by linarith)).trans_eq h2.symm).trans h1
  have hL_le_L' : ‖L‖ ≤ ‖L'‖ := by
    have : (1 + r) * r ^ 2 ≤ 1 := by nlinarith
    exact (show ‖L‖ ≤ (1 + r) * (‖L‖ - r ^ 3) by nlinarith).trans hL'_ge
  have hpoint : ∀ u : X, ‖L' u‖ ≤ ‖L u‖ + r * ‖y' (L u)‖ := fun u ↦ by
    have h := norm_add_le (L u) ((L' - L) u); rw [hdiff_u u] at h; simpa using h
  exact ⟨(x, y', L'), hx, hy', hLx, hdiff_norm, hL'_le, hL'_ge, hL_le_L', hpoint⟩

private lemma pow_three_pow_le_half_pow {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 16) (k d : ℕ) :
    a ^ (3 ^ (k + d)) ≤ (1 / 2 : ℝ) ^ d * a ^ (3 ^ k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : a ^ (3 ^ (k + d + 1)) ≤ (1 / 2 : ℝ) * a ^ (3 ^ (k + d)) := by
      have hexp : a ^ (3 ^ (k + d + 1)) = (a ^ (3 ^ (k + d))) ^ 2 * a ^ (3 ^ (k + d)) := by
        rw [pow_succ, pow_mul]; ring
      have hle1 : a ^ (3 ^ (k + d)) ≤ a := pow_le_of_le_one ha_pos.le (by linarith) (by positivity)
      have hnn : 0 ≤ a ^ (3 ^ (k + d)) := pow_nonneg ha_pos.le _
      rw [hexp]; exact mul_le_mul_of_nonneg_right (by nlinarith) hnn
    calc a ^ (3 ^ (k + (d + 1))) = a ^ (3 ^ (k + d + 1)) := by ring_nf
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d * a ^ (3 ^ k)) := hstep.trans (by gcongr)
      _ = (1 / 2 : ℝ) ^ (d + 1) * a ^ (3 ^ k) := by ring

private lemma sum_pow_three_pow_le {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 16) (k d : ℕ) :
    ∑ h ∈ Finset.range d, a ^ (3 ^ (k + h)) ≤ 2 * a ^ (3 ^ k) := by
  calc ∑ h ∈ Finset.range d, a ^ (3 ^ (k + h))
        ≤ (∑ h ∈ Finset.range d, (1 / 2 : ℝ) ^ h) * a ^ (3 ^ k) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun h _ ↦
            pow_three_pow_le_half_pow ha_pos ha_le k h
    _ ≤ 2 * a ^ (3 ^ k) := by
      gcongr; rw [geom_sum_eq (by norm_num)]
      have hgeom : ((1 / 2 : ℝ) ^ d - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ d := by ring
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d by positivity]

private lemma exists_ultrafilter_doubleDual_limit (x : ℕ → X) (hx : ∀ j, ‖x j‖ = 1) :
    ∃ z : StrongDual 𝕜 (StrongDual 𝕜 X), z ∈ Metric.closedBall 0 1 ∧
      ∀ f : StrongDual 𝕜 X, Tendsto (fun j ↦ f (x j)) (Filter.hyperfilter ℕ) (𝓝 (z f)) := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hlim : ∀ f : StrongDual 𝕜 X,
      ∃ c ∈ Metric.closedBall (0 : 𝕜) ‖f‖, Tendsto (fun j ↦ f (x j)) U (𝓝 c) := fun f ↦
    (isCompact_closedBall (0 : 𝕜) ‖f‖).ultrafilter_le_nhds (U.map (fun j ↦ f (x j))) <|
      Filter.le_principal_iff.mpr <| Filter.mem_map.mpr <| Filter.Eventually.of_forall fun j ↦ by
        simpa [mem_closedBall_zero_iff, hx j] using f.le_opNorm (x j)
  let zFun : StrongDual 𝕜 X → 𝕜 := fun f ↦ (hlim f).choose
  have hz_t : ∀ f, Tendsto (fun j ↦ f (x j)) U (𝓝 (zFun f)) := fun f ↦ (hlim f).choose_spec.2
  let zLin : StrongDual 𝕜 X →ₗ[𝕜] 𝕜 :=
    { toFun := zFun
      map_add' := fun f g ↦ tendsto_nhds_unique (hz_t (f + g))
        (by simpa only [add_apply] using (hz_t f).add (hz_t g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hz_t (c • f))
        (by simpa only [smul_apply, smul_eq_mul, RingHom.id_apply] using (hz_t f).const_mul c) }
  let z : StrongDual 𝕜 (StrongDual 𝕜 X) := zLin.mkContinuous 1 fun f ↦ by
    simpa [zLin, zFun] using mem_closedBall_zero_iff.mp (hlim f).choose_spec.1
  exact ⟨z, mem_closedBall_zero_iff.mpr (zLin.mkContinuous_norm_le zero_le_one _), hz_t⟩

private lemma exists_norm_sub_lt_and_isNormAttaining_secondAdjoint_of_norm_eq_one [CompleteSpace Y]
    (T : X →L[𝕜] Y) (hT : ‖T‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : X →L[𝕜] Y) (z : StrongDual 𝕜 (StrongDual 𝕜 X)),
      ‖S - T‖ < ε ∧ z ∈ Metric.closedBall 0 1 ∧
        ‖secondAdjoint S z‖ = ‖secondAdjoint S‖ ∧ ‖secondAdjoint S‖ = ‖S‖ := by
  set a : ℝ := min (1 / 16) (ε / 8)
  have ha_pos : 0 < a := lt_min (by norm_num) (by linarith)
  have ha_le : a ≤ 1 / 16 := min_le_left _ _
  have ha_eps : a ≤ ε / 8 := min_le_right _ _
  let α : ℕ → ℝ := fun k ↦ a ^ (3 ^ k)
  have hα_pos : ∀ k, 0 < α k := fun k ↦ pow_pos ha_pos _
  have hα_le : ∀ k, α k ≤ 1 / 16 := fun k ↦
    (pow_le_of_le_one ha_pos.le (by linarith) (by positivity)).trans ha_le
  have hα_succ : ∀ k, α (k + 1) = (α k) ^ 3 := fun k ↦ by dsimp [α]; rw [pow_succ, pow_mul]
  have hα_anti : Antitone α := fun m n hmn ↦
    pow_le_pow_of_le_one ha_pos.le (by linarith) (Nat.pow_le_pow_right (by norm_num) hmn)
  have hα_tendsto : Tendsto α atTop (𝓝 0) := squeeze_zero (fun k ↦ (hα_pos k).le)
    (fun k ↦ by simpa only [α, zero_add] using pow_three_pow_le_half_pow ha_pos ha_le 0 k)
    (by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (a ^ (3 ^ 0)))
  let build : ℕ → { L : X →L[𝕜] Y // 1 ≤ ‖L‖ } := fun k ↦ Nat.rec ⟨T, hT.ge⟩ (fun n prev ↦
    let h := lindenstrauss_step prev.val prev.property (hα_pos n) (hα_le n)
    ⟨h.choose.2.2, prev.property.trans h.choose_spec.2.2.2.2.2.2.1⟩) k
  let Tseq : ℕ → X →L[𝕜] Y := fun k ↦ (build k).val
  let hstep (k : ℕ) := lindenstrauss_step (build k).val (build k).property (hα_pos k) (hα_le k)
  let x : ℕ → X := fun k ↦ (hstep k).choose.1
  let y' : ℕ → StrongDual 𝕜 Y := fun k ↦ (hstep k).choose.2.1
  have hT0 : Tseq 0 = T := rfl
  have hx_norm : ∀ k, ‖x k‖ = 1 := fun k ↦ (hstep k).choose_spec.1
  have hy'_norm : ∀ k, ‖y' k‖ = 1 := fun k ↦ (hstep k).choose_spec.2.1
  have hTx_ge : ∀ k, ‖Tseq k‖ - α k ^ 3 ≤ ‖Tseq k (x k)‖ := fun k ↦ (hstep k).choose_spec.2.2.1
  have hTdiff : ∀ k, ‖Tseq (k + 1) - Tseq k‖ ≤ α k * ‖Tseq k‖ :=
    fun k ↦ (hstep k).choose_spec.2.2.2.1
  have hTnorm_le : ∀ k, ‖Tseq (k + 1)‖ ≤ (1 + α k) * ‖Tseq k‖ :=
    fun k ↦ (hstep k).choose_spec.2.2.2.2.1
  have hTnorm_ge : ∀ k, (1 + α k) * (‖Tseq k‖ - α k ^ 3) ≤ ‖Tseq (k + 1)‖ :=
    fun k ↦ (hstep k).choose_spec.2.2.2.2.2.1
  have hTnorm_mono : Monotone fun k ↦ ‖Tseq k‖ :=
    monotone_nat_of_le_succ fun k ↦ (hstep k).choose_spec.2.2.2.2.2.2.1
  have hTpoint : ∀ k (u : X), ‖Tseq (k + 1) u‖ ≤ ‖Tseq k u‖ + α k * ‖y' k (Tseq k u)‖ :=
    fun k ↦ (hstep k).choose_spec.2.2.2.2.2.2.2
  have hsum_lt : ∀ k, ∑ h ∈ Finset.range k, α h ≤ 1 / 8 := fun k ↦ by
    have h1 := sum_pow_three_pow_le ha_pos ha_le 0 k
    simp only [zero_add, pow_zero, pow_one] at h1; dsimp [α]; linarith
  have hTnorm_mul : ∀ k, ‖Tseq k‖ * (1 - ∑ h ∈ Finset.range k, α h) ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp [hT0, hT]
    | succ k ih =>
      rw [Finset.sum_range_succ]; set s := ∑ h ∈ Finset.range k, α h
      have hs_nn : 0 ≤ s := Finset.sum_nonneg fun h _ ↦ (hα_pos h).le
      have h1s' : 0 ≤ 1 - (s + α k) := by
        have := hsum_lt (k + 1); rw [Finset.sum_range_succ] at this; linarith
      have hprod : (1 + α k) * (1 - (s + α k)) ≤ 1 - s := by nlinarith [hα_pos k]
      linarith [mul_le_mul_of_nonneg_right (hTnorm_le k) h1s',
        mul_le_mul_of_nonneg_left hprod (norm_nonneg (Tseq k))]
  have hTdiff_two : ∀ k, ‖Tseq (k + 1) - Tseq k‖ ≤ 2 * α k := fun k ↦ by
    have h2 : ‖Tseq k‖ ≤ 2 := by nlinarith [hTnorm_mul k, hsum_lt k, norm_nonneg (Tseq k)]
    linarith [hTdiff k, mul_le_mul_of_nonneg_left h2 (hα_pos k).le]
  have hTdist : ∀ k d, ‖Tseq (k + d) - Tseq k‖ ≤ 4 * α k := fun k d ↦ by
    have hsum : ‖Tseq (k + d) - Tseq k‖ ≤ 2 * ∑ h ∈ Finset.range d, α (k + h) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, mul_add]
        have htri := norm_add_le (Tseq (k + d + 1) - Tseq (k + d)) (Tseq (k + d) - Tseq k)
        rw [show (Tseq (k + d + 1) - Tseq (k + d)) + (Tseq (k + d) - Tseq k) =
            Tseq (k + (d + 1)) - Tseq k by abel_nf] at htri
        linarith [hTdiff_two (k + d)]
    linarith [sum_pow_three_pow_le ha_pos ha_le k d]
  have hCauchy : CauchySeq Tseq :=
    cauchySeq_of_le_geometric (1 / 2) (2 * a) (by norm_num) fun k ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      have hpow : α k ≤ (1 / 2 : ℝ) ^ k * a := by
        simpa only [α, zero_add, pow_zero, pow_one] using pow_three_pow_le_half_pow ha_pos ha_le 0 k
      linarith [hTdiff_two k]
  obtain ⟨S, hS_tendsto⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hS_dist : ∀ k, ‖S - Tseq k‖ ≤ 4 * α k := fun k ↦
    le_of_tendsto (((hS_tendsto.comp (tendsto_add_atTop_nat k)).sub tendsto_const_nhds).norm)
      (Eventually.of_forall fun d ↦ by
        simpa only [Function.comp_apply, add_comm d k] using hTdist k d)
  have hST_lt : ‖S - T‖ < ε := by
    linarith [show ‖S - T‖ ≤ 4 * a by simpa [hT0, α] using hS_dist 0]
  have hkey : ∀ k j, k < j → ‖S‖ - 7 * α k ^ 2 - 8 * α k ≤ ‖y' k (S (x j))‖ := by
    intro k j hkj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    have htri : ‖Tseq (k + 1 + d) (x (k + 1 + d))‖ - ‖Tseq (k + 1) (x (k + 1 + d))‖ ≤
        4 * α (k + 1) := by
      have h1 : ‖Tseq (k + 1 + d) (x (k + 1 + d))‖ - ‖Tseq (k + 1) (x (k + 1 + d))‖ ≤
          ‖(Tseq (k + 1 + d) - Tseq (k + 1)) (x (k + 1 + d))‖ := by
        simpa only [sub_apply] using
          norm_sub_norm_le (Tseq (k + 1 + d) (x (k + 1 + d))) (Tseq (k + 1) (x (k + 1 + d)))
      exact h1.trans ((le_opNorm _ _).trans (by rw [hx_norm, mul_one]; exact hTdist (k + 1) d))
    have hαj_le : α (k + 1 + d) ^ 3 ≤ α (k + 1) :=
      (pow_le_pow_left₀ (hα_pos _).le (hα_anti (Nat.le_add_right _ _)) 3).trans
        (pow_le_of_le_one (hα_pos _).le ((hα_le (k + 1)).trans (by norm_num)) (by norm_num))
    have hlower : (1 + α k) * ‖Tseq k‖ - 7 * α k ^ 3 ≤ ‖Tseq (k + 1) (x (k + 1 + d))‖ := by
      have := hTnorm_mono (Nat.le_add_right (k + 1) d)
      have := hTx_ge (k + 1 + d); have := hTnorm_ge k; have := hα_le k
      have : 0 ≤ α k ^ 3 := by positivity
      rw [hα_succ k] at htri hαj_le; nlinarith
    have hupper : ‖Tseq (k + 1) (x (k + 1 + d))‖ ≤
        ‖Tseq k‖ + α k * ‖y' k (Tseq k (x (k + 1 + d)))‖ := by
      have : ‖Tseq k (x (k + 1 + d))‖ ≤ ‖Tseq k‖ := by
        simpa [hx_norm] using (Tseq k).le_opNorm (x (k + 1 + d))
      linarith [hTpoint k (x (k + 1 + d))]
    have hy'Tk : ‖Tseq k‖ - 7 * α k ^ 2 ≤ ‖y' k (Tseq k (x (k + 1 + d)))‖ :=
      le_of_mul_le_mul_left (by nlinarith : α k * (‖Tseq k‖ - 7 * α k ^ 2) ≤ _) (hα_pos k)
    have hS_sub : ‖S‖ - ‖Tseq k‖ ≤ 4 * α k := (norm_sub_norm_le _ _).trans (hS_dist k)
    have hy'S : ‖y' k (Tseq k (x (k + 1 + d)))‖ - ‖y' k (S (x (k + 1 + d)))‖ ≤ 4 * α k := by
      have h1 : ‖y' k (Tseq k (x (k + 1 + d)))‖ - ‖y' k (S (x (k + 1 + d)))‖ ≤
          ‖y' k ((Tseq k - S) (x (k + 1 + d)))‖ := by
        simpa only [map_sub, sub_apply] using
          norm_sub_norm_le (y' k (Tseq k (x (k + 1 + d)))) (y' k (S (x (k + 1 + d))))
      refine h1.trans (((y' k).le_opNorm _).trans ?_)
      refine (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)).trans ?_
      rw [hy'_norm, hx_norm, mul_one, one_mul, norm_sub_rev]; exact hS_dist k
    linarith
  obtain ⟨z, hz_ball, hz_tendsto⟩ := exists_ultrafilter_doubleDual_limit (𝕜 := 𝕜) x hx_norm
  have hS_le_z : ‖S‖ ≤ ‖secondAdjoint S z‖ := by
    have hbound : ∀ k, ‖S‖ - 7 * α k ^ 2 - 8 * α k ≤ ‖secondAdjoint S z‖ := fun k ↦
      (ge_of_tendsto (hz_tendsto ((y' k).comp S)).norm <|
        Nat.hyperfilter_le_atTop ((Filter.eventually_gt_atTop k).mono fun j hj ↦ hkey k j hj)).trans
        (by simpa [hy'_norm k] using (secondAdjoint S z).le_opNorm (y' k))
    have hlhs : Tendsto (fun k ↦ ‖S‖ - 7 * α k ^ 2 - 8 * α k) atTop (𝓝 ‖S‖) := by
      simpa using ((tendsto_const_nhds (x := ‖S‖)).sub
        ((hα_tendsto.pow 2).const_mul 7)).sub (hα_tendsto.const_mul 8)
    exact le_of_tendsto_of_tendsto' hlhs tendsto_const_nhds hbound
  have hnorm_eq : ‖secondAdjoint S z‖ = ‖secondAdjoint S‖ := by
    refine le_antisymm ?_ ((norm_secondAdjoint S).symm ▸ hS_le_z)
    exact ((secondAdjoint S).le_opNorm z).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz_ball))
  exact ⟨S, z, hST_lt, hz_ball, hnorm_eq, norm_secondAdjoint S⟩

/-- **Lindenstrauss's theorem (quantitative form)**: for any normed space `X`, Banach space `Y`
over `ℝ` or `ℂ`, bounded linear operator `T : X →L[𝕜] Y`, and `ε > 0`, there exists
`S : X →L[𝕜] Y` within `ε` of `T` whose second adjoint `S**` attains its operator norm at some
point of the closed unit ball of `X**`. -/
theorem exists_norm_sub_lt_and_isNormAttaining_secondAdjoint [CompleteSpace Y]
    (T : X →L[𝕜] Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : X →L[𝕜] Y) (z : StrongDual 𝕜 (StrongDual 𝕜 X)),
      ‖S - T‖ < ε ∧ z ∈ Metric.closedBall 0 1 ∧
        ‖secondAdjoint S z‖ = ‖secondAdjoint S‖ ∧ ‖secondAdjoint S‖ = ‖S‖ := by
  by_cases hT : T = 0
  · subst hT; exact ⟨0, 0, by simpa using hε, by simp, by simp, by simp⟩
  · have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
    set T₀ : X →L[𝕜] Y := ((‖T‖⁻¹ : ℝ) : 𝕜) • T
    have hT₀ : ‖T₀‖ = 1 := by simp [T₀, norm_smul, inv_mul_cancel₀ hT_pos.ne']
    obtain ⟨S₀, z, hS₀T₀, hz, hnorm₀, -⟩ :=
      exists_norm_sub_lt_and_isNormAttaining_secondAdjoint_of_norm_eq_one T₀ hT₀ (div_pos hε hT_pos)
    set S : X →L[𝕜] Y := ((‖T‖ : ℝ) : 𝕜) • S₀
    have hST : S - T = ((‖T‖ : ℝ) : 𝕜) • (S₀ - T₀) := by
      rw [smul_sub]; congr 1; simp only [T₀, smul_smul]
      rw [show ((‖T‖ : ℝ) : 𝕜) * ((‖T‖⁻¹ : ℝ) : 𝕜) = 1 by
        norm_cast; exact mul_inv_cancel₀ hT_pos.ne', one_smul]
    have hST_lt : ‖S - T‖ < ε := by
      rw [hST, norm_smul, RCLike.norm_ofReal, abs_of_pos hT_pos]
      exact (mul_lt_mul_of_pos_left hS₀T₀ hT_pos).trans_eq (mul_div_cancel₀ ε hT_pos.ne')
    exact ⟨S, z, hST_lt, hz, by simp only [S, secondAdjoint_smul, smul_apply, norm_smul, hnorm₀],
      norm_secondAdjoint S⟩

/-- **Lindenstrauss's theorem**: for any normed space `X` and Banach space `Y` over `ℝ` or `ℂ`,
the continuous linear operators `T : X →L[𝕜] Y` whose second adjoint `T**` is norm-attaining
form a dense subset of `X →L[𝕜] Y`. -/
theorem dense_setOf_isNormAttaining_secondAdjoint [CompleteSpace Y] :
    Dense {T : X →L[𝕜] Y | IsNormAttaining (secondAdjoint T)} := by
  rw [Metric.dense_iff]; intro T ε hε
  obtain ⟨S, z, hST, hz, hnorm, -⟩ := exists_norm_sub_lt_and_isNormAttaining_secondAdjoint T hε
  exact ⟨S, Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hST), z, hz, hnorm⟩

end Lindenstrauss

/-! ### Positive and negative `Nontrivial` witnesses for `IsNormAttaining` -/

section Witnesses

/-- Positive witness: the identity operator on `ℝ` attains its norm at `1`. -/
theorem isNormAttaining_id_real : IsNormAttaining (_root_.ContinuousLinearMap.id ℝ ℝ) :=
  ⟨1, by simp, by simp⟩

private lemma ellOne_hasSum_abs (x : lp (fun _ : ℕ ↦ ℝ) 1) : HasSum (fun n ↦ |x n|) ‖x‖ := by
  simpa [Real.norm_eq_abs] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x

private lemma ellOne_weight_norm_le (n : ℕ) (r : ℝ) :
    ‖((n + 1 : ℝ) / (n + 2)) * r‖ ≤ |r| := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))

private lemma ellOne_summable_weight_mul (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) / (n + 2)) * x n :=
  (ellOne_hasSum_abs x).summable.of_norm_bounded fun n ↦ ellOne_weight_norm_le n (x n)

/-- A bounded linear functional of norm `1` on `ℓ¹(ℕ; ℝ)`, given by
`x ↦ ∑' n, ((n + 1) / (n + 2)) * x n`, which does not attain its norm on the closed unit ball. -/
noncomputable def nonNormAttainingEllOneFunctional : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' n : ℕ, ((n + 1 : ℝ) / (n + 2)) * x n
      map_add' := fun x y ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, mul_add]
        exact (ellOne_summable_weight_mul x).tsum_add (ellOne_summable_weight_mul y)
      map_smul' := fun c x ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + 2)) * (c * x n)) =
            fun n : ℕ ↦ c * (((n + 1 : ℝ) / (n + 2)) * x n) by ext n; ring, tsum_mul_left] } 1
    fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have habs := ellOne_hasSum_abs x; have hsn := (ellOne_summable_weight_mul x).norm
      exact (norm_tsum_le_tsum_norm hsn).trans <|
        (hsn.tsum_le_tsum (fun n ↦ ellOne_weight_norm_le n (x n)) habs.summable).trans_eq
          habs.tsum_eq

@[simp]
theorem nonNormAttainingEllOneFunctional_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    nonNormAttainingEllOneFunctional x = ∑' n : ℕ, ((n + 1 : ℝ) / (n + 2)) * x n := by rfl

/-- The operator norm of `nonNormAttainingEllOneFunctional` equals `1`. -/
@[simp]
theorem norm_nonNormAttainingEllOneFunctional : ‖nonNormAttainingEllOneFunctional‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  by_contra hlt; push Not at hlt
  have hgap : 0 < 1 - ‖nonNormAttainingEllOneFunctional‖ := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - ‖nonNormAttainingEllOneFunctional‖))
  let eN : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single (E := fun _ : ℕ ↦ ℝ) 1 N (1 : ℝ)
  have hval : nonNormAttainingEllOneFunctional eN = (N + 1 : ℝ) / (N + 2) := by
    rw [nonNormAttainingEllOneFunctional_apply,
      tsum_eq_single N fun m hm ↦ by simp [eN, Pi.single_eq_of_ne hm]]; simp [eN]
  have hle : (N + 1 : ℝ) / (N + 2) ≤ ‖nonNormAttainingEllOneFunctional‖ := by
    have h1 := nonNormAttainingEllOneFunctional.le_opNorm eN
    rw [hval, show ‖eN‖ = 1 by simp [eN], mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at h1; exact h1
  have hN' : 1 < (N : ℝ) * (1 - ‖nonNormAttainingEllOneFunctional‖) := (div_lt_iff₀ hgap).mp hN
  linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < N + 2)).mpr
    (show ‖nonNormAttainingEllOneFunctional‖ * (N + 2) < N + 1 by nlinarith)]

/-- Negative witness: `nonNormAttainingEllOneFunctional` does not attain its norm on the closed
unit ball of `ℓ¹(ℕ; ℝ)`. -/
theorem not_isNormAttaining_nonNormAttainingEllOneFunctional :
    ¬ IsNormAttaining nonNormAttainingEllOneFunctional := by
  rintro ⟨x, hx_ball, hxeq⟩
  rw [mem_closedBall_zero_iff] at hx_ball
  rw [norm_nonNormAttainingEllOneFunctional, nonNormAttainingEllOneFunctional_apply] at hxeq
  have hx_ne : x ≠ 0 := by intro h0; subst h0; simp at hxeq
  obtain ⟨n₀, hn₀⟩ : ∃ n : ℕ, x n ≠ 0 := by
    by_contra h; push Not at h; exact hx_ne (lp.ext (funext h))
  have habs := ellOne_hasSum_abs x; have hsn := (ellOne_summable_weight_mul x).norm
  have hlt : ∑' n : ℕ, ‖((n + 1 : ℝ) / (n + 2)) * x n‖ < ∑' n : ℕ, |x n| := by
    refine hsn.tsum_lt_tsum (i := n₀) (fun n ↦ ellOne_weight_norm_le n (x n)) ?_ habs.summable
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_lt_of_lt_one_left (abs_pos.mpr hn₀) ((div_lt_one (by positivity)).mpr (by linarith))
  have hbound : ‖∑' n : ℕ, ((n + 1 : ℝ) / (n + 2)) * x n‖ < 1 :=
    (norm_tsum_le_tsum_norm hsn).trans_lt (hlt.trans_le (habs.tsum_eq.le.trans hx_ball))
  linarith

end Witnesses
end PaperLib.ContinuousLinearMap
