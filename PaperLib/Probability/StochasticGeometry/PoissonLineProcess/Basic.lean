/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Geometry.Integral.BuffonNeedle
public import Mathlib.Analysis.Convex.Segment

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Normal-Offset Planar Lines and the Cauchy–Crofton Chord-Length Identity

This module develops the normal-offset arc-length isometric parameterization `planarLineParam`,
affine line carrier `planarLineCarrier`, parameter-space orientation folding and reflection maps
(`planarLineFold`, `planarLineUnfold`, `planarLineSwapAngle`) relating the positive-offset cylinder
$[0, 2\pi) \times (0, \infty)$ to the signed-offset strip $[0, \pi) \times \mathbb{R}$, the polar
frame measurable equivalence `polarFrameEquiv`, and the planar Cauchy–Crofton chord-length identity
`lintegral_planarChordLengthENN` / `integral_planarChordLength` on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.Geometry.planarLineParam`, `PaperLib.Geometry.isometry_planarLineParam`,
  `PaperLib.Geometry.planarLineCarrier`: normal-offset arc-length isometric parameterization
  $v \mapsto r(\cos\theta, \sin\theta) + v(-\sin\theta, \cos\theta)$, the affine line
  $\{x \in \mathbb{R}^2 \mid \langle u(\theta), x \rangle = r\}$, and its distance, convexity,
  translation, periodicity, ball-hitting, and segment-hitting properties.
- `PaperLib.Geometry.planarLineFold`, `PaperLib.Geometry.planarLineUnfold`,
  `PaperLib.Geometry.planarLineSwapAngle`, `PaperLib.Geometry.map_planarLineFold_cylinder_volume`,
  `PaperLib.Geometry.map_planarLineUnfold_strip_volume`,
  `PaperLib.Geometry.map_planarLineSwapAngle_strip_volume`: orientation-folding and complementary
  angle reflection maps unifying the $[0, 2\pi) \times (0, \infty)$ cylinder and
  $[0, \pi) \times \mathbb{R}$ strip parameter spaces with exact Lebesgue measure preservation.
- `PaperLib.Geometry.polarFrameEquiv`, `PaperLib.Geometry.measurePreserving_polarFrameEquiv`:
  Borel measurable equivalence $\mathbb{R} \times \mathbb{R} \simeq_{\mathrm{m}} \mathbb{R}^2$
  induced by the polar orthonormal frame and preservation of planar Lebesgue volume.
- `PaperLib.Geometry.planarChordLengthENN`, `PaperLib.Geometry.planarChordLength`,
  `PaperLib.Geometry.planarChordLengthENN_eq_hausdorffMeasure_one`: extended and real chord lengths
  of `planarLineCarrier θ r ∩ S` via one-dimensional Lebesgue and Hausdorff measures.
- `PaperLib.Geometry.lintegral_planarChordLengthENN`,
  `PaperLib.Geometry.lintegral_planarChordLengthENN_strip`,
  `PaperLib.Geometry.integral_planarChordLength`: planar Cauchy–Crofton identity
  $\int_0^{2\pi} \int_0^\infty |L(\theta, r) \cap S|_1 \,dr\,d\theta = \pi\,\mathrm{Area}(S)$
  for measurable subsets $S \subseteq \mathbb{R}^2$.
- `PaperLib.Geometry.planarChordLengthENN_closedBall`,
  `PaperLib.Geometry.lintegral_planarChordLengthENN_closedBall`: closed-disk benchmark evaluation
  and nontrivial chord-length separation witnesses.

## References

- R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008,
  DOI `10.1007/978-3-540-78859-1`.
- L. A. Santaló, *Integral Geometry and Geometric Probability*, 2nd ed., Cambridge University
  Press, 2004, DOI `10.1017/cbo9780511617331`.
- S. N. Chiu, D. Stoyan, W. S. Kendall, and J. Mecke, *Stochastic Geometry and its Applications*,
  Wiley, 2013, DOI `10.1002/9781118658222`.
- R. E. Miles, *Random Polygons Determined by Random Lines in a Plane*, PNAS 52 (1964), 901–907,
  DOI `10.1073/pnas.52.4.901`, and *The various aggregates of random polygons determined by random
  lines in a plane*, Adv. Math. 10 (1973), 256–290, DOI `10.1016/0001-8708(73)90110-2`.
* Mohammad Taha Shah, Ankit Kumar, Gourab Ghatak, Shobha Sundar Ram, *Impact of Urban Street
  Geometry on the Detection Probability of Automotive Radars*, arXiv:2312.05623 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Geometry

section NormalOffsetLines

/-- Normal-offset parameterization $\gamma_{\theta, r}(v) = r(\cos\theta, \sin\theta) +
v(-\sin\theta, \cos\theta)$ of an affine line in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarLineParam (θ r v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  r • polarUnitVec θ + v • polarOrthVec θ

/-- Definitional equation for `PaperLib.Geometry.planarLineParam`. -/
lemma planarLineParam_def (θ r v : ℝ) :
    planarLineParam θ r v = r • polarUnitVec θ + v • polarOrthVec θ := rfl

/-- First Cartesian coordinate of `PaperLib.Geometry.planarLineParam`. -/
@[simp, grind =]
theorem planarLineParam_apply_zero (θ r v : ℝ) :
    planarLineParam θ r v 0 = r * Real.cos θ - v * Real.sin θ := by
  simp only [planarLineParam_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    polarUnitVec_apply_zero, polarOrthVec_apply_zero]
  ring

/-- Second Cartesian coordinate of `PaperLib.Geometry.planarLineParam`. -/
@[simp, grind =]
theorem planarLineParam_apply_one (θ r v : ℝ) :
    planarLineParam θ r v 1 = r * Real.sin θ + v * Real.cos θ := by
  simp only [planarLineParam_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    polarUnitVec_apply_one, polarOrthVec_apply_one]

/-- Squared Euclidean norm of `PaperLib.Geometry.planarLineParam θ r v` equals $r^2 + v^2$. -/
@[simp, grind =]
theorem norm_sq_planarLineParam (θ r v : ℝ) :
    ‖planarLineParam θ r v‖ ^ 2 = r ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, planarLineParam_apply_zero,
    planarLineParam_apply_one]
  linear_combination (r ^ 2 + v ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Normal inner-product coordinate of `PaperLib.Geometry.planarLineParam θ r v` along
`polarUnitVec θ`. -/
@[simp, grind =]
theorem inner_polarUnitVec_planarLineParam (θ r v : ℝ) :
    ⟪polarUnitVec θ, planarLineParam θ r v⟫ = r := by
  have hself : ⟪polarUnitVec θ, polarUnitVec θ⟫ = 1 :=
    OrientedLine.inner_dir_self (⟨polarUnitVec θ, polarUnitVec_mem_sphere θ⟩, 0)
  have horth : ⟪polarUnitVec θ, polarOrthVec θ⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_polarOrthVec_polarUnitVec θ
  rw [planarLineParam_def, inner_add_right, inner_smul_right, inner_smul_right, hself, horth,
    mul_one, mul_zero, add_zero]

/-- Tangent inner-product coordinate of `PaperLib.Geometry.planarLineParam θ r v` along
`polarOrthVec θ`. -/
@[simp, grind =]
theorem inner_polarOrthVec_planarLineParam (θ r v : ℝ) :
    ⟪polarOrthVec θ, planarLineParam θ r v⟫ = v := by
  have hself : ⟪polarOrthVec θ, polarOrthVec θ⟫ = 1 :=
    OrientedLine.inner_dir_self (⟨polarOrthVec θ, polarOrthVec_mem_sphere θ⟩, 0)
  rw [planarLineParam_def, inner_add_right, inner_smul_right, inner_smul_right,
    inner_polarOrthVec_polarUnitVec, hself, mul_zero, mul_one, zero_add]

private lemma polarUnitVec_add_pi (θ : ℝ) :
    polarUnitVec (θ + Real.pi) = -polarUnitVec θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

private lemma polarOrthVec_add_pi (θ : ℝ) :
    polarOrthVec (θ + Real.pi) = -polarOrthVec θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Antipodal symmetry $\gamma_{\theta + \pi, -r}(-v) = \gamma_{\theta, r}(v)$. -/
@[simp, grind =]
theorem planarLineParam_add_pi (θ r v : ℝ) :
    planarLineParam (θ + Real.pi) (-r) (-v) = planarLineParam θ r v := by
  rw [planarLineParam_def, polarUnitVec_add_pi, polarOrthVec_add_pi, smul_neg, neg_smul, neg_neg,
    smul_neg, neg_smul, neg_neg, ← planarLineParam_def]

/-- Joint continuity of $(\theta, r, v) \mapsto \gamma_{\theta, r}(v)$. -/
@[continuity, fun_prop]
theorem continuous_planarLineParam :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ planarLineParam p.1 p.2.1 p.2.2) :=
  (continuous_fst.comp continuous_snd).smul (continuous_polarUnitVec.comp continuous_fst) |>.add
    ((continuous_snd.comp continuous_snd).smul (continuous_polarOrthVec.comp continuous_fst))

/-- Joint Borel measurability of $(\theta, r, v) \mapsto \gamma_{\theta, r}(v)$. -/
@[fun_prop]
theorem measurable_planarLineParam :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ planarLineParam p.1 p.2.1 p.2.2) :=
  continuous_planarLineParam.measurable

/-- `PaperLib.Geometry.planarLineParam θ r` is an `Isometry` from $\mathbb{R}$ into
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_planarLineParam (θ r : ℝ) : Isometry (planarLineParam θ r) := by
  refine Isometry.of_dist_eq fun v₁ v₂ ↦ ?_
  rw [dist_eq_norm, Real.dist_eq]
  have hdiff : planarLineParam θ r v₁ - planarLineParam θ r v₂ =
      (v₁ - v₂) • polarOrthVec θ := by
    rw [planarLineParam_def, planarLineParam_def, sub_smul]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, norm_polarOrthVec, mul_one]

/-- Affine line $L(\theta, r) = \{x \in \mathbb{R}^2 \mid \langle u(\theta), x \rangle = r\}$. -/
@[expose] def planarLineCarrier (θ r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ⟪polarUnitVec θ, x⟫ = r}

/-- Definitional equation for `PaperLib.Geometry.planarLineCarrier`. -/
lemma planarLineCarrier_def (θ r : ℝ) :
    planarLineCarrier θ r = {x | ⟪polarUnitVec θ, x⟫ = r} := rfl

/-- Cartesian coordinate characterization $x_0 \cos\theta + x_1 \sin\theta = r$ for
`PaperLib.Geometry.planarLineCarrier`. -/
@[simp, grind =]
theorem mem_planarLineCarrier_iff {θ r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarLineCarrier θ r ↔ x 0 * Real.cos θ + x 1 * Real.sin θ = r := by
  rw [planarLineCarrier_def, Set.mem_ofPred_eq, ← polarCoordProjUnit_def, polarCoordProjUnit_eq]

/-- Range representation $L(\theta, r) = \mathrm{range}(\gamma_{\theta, r})$. -/
theorem planarLineCarrier_eq_range (θ r : ℝ) :
    planarLineCarrier θ r = Set.range (planarLineParam θ r) := by
  ext x
  constructor
  · intro hx
    refine ⟨⟪polarOrthVec θ, x⟫, ?_⟩
    rw [planarLineParam_def, ← hx, ← polarCoordProjUnit_def, ← polarCoordProjOrth_def,
      polarCoordProjUnit_smul_add_polarCoordProjOrth_smul]
  · rintro ⟨v, rfl⟩
    rw [planarLineCarrier_def, Set.mem_ofPred_eq, inner_polarUnitVec_planarLineParam]

/-- Identification of `PaperLib.Geometry.planarLineCarrier θ r` with
`(needleOrientedLine θ r).carrier`. -/
theorem planarLineCarrier_eq_carrier_needleOrientedLine (θ r : ℝ) :
    planarLineCarrier θ r = (needleOrientedLine θ r).carrier := by
  rw [planarLineCarrier_eq_range]
  ext x
  rw [OrientedLine.mem_carrier_iff, orthBase_needleOrientedLine, dir_needleOrientedLine]
  simp only [Set.mem_range, planarLineParam_def, eq_comm]

/-- Identification of `PaperLib.Geometry.planarLineCarrier θ r` with the Euclidean image of
`orthNeedleLine θ r`. -/
theorem planarLineCarrier_eq_image_orthNeedleLine (θ r : ℝ) :
    planarLineCarrier θ r = complexEuclideanEquiv '' orthNeedleLine θ r := by
  rw [planarLineCarrier_eq_carrier_needleOrientedLine, carrier_needleOrientedLine]

/-- Every affine line `PaperLib.Geometry.planarLineCarrier θ r` is closed in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_planarLineCarrier (θ r : ℝ) : IsClosed (planarLineCarrier θ r) :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- Every affine line `PaperLib.Geometry.planarLineCarrier θ r` is Borel measurable. -/
theorem measurableSet_planarLineCarrier (θ r : ℝ) : MeasurableSet (planarLineCarrier θ r) :=
  (isClosed_planarLineCarrier θ r).measurableSet

/-- Antipodal invariance $L(\theta + \pi, -r) = L(\theta, r)$. -/
@[simp, grind =]
theorem planarLineCarrier_add_pi (θ r : ℝ) :
    planarLineCarrier (θ + Real.pi) (-r) = planarLineCarrier θ r := by
  ext x
  rw [planarLineCarrier_def, planarLineCarrier_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    polarUnitVec_add_pi, inner_neg_left, neg_inj]

/-- Antipodal invariance $L(\theta - \pi, -r) = L(\theta, r)$. -/
@[simp, grind =]
theorem planarLineCarrier_sub_pi (θ r : ℝ) :
    planarLineCarrier (θ - Real.pi) (-r) = planarLineCarrier θ r := by
  have h := planarLineCarrier_add_pi (θ - Real.pi) (-r)
  simpa [sub_add_cancel, neg_neg] using h.symm

/-- $2\pi$-periodicity $L(\theta + 2\pi, r) = L(\theta, r)$. -/
@[simp, grind =]
theorem planarLineCarrier_add_two_pi (θ r : ℝ) :
    planarLineCarrier (θ + 2 * Real.pi) r = planarLineCarrier θ r := by
  rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, ← neg_neg r,
    planarLineCarrier_add_pi, neg_neg, planarLineCarrier_add_pi]

/-- $2\pi$-periodicity $L(\theta - 2\pi, r) = L(\theta, r)$. -/
@[simp, grind =]
theorem planarLineCarrier_sub_two_pi (θ r : ℝ) :
    planarLineCarrier (θ - 2 * Real.pi) r = planarLineCarrier θ r := by
  have h := planarLineCarrier_add_two_pi (θ - 2 * Real.pi) r
  simpa [sub_add_cancel] using h.symm

/-- The orthogonal basepoint $r\,u(\theta)$ lies on `PaperLib.Geometry.planarLineCarrier θ r`. -/
theorem smul_polarUnitVec_mem_planarLineCarrier (θ r : ℝ) :
    r • polarUnitVec θ ∈ planarLineCarrier θ r := by
  have h := inner_polarUnitVec_planarLineParam θ r 0
  rw [planarLineParam_def, zero_smul, add_zero] at h
  exact h

/-- Every affine line `PaperLib.Geometry.planarLineCarrier θ r` is nonempty. -/
theorem planarLineCarrier_nonempty (θ r : ℝ) : (planarLineCarrier θ r).Nonempty :=
  ⟨r • polarUnitVec θ, smul_polarUnitVec_mem_planarLineCarrier θ r⟩

/-- Every affine line `PaperLib.Geometry.planarLineCarrier θ r` is convex in $\mathbb{R}^2$. -/
theorem convex_planarLineCarrier (θ r : ℝ) : Convex ℝ (planarLineCarrier θ r) := by
  intro x hx y hy a b _ _ hab
  rw [planarLineCarrier_def, Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy, ← add_mul, hab,
    one_mul]

/-- Every point on `PaperLib.Geometry.planarLineCarrier θ r` has Euclidean norm at least $|r|$. -/
theorem abs_le_norm_of_mem_planarLineCarrier {θ r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarLineCarrier θ r) : |r| ≤ ‖x‖ := by
  rw [planarLineCarrier_def, Set.mem_ofPred_eq] at hx
  rw [← hx]
  exact (abs_real_inner_le_norm (polarUnitVec θ) x).trans_eq
    (by rw [norm_polarUnitVec, one_mul])

/-- The Euclidean distance from the origin $0$ to `PaperLib.Geometry.planarLineCarrier θ r` equals
$|r|$. -/
@[simp, grind =]
theorem infDist_zero_planarLineCarrier (θ r : ℝ) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) (planarLineCarrier θ r) = |r| := by
  refine le_antisymm ?_ ((Metric.le_infDist (planarLineCarrier_nonempty θ r)).mpr fun x hx ↦ by
    simpa only [dist_zero_left] using abs_le_norm_of_mem_planarLineCarrier hx)
  exact (Metric.infDist_le_dist_of_mem (smul_polarUnitVec_mem_planarLineCarrier θ r)).trans_eq
    (by rw [dist_zero_left, norm_smul, Real.norm_eq_abs, norm_polarUnitVec, mul_one])

/-- `PaperLib.Geometry.planarLineCarrier θ r` meets `Metric.closedBall 0 R` iff $|r| \le R$. -/
theorem planarLineCarrier_inter_closedBall_zero_nonempty_iff (θ r R : ℝ) :
    (planarLineCarrier θ r ∩ Metric.closedBall 0 R).Nonempty ↔ |r| ≤ R :=
  ⟨fun ⟨_, hx, hxb⟩ ↦
      (abs_le_norm_of_mem_planarLineCarrier hx).trans (mem_closedBall_zero_iff.mp hxb),
    fun hR ↦ ⟨r • polarUnitVec θ, smul_polarUnitVec_mem_planarLineCarrier θ r, by
      rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, norm_polarUnitVec, mul_one]⟩⟩

/-- `PaperLib.Geometry.planarLineCarrier θ r` meets `Metric.ball 0 R` iff $|r| < R$. -/
theorem planarLineCarrier_inter_ball_zero_nonempty_iff (θ r R : ℝ) :
    (planarLineCarrier θ r ∩ Metric.ball 0 R).Nonempty ↔ |r| < R :=
  ⟨fun ⟨_, hx, hxb⟩ ↦
      (abs_le_norm_of_mem_planarLineCarrier hx).trans_lt (mem_ball_zero_iff.mp hxb),
    fun hR ↦ ⟨r • polarUnitVec θ, smul_polarUnitVec_mem_planarLineCarrier θ r, by
      rwa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_polarUnitVec, mul_one]⟩⟩

/-- Translating `PaperLib.Geometry.planarLineCarrier θ r` by $v \in \mathbb{R}^2$ shifts its signed
offset by $\langle u(\theta), v \rangle$. -/
theorem vadd_planarLineCarrier (v : EuclideanSpace ℝ (Fin 2)) (θ r : ℝ) :
    v +ᵥ planarLineCarrier θ r = planarLineCarrier θ (r + ⟪polarUnitVec θ, v⟫) := by
  ext w
  simp only [Set.mem_vadd_set, vadd_eq_add, planarLineCarrier_def, Set.mem_ofPred_eq]
  refine ⟨fun ⟨z, hz, hzw⟩ ↦ ?_, fun hw ↦ ⟨w - v, ?_, add_sub_cancel v w⟩⟩
  · subst hzw
    rw [inner_add_right, hz, add_comm]
  · rw [inner_sub_right, hw, add_sub_cancel_right]

/-- `PaperLib.Geometry.planarLineCarrier θ r` meets `segment ℝ A B` iff
$r \in \mathrm{uIcc}\langle u(\theta), A \rangle \langle u(\theta), B \rangle$. -/
theorem planarLineCarrier_inter_segment_nonempty_iff (θ r : ℝ)
    (A B : EuclideanSpace ℝ (Fin 2)) :
    (planarLineCarrier θ r ∩ segment ℝ A B).Nonempty ↔
      r ∈ Set.uIcc ⟪polarUnitVec θ, A⟫ ⟪polarUnitVec θ, B⟫ := by
  set a : ℝ := ⟪polarUnitVec θ, A⟫
  set b : ℝ := ⟪polarUnitVec θ, B⟫
  rw [Set.uIcc]
  refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rintro ⟨z, hz_line, u, v, hu, hv, huv, rfl⟩
    rw [planarLineCarrier_def, Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right,
      real_inner_smul_right] at hz_line
    exact ⟨by calc min a b = (u + v) * min a b := by rw [huv, one_mul]
      _ ≤ u * a + v * b := by nlinarith [min_le_left a b, min_le_right a b]
      _ = r := hz_line, by calc r = u * a + v * b := hz_line.symm
      _ ≤ (u + v) * max a b := by nlinarith [le_max_left a b, le_max_right a b]
      _ = max a b := by rw [huv, one_mul]⟩
  · by_cases hab : a = b
    · refine ⟨A, ?_, left_mem_segment ℝ A B⟩
      rw [planarLineCarrier_def, Set.mem_ofPred_eq]
      have hmin : min a b = a := by simp [hab]
      have hmax : max a b = a := by simp [hab]
      linarith
    · let t : ℝ := (r - a) / (b - a)
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have ht0 : 0 ≤ t := by
        dsimp [t]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact div_nonneg (by linarith [min_eq_left hlt.le]) (by linarith)
        · exact div_nonneg_of_nonpos (by linarith [max_eq_left hgt.le]) (by linarith)
      have ht1 : t ≤ 1 := by
        dsimp [t]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [div_le_one (by linarith)]; linarith [max_eq_right hlt.le]
        · rw [div_le_one_of_neg (by linarith)]; linarith [min_eq_right hgt.le]
      refine ⟨(1 - t) • A + t • B, ?_, ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩⟩
      rw [planarLineCarrier_def, Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      change (1 - t) * a + t * b = r
      dsimp [t]
      field_simp [hba]
      ring

/-- At angle $\theta \in \mathbb{R}$, the Lebesgue measure of offsets $r$ hitting `segment ℝ A B`
equals $|\langle u(\theta), B - A \rangle|$. -/
theorem volume_setOf_planarLineCarrier_inter_segment_nonempty (θ : ℝ)
    (A B : EuclideanSpace ℝ (Fin 2)) :
    volume {r : ℝ | (planarLineCarrier θ r ∩ segment ℝ A B).Nonempty} =
      ENNReal.ofReal |⟪polarUnitVec θ, B - A⟫| := by
  rw [show {r : ℝ | (planarLineCarrier θ r ∩ segment ℝ A B).Nonempty} =
      Set.uIcc ⟪polarUnitVec θ, A⟫ ⟪polarUnitVec θ, B⟫ from
      Set.ext fun r ↦ planarLineCarrier_inter_segment_nonempty_iff θ r A B,
    Set.uIcc, Real.volume_Icc, inner_sub_right]
  congr 1
  rcases le_total ⟪polarUnitVec θ, A⟫ ⟪polarUnitVec θ, B⟫ with hle | hge
  · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (by linarith)]
  · rw [max_eq_left hge, min_eq_right hge, abs_of_nonpos (by linarith)]; ring

end NormalOffsetLines

section ParameterSpaces

/-- The $2$-to-$1$ orientation-folding map $\Upsilon(\theta, r) = (\theta, r)$ for $\theta < \pi$
and $(\theta - \pi, -r)$ for $\theta \ge \pi$, reducing $[0, 2\pi) \times \mathbb{R}$ (and the
positive-offset cylinder $[0, 2\pi) \times (0, \infty)$) to the strip $[0, \pi) \times \mathbb{R}$
while preserving `PaperLib.Geometry.planarLineCarrier`. -/
@[expose] def planarLineFold (q : ℝ × ℝ) : ℝ × ℝ :=
  if q.1 < Real.pi then q else (q.1 - Real.pi, -q.2)

/-- Definitional equation for `PaperLib.Geometry.planarLineFold`. -/
lemma planarLineFold_def (q : ℝ × ℝ) :
    planarLineFold q = if q.1 < Real.pi then q else (q.1 - Real.pi, -q.2) := rfl

/-- Evaluation of `PaperLib.Geometry.planarLineFold` when `q.1 < π`. -/
theorem planarLineFold_of_lt_pi {q : ℝ × ℝ} (hq : q.1 < Real.pi) :
    planarLineFold q = q := by
  simp [planarLineFold_def, hq]

/-- Evaluation of `PaperLib.Geometry.planarLineFold` when `π ≤ q.1`. -/
theorem planarLineFold_of_pi_le {q : ℝ × ℝ} (hq : Real.pi ≤ q.1) :
    planarLineFold q = (q.1 - Real.pi, -q.2) := by
  simp [planarLineFold_def, not_lt.mpr hq]

/-- `PaperLib.Geometry.planarLineFold` is Borel measurable on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_planarLineFold : Measurable planarLineFold :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_id
    ((measurable_fst.sub measurable_const).prodMk measurable_snd.neg)

/-- `PaperLib.Geometry.planarLineFold` preserves `PaperLib.Geometry.planarLineCarrier` everywhere
on $\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
theorem planarLineCarrier_planarLineFold (q : ℝ × ℝ) :
    planarLineCarrier (planarLineFold q).1 (planarLineFold q).2 =
      planarLineCarrier q.1 q.2 := by
  by_cases hq : q.1 < Real.pi
  · rw [planarLineFold_of_lt_pi hq]
  · rw [planarLineFold_of_pi_le (not_lt.mp hq), planarLineCarrier_sub_pi]

/-- `PaperLib.Geometry.planarLineFold` maps $[0, 2\pi) \times \mathbb{R}$ into
$[0, \pi) \times \mathbb{R}$. -/
theorem mapsTo_planarLineFold :
    Set.MapsTo planarLineFold (Set.Ico 0 (2 * Real.pi) ×ˢ (Set.univ : Set ℝ))
      (Set.Ico 0 Real.pi ×ˢ (Set.univ : Set ℝ)) := by
  rintro ⟨θ, p⟩ ⟨⟨h0, h2pi⟩, _⟩
  by_cases hlt : θ < Real.pi
  · rw [planarLineFold_of_lt_pi hlt]; exact ⟨⟨h0, hlt⟩, trivial⟩
  · rw [planarLineFold_of_pi_le (not_lt.mp hlt)]
    exact ⟨⟨by linarith, by linarith⟩, trivial⟩

/-- `PaperLib.Geometry.planarLineFold` maps the positive-offset cylinder
$[0, 2\pi) \times (0, \infty)$ into $[0, \pi) \times (\mathbb{R} \setminus \{0\})$. -/
theorem mapsTo_planarLineFold_cylinder :
    Set.MapsTo planarLineFold (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioi 0)
      (Set.Ico 0 Real.pi ×ˢ ({(0 : ℝ)}ᶜ)) := by
  rintro ⟨θ, r⟩ ⟨⟨h0, h2pi⟩, hr⟩
  by_cases hlt : θ < Real.pi
  · rw [planarLineFold_of_lt_pi hlt]
    exact ⟨⟨h0, hlt⟩, ne_of_gt hr⟩
  · rw [planarLineFold_of_pi_le (not_lt.mp hlt)]
    exact ⟨⟨by linarith, by linarith⟩, neg_ne_zero.mpr (ne_of_gt hr)⟩

/-- Exact $2$-to-$1$ fiber of `PaperLib.Geometry.planarLineFold` inside
$[0, 2\pi) \times \mathbb{R}$ over $[0, \pi) \times \mathbb{R}$. -/
theorem preimage_planarLineFold_inter_directed {φ : ℝ} (hφ : φ ∈ Set.Ico 0 Real.pi) (p : ℝ) :
    planarLineFold ⁻¹' {(φ, p)} ∩ (Set.Ico 0 (2 * Real.pi) ×ˢ (Set.univ : Set ℝ)) =
      {(φ, p), (φ + Real.pi, -p)} ∧ (φ, p) ≠ (φ + Real.pi, -p) := by
  refine ⟨?_, fun h ↦ by linarith [(Prod.mk.inj h).1, Real.pi_pos]⟩
  ext ⟨θ, r⟩
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod, mem_Ico, mem_univ, and_true,
    mem_insert_iff, Prod.mk.injEq]
  refine ⟨fun ⟨heq, h0, h2pi⟩ ↦ ?_, ?_⟩
  · by_cases hlt : θ < Real.pi
    · rw [planarLineFold_of_lt_pi hlt] at heq; exact Or.inl (Prod.mk.inj heq)
    · rw [planarLineFold_of_pi_le (not_lt.mp hlt)] at heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq; exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨planarLineFold_of_lt_pi hφ.2, hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
    · refine ⟨?_, by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
      rw [planarLineFold_of_pi_le (q := (φ + Real.pi, -p)) (by linarith [hφ.1])]; simp

/-- Right inverse to `PaperLib.Geometry.planarLineFold` sending the signed-offset strip
$[0, \pi) \times (\mathbb{R} \setminus \{0\})$ onto the positive-offset cylinder
$[0, 2\pi) \times (0, \infty)$: `(θ, r)` when `0 < r` and `(θ + π, -r)` when `r ≤ 0`. -/
@[expose] def planarLineUnfold (q : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < q.2 then q else (q.1 + Real.pi, -q.2)

/-- Definitional equation for `PaperLib.Geometry.planarLineUnfold`. -/
lemma planarLineUnfold_def (q : ℝ × ℝ) :
    planarLineUnfold q = if 0 < q.2 then q else (q.1 + Real.pi, -q.2) := rfl

/-- Evaluation of `PaperLib.Geometry.planarLineUnfold` when `0 < q.2`. -/
theorem planarLineUnfold_of_pos {q : ℝ × ℝ} (hq : 0 < q.2) :
    planarLineUnfold q = q := by
  simp [planarLineUnfold_def, hq]

/-- Evaluation of `PaperLib.Geometry.planarLineUnfold` when `q.2 ≤ 0`. -/
theorem planarLineUnfold_of_nonpos {q : ℝ × ℝ} (hq : q.2 ≤ 0) :
    planarLineUnfold q = (q.1 + Real.pi, -q.2) := by
  simp [planarLineUnfold_def, not_lt.mpr hq]

/-- `PaperLib.Geometry.planarLineUnfold` is Borel measurable on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_planarLineUnfold : Measurable planarLineUnfold :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_id
    ((measurable_fst.add measurable_const).prodMk measurable_snd.neg)

/-- `PaperLib.Geometry.planarLineUnfold` preserves `PaperLib.Geometry.planarLineCarrier` everywhere
on $\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
theorem planarLineCarrier_planarLineUnfold (q : ℝ × ℝ) :
    planarLineCarrier (planarLineUnfold q).1 (planarLineUnfold q).2 =
      planarLineCarrier q.1 q.2 := by
  by_cases hq : 0 < q.2
  · rw [planarLineUnfold_of_pos hq]
  · rw [planarLineUnfold_of_nonpos (not_lt.mp hq), planarLineCarrier_add_pi]

/-- `PaperLib.Geometry.planarLineUnfold` maps $[0, \pi) \times (\mathbb{R} \setminus \{0\})$ into
the positive-offset cylinder $[0, 2\pi) \times (0, \infty)$. -/
theorem mapsTo_planarLineUnfold :
    Set.MapsTo planarLineUnfold (Set.Ico 0 Real.pi ×ˢ ({(0 : ℝ)}ᶜ))
      (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioi 0) := by
  rintro ⟨θ, r⟩ ⟨⟨h0, hpi⟩, hr⟩
  by_cases hpos : 0 < r
  · rw [planarLineUnfold_of_pos hpos]
    exact ⟨⟨h0, by linarith [Real.pi_pos]⟩, hpos⟩
  · rw [planarLineUnfold_of_nonpos (not_lt.mp hpos)]
    have hneg : r < 0 := lt_of_le_of_ne (not_lt.mp hpos) hr
    exact ⟨⟨by linarith [Real.pi_pos], by linarith⟩, neg_pos.mpr hneg⟩

/-- `PaperLib.Geometry.planarLineUnfold` is left-inverse to `PaperLib.Geometry.planarLineFold` on
the positive-offset cylinder $[0, 2\pi) \times (0, \infty)$. -/
theorem planarLineUnfold_planarLineFold {q : ℝ × ℝ}
    (hq : q ∈ Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioi 0) :
    planarLineUnfold (planarLineFold q) = q := by
  rcases q with ⟨θ, r⟩
  rcases hq with ⟨_, hr⟩
  by_cases hlt : θ < Real.pi
  · rw [planarLineFold_of_lt_pi hlt, planarLineUnfold_of_pos hr]
  · rw [planarLineFold_of_pi_le (not_lt.mp hlt),
      planarLineUnfold_of_nonpos (show -r ≤ 0 by linarith [Set.mem_Ioi.mp hr])]
    simp

/-- `PaperLib.Geometry.planarLineFold` is left-inverse to `PaperLib.Geometry.planarLineUnfold` on
the punctured strip $[0, \pi) \times (\mathbb{R} \setminus \{0\})$. -/
theorem planarLineFold_planarLineUnfold {q : ℝ × ℝ}
    (hq : q ∈ Set.Ico 0 Real.pi ×ˢ ({(0 : ℝ)}ᶜ)) :
    planarLineFold (planarLineUnfold q) = q := by
  rcases q with ⟨θ, r⟩
  rcases hq with ⟨⟨h0, hpi⟩, _⟩
  by_cases hpos : 0 < r
  · rw [planarLineUnfold_of_pos hpos, planarLineFold_of_lt_pi hpi]
  · rw [planarLineUnfold_of_nonpos (not_lt.mp hpos),
      planarLineFold_of_pi_le (show Real.pi ≤ θ + Real.pi by linarith)]
    simp

/-- Complementary-angle involution on $[0, \pi) \times \mathbb{R}$ mapping $(\theta, r)$ to
$(\pi / 2 - \theta, r)$ when $\theta \le \pi / 2$ and $(3\pi / 2 - \theta, -r)$ when
$\theta > \pi / 2$, translating between $(\cos\theta, \sin\theta)$ and $(\sin\varphi, \cos\varphi)$
normal conventions while preserving the geometric affine line. -/
@[expose] def planarLineSwapAngle (q : ℝ × ℝ) : ℝ × ℝ :=
  if q.1 ≤ Real.pi / 2 then (Real.pi / 2 - q.1, q.2) else (3 * Real.pi / 2 - q.1, -q.2)

/-- Definitional equation for `PaperLib.Geometry.planarLineSwapAngle`. -/
lemma planarLineSwapAngle_def (q : ℝ × ℝ) :
    planarLineSwapAngle q =
      if q.1 ≤ Real.pi / 2 then (Real.pi / 2 - q.1, q.2) else (3 * Real.pi / 2 - q.1, -q.2) := rfl

/-- Evaluation of `PaperLib.Geometry.planarLineSwapAngle` when `q.1 ≤ π / 2`. -/
theorem planarLineSwapAngle_of_le {q : ℝ × ℝ} (hq : q.1 ≤ Real.pi / 2) :
    planarLineSwapAngle q = (Real.pi / 2 - q.1, q.2) := by
  simp [planarLineSwapAngle_def, hq]

/-- Evaluation of `PaperLib.Geometry.planarLineSwapAngle` when `π / 2 < q.1`. -/
theorem planarLineSwapAngle_of_gt {q : ℝ × ℝ} (hq : Real.pi / 2 < q.1) :
    planarLineSwapAngle q = (3 * Real.pi / 2 - q.1, -q.2) := by
  simp [planarLineSwapAngle_def, not_le.mpr hq]

/-- `PaperLib.Geometry.planarLineSwapAngle` is Borel measurable on
$\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_planarLineSwapAngle : Measurable planarLineSwapAngle :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    ((measurable_const.sub measurable_fst).prodMk measurable_snd)
    ((measurable_const.sub measurable_fst).prodMk measurable_snd.neg)

/-- Applying the complementary angle $\pi / 2 - \cdot$ after `planarLineSwapAngle` recovers
`PaperLib.Geometry.planarLineCarrier q.1 q.2` everywhere on $\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
theorem planarLineCarrier_pi_div_two_sub_planarLineSwapAngle (q : ℝ × ℝ) :
    planarLineCarrier (Real.pi / 2 - (planarLineSwapAngle q).1) (planarLineSwapAngle q).2 =
      planarLineCarrier q.1 q.2 := by
  by_cases hq : q.1 ≤ Real.pi / 2
  · rw [planarLineSwapAngle_of_le hq]
    simp only [sub_sub_cancel]
  · rw [planarLineSwapAngle_of_gt (not_le.mp hq)]
    have h : Real.pi / 2 - (3 * Real.pi / 2 - q.1) = q.1 - Real.pi := by ring
    rw [h, planarLineCarrier_sub_pi]

/-- `PaperLib.Geometry.planarLineSwapAngle` maps `planarLineCarrier (π / 2 - φ) p` to
`planarLineCarrier` everywhere on $\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
theorem planarLineCarrier_planarLineSwapAngle (q : ℝ × ℝ) :
    planarLineCarrier (planarLineSwapAngle q).1 (planarLineSwapAngle q).2 =
      planarLineCarrier (Real.pi / 2 - q.1) q.2 := by
  by_cases hq : q.1 ≤ Real.pi / 2
  · rw [planarLineSwapAngle_of_le hq]
  · rw [planarLineSwapAngle_of_gt (not_le.mp hq)]
    have h : 3 * Real.pi / 2 - q.1 = (Real.pi / 2 - q.1) + Real.pi := by ring
    rw [h, planarLineCarrier_add_pi]

/-- `PaperLib.Geometry.planarLineSwapAngle` preserves $[0, \pi) \times \mathbb{R}$. -/
theorem mapsTo_planarLineSwapAngle :
    Set.MapsTo planarLineSwapAngle (Set.Ico 0 Real.pi ×ˢ (Set.univ : Set ℝ))
      (Set.Ico 0 Real.pi ×ˢ (Set.univ : Set ℝ)) := by
  rintro ⟨θ, r⟩ ⟨⟨h0, hpi⟩, _⟩
  by_cases hle : θ ≤ Real.pi / 2
  · rw [planarLineSwapAngle_of_le hle]
    exact ⟨⟨by linarith, by linarith [Real.pi_pos]⟩, trivial⟩
  · rw [planarLineSwapAngle_of_gt (not_le.mp hle)]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith⟩, trivial⟩

/-- `PaperLib.Geometry.planarLineSwapAngle` preserves the punctured strip
$[0, \pi) \times (\mathbb{R} \setminus \{0\})$. -/
theorem mapsTo_planarLineSwapAngle_nonzero :
    Set.MapsTo planarLineSwapAngle (Set.Ico 0 Real.pi ×ˢ ({(0 : ℝ)}ᶜ))
      (Set.Ico 0 Real.pi ×ˢ ({(0 : ℝ)}ᶜ)) := by
  rintro ⟨θ, r⟩ ⟨⟨h0, hpi⟩, hr⟩
  by_cases hle : θ ≤ Real.pi / 2
  · rw [planarLineSwapAngle_of_le hle]
    exact ⟨⟨by linarith, by linarith [Real.pi_pos]⟩, hr⟩
  · rw [planarLineSwapAngle_of_gt (not_le.mp hle)]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith⟩, neg_ne_zero.mpr hr⟩

/-- `PaperLib.Geometry.planarLineSwapAngle` is an involution on $[0, \pi) \times \mathbb{R}$. -/
theorem planarLineSwapAngle_involutive {q : ℝ × ℝ} (hq : q.1 ∈ Set.Ico 0 Real.pi) :
    planarLineSwapAngle (planarLineSwapAngle q) = q := by
  rcases q with ⟨θ, r⟩
  rcases hq with ⟨h0, hpi⟩
  by_cases hle : θ ≤ Real.pi / 2
  · rw [planarLineSwapAngle_of_le (q := (θ, r)) hle, planarLineSwapAngle_of_le (by dsimp; linarith)]
    exact Prod.ext (by dsimp; ring) rfl
  · rw [planarLineSwapAngle_of_gt (q := (θ, r)) (not_le.mp hle),
      planarLineSwapAngle_of_gt (by dsimp; linarith)]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)

/-- Pushing the cylinder reference Lebesgue measure on $[0, 2\pi) \times (0, \infty)$ forward
along `PaperLib.Geometry.planarLineFold` yields the strip reference measure
`Leb|_{[0, π)} ⊗ Leb` on $[0, \pi) \times \mathbb{R}$. -/
theorem map_planarLineFold_cylinder_volume :
    ((volume.prod volume).restrict (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioi 0)).map planarLineFold =
      (volume.restrict (Set.Ico 0 Real.pi)).prod volume := by
  have hunion : Set.Ico (0 : ℝ) (2 * Real.pi) =
      Set.Ico 0 Real.pi ∪ Set.Ico Real.pi (2 * Real.pi) :=
    (Set.Ico_union_Ico_eq_Ico Real.pi_pos.le (by linarith [Real.pi_pos])).symm
  have hdisj : Disjoint (Set.Ico (0 : ℝ) Real.pi) (Set.Ico Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hsplit : (volume.prod volume).restrict (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ)) =
      (volume.restrict (Set.Ico 0 Real.pi)).prod (volume.restrict (Set.Ioi (0 : ℝ))) +
        (volume.restrict (Set.Ico Real.pi (2 * Real.pi))).prod
          (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [← Measure.prod_restrict, hunion, Measure.restrict_union hdisj measurableSet_Ico]
    ext s hs
    simp [Measure.prod_apply hs, lintegral_add_measure]
  have hmap1 :
      ((volume.restrict (Set.Ico 0 Real.pi)).prod (volume.restrict (Set.Ioi (0 : ℝ)))).map
          planarLineFold =
        (volume.restrict (Set.Ico 0 Real.pi)).prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
    ext s hs
    rw [Measure.map_apply measurable_planarLineFold hs,
      Measure.prod_apply (measurable_planarLineFold hs), Measure.prod_apply hs]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ico).mono fun θ hθ ↦ ?_)
    exact congrArg (volume.restrict (Set.Ioi (0 : ℝ)))
      (Set.ext fun r ↦ by simp [planarLineFold_of_lt_pi (q := (θ, r)) hθ.2])
  have hshift_angle : (volume.restrict (Set.Ico Real.pi (2 * Real.pi))).map
      (fun θ : ℝ ↦ θ - Real.pi) = volume.restrict (Set.Ico 0 Real.pi) := by
    ext A hA
    have hm : Measurable (fun θ : ℝ ↦ θ - Real.pi) := by fun_prop
    rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA]
    have hpre : (fun θ : ℝ ↦ θ - Real.pi) ⁻¹' A ∩ Set.Ico Real.pi (2 * Real.pi) =
        (fun θ : ℝ ↦ θ - Real.pi) ⁻¹' (A ∩ Set.Ico 0 Real.pi) := by
      ext θ
      simp only [mem_inter_iff, mem_preimage, mem_Ico]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [hpre]
    exact (measurePreserving_sub_right volume Real.pi).measure_preimage
      (hA.inter measurableSet_Ico).nullMeasurableSet
  have hneg_pos : (volume.restrict (Set.Ioi (0 : ℝ))).map (Neg.neg : ℝ → ℝ) =
      volume.restrict (Set.Iio (0 : ℝ)) := by
    ext B hB
    rw [Measure.map_apply measurable_neg hB, Measure.restrict_apply (measurable_neg hB),
      Measure.restrict_apply hB]
    have hpre : Neg.neg ⁻¹' B ∩ Set.Ioi (0 : ℝ) = Neg.neg ⁻¹' (B ∩ Set.Iio (0 : ℝ)) := by
      ext r
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [hpre]
    exact (Measure.measurePreserving_neg volume).measure_preimage
      (hB.inter measurableSet_Iio).nullMeasurableSet
  have hmap2 :
      ((volume.restrict (Set.Ico Real.pi (2 * Real.pi))).prod
          (volume.restrict (Set.Ioi (0 : ℝ)))).map planarLineFold =
        (volume.restrict (Set.Ico 0 Real.pi)).prod (volume.restrict (Set.Iio (0 : ℝ))) := by
    ext s hs
    rw [Measure.map_apply measurable_planarLineFold hs,
      Measure.prod_apply (measurable_planarLineFold hs), Measure.prod_apply hs]
    have hinner : ∀ᵐ θ ∂volume.restrict (Set.Ico Real.pi (2 * Real.pi)),
        (volume.restrict (Set.Ioi (0 : ℝ))) (Prod.mk θ ⁻¹' (planarLineFold ⁻¹' s)) =
          (volume.restrict (Set.Iio (0 : ℝ))) (Prod.mk (θ - Real.pi) ⁻¹' s) :=
      (ae_restrict_mem measurableSet_Ico).mono fun θ hθ ↦ by
        rw [← hneg_pos, Measure.map_apply measurable_neg (measurable_prodMk_left hs)]
        exact congrArg (volume.restrict (Set.Ioi (0 : ℝ)))
          (Set.ext fun r ↦ by simp [planarLineFold_of_pi_le (q := (θ, r)) hθ.1])
    rw [lintegral_congr_ae hinner,
      ← lintegral_map (measurable_measure_prodMk_left hs)
        (show Measurable fun θ : ℝ ↦ θ - Real.pi by fun_prop), hshift_angle]
  rw [hsplit, Measure.map_add _ _ measurable_planarLineFold, hmap1, hmap2]
  ext s hs
  rw [add_apply, Measure.prod_apply hs, Measure.prod_apply hs, Measure.prod_apply hs,
    ← lintegral_add_left (measurable_measure_prodMk_left hs)]
  refine lintegral_congr fun θ ↦ ?_
  have hdisj_r : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  have hae : (Set.Ioi (0 : ℝ) ∪ Set.Iio 0 : Set ℝ) =ᵐ[volume] Set.univ := by
    rw [Set.Ioi_union_Iio]
    exact ae_iff.mpr (by simp)
  rw [← add_apply, ← Measure.restrict_union hdisj_r measurableSet_Iio,
    Measure.restrict_congr_set hae, Measure.restrict_univ]

/-- Pushing the strip reference Lebesgue measure `Leb|_{[0, π)} ⊗ Leb` forward along
`PaperLib.Geometry.planarLineUnfold` yields the cylinder reference measure on
$[0, 2\pi) \times (0, \infty)$. -/
theorem map_planarLineUnfold_strip_volume :
    ((volume.restrict (Set.Ico 0 Real.pi)).prod volume).map planarLineUnfold =
      (volume.prod volume).restrict (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioi 0) := by
  rw [← map_planarLineFold_cylinder_volume,
    Measure.map_map measurable_planarLineUnfold measurable_planarLineFold]
  have hae : (planarLineUnfold ∘ planarLineFold) =ᵐ[
      (volume.prod volume).restrict (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioi 0)] id :=
    (ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)).mono fun _ hq ↦
      planarLineUnfold_planarLineFold hq
  rw [Measure.map_congr hae, Measure.map_id]

/-- Pushing the strip reference Lebesgue measure `Leb|_{[0, π)} ⊗ Leb` forward along
`PaperLib.Geometry.planarLineSwapAngle` leaves it invariant. -/
theorem map_planarLineSwapAngle_strip_volume :
    ((volume.restrict (Set.Ico 0 Real.pi)).prod volume).map planarLineSwapAngle =
      (volume.restrict (Set.Ico 0 Real.pi)).prod volume := by
  have hunion : Set.Ico (0 : ℝ) Real.pi =
      Set.Icc 0 (Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) Real.pi := by
    ext θ
    simp only [mem_Ico, mem_union, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨h0, hpi⟩
      rcases le_or_gt θ (Real.pi / 2) with hle | hgt
      · exact Or.inl ⟨h0, hle⟩
      · exact Or.inr ⟨hgt, hpi⟩
    · rintro (⟨h0, hle⟩ | ⟨hgt, hpi⟩)
      · exact ⟨h0, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], hpi⟩
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (Real.pi / 2)) (Set.Ioo (Real.pi / 2) Real.pi) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hsplit : (volume.restrict (Set.Ico 0 Real.pi)).prod (volume : Measure ℝ) =
      (volume.restrict (Set.Icc 0 (Real.pi / 2))).prod volume +
        (volume.restrict (Set.Ioo (Real.pi / 2) Real.pi)).prod volume := by
    rw [hunion, Measure.restrict_union hdisj measurableSet_Ioo]
    ext s hs
    simp [Measure.prod_apply hs, lintegral_add_measure]
  have hrefl1 : (volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2))).map
      (fun θ : ℝ ↦ Real.pi / 2 - θ) = volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    ext A hA
    have hm : Measurable (fun θ : ℝ ↦ Real.pi / 2 - θ) := by fun_prop
    have hmp : MeasurePreserving (fun θ : ℝ ↦ Real.pi / 2 - θ) volume volume := by
      simpa only [Function.comp_def, sub_eq_add_neg] using
        (measurePreserving_add_left volume (Real.pi / 2)).comp
          (Measure.measurePreserving_neg volume)
    rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA]
    have hpre : (fun θ : ℝ ↦ Real.pi / 2 - θ) ⁻¹' A ∩ Set.Icc 0 (Real.pi / 2) =
        (fun θ : ℝ ↦ Real.pi / 2 - θ) ⁻¹' (A ∩ Set.Icc 0 (Real.pi / 2)) := by
      ext θ
      simp only [mem_inter_iff, mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [hpre]
    exact hmp.measure_preimage (hA.inter measurableSet_Icc).nullMeasurableSet
  have hrefl2 : (volume.restrict (Set.Ioo (Real.pi / 2) Real.pi)).map
      (fun θ : ℝ ↦ 3 * Real.pi / 2 - θ) = volume.restrict (Set.Ioo (Real.pi / 2) Real.pi) := by
    ext A hA
    have hm : Measurable (fun θ : ℝ ↦ 3 * Real.pi / 2 - θ) := by fun_prop
    have hmp : MeasurePreserving (fun θ : ℝ ↦ 3 * Real.pi / 2 - θ) volume volume := by
      simpa only [Function.comp_def, sub_eq_add_neg] using
        (measurePreserving_add_left volume (3 * Real.pi / 2)).comp
          (Measure.measurePreserving_neg volume)
    rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA]
    have hpre : (fun θ : ℝ ↦ 3 * Real.pi / 2 - θ) ⁻¹' A ∩ Set.Ioo (Real.pi / 2) Real.pi =
        (fun θ : ℝ ↦ 3 * Real.pi / 2 - θ) ⁻¹' (A ∩ Set.Ioo (Real.pi / 2) Real.pi) := by
      ext θ
      simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [hpre]
    exact hmp.measure_preimage (hA.inter measurableSet_Ioo).nullMeasurableSet
  have hmap1 : ((volume.restrict (Set.Icc 0 (Real.pi / 2))).prod (volume : Measure ℝ)).map
      planarLineSwapAngle = (volume.restrict (Set.Icc 0 (Real.pi / 2))).prod volume := by
    ext s hs
    rw [Measure.map_apply measurable_planarLineSwapAngle hs,
      Measure.prod_apply (measurable_planarLineSwapAngle hs), Measure.prod_apply hs]
    have hinner : ∀ᵐ θ ∂volume.restrict (Set.Icc 0 (Real.pi / 2)),
        volume (Prod.mk θ ⁻¹' (planarLineSwapAngle ⁻¹' s)) =
          volume (Prod.mk (Real.pi / 2 - θ) ⁻¹' s) :=
      (ae_restrict_mem measurableSet_Icc).mono fun θ hθ ↦ by
        congr 1; ext r; simp [planarLineSwapAngle_of_le (q := (θ, r)) hθ.2]
    rw [lintegral_congr_ae hinner,
      ← lintegral_map (measurable_measure_prodMk_left hs)
        (show Measurable fun θ : ℝ ↦ Real.pi / 2 - θ by fun_prop), hrefl1]
  have hmap2 : ((volume.restrict (Set.Ioo (Real.pi / 2) Real.pi)).prod (volume : Measure ℝ)).map
      planarLineSwapAngle = (volume.restrict (Set.Ioo (Real.pi / 2) Real.pi)).prod volume := by
    ext s hs
    rw [Measure.map_apply measurable_planarLineSwapAngle hs,
      Measure.prod_apply (measurable_planarLineSwapAngle hs), Measure.prod_apply hs]
    have hinner : ∀ᵐ θ ∂volume.restrict (Set.Ioo (Real.pi / 2) Real.pi),
        volume (Prod.mk θ ⁻¹' (planarLineSwapAngle ⁻¹' s)) =
          volume (Prod.mk (3 * Real.pi / 2 - θ) ⁻¹' s) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦ by
        rw [show Prod.mk θ ⁻¹' (planarLineSwapAngle ⁻¹' s) =
            Neg.neg ⁻¹' (Prod.mk (3 * Real.pi / 2 - θ) ⁻¹' s) by
          ext r; simp [planarLineSwapAngle_of_gt (q := (θ, r)) hθ.1]]
        exact (Measure.measurePreserving_neg volume).measure_preimage
          (measurable_prodMk_left hs).nullMeasurableSet
    rw [lintegral_congr_ae hinner,
      ← lintegral_map (measurable_measure_prodMk_left hs)
        (show Measurable fun θ : ℝ ↦ 3 * Real.pi / 2 - θ by fun_prop), hrefl2]
  rw [hsplit, Measure.map_add _ _ measurable_planarLineSwapAngle, hmap1, hmap2]

end ParameterSpaces

section CauchyCrofton

/-- Polar orthonormal frame measurable equivalence $(r, v) \mapsto \gamma_{\theta, r}(v)$ from
$\mathbb{R} \times \mathbb{R}$ to `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def polarFrameEquiv (θ : ℝ) : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) where
  toFun p := planarLineParam θ p.1 p.2
  invFun x := (⟪polarUnitVec θ, x⟫, ⟪polarOrthVec θ, x⟫)
  left_inv p := by
    ext <;> simp
  right_inv x := by
    simp only [planarLineParam_def, ← polarCoordProjUnit_def, ← polarCoordProjOrth_def,
      polarCoordProjUnit_smul_add_polarCoordProjOrth_smul]
  measurable_toFun :=
    (continuous_planarLineParam.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).measurable
  measurable_invFun :=
    ((continuous_const.inner continuous_id).prodMk
      (continuous_const.inner continuous_id)).measurable

/-- Definitional forward evaluation of `PaperLib.Geometry.polarFrameEquiv`. -/
lemma polarFrameEquiv_def (θ : ℝ) :
    (polarFrameEquiv θ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun p ↦ planarLineParam θ p.1 p.2 := rfl

/-- Forward evaluation of `PaperLib.Geometry.polarFrameEquiv`. -/
@[simp, grind =]
theorem polarFrameEquiv_apply (θ : ℝ) (p : ℝ × ℝ) :
    polarFrameEquiv θ p = planarLineParam θ p.1 p.2 := rfl

/-- Inverse evaluation of `PaperLib.Geometry.polarFrameEquiv`. -/
@[simp, grind =]
theorem polarFrameEquiv_symm_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (polarFrameEquiv θ).symm x = (⟪polarUnitVec θ, x⟫, ⟪polarOrthVec θ, x⟫) := rfl

private noncomputable def polarFrameComplexBridge (θ : ℝ) :
    ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  Complex.measurableEquivRealProd.symm.trans
    ((unitDirLinearIsometryEquiv θ).toMeasurableEquiv.trans
      complexEuclideanEquiv.toMeasurableEquiv)

private lemma polarFrameEquiv_eq_bridge (θ : ℝ) :
    polarFrameEquiv θ = polarFrameComplexBridge θ := by
  ext ⟨r, v⟩ i
  have hsymm : Complex.measurableEquivRealProd.symm (r, v) = (r : ℂ) + (v : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  change planarLineParam θ r v i =
    complexEuclideanEquiv (unitDirLinearIsometryEquiv θ
      (Complex.measurableEquivRealProd.symm (r, v))) i
  rw [hsymm, unitDirLinearIsometryEquiv_apply, mul_add,
    show unitDir θ * (r : ℂ) = r • unitDir θ by rw [Complex.real_smul, mul_comm],
    show unitDir θ * ((v : ℂ) * Complex.I) = v • (Complex.I * unitDir θ) by
      rw [Complex.real_smul]; ring,
    map_add, map_smul, map_smul, complexEuclideanEquiv_unitDir, complexEuclideanEquiv_I_mul_unitDir,
    ← planarLineParam_def]

/-- For every angle $\theta \in \mathbb{R}$, `PaperLib.Geometry.polarFrameEquiv θ` preserves
planar Lebesgue volume `volume.prod volume` to `volume` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_polarFrameEquiv (θ : ℝ) :
    MeasurePreserving (polarFrameEquiv θ) (volume.prod volume) volume := by
  rw [polarFrameEquiv_eq_bridge]
  exact Complex.volume_preserving_equiv_real_prod.symm.trans
    ((unitDirLinearIsometryEquiv θ).measurePreserving.trans measurePreserving_complexEuclideanEquiv)

/-- Extended chord length $\ell_S(\theta, r) = \lambda_1(\gamma_{\theta, r}^{-1}(S)) \in
[0, \infty]$ of the affine line $L(\theta, r)$ inside $S \subseteq \mathbb{R}^2$. -/
@[expose] def planarChordLengthENN (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) : ℝ≥0∞ :=
  volume ((planarLineParam θ r) ⁻¹' S)

/-- Definitional equation for `PaperLib.Geometry.planarChordLengthENN`. -/
lemma planarChordLengthENN_def (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) :
    planarChordLengthENN S θ r = volume ((planarLineParam θ r) ⁻¹' S) := rfl

/-- Real-valued chord length $(\ell_S(\theta, r)).\mathrm{toReal} \in \mathbb{R}$ of
$L(\theta, r)$ inside $S \subseteq \mathbb{R}^2$. -/
@[expose] def planarChordLength (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) : ℝ :=
  (planarChordLengthENN S θ r).toReal

/-- Definitional equation for `PaperLib.Geometry.planarChordLength`. -/
lemma planarChordLength_def (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) :
    planarChordLength S θ r = (planarChordLengthENN S θ r).toReal := rfl

/-- The extended chord length $\ell_S(\theta, r)$ coincides with the one-dimensional Hausdorff
measure $\mathcal{H}^1(L(\theta, r) \cap S)$ for every subset $S \subseteq \mathbb{R}^2$. -/
theorem planarChordLengthENN_eq_hausdorffMeasure_one
    (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) :
    planarChordLengthENN S θ r = μH[1] (planarLineCarrier θ r ∩ S) := by
  rw [planarChordLengthENN_def, ← hausdorffMeasure_real,
    ← (isometry_planarLineParam θ r).hausdorffMeasure_image (Or.inl zero_le_one),
    Set.image_preimage_eq_inter_range, planarLineCarrier_eq_range, Set.inter_comm]

/-- Antipodal symmetry $\ell_S(\theta + \pi, -r) = \ell_S(\theta, r)$ of extended chord lengths. -/
@[simp, grind =]
theorem planarChordLengthENN_add_pi (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) :
    planarChordLengthENN S (θ + Real.pi) (-r) = planarChordLengthENN S θ r := by
  rw [planarChordLengthENN_def, planarChordLengthENN_def]
  have hpre : (planarLineParam (θ + Real.pi) (-r)) ⁻¹' S =
      Neg.neg ⁻¹' ((planarLineParam θ r) ⁻¹' S) := by
    ext v
    have h := planarLineParam_add_pi θ r (-v)
    rw [neg_neg] at h
    simp only [Set.mem_preimage, h]
  rw [hpre, (Measure.measurePreserving_neg volume).measure_preimage_emb measurableEmbedding_neg]

/-- Joint Borel measurability of $(\theta, r) \mapsto \ell_S(\theta, r)$ for any Borel set
$S \subseteq \mathbb{R}^2$. -/
@[fun_prop]
theorem measurable_planarChordLengthENN {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) :
    Measurable (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) := by
  have hind : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (planarLineParam q.1.1 q.1.2 q.2)) :=
    (measurable_one.indicator hS).comp
      (measurable_planarLineParam.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have heq : (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∫⁻ v : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (planarLineParam p.1 p.2 v) := by
    ext p
    rw [planarChordLengthENN_def]
    have hp : Measurable (planarLineParam p.1 p.2) :=
      measurable_planarLineParam.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [← lintegral_indicator_one (hp hS)]
    rfl
  exact heq ▸ hind.lintegral_prod_right'

/-- Fixed-angle Fubini slice identity $\int_{\mathbb{R}} \ell_S(\theta, r)\,dr = \lambda_2(S)$ for
every Borel set $S \subseteq \mathbb{R}^2$ and every $\theta \in \mathbb{R}$. -/
theorem lintegral_planarChordLengthENN_univ_right {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (θ : ℝ) :
    ∫⁻ r : ℝ, planarChordLengthENN S θ r = volume S := by
  have hm : AEMeasurable
      (fun p : ℝ × ℝ ↦ S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (polarFrameEquiv θ p))
      (volume.prod volume) :=
    ((measurable_one.indicator hS).comp (polarFrameEquiv θ).measurable).aemeasurable
  rw [← lintegral_indicator_one hS,
    ← (measurePreserving_polarFrameEquiv θ).lintegral_comp_emb
      (polarFrameEquiv θ).measurableEmbedding,
    lintegral_prod
      (fun p : ℝ × ℝ ↦ S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (polarFrameEquiv θ p)) hm]
  refine lintegral_congr fun r ↦ ?_
  rw [planarChordLengthENN_def,
    ← lintegral_indicator_one ((isometry_planarLineParam θ r).continuous.measurable hS)]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : planarLineParam θ r v ∈ S <;> simp [hv]

/-- **Planar Cauchy–Crofton chord-length identity on the signed-offset strip** $[0, \pi) \times
\mathbb{R}$: for every Borel subset $S \subseteq \mathbb{R}^2$,
$\int_{[0, \pi)} \int_{\mathbb{R}} \ell_S(\theta, r)\,dr\,d\theta = \pi\,\lambda_2(S)$. -/
theorem lintegral_planarChordLengthENN_strip {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) :
    (∫⁻ θ in Set.Ico 0 Real.pi, ∫⁻ r : ℝ, planarChordLengthENN S θ r) =
      ENNReal.ofReal Real.pi * volume S := by
  simp_rw [lintegral_planarChordLengthENN_univ_right hS]
  rw [setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm]

/-- **Planar Cauchy–Crofton chord-length identity** (extended-real form): for every Borel subset
$S \subseteq \mathbb{R}^2$,
$\int_{[0, 2\pi)} \int_{(0, \infty)} \ell_S(\theta, r)\,dr\,d\theta = \pi\,\lambda_2(S)$. -/
theorem lintegral_planarChordLengthENN {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) :
    (∫⁻ θ in Set.Ico 0 (2 * Real.pi), ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) =
      ENNReal.ofReal Real.pi * volume S := by
  have hsplit_theta : Set.Ico 0 (2 * Real.pi) =
      Set.Ico 0 Real.pi ∪ Set.Ico Real.pi (2 * Real.pi) := by
    have h1 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    have h2 : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    exact (Set.Ico_union_Ico_eq_Ico h1 h2).symm
  have hdisj_theta : Disjoint (Set.Ico (0 : ℝ) Real.pi) (Set.Ico Real.pi (2 * Real.pi)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  rw [hsplit_theta, lintegral_union measurableSet_Ico hdisj_theta]
  have hsecond : (∫⁻ θ in Set.Ico Real.pi (2 * Real.pi),
        ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) =
      ∫⁻ θ in Set.Ico 0 Real.pi, ∫⁻ r in Set.Iio 0, planarChordLengthENN S θ r := by
    have himg : Set.Ico Real.pi (2 * Real.pi) =
        (fun x : ℝ ↦ x + Real.pi) '' Set.Ico 0 Real.pi := by
      rw [Set.image_add_const_Ico, zero_add, two_mul]
    have hmp := (measurePreserving_add_right volume Real.pi).setLIntegral_comp_emb
      (measurableEmbedding_addRight Real.pi)
      (fun θ ↦ ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) (Set.Ico 0 Real.pi)
    rw [himg, ← hmp]
    refine setLIntegral_congr_fun measurableSet_Ico fun θ _ ↦ ?_
    have himg_r : Set.Iio (0 : ℝ) = Neg.neg '' Set.Ioi (0 : ℝ) := by
      ext r
      simp
    have hmp_r := (Measure.measurePreserving_neg volume).setLIntegral_comp_emb
      (measurableEmbedding_neg (α := ℝ)) (fun r ↦ planarChordLengthENN S θ r) (Set.Ioi 0)
    rw [himg_r, ← hmp_r]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simpa using planarChordLengthENN_add_pi S θ (-r)
  have hm_r : Measurable (fun θ : ℝ ↦ ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) := by
    have hm_pair : Measurable (fun p : ℝ × ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator (fun y ↦ planarChordLengthENN S p.1 y) p.2) := by
      have h1 : Measurable (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) :=
        measurable_planarChordLengthENN hS
      have h2 : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
        MeasurableSet.univ.prod measurableSet_Ioi
      have heq1 : (fun p : ℝ × ℝ ↦
          (Set.Ioi (0 : ℝ)).indicator (fun y ↦ planarChordLengthENN S p.1 y) p.2) =
          ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator
            (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) := by
        ext p
        by_cases hp : p.2 ∈ Set.Ioi (0 : ℝ) <;> simp [hp]
      exact heq1 ▸ h1.indicator h2
    have heq : (fun θ : ℝ ↦ ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) =
        fun θ : ℝ ↦ ∫⁻ r : ℝ,
          (Set.Ioi (0 : ℝ)).indicator (fun y ↦ planarChordLengthENN S θ y) r :=
      funext fun θ ↦ (lintegral_indicator (f := fun y ↦ planarChordLengthENN S θ y)
        measurableSet_Ioi).symm
    exact heq ▸ hm_pair.lintegral_prod_right'
  rw [hsecond, ← lintegral_add_left hm_r]
  have hcomb : ∀ θ : ℝ, (∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) +
      (∫⁻ r in Set.Iio 0, planarChordLengthENN S θ r) = volume S := fun θ ↦ by
    have hdisj_r : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_asymm hx1 hx2
    rw [← lintegral_union measurableSet_Iio hdisj_r]
    have hae : (Set.Ioi (0 : ℝ) ∪ Set.Iio 0 : Set ℝ) =ᵐ[volume] Set.univ := by
      rw [Set.Ioi_union_Iio]
      exact ae_iff.mpr (by simp)
    rw [setLIntegral_congr hae, Measure.restrict_univ]
    exact lintegral_planarChordLengthENN_univ_right hS θ
  rw [setLIntegral_congr_fun measurableSet_Ico fun θ _ ↦ hcomb θ, setLIntegral_const,
    Real.volume_Ico, sub_zero, mul_comm]

/-- **Planar Cauchy–Crofton chord-length identity** (real-valued form): for every finite-volume
Borel subset $S \subseteq \mathbb{R}^2$,
$\int_{[0, 2\pi)} \int_{(0, \infty)} \ell_S^{\mathbb{R}}(\theta, r)\,dr\,d\theta =
\pi\,\lambda_2^{\mathbb{R}}(S)$. -/
theorem integral_planarChordLength {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) :
    (∫ θ in Set.Ico 0 (2 * Real.pi), ∫ r in Set.Ioi 0, planarChordLength S θ r) =
      Real.pi * volume.real S := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) :=
    measurable_planarChordLengthENN hS
  have hlt : (∫⁻ θ in Set.Ico 0 (2 * Real.pi),
      ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) ≠ ⊤ := by
    rw [lintegral_planarChordLengthENN hS]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hm_outer : Measurable (fun θ : ℝ ↦ ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) := by
    have heq : (fun θ : ℝ ↦ ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) =
        fun θ : ℝ ↦ ∫⁻ r : ℝ, ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator
          (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) (θ, r) := by
      ext θ
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [hr]
    exact heq ▸
      (hmeas.indicator ((MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).prod
        measurableSet_Ioi)).lintegral_prod_right'
  have hae_fin : ∀ᵐ θ ∂volume.restrict (Set.Ico 0 (2 * Real.pi)),
      (∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) < ⊤ :=
    MeasureTheory.ae_lt_top hm_outer hlt
  have htoReal : (∫ θ in Set.Ico 0 (2 * Real.pi), ∫ r in Set.Ioi 0, planarChordLength S θ r) =
      (∫⁻ θ in Set.Ico 0 (2 * Real.pi),
        ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r).toReal := by
    have hinner : (fun θ ↦ ∫ r in Set.Ioi 0, planarChordLength S θ r) =ᵐ[
        volume.restrict (Set.Ico 0 (2 * Real.pi))]
        fun θ ↦ (∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r).toReal := by
      filter_upwards [hae_fin] with θ hθ
      exact integral_toReal (hmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (MeasureTheory.ae_lt_top (hmeas.comp (measurable_const.prodMk measurable_id)) hθ.ne)
    rw [integral_congr_ae hinner, integral_toReal hm_outer.aemeasurable hae_fin]
  rw [htoReal, lintegral_planarChordLengthENN hS, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le, measureReal_def]

/-- Exact chord length of the horizontal line $\theta = \pi / 2$ at offset $r \in [0, R]$ inside
the closed disk $\overline{B}(0, R) \subseteq \mathbb{R}^2$. -/
theorem planarChordLengthENN_closedBall {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    planarChordLengthENN (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) (Real.pi / 2) r =
      ENNReal.ofReal (2 * Real.sqrt (R ^ 2 - r ^ 2)) := by
  rw [planarChordLengthENN_def]
  set s : ℝ := Real.sqrt (R ^ 2 - r ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := le_trans hr0 hrR
  have hsq : r ^ 2 + s ^ 2 = R ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have hpre : (planarLineParam (Real.pi / 2) r) ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R = Set.Icc (-s) s := by
    ext v
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_Icc,
      ← sq_le_sq₀ (norm_nonneg _) hR0, norm_sq_planarLineParam, ← hsq]
    constructor <;> intro hv
    · have hv2 : v ^ 2 ≤ s ^ 2 := by linarith
      exact abs_le.mp ((sq_le_sq₀ (abs_nonneg v) hs0).mp (by simpa [sq_abs] using hv2))
    · have hv2 : |v| ≤ s := abs_le.mpr hv
      have hvsq : v ^ 2 ≤ s ^ 2 := by
        simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg v) hs0).mpr hv2
      linarith
  rw [hpre, Real.volume_Icc, sub_neg_eq_add, two_mul]

/-- Closed-disk benchmark for the planar Cauchy–Crofton chord-length integral: on
$\overline{B}(0, R)$ ($R \ge 0$),
$\int_{[0, 2\pi)} \int_{(0, \infty)} \ell_{\overline{B}(0, R)}(\theta, r)\,dr\,d\theta =
\pi^2 R^2$. -/
theorem lintegral_planarChordLengthENN_closedBall {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ θ in Set.Ico 0 (2 * Real.pi),
        ∫⁻ r in Set.Ioi 0,
          planarChordLengthENN (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) θ r) =
      ENNReal.ofReal (Real.pi ^ 2 * R ^ 2) := by
  have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [EuclideanSpace.volume_closedBall_fin_two 0 R, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hR]
  rw [lintegral_planarChordLengthENN measurableSet_closedBall, hvol,
    ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  ring

end CauchyCrofton

end PaperLib.Geometry
