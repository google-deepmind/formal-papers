module

public import PaperLib.Combinatorics.PolygonalComplex.Realization.Base

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Topology.Circle.Loop

/-!
# Disk Reparametrizations and Piecewise-Linear Circle Homeomorphisms

Helper homeomorphisms of `Circle`, `Metric.closedBall (0 : ℂ) 1`, and `TopCat.disk.{0} 2`
supporting cyclic face rotations and two-cell merging along a chord:

- `rotDisk`: rotation of `TopCat.disk.{0} 2` by angle `θ`.
- `radialHomeomorph`: radial extension of any circle homeomorphism `h : Circle ≃ₜ Circle` to
  `TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2`.
- `circleBreakEquiv`: piecewise-linear homeomorphism of `Circle` sending break parameter `u` to `v`.
- `upperFold`, `lowerFold`, `upperUnfold`, `lowerUnfold`: upper/lower half-disk shearing maps
  splitting the closed unit disk `Metric.closedBall (0 : ℂ) 1` along `[-1, 1]`.

## References

* Natalia S. Dergacheva, Anton A. Klyachko, *Forester's lattices and small non-Leighton
  complexes*, arXiv:2407.06680 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set Topology unitInterval
open scoped ContinuousMap Real

namespace TauCeti.PolygonalComplex

/-! ### 1. Disk Rotations and Radial Extensions -/

/-- Rotation of `Metric.closedBall (0 : ℂ) 1` by angle `θ`. -/
def rotComplexClosedBall (θ : ℝ) :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun z := ⟨(Circle.exp θ : ℂ) * (z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.mp z.property⟩
  invFun z := ⟨(Circle.exp (-θ) : ℂ) * (z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.mp z.property⟩
  left_inv z := Subtype.ext <| by
    dsimp only
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero,
      Circle.coe_one, one_mul]
  right_inv z := Subtype.ext <| by
    dsimp only
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      Circle.coe_one, one_mul]
  continuous_toFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _

/-- Rotation of `TopCat.disk.{0} 2` by angle `θ`. -/
def rotDisk (θ : ℝ) : TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 :=
  (diskTwoHomeomorphComplexClosedBall.trans (rotComplexClosedBall θ)).trans
    diskTwoHomeomorphComplexClosedBall.symm

@[simp]
theorem rotDisk_boundary (θ : ℝ) (s : TopCat.diskBoundary.{0} 2) :
    rotDisk θ (TopCat.diskBoundaryInclusion.{0} 2 s) =
      TopCat.diskBoundaryInclusion.{0} 2
        (diskBoundaryTwoHomeomorphCircle.symm
          (Circle.exp θ * diskBoundaryTwoHomeomorphCircle s)) := by
  apply diskTwoHomeomorphComplexClosedBall.injective
  apply Subtype.ext
  have h1 : diskTwoHomeomorphComplexClosedBall (rotDisk θ (TopCat.diskBoundaryInclusion.{0} 2 s)) =
      rotComplexClosedBall θ
        (diskTwoHomeomorphComplexClosedBall (TopCat.diskBoundaryInclusion.{0} 2 s)) := by
    simp [rotDisk]
  rw [h1, diskTwoHomeomorphComplexClosedBall_boundary, Homeomorph.apply_symm_apply]
  change (Circle.exp θ : ℂ) *
      (diskTwoHomeomorphComplexClosedBall (TopCat.diskBoundaryInclusion.{0} 2 s) : ℂ) = _
  rw [diskTwoHomeomorphComplexClosedBall_boundary, Circle.coe_mul]

private def radialHomeomorphFun (h : Circle → Circle) (x : TopCat.disk.{0} 2) :
    TopCat.disk.{0} 2 := by
  classical
  exact if hx : x = TauCeti.diskCenter.{0} 2 then TauCeti.diskCenter.{0} 2
  else diskTwoPolar (diskTwoRadius x) (h (diskTwoAngle x hx))

private lemma radialHomeomorphFun_polar (h : Circle → Circle) (r : I) (z : Circle) :
    radialHomeomorphFun h (diskTwoPolar r z) = diskTwoPolar r (h z) := by
  classical
  dsimp only [radialHomeomorphFun]
  split_ifs with hr
  · have hr0 : r = 0 := by
      have hrad := congrArg diskTwoRadius hr
      rw [diskTwoRadius_diskTwoPolar] at hrad
      rw [hrad]
      simp
    subst hr0; simp
  · have hrad : diskTwoRadius (diskTwoPolar r z) = r := diskTwoRadius_diskTwoPolar r z
    have hr0 : r ≠ 0 := fun h0 ↦ hr (by subst h0; simp)
    have hpol := diskTwoPolar_radius_angle (diskTwoPolar r z) hr
    rw [hrad, diskTwoPolar_eq_iff] at hpol
    rcases hpol with ⟨h0, _⟩ | ⟨_, hEq⟩
    · exact absurd h0 hr0
    · rw [hrad, hEq]

private lemma continuous_radialHomeomorphFun {h : Circle → Circle} (hh : Continuous h) :
    Continuous (radialHomeomorphFun h) := by
  rw [diskTwoPolar_isQuotientMap.continuous_iff]
  change Continuous (fun p : I × Circle ↦ radialHomeomorphFun h (diskTwoPolar p.1 p.2))
  simp_rw [radialHomeomorphFun_polar]
  exact continuous_diskTwoPolar.comp (continuous_fst.prodMk (hh.comp continuous_snd))

/-- Radial cone extension of a circle homeomorphism `h : Circle ≃ₜ Circle` to a self-homeomorphism
of `TopCat.disk.{0} 2`. -/
def radialHomeomorph (h : Circle ≃ₜ Circle) :
    TopCat.disk.{0} 2 ≃ₜ TopCat.disk.{0} 2 where
  toFun := radialHomeomorphFun h
  invFun := radialHomeomorphFun h.symm
  left_inv x := by
    obtain ⟨⟨r, z⟩, rfl⟩ := diskTwoPolar_surjective x
    rw [radialHomeomorphFun_polar, radialHomeomorphFun_polar, h.symm_apply_apply]
  right_inv x := by
    obtain ⟨⟨r, z⟩, rfl⟩ := diskTwoPolar_surjective x
    rw [radialHomeomorphFun_polar, radialHomeomorphFun_polar, h.apply_symm_apply]
  continuous_toFun := continuous_radialHomeomorphFun h.continuous
  continuous_invFun := continuous_radialHomeomorphFun h.symm.continuous

@[simp]
theorem radialHomeomorph_boundary (h : Circle ≃ₜ Circle) (s : TopCat.diskBoundary.{0} 2) :
    radialHomeomorph h (TopCat.diskBoundaryInclusion.{0} 2 s) =
      TopCat.diskBoundaryInclusion.{0} 2
        (diskBoundaryTwoHomeomorphCircle.symm (h (diskBoundaryTwoHomeomorphCircle s))) := by
  have hs := diskTwoPolar_one (diskBoundaryTwoHomeomorphCircle s)
  rw [Homeomorph.symm_apply_apply] at hs
  change radialHomeomorphFun h (TopCat.diskBoundaryInclusion.{0} 2 s) = _
  rw [← hs, radialHomeomorphFun_polar, diskTwoPolar_one]

@[simp]
theorem radialHomeomorph_symm_boundary (h : Circle ≃ₜ Circle)
    (s : TopCat.diskBoundary.{0} 2) :
    (radialHomeomorph h).symm (TopCat.diskBoundaryInclusion.{0} 2 s) =
      TopCat.diskBoundaryInclusion.{0} 2
        (diskBoundaryTwoHomeomorphCircle.symm (h.symm (diskBoundaryTwoHomeomorphCircle s))) := by
  have hs := diskTwoPolar_one (diskBoundaryTwoHomeomorphCircle s)
  rw [Homeomorph.symm_apply_apply] at hs
  change radialHomeomorphFun h.symm (TopCat.diskBoundaryInclusion.{0} 2 s) = _
  rw [← hs, radialHomeomorphFun_polar, diskTwoPolar_one]

/-! ### 2. Piecewise-Linear Interval and Circle Reparametrization -/

/-- Piecewise-linear homeomorphism `[0, 1] → [0, 1]` sending `0 ↦ 0`, `u ↦ v`, and `1 ↦ 1`. -/
def plIntervalFun (u v : ℝ) (t : I) : I :=
  if (t : ℝ) ≤ u then
    Set.projIcc 0 1 zero_le_one ((t : ℝ) * v / u)
  else
    Set.projIcc 0 1 zero_le_one (v + ((t : ℝ) - u) * (1 - v) / (1 - u))

theorem plIntervalFun_le {u v : ℝ} (hu0 : 0 < u) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {t : I} (ht : (t : ℝ) ≤ u) :
    (plIntervalFun u v t : ℝ) = (t : ℝ) * v / u := by
  rw [plIntervalFun, ite_eq_left ht]
  have h1 : 0 ≤ (t : ℝ) * v / u := div_nonneg (mul_nonneg t.property.1 hv0) hu0.le
  have h2 : (t : ℝ) * v / u ≤ 1 := by
    rw [div_le_one hu0]
    exact (mul_le_mul_of_nonneg_right ht hv0).trans (by nlinarith)
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨h1, h2⟩)

theorem plIntervalFun_ge {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {t : I} (ht : u ≤ (t : ℝ)) :
    (plIntervalFun u v t : ℝ) = v + ((t : ℝ) - u) * (1 - v) / (1 - u) := by
  by_cases htu : (t : ℝ) = u
  · rw [plIntervalFun_le hu0 hv0 hv1 htu.le, htu, sub_self, zero_mul, zero_div, add_zero,
      mul_div_cancel_left₀ _ hu0.ne']
  · have hnot : ¬ (t : ℝ) ≤ u := fun h ↦ htu (le_antisymm h ht)
    rw [plIntervalFun, ite_eq_right hnot]
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have h1 : 0 ≤ v + ((t : ℝ) - u) * (1 - v) / (1 - u) := by
      have hdiv : 0 ≤ ((t : ℝ) - u) * (1 - v) / (1 - u) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hv1)) h1u.le
      linarith
    have h2 : v + ((t : ℝ) - u) * (1 - v) / (1 - u) ≤ 1 := by
      have hle : ((t : ℝ) - u) * (1 - v) / (1 - u) ≤ 1 - v := by
        rw [div_le_iff₀ h1u, mul_comm (1 - v) (1 - u)]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right t.property.2 u) (sub_nonneg.mpr hv1)
      linarith
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨h1, h2⟩)

private lemma continuous_plIntervalFun {u v : ℝ} (hu0 : u ≠ 0) :
    Continuous (plIntervalFun u v) := by
  refine continuous_if_le continuous_subtypeVal continuous_const
    (continuous_projIcc.comp
      (((continuous_subtypeVal.mul continuous_const).div_const _))).continuousOn
    (continuous_projIcc.comp (continuous_const.add
      ((((continuous_subtypeVal.sub continuous_const).mul
        continuous_const).div_const _)))).continuousOn
    fun t ht ↦ Subtype.ext ?_
  have h1 : (t : ℝ) * v / u = v := by rw [ht]; field_simp [hu0]
  have h2 : v + ((t : ℝ) - u) * (1 - v) / (1 - u) = v := by rw [ht]; ring
  rw [h1, h2]

@[simp]
theorem plIntervalFun_zero {u v : ℝ} (hu0 : 0 < u) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    plIntervalFun u v 0 = 0 :=
  Subtype.ext <| by rw [plIntervalFun_le hu0 hv0 hv1 hu0.le]; simp

@[simp]
theorem plIntervalFun_one {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    plIntervalFun u v 1 = 1 :=
  Subtype.ext <| by
    rw [plIntervalFun_ge hu0 hu1 hv0 hv1 hu1.le]
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
    simp; field_simp [h1u]; ring

@[simp]
theorem plIntervalFun_comp {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (t : I) :
    plIntervalFun v u (plIntervalFun u v t) = t := by
  apply Subtype.ext
  by_cases ht : (t : ℝ) ≤ u
  · have h1 := plIntervalFun_le hu0 hv0.le hv1.le ht
    have hle : (plIntervalFun u v t : ℝ) ≤ v := by
      rw [h1, div_le_iff₀ hu0, mul_comm v u]
      exact mul_le_mul_of_nonneg_right ht hv0.le
    rw [plIntervalFun_le hv0 hu0.le hu1.le hle, h1]
    field_simp [hu0.ne', hv0.ne']
  · have ht' : u ≤ (t : ℝ) := (not_le.mp ht).le
    have h1 := plIntervalFun_ge hu0 hu1 hv0.le hv1.le ht'
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
    have h1v : 1 - v ≠ 0 := (sub_pos.mpr hv1).ne'
    have hge : v ≤ (plIntervalFun u v t : ℝ) := by
      rw [h1]
      have hdiv : 0 ≤ ((t : ℝ) - u) * (1 - v) / (1 - u) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hv1.le)) (sub_pos.mpr hu1).le
      linarith
    rw [plIntervalFun_ge hv0 hv1 hu0.le hu1.le hge, h1]
    field_simp [h1u, h1v]; ring

/-- Piecewise-linear circle homeomorphism induced by `plIntervalFun u v`. -/
def circleBreakEquiv (u v : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) : Circle ≃ₜ Circle :=
  let hq : IsQuotientMap TauCeti.unitToCircle :=
    TauCeti.unitToCircle.continuous.isClosedMap.isQuotientMap
      TauCeti.unitToCircle.continuous TauCeti.unitToCircle_surjective
  let fwdI : C(I, Circle) :=
    ⟨TauCeti.unitToCircle ∘ plIntervalFun u v,
      TauCeti.unitToCircle.continuous.comp (continuous_plIntervalFun hu0.ne')⟩
  let bwdI : C(I, Circle) :=
    ⟨TauCeti.unitToCircle ∘ plIntervalFun v u,
      TauCeti.unitToCircle.continuous.comp (continuous_plIntervalFun hv0.ne')⟩
  let hcompat₁ : ∀ a b : I, TauCeti.unitToCircle a = TauCeti.unitToCircle b →
      fwdI a = fwdI b := by
    intro a b hab
    rcases TauCeti.eq_or_of_unitToCircle_eq hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp [fwdI, plIntervalFun_zero hu0 hv0.le hv1.le, plIntervalFun_one hu0 hu1 hv0.le hv1.le]
    · simp [fwdI, plIntervalFun_zero hu0 hv0.le hv1.le, plIntervalFun_one hu0 hu1 hv0.le hv1.le]
  let hcompat₂ : ∀ a b : I, TauCeti.unitToCircle a = TauCeti.unitToCircle b →
      bwdI a = bwdI b := by
    intro a b hab
    rcases TauCeti.eq_or_of_unitToCircle_eq hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp [bwdI, plIntervalFun_zero hv0 hu0.le hu1.le, plIntervalFun_one hv0 hv1 hu0.le hu1.le]
    · simp [bwdI, plIntervalFun_zero hv0 hu0.le hu1.le, plIntervalFun_one hv0 hv1 hu0.le hu1.le]
  let fwdFun : Circle → Circle := fun z ↦ fwdI (TauCeti.unitToCircle_surjective z).choose
  let bwdFun : Circle → Circle := fun z ↦ bwdI (TauCeti.unitToCircle_surjective z).choose
  have hfwd_app : ∀ t : I, fwdFun (TauCeti.unitToCircle t) = fwdI t := fun t ↦
    hcompat₁ _ t (TauCeti.unitToCircle_surjective (TauCeti.unitToCircle t)).choose_spec
  have hbwd_app : ∀ t : I, bwdFun (TauCeti.unitToCircle t) = bwdI t := fun t ↦
    hcompat₂ _ t (TauCeti.unitToCircle_surjective (TauCeti.unitToCircle t)).choose_spec
  { toFun := fwdFun
    invFun := bwdFun
    left_inv z := by
      obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
      rw [hfwd_app t]; change bwdFun (TauCeti.unitToCircle (plIntervalFun u v t)) = _
      rw [hbwd_app]; change TauCeti.unitToCircle (plIntervalFun v u (plIntervalFun u v t)) = _
      rw [plIntervalFun_comp hu0 hu1 hv0 hv1 t]
    right_inv z := by
      obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
      rw [hbwd_app t]; change fwdFun (TauCeti.unitToCircle (plIntervalFun v u t)) = _
      rw [hfwd_app]; change TauCeti.unitToCircle (plIntervalFun u v (plIntervalFun v u t)) = _
      rw [plIntervalFun_comp hv0 hv1 hu0 hu1 t]
    continuous_toFun := by
      rw [hq.continuous_iff]
      convert fwdI.continuous using 1
      funext t; exact hfwd_app t
    continuous_invFun := by
      rw [hq.continuous_iff]
      convert bwdI.continuous using 1
      funext t; exact hbwd_app t }

@[simp]
theorem circleBreakEquiv_unitToCircle (u v : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) (t : I) :
    circleBreakEquiv u v hu0 hu1 hv0 hv1 (TauCeti.unitToCircle t) =
      TauCeti.unitToCircle (plIntervalFun u v t) := by
  change TauCeti.unitToCircle (plIntervalFun u v _) = _
  have hspec := (TauCeti.unitToCircle_surjective (TauCeti.unitToCircle t)).choose_spec
  rcases TauCeti.eq_or_of_unitToCircle_eq hspec with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h]
  · rw [h1, h2, plIntervalFun_zero hu0 hv0.le hv1.le, plIntervalFun_one hu0 hu1 hv0.le hv1.le]
    simp [TauCeti.unitToCircle_apply]
  · rw [h1, h2, plIntervalFun_zero hu0 hv0.le hv1.le, plIntervalFun_one hu0 hu1 hv0.le hv1.le]
    simp [TauCeti.unitToCircle_apply]

@[simp]
theorem circleBreakEquiv_symm_unitToCircle (u v : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) (t : I) :
    (circleBreakEquiv u v hu0 hu1 hv0 hv1).symm (TauCeti.unitToCircle t) =
      TauCeti.unitToCircle (plIntervalFun v u t) := by
  change TauCeti.unitToCircle (plIntervalFun v u _) = _
  have hspec := (TauCeti.unitToCircle_surjective (TauCeti.unitToCircle t)).choose_spec
  rcases TauCeti.eq_or_of_unitToCircle_eq hspec with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h]
  · rw [h1, h2, plIntervalFun_zero hv0 hu0.le hu1.le, plIntervalFun_one hv0 hv1 hu0.le hu1.le]
    simp [TauCeti.unitToCircle_apply]
  · rw [h1, h2, plIntervalFun_zero hv0 hu0.le hu1.le, plIntervalFun_one hv0 hv1 hu0.le hu1.le]
    simp [TauCeti.unitToCircle_apply]

/-! ### 3. Upper/Lower Half-Disk Shearing Maps -/

/-- Check `w.re ^ 2 + w.im ^ 2 ≤ 1` for points in `Metric.closedBall (0 : ℂ) 1`. -/
theorem normSq_le_one_of_mem_closedBall {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    w.re ^ 2 + w.im ^ 2 ≤ 1 := by
  have h1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have h2 : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  rw [Complex.normSq_apply] at h2
  nlinarith

/-- Membership in `Metric.closedBall (0 : ℂ) 1` from `x ^ 2 + y ^ 2 ≤ 1`. -/
theorem mem_closedBall_of_re_im_sq_le_one {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    (x + Complex.I * y : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  have hnorm : Complex.normSq (x + Complex.I * y : ℂ) = x ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply]; simp [sq]
  have hsq : ‖(x + Complex.I * y : ℂ)‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, hnorm]; exact h
  nlinarith [norm_nonneg (x + Complex.I * y : ℂ)]

private def sqrtOneSubSq (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

private lemma sq_sqrtOneSubSq {x : ℝ} (hx : x ^ 2 ≤ 1) : sqrtOneSubSq x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr hx)

private lemma sqrtOneSubSq_nonneg (x : ℝ) : 0 ≤ sqrtOneSubSq x := Real.sqrt_nonneg _

private def clampY (x y : ℝ) : ℝ := max (-sqrtOneSubSq x) (min (sqrtOneSubSq x) y)

private lemma clampY_sq_le {x : ℝ} (hx : x ^ 2 ≤ 1) (y : ℝ) :
    x ^ 2 + (clampY x y) ^ 2 ≤ 1 := by
  have hs0 : 0 ≤ sqrtOneSubSq x := sqrtOneSubSq_nonneg x
  have hlo : -sqrtOneSubSq x ≤ clampY x y := le_max_left _ _
  have hhi : clampY x y ≤ sqrtOneSubSq x := max_le (neg_le_self hs0) (min_le_left _ _)
  have hsq : (clampY x y) ^ 2 ≤ sqrtOneSubSq x ^ 2 := by nlinarith
  rw [sq_sqrtOneSubSq hx] at hsq
  linarith

private lemma clampY_eq_self {x y : ℝ} (hlo : -sqrtOneSubSq x ≤ y) (hhi : y ≤ sqrtOneSubSq x) :
    clampY x y = y := by
  rw [clampY, min_eq_right hhi, max_eq_right hlo]

/-- Vertical fold sending the full disk into its upper half-disk `(x, (y + √(1 - x²)) / 2)`. -/
def upperFold (z : Metric.closedBall (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(z : ℂ).re + Complex.I * ((((z : ℂ).im + sqrtOneSubSq (z : ℂ).re) / 2 : ℝ) : ℂ), by
    have hsq := normSq_le_one_of_mem_closedBall z.property
    have hx : (z : ℂ).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z : ℂ).im]
    have hy : (z : ℂ).im ^ 2 ≤ sqrtOneSubSq (z : ℂ).re ^ 2 := by
      rw [sq_sqrtOneSubSq hx]; linarith
    have hs0 := sqrtOneSubSq_nonneg (z : ℂ).re
    have hyabs : |(z : ℂ).im| ≤ sqrtOneSubSq (z : ℂ).re := by
      rw [← abs_of_nonneg hs0]; exact sq_le_sq.mp hy
    have h1 := (abs_le.mp hyabs).1
    have h2 := (abs_le.mp hyabs).2
    have him_sq : (((z : ℂ).im + sqrtOneSubSq (z : ℂ).re) / 2) ^ 2 ≤ 1 - (z : ℂ).re ^ 2 := by
      rw [← sq_sqrtOneSubSq hx]; nlinarith
    exact mem_closedBall_of_re_im_sq_le_one (x := (z : ℂ).re)
      (y := ((z : ℂ).im + sqrtOneSubSq (z : ℂ).re) / 2) (by linarith)⟩

/-- Vertical fold sending the full disk into its lower half-disk `(x, (y - √(1 - x²)) / 2)`. -/
def lowerFold (z : Metric.closedBall (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(z : ℂ).re + Complex.I * ((((z : ℂ).im - sqrtOneSubSq (z : ℂ).re) / 2 : ℝ) : ℂ), by
    have hsq := normSq_le_one_of_mem_closedBall z.property
    have hx : (z : ℂ).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z : ℂ).im]
    have hy : (z : ℂ).im ^ 2 ≤ sqrtOneSubSq (z : ℂ).re ^ 2 := by
      rw [sq_sqrtOneSubSq hx]; linarith
    have hs0 := sqrtOneSubSq_nonneg (z : ℂ).re
    have hyabs : |(z : ℂ).im| ≤ sqrtOneSubSq (z : ℂ).re := by
      rw [← abs_of_nonneg hs0]; exact sq_le_sq.mp hy
    have h1 := (abs_le.mp hyabs).1
    have h2 := (abs_le.mp hyabs).2
    have him_sq : (((z : ℂ).im - sqrtOneSubSq (z : ℂ).re) / 2) ^ 2 ≤ 1 - (z : ℂ).re ^ 2 := by
      rw [← sq_sqrtOneSubSq hx]; nlinarith
    exact mem_closedBall_of_re_im_sq_le_one (x := (z : ℂ).re)
      (y := ((z : ℂ).im - sqrtOneSubSq (z : ℂ).re) / 2) (by linarith)⟩

/-- Inverse vertical unfold on the upper half-disk `(x, clamp (2y - √(1 - x²)))`. -/
def upperUnfold (w : Metric.closedBall (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(w : ℂ).re + Complex.I * clampY (w : ℂ).re (2 * (w : ℂ).im - sqrtOneSubSq (w : ℂ).re), by
    have hsq := normSq_le_one_of_mem_closedBall w.property
    exact mem_closedBall_of_re_im_sq_le_one
      (clampY_sq_le (by nlinarith [sq_nonneg (w : ℂ).im]) _)⟩

/-- Inverse vertical unfold on the lower half-disk `(x, clamp (2y + √(1 - x²)))`. -/
def lowerUnfold (w : Metric.closedBall (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(w : ℂ).re + Complex.I * clampY (w : ℂ).re (2 * (w : ℂ).im + sqrtOneSubSq (w : ℂ).re), by
    have hsq := normSq_le_one_of_mem_closedBall w.property
    exact mem_closedBall_of_re_im_sq_le_one
      (clampY_sq_le (by nlinarith [sq_nonneg (w : ℂ).im]) _)⟩

@[simp] private lemma upperFold_re (z : Metric.closedBall (0 : ℂ) 1) :
    (upperFold z : ℂ).re = (z : ℂ).re := by simp [upperFold]

@[simp] private lemma upperFold_im (z : Metric.closedBall (0 : ℂ) 1) :
    (upperFold z : ℂ).im = ((z : ℂ).im + sqrtOneSubSq (z : ℂ).re) / 2 := by simp [upperFold]

@[simp] private lemma lowerFold_re (z : Metric.closedBall (0 : ℂ) 1) :
    (lowerFold z : ℂ).re = (z : ℂ).re := by simp [lowerFold]

@[simp] private lemma lowerFold_im (z : Metric.closedBall (0 : ℂ) 1) :
    (lowerFold z : ℂ).im = ((z : ℂ).im - sqrtOneSubSq (z : ℂ).re) / 2 := by simp [lowerFold]

@[simp] private lemma upperUnfold_re (w : Metric.closedBall (0 : ℂ) 1) :
    (upperUnfold w : ℂ).re = (w : ℂ).re := by simp [upperUnfold]

@[simp] private lemma upperUnfold_im (w : Metric.closedBall (0 : ℂ) 1) :
    (upperUnfold w : ℂ).im = clampY (w : ℂ).re (2 * (w : ℂ).im - sqrtOneSubSq (w : ℂ).re) := by
  simp [upperUnfold]

@[simp] private lemma lowerUnfold_re (w : Metric.closedBall (0 : ℂ) 1) :
    (lowerUnfold w : ℂ).re = (w : ℂ).re := by simp [lowerUnfold]

@[simp] private lemma lowerUnfold_im (w : Metric.closedBall (0 : ℂ) 1) :
    (lowerUnfold w : ℂ).im = clampY (w : ℂ).re (2 * (w : ℂ).im + sqrtOneSubSq (w : ℂ).re) := by
  simp [lowerUnfold]

theorem continuous_upperFold : Continuous upperFold := by
  refine Continuous.subtype_mk ?_ _
  unfold sqrtOneSubSq; fun_prop

theorem continuous_lowerFold : Continuous lowerFold := by
  refine Continuous.subtype_mk ?_ _
  unfold sqrtOneSubSq; fun_prop

theorem continuous_upperUnfold : Continuous upperUnfold := by
  refine Continuous.subtype_mk ?_ _
  unfold clampY sqrtOneSubSq; fun_prop

theorem continuous_lowerUnfold : Continuous lowerUnfold := by
  refine Continuous.subtype_mk ?_ _
  unfold clampY sqrtOneSubSq; fun_prop

private lemma abs_im_le_sqrtOneSubSq (z : Metric.closedBall (0 : ℂ) 1) :
    |(z : ℂ).im| ≤ sqrtOneSubSq (z : ℂ).re := by
  have hsq := normSq_le_one_of_mem_closedBall z.property
  have hx : (z : ℂ).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z : ℂ).im]
  have hy : (z : ℂ).im ^ 2 ≤ sqrtOneSubSq (z : ℂ).re ^ 2 := by
    rw [sq_sqrtOneSubSq hx]; linarith
  rw [← abs_of_nonneg (sqrtOneSubSq_nonneg _)]
  exact sq_le_sq.mp hy

theorem upperFold_im_nonneg (z : Metric.closedBall (0 : ℂ) 1) :
    0 ≤ (upperFold z : ℂ).im := by
  rw [upperFold_im]; linarith [(abs_le.mp (abs_im_le_sqrtOneSubSq z)).1]

theorem lowerFold_im_nonpos (z : Metric.closedBall (0 : ℂ) 1) :
    (lowerFold z : ℂ).im ≤ 0 := by
  rw [lowerFold_im]; linarith [(abs_le.mp (abs_im_le_sqrtOneSubSq z)).2]

@[simp]
theorem upperUnfold_upperFold (z : Metric.closedBall (0 : ℂ) 1) :
    upperUnfold (upperFold z) = z := by
  apply Subtype.ext; apply Complex.ext
  · simp
  · have hyabs := abs_im_le_sqrtOneSubSq z
    rw [upperUnfold_im, upperFold_re, upperFold_im,
      show 2 * (((z : ℂ).im + sqrtOneSubSq (z : ℂ).re) / 2) -
        sqrtOneSubSq (z : ℂ).re = (z : ℂ).im by ring]
    exact clampY_eq_self (abs_le.mp hyabs).1 (abs_le.mp hyabs).2

@[simp]
theorem lowerUnfold_lowerFold (z : Metric.closedBall (0 : ℂ) 1) :
    lowerUnfold (lowerFold z) = z := by
  apply Subtype.ext; apply Complex.ext
  · simp
  · have hyabs := abs_im_le_sqrtOneSubSq z
    rw [lowerUnfold_im, lowerFold_re, lowerFold_im,
      show 2 * (((z : ℂ).im - sqrtOneSubSq (z : ℂ).re) / 2) +
        sqrtOneSubSq (z : ℂ).re = (z : ℂ).im by ring]
    exact clampY_eq_self (abs_le.mp hyabs).1 (abs_le.mp hyabs).2

theorem upperFold_upperUnfold {w : Metric.closedBall (0 : ℂ) 1} (hw : 0 ≤ (w : ℂ).im) :
    upperFold (upperUnfold w) = w := by
  apply Subtype.ext; apply Complex.ext
  · simp
  · have hsq := normSq_le_one_of_mem_closedBall w.property
    have hx : (w : ℂ).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w : ℂ).im]
    have hy : (w : ℂ).im ^ 2 ≤ sqrtOneSubSq (w : ℂ).re ^ 2 := by
      rw [sq_sqrtOneSubSq hx]; linarith
    have hw_le : (w : ℂ).im ≤ sqrtOneSubSq (w : ℂ).re := by
      have hyabs : |(w : ℂ).im| ≤ sqrtOneSubSq (w : ℂ).re := by
        rw [← abs_of_nonneg (sqrtOneSubSq_nonneg _)]; exact sq_le_sq.mp hy
      exact (abs_le.mp hyabs).2
    rw [upperFold_im, upperUnfold_re, upperUnfold_im, clampY_eq_self (by linarith) (by linarith)]
    ring

theorem lowerFold_lowerUnfold {w : Metric.closedBall (0 : ℂ) 1} (hw : (w : ℂ).im ≤ 0) :
    lowerFold (lowerUnfold w) = w := by
  apply Subtype.ext; apply Complex.ext
  · simp
  · have hsq := normSq_le_one_of_mem_closedBall w.property
    have hx : (w : ℂ).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w : ℂ).im]
    have hy : (w : ℂ).im ^ 2 ≤ sqrtOneSubSq (w : ℂ).re ^ 2 := by
      rw [sq_sqrtOneSubSq hx]; linarith
    have hw_ge : -sqrtOneSubSq (w : ℂ).re ≤ (w : ℂ).im := by
      have hyabs : |(w : ℂ).im| ≤ sqrtOneSubSq (w : ℂ).re := by
        rw [← abs_of_nonneg (sqrtOneSubSq_nonneg _)]; exact sq_le_sq.mp hy
      exact (abs_le.mp hyabs).1
    rw [lowerFold_im, lowerUnfold_re, lowerUnfold_im, clampY_eq_self (by linarith) (by linarith)]
    ring

theorem upperFold_mem_sphere_of_im_nonneg (t : I) (ht : t.val ≤ 1 / 2) :
    let w : Metric.closedBall (0 : ℂ) 1 :=
      ⟨(TauCeti.unitToCircle t : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩
    upperFold w = w := by
  intro w
  apply Subtype.ext; apply Complex.ext
  · simp
  · have hre : (w : ℂ).re = Real.cos (2 * Real.pi * t.val) := by
      dsimp only [w]; rw [TauCeti.unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : (w : ℂ).im = Real.sin (2 * Real.pi * t.val) := by
      dsimp only [w]; rw [TauCeti.unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hsin0 : 0 ≤ (w : ℂ).im := by
      rw [him]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) t.property.1)
        (by nlinarith [Real.pi_pos])
    have hs : sqrtOneSubSq (w : ℂ).re = (w : ℂ).im := by
      rw [sqrtOneSubSq, hre, show 1 - Real.cos (2 * Real.pi * t.val) ^ 2 =
        Real.sin (2 * Real.pi * t.val) ^ 2 by
          linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t.val)],
        Real.sqrt_sq_eq_abs, ← him, abs_of_nonneg hsin0]
    rw [upperFold_im, hs]; ring

theorem lowerFold_mem_sphere_of_im_nonpos (t : I) (ht : 1 / 2 ≤ t.val) :
    let w : Metric.closedBall (0 : ℂ) 1 :=
      ⟨(TauCeti.unitToCircle t : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩
    lowerFold w = w := by
  intro w
  apply Subtype.ext; apply Complex.ext
  · simp
  · have hre : (w : ℂ).re = Real.cos (2 * Real.pi * t.val) := by
      dsimp only [w]; rw [TauCeti.unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : (w : ℂ).im = Real.sin (2 * Real.pi * t.val) := by
      dsimp only [w]; rw [TauCeti.unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hsin0 : (w : ℂ).im ≤ 0 := by
      rw [him]
      have harg : 2 * Real.pi * t.val - Real.pi ∈ Set.Icc 0 Real.pi := by
        constructor <;> nlinarith [Real.pi_pos, t.property.2]
      have hsin : Real.sin (2 * Real.pi * t.val) = -Real.sin (2 * Real.pi * t.val - Real.pi) := by
        conv_lhs =>
          rw [show 2 * Real.pi * t.val = (2 * Real.pi * t.val - Real.pi) + Real.pi by ring,
            Real.sin_add_pi]
      rw [hsin]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi harg.1 harg.2]
    have hs : sqrtOneSubSq (w : ℂ).re = -(w : ℂ).im := by
      rw [sqrtOneSubSq, hre, show 1 - Real.cos (2 * Real.pi * t.val) ^ 2 =
        Real.sin (2 * Real.pi * t.val) ^ 2 by
          linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t.val)],
        Real.sqrt_sq_eq_abs, ← him, abs_of_nonpos hsin0]
    rw [lowerFold_im, hs]; ring

theorem upperFold_diameter (s : I) :
    let z : Metric.closedBall (0 : ℂ) 1 :=
      ⟨(TauCeti.unitToCircle ⟨(1 + s.val) / 2,
        by linarith [s.property.1], by linarith [s.property.2]⟩ : ℂ),
        mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩
    (upperFold z : ℂ) = ((-Real.cos (Real.pi * s.val) : ℝ) : ℂ) := by
  intro z
  have hre : (z : ℂ).re = -Real.cos (Real.pi * s.val) := by
    dsimp only [z]
    rw [TauCeti.unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      show 2 * Real.pi * ((1 + s.val) / 2) = Real.pi * s.val + Real.pi by ring, Real.cos_add_pi]
  have him : (z : ℂ).im = -Real.sin (Real.pi * s.val) := by
    dsimp only [z]
    rw [TauCeti.unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show 2 * Real.pi * ((1 + s.val) / 2) = Real.pi * s.val + Real.pi by ring, Real.sin_add_pi]
  have hsin : 0 ≤ Real.sin (Real.pi * s.val) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.property.1)
      (by nlinarith [Real.pi_pos, s.property.2])
  have hs : sqrtOneSubSq (z : ℂ).re = Real.sin (Real.pi * s.val) := by
    rw [sqrtOneSubSq, hre, neg_sq, show 1 - Real.cos (Real.pi * s.val) ^ 2 =
      Real.sin (Real.pi * s.val) ^ 2 by linarith [Real.sin_sq_add_cos_sq (Real.pi * s.val)],
      Real.sqrt_sq hsin]
  apply Complex.ext
  · rw [upperFold_re, hre, Complex.ofReal_re]
  · rw [upperFold_im, him, hs, Complex.ofReal_im]; ring

theorem lowerFold_diameter (s : I) :
    let z : Metric.closedBall (0 : ℂ) 1 :=
      ⟨(TauCeti.unitToCircle ⟨(1 - s.val) / 2,
        by linarith [s.property.2], by linarith [s.property.1]⟩ : ℂ),
        mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩
    (lowerFold z : ℂ) = ((-Real.cos (Real.pi * s.val) : ℝ) : ℂ) := by
  intro z
  have hre : (z : ℂ).re = -Real.cos (Real.pi * s.val) := by
    dsimp only [z]
    rw [TauCeti.unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      show 2 * Real.pi * ((1 - s.val) / 2) = Real.pi - Real.pi * s.val by ring, Real.cos_pi_sub]
  have him : (z : ℂ).im = Real.sin (Real.pi * s.val) := by
    dsimp only [z]
    rw [TauCeti.unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show 2 * Real.pi * ((1 - s.val) / 2) = Real.pi - Real.pi * s.val by ring, Real.sin_pi_sub]
  have hsin : 0 ≤ Real.sin (Real.pi * s.val) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.property.1)
      (by nlinarith [Real.pi_pos, s.property.2])
  have hs : sqrtOneSubSq (z : ℂ).re = Real.sin (Real.pi * s.val) := by
    rw [sqrtOneSubSq, hre, neg_sq, show 1 - Real.cos (Real.pi * s.val) ^ 2 =
      Real.sin (Real.pi * s.val) ^ 2 by linarith [Real.sin_sq_add_cos_sq (Real.pi * s.val)],
      Real.sqrt_sq hsin]
  apply Complex.ext
  · rw [lowerFold_re, hre, Complex.ofReal_re]
  · rw [lowerFold_im, him, hs, Complex.ofReal_im]; ring

theorem upperUnfold_on_diameter {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1)
    (s : I) (hxs : x = -Real.cos (Real.pi * s.val)) :
    (upperUnfold ⟨(x : ℂ), mem_closedBall_zero_iff.mpr
      (by simpa [Complex.norm_real] using abs_le.mpr hx)⟩ : ℂ) =
      (TauCeti.unitToCircle ⟨(1 + s.val) / 2,
        by linarith [s.property.1], by linarith [s.property.2]⟩ : ℂ) := by
  have hz := upperFold_diameter s
  set z : Metric.closedBall (0 : ℂ) 1 :=
    ⟨(TauCeti.unitToCircle ⟨(1 + s.val) / 2,
      by linarith [s.property.1], by linarith [s.property.2]⟩ : ℂ),
      mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩
  have huf : upperFold z =
      ⟨(x : ℂ), mem_closedBall_zero_iff.mpr
        (by simpa [Complex.norm_real] using abs_le.mpr hx)⟩ :=
    Subtype.ext (hz.trans (congrArg Complex.ofReal hxs.symm))
  rw [← huf, upperUnfold_upperFold]

theorem lowerUnfold_on_diameter {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1)
    (s : I) (hxs : x = -Real.cos (Real.pi * s.val)) :
    (lowerUnfold ⟨(x : ℂ), mem_closedBall_zero_iff.mpr
      (by simpa [Complex.norm_real] using abs_le.mpr hx)⟩ : ℂ) =
      (TauCeti.unitToCircle ⟨(1 - s.val) / 2,
        by linarith [s.property.2], by linarith [s.property.1]⟩ : ℂ) := by
  have hz := lowerFold_diameter s
  set z : Metric.closedBall (0 : ℂ) 1 :=
    ⟨(TauCeti.unitToCircle ⟨(1 - s.val) / 2,
      by linarith [s.property.2], by linarith [s.property.1]⟩ : ℂ),
      mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩
  have hlf : lowerFold z =
      ⟨(x : ℂ), mem_closedBall_zero_iff.mpr
        (by simpa [Complex.norm_real] using abs_le.mpr hx)⟩ :=
    Subtype.ext (hz.trans (congrArg Complex.ofReal hxs.symm))
  rw [← hlf, lowerUnfold_lowerFold]

end TauCeti.PolygonalComplex
