module

public import PaperLib.AlgebraicTopology.Sphere.UnreducedSuspension
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.Topology.Sphere.Suspension

/-!
# Canonical Suspension Homeomorphisms of Euclidean Spheres

This module constructs the explicit homeomorphisms identifying the unreduced suspension of a
Euclidean unit sphere with the next-dimensional Euclidean unit sphere for every dimension
`n : ℕ` (including `n = 0`, where `S(ℝ⁰) = ∅` and `S(∅) ≃ₜ S⁰ = {-1, 1}`), establishes
equivariance between polar time-reversal `TauCeti.UnreducedSuspension.flip` and reflection in the
last coordinate `TauCeti.sphereLastFlip`, and descends `TauCeti.suspensionToSphere` to a
homeomorphism `TauCeti.circleSuspensionHomeomorphSphere2 : UnreducedSuspension Circle ≃ₜ Sphere2`.

## Main declarations

- `TauCeti.sphereLastFlip`: involutive self-homeomorphism of `sphere (0 : EuclideanSpace ℝ
  (Fin (n + 1))) 1` negating the height coordinate `Fin.last n` and fixing equatorial coordinates
  `i.castSucc`.
- `TauCeti.sphereSuspensionCyl`, `TauCeti.sphereSuspensionHomeomorph`: explicit continuous meridian
  collapse `(t, x) ↦ (sin (π t) • x, cos (π t))` and descended homeomorphism
  `UnreducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
  sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` valid for all `n : ℕ` (including `n = 0`), with
  polar-flip equivariance `TauCeti.sphereSuspensionHomeomorph_flip`.
- `TauCeti.circleSuspensionHomeomorphSphere2`: explicit homeomorphism
  `UnreducedSuspension Circle ≃ₜ Sphere2` factoring `TauCeti.suspensionToSphere` through
  `TauCeti.UnreducedSuspension.mk`.
-/

public section

noncomputable section

open Metric Real Set Topology unitInterval

namespace TauCeti

section SphereSuspension

/-- Reflection homeomorphism of the unit sphere `Sⁿ ⊆ ℝⁿ⁺¹` negating the height coordinate
`Fin.last n` and fixing all equatorial coordinates `i.castSucc`. -/
def sphereLastFlip (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  let f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun y ↦
    ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
      (fun i ↦ (y : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc)
      (-(y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))), by
      rw [mem_sphere_zero_iff_norm]
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_sq]
      have hy := EuclideanSpace.real_norm_sq_eq (y : EuclideanSpace ℝ (Fin (n + 1)))
      rw [Fin.sum_univ_castSucc, norm_eq_of_mem_sphere, one_pow] at hy
      exact hy.symm⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    refine Continuous.finSnoc (continuous_pi fun i ↦ ?_) ?_
    · exact (PiLp.continuous_apply 2 _ i.castSucc).comp continuous_subtypeVal
    · exact ((PiLp.continuous_apply 2 _ (Fin.last n)).comp continuous_subtypeVal).neg
  have hf_inv : Function.Involutive f := fun y ↦ by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [f]
  exact
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      continuous_toFun := hf_cont
      continuous_invFun := hf_cont }

/-- Explicit `Fin.snoc` vector formula for `TauCeti.sphereLastFlip`. -/
theorem sphereLastFlip_def (n : ℕ) (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereLastFlip n y : EuclideanSpace ℝ (Fin (n + 1))) =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (fun i ↦ (y : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc)
        (-(y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))) := by
  rfl

/-- `sphereLastFlip n` fixes every equatorial coordinate `i.castSucc`. -/
@[simp, grind =]
theorem coe_sphereLastFlip_castSucc (n : ℕ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (i : Fin n) :
    (sphereLastFlip n y : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc =
      (y : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc := by
  simp [sphereLastFlip_def]

/-- `sphereLastFlip n` negates the last coordinate `Fin.last n`. -/
@[simp, grind =]
theorem coe_sphereLastFlip_last (n : ℕ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereLastFlip n y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) =
      -(y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) := by
  simp [sphereLastFlip_def]

/-- `sphereLastFlip n` is its own inverse homeomorphism. -/
@[simp, grind =]
theorem sphereLastFlip_symm (n : ℕ) : (sphereLastFlip n).symm = sphereLastFlip n := by
  rfl

/-- Applying `sphereLastFlip n` twice is the identity. -/
@[simp, grind =]
theorem sphereLastFlip_sphereLastFlip (n : ℕ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereLastFlip n (sphereLastFlip n y) = y := by
  exact (sphereLastFlip n).left_inv y

/-- `sphereLastFlip n` maps the north pole to the south pole `-sphereNorthPole n`. -/
@[simp, grind =]
theorem sphereLastFlip_sphereNorthPole (n : ℕ) :
    sphereLastFlip n (sphereNorthPole n) = -sphereNorthPole n := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.castSucc_ne_last]

/-- `sphereLastFlip n` maps the south pole `-sphereNorthPole n` to `sphereNorthPole n`. -/
@[simp, grind =]
theorem sphereLastFlip_neg_sphereNorthPole (n : ℕ) :
    sphereLastFlip n (-sphereNorthPole n) = sphereNorthPole n := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.castSucc_ne_last]

private def sphereSuspToVec (n : ℕ) (t : I) (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
    (fun i ↦ sin (π * t) * (x : EuclideanSpace ℝ (Fin n)) i) (cos (π * t)))

private lemma norm_sphereSuspToVec (n : ℕ) (t : I)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖sphereSuspToVec n t x‖ = 1 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [sphereSuspToVec, PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last, mul_pow,
    ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, hx, one_pow, mul_one]
  exact sin_sq_add_cos_sq _

/-- Continuous cylinder collapse `I × S(ℝⁿ) → S(ℝⁿ⁺¹)` sending `(t, x)` to
`(sin (π t) • x, cos (π t))`, collapsing `{0} × S(ℝⁿ)` to `sphereNorthPole n` and `{1} × S(ℝⁿ)` to
`-sphereNorthPole n`. -/
def sphereSuspensionCyl (n : ℕ) :
    C(I × sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  toFun p := ⟨sphereSuspToVec n p.1 p.2,
    mem_sphere_zero_iff_norm.2 (norm_sphereSuspToVec n p.1 p.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    refine Continuous.finSnoc (continuous_pi fun i ↦ ?_) ?_ <;> fun_prop

/-- Explicit `Fin.snoc` vector formula for `TauCeti.sphereSuspensionCyl`. -/
theorem sphereSuspensionCyl_def (n : ℕ) (p : I × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (sphereSuspensionCyl n p : EuclideanSpace ℝ (Fin (n + 1))) =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (fun i ↦ sin (π * p.1) * (p.2 : EuclideanSpace ℝ (Fin n)) i) (cos (π * p.1))) := by
  rfl

/-- Equatorial coordinate `i.castSucc` of `sphereSuspensionCyl n p`. -/
@[simp, grind =]
theorem coe_sphereSuspensionCyl_castSucc (n : ℕ)
    (p : I × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin n) :
    (sphereSuspensionCyl n p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc =
      sin (π * p.1) * (p.2 : EuclideanSpace ℝ (Fin n)) i := by
  simp [sphereSuspensionCyl_def]

/-- Last coordinate `Fin.last n` of `sphereSuspensionCyl n p`. -/
@[simp, grind =]
theorem coe_sphereSuspensionCyl_last (n : ℕ)
    (p : I × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (sphereSuspensionCyl n p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = cos (π * p.1) := by
  simp [sphereSuspensionCyl_def]

/-- At `t = 0`, `sphereSuspensionCyl n` collapses every `x` to `sphereNorthPole n`. -/
@[simp, grind =]
theorem sphereSuspensionCyl_zero (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereSuspensionCyl n (0, x) = sphereNorthPole n := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.castSucc_ne_last]

/-- At `t = 1`, `sphereSuspensionCyl n` collapses every `x` to `-sphereNorthPole n`. -/
@[simp, grind =]
theorem sphereSuspensionCyl_one (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereSuspensionCyl n (1, x) = -sphereNorthPole n := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.castSucc_ne_last]

private def sphereSuspToFun (n : ℕ) :
    C(UnreducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  UnreducedSuspension.desc (sphereNorthPole n) (-sphereNorthPole n)
    (sphereSuspensionCyl n) (sphereSuspensionCyl_zero n) (sphereSuspensionCyl_one n)

private def sphereHeightToI (n : ℕ) (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : I :=
  ⟨arccos ((y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) / π,
    div_nonneg (arccos_nonneg _) pi_pos.le,
    (div_le_one pi_pos).2 (arccos_le_pi _)⟩

private def sphereToEquatorVec (n : ℕ) (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    (y : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc /
      √(1 - (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ^ 2)

private lemma abs_apply_last_le_one (n : ℕ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    |(y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)| ≤ 1 := by
  have h := PiLp.norm_apply_le (p := 2) (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
  rwa [norm_eq_of_mem_sphere, Real.norm_eq_abs] at h

private lemma abs_apply_last_lt_one {n : ℕ}
    {y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hy1 : (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ≠ 1)
    (hyn1 : (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ≠ -1) :
    |(y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)| < 1 :=
  lt_of_le_of_ne (abs_apply_last_le_one n y) fun heq ↦ by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 heq with h | h
    · exact hy1 h
    · exact hyn1 h

private lemma norm_sphereToEquatorVec (n : ℕ)
    {y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hy : |(y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)| < 1) :
    ‖sphereToEquatorVec n y‖ = 1 := by
  have hy_norm : ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have hsum : ∑ i : Fin n, (y : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc ^ 2 +
      (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (y : EuclideanSpace ℝ (Fin (n + 1)))
    rwa [Fin.sum_univ_castSucc, hy_norm, one_pow, eq_comm] at this
  have hpos : 0 < 1 - (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one _).2 hy
    linarith
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [sphereToEquatorVec, PiLp.toLp_apply, div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
  rw [div_eq_iff hpos.ne']
  linarith

private def sphereSuspInvFun (n : ℕ) (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    UnreducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  if hy1 : (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 1 then
    UnreducedSuspension.north
  else if hyn1 : (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = -1 then
    UnreducedSuspension.south
  else
    UnreducedSuspension.mk
      (sphereHeightToI n y, ⟨sphereToEquatorVec n y,
        mem_sphere_zero_iff_norm.2
          (norm_sphereToEquatorVec n (abs_apply_last_lt_one hy1 hyn1))⟩)

private lemma sphereSuspLeftInv (n : ℕ) :
    Function.LeftInverse (sphereSuspInvFun n) (sphereSuspToFun n) := by
  intro z
  induction z using UnreducedSuspension.inductionOn with
  | north => simp [sphereSuspToFun, sphereSuspInvFun]
  | south =>
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [sphereSuspToFun, sphereSuspInvFun, hne]
  | mk p =>
    rcases p with ⟨t, x⟩
    by_cases ht0 : t = 0
    · subst ht0; simp [sphereSuspToFun, sphereSuspInvFun]
    · by_cases ht1 : t = 1
      · subst ht1
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [sphereSuspToFun, sphereSuspInvFun, hne]
      · have hsin : 0 < sin (π * t) := sin_pi_mul_pos ht0 ht1
        have hlast := coe_sphereSuspensionCyl_last n (t, x)
        have hne1 :
            (sphereSuspensionCyl n (t, x) : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ≠ 1 :=
          hlast ▸ fun hc ↦ ht0 (cos_pi_mul_strictAnti.injective (by simpa using hc))
        have hnen1 :
            (sphereSuspensionCyl n (t, x) : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ≠ -1 :=
          hlast ▸ fun hc ↦ ht1 (cos_pi_mul_strictAnti.injective (by simpa using hc))
        simp only [sphereSuspToFun, UnreducedSuspension.desc_mk]
        dsimp only [sphereSuspInvFun]
        split_ifs with hy1
        · exact absurd hy1 hne1
        · refine congrArg UnreducedSuspension.mk (Prod.ext ?_ (Subtype.ext ?_))
          · refine Subtype.ext ?_
            have h0 : 0 ≤ π * (t : ℝ) := mul_nonneg pi_pos.le t.property.1
            have hpi : π * (t : ℝ) ≤ π := mul_le_of_le_one_right pi_pos.le t.property.2
            simp only [sphereHeightToI, hlast, arccos_cos h0 hpi]
            exact mul_div_cancel_left₀ (t : ℝ) pi_ne_zero
          · ext i
            have hsqrt : √(1 - cos (π * t) ^ 2) = sin (π * t) := by
              rw [← sin_sq_add_cos_sq (π * (t : ℝ))]
              ring_nf
              exact Real.sqrt_sq hsin.le
            simp only [sphereToEquatorVec, PiLp.toLp_apply, coe_sphereSuspensionCyl_castSucc,
              hlast, hsqrt]
            exact mul_div_cancel_left₀ _ hsin.ne'

private lemma sphereSuspRightInv (n : ℕ) :
    Function.RightInverse (sphereSuspInvFun n) (sphereSuspToFun n) := by
  intro y
  dsimp only [sphereSuspInvFun]
  split_ifs with hy1 hyn1
  · rw [sphereSuspToFun, UnreducedSuspension.desc_north]
    exact (eq_sphereNorthPole_iff.2 hy1).symm
  · rw [sphereSuspToFun, UnreducedSuspension.desc_south]
    have hneg : (-y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = sphereNorthPole n :=
      eq_sphereNorthPole_iff.2 (by simp [hyn1])
    exact (neg_eq_iff_eq_neg.1 hneg).symm
  · rw [sphereSuspToFun, UnreducedSuspension.desc_mk]
    have habs : |(y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)| < 1 :=
      abs_apply_last_lt_one hy1 hyn1
    have hle := abs_le.1 (abs_apply_last_le_one n y)
    have hpos : 0 < √(1 - (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ^ 2) := by
      refine Real.sqrt_pos.2 ?_
      have := (sq_lt_one_iff_abs_lt_one _).2 habs
      linarith
    have hpi : π * (sphereHeightToI n y : ℝ) =
        arccos ((y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) :=
      mul_div_cancel₀ _ pi_ne_zero
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [coe_sphereSuspensionCyl_last, hpi]
      exact cos_arccos hle.1 hle.2
    · rw [coe_sphereSuspensionCyl_castSucc, hpi, sin_arccos]
      simp only [sphereToEquatorVec, PiLp.toLp_apply]
      exact mul_div_cancel₀ _ hpos.ne'

/-- Canonical homeomorphism `UnreducedSuspension S(ℝⁿ) ≃ₜ S(ℝⁿ⁺¹)` for every `n : ℕ` (including
`n = 0`, where `S(ℝ⁰) = ∅` and `S(ℝ¹) = {±1}`), sending `north` to `sphereNorthPole n`, `south`
to `-sphereNorthPole n`, and `mk (t, x)` to `sphereSuspensionCyl n (t, x)`. -/
def sphereSuspensionHomeomorph (n : ℕ) :
    UnreducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  (sphereSuspToFun n).continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := sphereSuspToFun n
        invFun := sphereSuspInvFun n
        left_inv := sphereSuspLeftInv n
        right_inv := sphereSuspRightInv n })

/-- Universal-descent formula for `TauCeti.sphereSuspensionHomeomorph`. -/
theorem sphereSuspensionHomeomorph_def (n : ℕ)
    (z : UnreducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    sphereSuspensionHomeomorph n z =
      UnreducedSuspension.desc (sphereNorthPole n) (-sphereNorthPole n)
        (sphereSuspensionCyl n) (sphereSuspensionCyl_zero n) (sphereSuspensionCyl_one n) z := by
  rfl

/-- `sphereSuspensionHomeomorph n` sends `UnreducedSuspension.north` to `sphereNorthPole n`. -/
@[simp, grind =]
theorem sphereSuspensionHomeomorph_north (n : ℕ) :
    sphereSuspensionHomeomorph n UnreducedSuspension.north = sphereNorthPole n := by
  rw [sphereSuspensionHomeomorph_def, UnreducedSuspension.desc_north]

/-- `sphereSuspensionHomeomorph n` sends `UnreducedSuspension.south` to `-sphereNorthPole n`. -/
@[simp, grind =]
theorem sphereSuspensionHomeomorph_south (n : ℕ) :
    sphereSuspensionHomeomorph n UnreducedSuspension.south = -sphereNorthPole n := by
  rw [sphereSuspensionHomeomorph_def, UnreducedSuspension.desc_south]

/-- Evaluation of `TauCeti.sphereSuspensionHomeomorph` on meridian classes `mk p`. -/
theorem sphereSuspensionHomeomorph_mk (n : ℕ)
    (p : I × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereSuspensionHomeomorph n (UnreducedSuspension.mk p) = sphereSuspensionCyl n p := by
  rw [sphereSuspensionHomeomorph_def, UnreducedSuspension.desc_mk]

/-- Equatorial coordinate `i.castSucc` of
`sphereSuspensionHomeomorph n (UnreducedSuspension.mk p)`. -/
@[simp, grind =]
theorem coe_sphereSuspensionHomeomorph_mk_castSucc (n : ℕ)
    (p : I × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin n) :
    (sphereSuspensionHomeomorph n (UnreducedSuspension.mk p) :
        EuclideanSpace ℝ (Fin (n + 1))) i.castSucc =
      sin (π * p.1) * (p.2 : EuclideanSpace ℝ (Fin n)) i := by
  rw [sphereSuspensionHomeomorph_mk, coe_sphereSuspensionCyl_castSucc]

/-- Last coordinate `Fin.last n` of `sphereSuspensionHomeomorph n (UnreducedSuspension.mk p)`. -/
@[simp, grind =]
theorem coe_sphereSuspensionHomeomorph_mk_last (n : ℕ)
    (p : I × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (sphereSuspensionHomeomorph n (UnreducedSuspension.mk p) :
        EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) =
      cos (π * p.1) := by
  rw [sphereSuspensionHomeomorph_mk, coe_sphereSuspensionCyl_last]

/-- The inverse of `sphereSuspensionHomeomorph n` maps `sphereNorthPole n` to `north`. -/
@[simp, grind =]
theorem sphereSuspensionHomeomorph_symm_sphereNorthPole (n : ℕ) :
    (sphereSuspensionHomeomorph n).symm (sphereNorthPole n) = UnreducedSuspension.north :=
  (sphereSuspensionHomeomorph n).symm_apply_eq.2 (sphereSuspensionHomeomorph_north n).symm

/-- The inverse of `sphereSuspensionHomeomorph n` maps `-sphereNorthPole n` to `south`. -/
@[simp, grind =]
theorem sphereSuspensionHomeomorph_symm_neg_sphereNorthPole (n : ℕ) :
    (sphereSuspensionHomeomorph n).symm (-sphereNorthPole n) = UnreducedSuspension.south :=
  (sphereSuspensionHomeomorph n).symm_apply_eq.2 (sphereSuspensionHomeomorph_south n).symm

/-- Polar-flip equivariance: `sphereSuspensionHomeomorph n` intertwines `UnreducedSuspension.flip`
with negation of the `Fin.last n` coordinate (`sphereLastFlip n`). -/
@[simp, grind =]
theorem sphereSuspensionHomeomorph_flip (n : ℕ)
    (z : UnreducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    sphereSuspensionHomeomorph n (UnreducedSuspension.flip _ z) =
      sphereLastFlip n (sphereSuspensionHomeomorph n z) := by
  induction z using UnreducedSuspension.inductionOn with
  | north => simp
  | south => simp
  | mk p =>
    rcases p with ⟨t, x⟩
    have harg : π * (σ t : ℝ) = π - π * (t : ℝ) := by
      rw [unitInterval.coe_symm_eq]
      ring
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [UnreducedSuspension.flip_mk, coe_sphereSuspensionHomeomorph_mk_last,
        coe_sphereLastFlip_last, coe_sphereSuspensionHomeomorph_mk_last, harg, cos_pi_sub]
    · rw [UnreducedSuspension.flip_mk, coe_sphereSuspensionHomeomorph_mk_castSucc,
        coe_sphereLastFlip_castSucc, coe_sphereSuspensionHomeomorph_mk_castSucc, harg, sin_pi_sub]

/-- Inverse polar-flip equivariance intertwining `sphereLastFlip n` with
`UnreducedSuspension.flip`. -/
@[simp, grind =]
theorem sphereSuspensionHomeomorph_symm_sphereLastFlip (n : ℕ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereSuspensionHomeomorph n).symm (sphereLastFlip n y) =
      UnreducedSuspension.flip _ ((sphereSuspensionHomeomorph n).symm y) := by
  apply (sphereSuspensionHomeomorph n).injective
  rw [Homeomorph.apply_symm_apply, sphereSuspensionHomeomorph_flip, Homeomorph.apply_symm_apply]

end SphereSuspension

section CircleSuspension

private def circleSuspToFun : C(UnreducedSuspension Circle, Sphere2) :=
  UnreducedSuspension.desc Sphere2.north Sphere2.south suspensionToSphere
    (fun z ↦ (suspensionToSphere_eq_north_iff (0, z)).2 rfl)
    (fun z ↦ (suspensionToSphere_eq_south_iff (1, z)).2 rfl)

private lemma circleSuspToFun_injective : Function.Injective circleSuspToFun := by
  intro z₁ z₂ h
  obtain ⟨p₁, rfl⟩ := UnreducedSuspension.mk_surjective z₁
  obtain ⟨p₂, rfl⟩ := UnreducedSuspension.mk_surjective z₂
  rw [circleSuspToFun, UnreducedSuspension.desc_mk, UnreducedSuspension.desc_mk] at h
  exact UnreducedSuspension.mk_eq_mk_iff.2 (eq_or_of_suspensionToSphere_eq h)

private lemma circleSuspToFun_surjective : Function.Surjective circleSuspToFun := fun v ↦
  let ⟨p, hp⟩ := suspensionToSphere_surjective v
  ⟨UnreducedSuspension.mk p, (UnreducedSuspension.desc_mk ..).trans hp⟩

/-- Homeomorphism `UnreducedSuspension Circle ≃ₜ Sphere2` factoring `TauCeti.suspensionToSphere`
through `UnreducedSuspension.mk`. -/
def circleSuspensionHomeomorphSphere2 : UnreducedSuspension Circle ≃ₜ Sphere2 :=
  circleSuspToFun.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective circleSuspToFun
      ⟨circleSuspToFun_injective, circleSuspToFun_surjective⟩)

/-- Universal-descent formula for `TauCeti.circleSuspensionHomeomorphSphere2`. -/
theorem circleSuspensionHomeomorphSphere2_def (z : UnreducedSuspension Circle) :
    circleSuspensionHomeomorphSphere2 z =
      UnreducedSuspension.desc Sphere2.north Sphere2.south suspensionToSphere
        (fun w ↦ (suspensionToSphere_eq_north_iff (0, w)).2 rfl)
        (fun w ↦ (suspensionToSphere_eq_south_iff (1, w)).2 rfl) z := by
  rfl

/-- Evaluation of `circleSuspensionHomeomorphSphere2` on a meridian class `mk p`. -/
@[simp, grind =]
theorem circleSuspensionHomeomorphSphere2_mk (p : I × Circle) :
    circleSuspensionHomeomorphSphere2 (UnreducedSuspension.mk p) = suspensionToSphere p := by
  rw [circleSuspensionHomeomorphSphere2_def, UnreducedSuspension.desc_mk]

/-- `circleSuspensionHomeomorphSphere2` maps `UnreducedSuspension.north` to `Sphere2.north`. -/
@[simp, grind =]
theorem circleSuspensionHomeomorphSphere2_north :
    circleSuspensionHomeomorphSphere2 UnreducedSuspension.north = Sphere2.north := by
  rw [circleSuspensionHomeomorphSphere2_def, UnreducedSuspension.desc_north]

/-- `circleSuspensionHomeomorphSphere2` maps `UnreducedSuspension.south` to `Sphere2.south`. -/
@[simp, grind =]
theorem circleSuspensionHomeomorphSphere2_south :
    circleSuspensionHomeomorphSphere2 UnreducedSuspension.south = Sphere2.south := by
  rw [circleSuspensionHomeomorphSphere2_def, UnreducedSuspension.desc_south]

/-- The inverse of `circleSuspensionHomeomorphSphere2` maps `Sphere2.north` to `north`. -/
@[simp, grind =]
theorem circleSuspensionHomeomorphSphere2_symm_north :
    circleSuspensionHomeomorphSphere2.symm Sphere2.north = UnreducedSuspension.north :=
  circleSuspensionHomeomorphSphere2.symm_apply_eq.2 circleSuspensionHomeomorphSphere2_north.symm

/-- The inverse of `circleSuspensionHomeomorphSphere2` maps `Sphere2.south` to `south`. -/
@[simp, grind =]
theorem circleSuspensionHomeomorphSphere2_symm_south :
    circleSuspensionHomeomorphSphere2.symm Sphere2.south = UnreducedSuspension.south :=
  circleSuspensionHomeomorphSphere2.symm_apply_eq.2 circleSuspensionHomeomorphSphere2_south.symm

end CircleSuspension

end TauCeti
