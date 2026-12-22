module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Topology.ComplexProjectiveSpace.Charts
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous

/-!
# Classical Hopf Map `S³ → S²`, Homeomorphism `CP¹ ≃ₜ S²`, and Stereographic Charts

This module constructs the classical Hopf map `S³ → S² ⊆ ℝ³`, descends it to the canonical
homeomorphism `cpOneHomeomorphSphere : ComplexProjectiveSpace 1 ≃ₜ S²`, and establishes exact
compatibility with `TauCeti.ComplexProjectiveSpace.affineChart` and Mathlib's `stereographic`
projection centred at `northPole3 = (0, 0, 1)` and `southPole3 = (0, 0, -1)`.

## Main declarations

* `HopfMap.hopfVec`, `hopfVec_def`, `hopfVec_apply_zero`, `hopfVec_apply_one`, `hopfVec_apply_two`,
  `hopfVec_smul`, `norm_hopfVec_sq`, `norm_hopfVec`.
* `HopfMap.hopfSphereMap`, `hopfSphereMap_smul`, `continuous_hopfSphereMap`,
  `surjective_hopfSphereMap`, `TauCeti.ComplexProjectiveSpace.hopfSphereMap_eq_iff`.
* `HopfMap.northPole3`, `HopfMap.southPole3`, `TauCeti.ComplexProjectiveSpace.cpOneToSphere`,
  `bijective_cpOneToSphere`, `continuous_cpOneToSphere`, `cpOneHomeomorphSphere`,
  `cpOneHomeomorphSphere_mk`, `cpOneHomeomorphSphere_basePoint`,
  `cpOneHomeomorphSphere_mk_single_one`, `cpOneHomeomorphSphere_eq_northPole_iff`,
  `cpOneHomeomorphSphere_eq_southPole_iff`.
* `TauCeti.ComplexProjectiveSpace.mem_affineOpen_zero_iff_ne_northPole`,
  `mem_affineOpen_one_iff_ne_southPole`, `hopfVec_stereo_north_complex`,
  `hopfVec_div_one_sub_two_re`, `hopfVec_div_one_sub_two_im`, `hopfVec_stereo_south_complex`,
  `stereographic_northPole3_hopfSphereMap_apply_zero`,
  `stereographic_northPole3_hopfSphereMap_apply_one`,
  `stereographic_southPole3_hopfSphereMap_apply_zero`,
  `stereographic_southPole3_hopfSphereMap_apply_one`.
* `TauCeti.ComplexProjectiveSpace.nontrivial_cpOne`, `basePoint_hopf_witness`,
  `single_one_hopf_witness`, `equatorial_hopfSphereMap_witness`.

## References

* A. I. Komech, E. A. Kopylova, *On single-frequency asymptotics for the Maxwell-Bloch
  equations: pure states*, arXiv:2603.17888 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Metric Set Topology

namespace HopfMap

/-! ### 1. Quadratic Hopf map `hopfVec` and sphere map `hopfSphereMap : S³ → S²` -/

section HopfSphereMap

private lemma norm_sq_fin2 (v : EuclideanSpace ℂ (Fin 2)) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma conj_mul_self_eq_norm_sq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']; push_cast; rfl

/-- Quadratic Hopf map `ℂ² → ℝ³` sending `(z₀, z₁)` to
`(2 Re(z̄₀ z₁), 2 Im(z̄₀ z₁), |z₁|² - |z₀|²)`. -/
def hopfVec (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * (starRingEnd ℂ (v 0) * v 1).re, 2 * (starRingEnd ℂ (v 0) * v 1).im,
    ‖v 1‖ ^ 2 - ‖v 0‖ ^ 2]

/-- Unfolding identity for `hopfVec`. -/
theorem hopfVec_def (v : EuclideanSpace ℂ (Fin 2)) : hopfVec v = WithLp.toLp 2
    ![2 * (starRingEnd ℂ (v 0) * v 1).re, 2 * (starRingEnd ℂ (v 0) * v 1).im,
      ‖v 1‖ ^ 2 - ‖v 0‖ ^ 2] := (rfl)

@[simp, grind =] theorem hopfVec_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    hopfVec v 0 = 2 * (starRingEnd ℂ (v 0) * v 1).re := (rfl)

@[simp, grind =] theorem hopfVec_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    hopfVec v 1 = 2 * (starRingEnd ℂ (v 0) * v 1).im := (rfl)

@[simp, grind =] theorem hopfVec_apply_two (v : EuclideanSpace ℂ (Fin 2)) :
    hopfVec v 2 = ‖v 1‖ ^ 2 - ‖v 0‖ ^ 2 := (rfl)

/-- The ambient quadratic Hopf map `hopfVec : ℂ² → ℝ³` is continuous. -/
@[fun_prop]
theorem continuous_hopfVec : Continuous hopfVec := by
  have h0 : Continuous fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1 := PiLp.continuous_apply 2 _ 1
  have hprod := (Complex.continuous_conj.comp h0).mul h1
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp <| continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_const.mul (Complex.continuous_re.comp hprod)
  · exact continuous_const.mul (Complex.continuous_im.comp hprod)
  · exact (h1.norm.pow 2).sub (h0.norm.pow 2)

/-- Complex scaling acts quadratically on `hopfVec`: `hopfVec (c • v) = (‖c‖ ^ 2) • hopfVec v`. -/
theorem hopfVec_smul (c : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    hopfVec (c • v) = (‖c‖ ^ 2) • hopfVec v := by
  have hmul : starRingEnd ℂ ((c • v) 0) * (c • v) 1 =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (v 0) * v 1) := by
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
    calc starRingEnd ℂ c * starRingEnd ℂ (v 0) * (c * v 1)
        = (starRingEnd ℂ c * c) * (starRingEnd ℂ (v 0) * v 1) := by ring
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (v 0) * v 1) := by rw [conj_mul_self_eq_norm_sq]
  refine PiLp.ext fun i ↦ ?_; fin_cases i
  · change hopfVec (c • v) 0 = ‖c‖ ^ 2 * hopfVec v 0
    rw [hopfVec_apply_zero, hopfVec_apply_zero, hmul, Complex.re_ofReal_mul]; ring
  · change hopfVec (c • v) 1 = ‖c‖ ^ 2 * hopfVec v 1
    rw [hopfVec_apply_one, hopfVec_apply_one, hmul, Complex.im_ofReal_mul]; ring
  · change hopfVec (c • v) 2 = ‖c‖ ^ 2 * hopfVec v 2
    simp [hopfVec_apply_two, mul_pow]; ring

/-- Squared Euclidean norm identity `‖hopfVec v‖ ^ 2 = (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ^ 2`. -/
theorem norm_hopfVec_sq (v : EuclideanSpace ℂ (Fin 2)) :
    ‖hopfVec v‖ ^ 2 = (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ^ 2 := by
  rw [norm_sq_fin3, hopfVec_apply_zero, hopfVec_apply_one, hopfVec_apply_two]
  have hre_im : (starRingEnd ℂ (v 0) * v 1).re ^ 2 + (starRingEnd ℂ (v 0) * v 1).im ^ 2 =
      ‖v 0‖ ^ 2 * ‖v 1‖ ^ 2 := by
    rw [show (starRingEnd ℂ (v 0) * v 1).re ^ 2 + (starRingEnd ℂ (v 0) * v 1).im ^ 2 =
      Complex.normSq (starRingEnd ℂ (v 0) * v 1) by rw [Complex.normSq_apply]; ring,
      Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, mul_pow]
  nlinarith [hre_im]

/-- Euclidean norm of `hopfVec v` equals `‖v‖ ^ 2`. -/
@[simp, grind =] theorem norm_hopfVec (v : EuclideanSpace ℂ (Fin 2)) : ‖hopfVec v‖ = ‖v‖ ^ 2 := by
  have hsq : ‖hopfVec v‖ ^ 2 = (‖v‖ ^ 2) ^ 2 := by rw [norm_hopfVec_sq, norm_sq_fin2]
  nlinarith [norm_nonneg (hopfVec v), sq_nonneg ‖v‖]

/-- Classical Hopf map `S³ → S²` restricting `hopfVec` to the unit sphere of `ℂ²`. -/
def hopfSphereMap (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨hopfVec v.val, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_hopfVec, mem_sphere_zero_iff_norm.1 v.property, one_pow]⟩

/-- Unfolding identity for `hopfSphereMap`. -/
theorem hopfSphereMap_def (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfSphereMap v = ⟨hopfVec v.val, mem_sphere_zero_iff_norm.2 <| by
      rw [norm_hopfVec, mem_sphere_zero_iff_norm.1 v.property, one_pow]⟩ := (rfl)

@[simp, grind =] theorem coe_hopfSphereMap (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (hopfSphereMap v : EuclideanSpace ℝ (Fin 3)) = hopfVec v.val := (rfl)

/-- `hopfSphereMap` is invariant under the unit-circle action `S¹` on `S³`. -/
@[simp, grind =]
theorem hopfSphereMap_smul (c : sphere (0 : ℂ) 1) (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfSphereMap (c • v) = hopfSphereMap v := by
  ext1
  change hopfVec ((c : ℂ) • v.val) = hopfVec v.val
  rw [hopfVec_smul, mem_sphere_zero_iff_norm.1 c.property]; simp

/-- The classical Hopf map `hopfSphereMap : S³ → S²` is continuous. -/
@[fun_prop] theorem continuous_hopfSphereMap : Continuous hopfSphereMap :=
  Continuous.subtype_mk (continuous_hopfVec.comp continuous_subtypeVal) _

/-- The sphere Hopf map `hopfSphereMap : S³ → S²` is surjective, with an explicit section away
from the north pole. -/
theorem surjective_hopfSphereMap : Function.Surjective hopfSphereMap := by
  intro y
  have hy_sq : y.val 0 ^ 2 + y.val 1 ^ 2 + y.val 2 ^ 2 = 1 := by
    rw [← norm_sq_fin3, mem_sphere_zero_iff_norm.1 y.property, one_pow]
  by_cases hy2 : y.val 2 = 1
  · have hy0 : y.val 0 = 0 := by nlinarith [sq_nonneg (y.val 1)]
    have hy1 : y.val 1 = 0 := by nlinarith [sq_nonneg (y.val 0)]
    refine ⟨⟨EuclideanSpace.single 1 1, by simp⟩, Subtype.ext <| PiLp.ext fun i ↦ ?_⟩
    fin_cases i <;> simp [hopfVec_def, hy0, hy1, hy2]
  · have hy2_lt : y.val 2 < 1 :=
      lt_of_le_of_ne (by nlinarith [sq_nonneg (y.val 0), sq_nonneg (y.val 1)]) hy2
    have hpos : 0 < (1 - y.val 2) / 2 := by linarith
    let r : ℝ := Real.sqrt ((1 - y.val 2) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.2 hpos
    have hr_sq : r ^ 2 = (1 - y.val 2) / 2 := Real.sq_sqrt hpos.le
    let z₀ : ℂ := (r : ℂ); let z₁ : ℂ := ((y.val 0 : ℂ) + Complex.I * (y.val 1 : ℂ)) / (2 * z₀)
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr_pos.ne'
    have hz₀_norm : ‖z₀‖ ^ 2 = (1 - y.val 2) / 2 := by
      simp [z₀, Real.norm_of_nonneg hr_pos.le, hr_sq]
    have hz₁_norm : ‖z₁‖ ^ 2 = (1 + y.val 2) / 2 := by
      have hnum : ‖(y.val 0 : ℂ) + Complex.I * (y.val 1 : ℂ)‖ ^ 2 = y.val 0 ^ 2 + y.val 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hden : ‖(2 : ℂ) * z₀‖ ^ 2 = 4 * r ^ 2 := by
        rw [norm_mul, mul_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
          show ‖z₀‖ = r by simp [z₀, hr_pos.le]]; ring
      have hne : 1 - y.val 2 ≠ 0 := by linarith
      rw [norm_div, div_pow, hnum, hden, hr_sq,
        show y.val 0 ^ 2 + y.val 1 ^ 2 = (1 - y.val 2) * (1 + y.val 2) by linarith]
      field_simp [hne]; norm_num
    let vVec : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![z₀, z₁]
    have hv0 : vVec 0 = z₀ := rfl; have hv1 : vVec 1 = z₁ := rfl
    have hv_norm : ‖vVec‖ = 1 := by
      have hsq : ‖vVec‖ ^ 2 = 1 := by rw [norm_sq_fin2, hv0, hv1]; linarith [hz₀_norm, hz₁_norm]
      nlinarith [norm_nonneg vVec]
    have hprod : starRingEnd ℂ z₀ * z₁ =
        ((y.val 0 / 2 : ℝ) : ℂ) + ((y.val 1 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [Complex.conj_ofReal]; dsimp [z₀, z₁]; field_simp [hr_ne]; push_cast; ring
    refine ⟨⟨vVec, mem_sphere_zero_iff_norm.2 hv_norm⟩, Subtype.ext <| PiLp.ext fun i ↦ ?_⟩
    fin_cases i
    · change hopfVec vVec 0 = y.val 0; rw [hopfVec_apply_zero, hv0, hv1, hprod]; simp; ring
    · change hopfVec vVec 1 = y.val 1; rw [hopfVec_apply_one, hv0, hv1, hprod]; simp; ring
    · change hopfVec vVec 2 =
      y.val 2; rw [hopfVec_apply_two, hv0, hv1]; linarith [hz₀_norm, hz₁_norm]

/-- Complex horizontal combination
`(hopfVec v 0 : ℂ) + I * hopfVec v 1 = 2 * starRingEnd ℂ (v 0) * v 1`. -/
theorem hopfVec_complex_add_mul_I (v : EuclideanSpace ℂ (Fin 2)) :
    (hopfVec v 0 : ℂ) + Complex.I * (hopfVec v 1 : ℂ) = 2 * (starRingEnd ℂ (v 0) * v 1) := by
  rw [hopfVec_apply_zero, hopfVec_apply_one]; push_cast
  linear_combination 2 * Complex.re_add_im (starRingEnd ℂ (v 0) * v 1)

/-- Vertical deficit `1 - hopfVec v.1 2` on `S³` equals `2 * ‖v.1 0‖ ^ 2`. -/
theorem one_sub_hopfVec_two (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    1 - hopfVec v.val 2 = 2 * ‖v.val 0‖ ^ 2 := by
  have hv1 : ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 = 1 := by
    rw [← norm_sq_fin2, mem_sphere_zero_iff_norm.1 v.property, one_pow]
  rw [hopfVec_apply_two]; linarith

/-- Vertical sum `1 + hopfVec v.1 2` on `S³` equals `2 * ‖v.1 1‖ ^ 2`. -/
theorem one_add_hopfVec_two (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    1 + hopfVec v.val 2 = 2 * ‖v.val 1‖ ^ 2 := by
  have hv1 : ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 = 1 := by
    rw [← norm_sq_fin2, mem_sphere_zero_iff_norm.1 v.property, one_pow]
  rw [hopfVec_apply_two]; linarith

end HopfSphereMap

/-! ### 2. Poles on `S²` -/

section Poles

/-- North pole `(0, 0, 1)` of the unit two-sphere `S² ⊆ ℝ³`. -/
def northPole3 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩

/-- Unfolding identity for `northPole3`. -/
theorem northPole3_def :
    northPole3 = (⟨EuclideanSpace.single 2 1, by simp⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := (rfl)

@[simp, grind =] theorem coe_northPole3 :
    (northPole3 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 1 := (rfl)

/-- South pole `(0, 0, -1)` of the unit two-sphere `S² ⊆ ℝ³`. -/
def southPole3 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 (-1), by simp⟩

/-- Unfolding identity for `southPole3`. -/
theorem southPole3_def :
    southPole3 = (⟨EuclideanSpace.single 2 (-1), by simp⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := (rfl)

@[simp, grind =] theorem coe_southPole3 :
    (southPole3 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 (-1) := (rfl)

/-- `southPole3` is the antipode of `northPole3`. -/
theorem southPole3_eq_neg_northPole3 : southPole3 = -northPole3 := by
  ext i; fin_cases i <;> simp

/-- `northPole3` and `southPole3` are distinct points of `S²`. -/
theorem northPole3_ne_southPole3 : northPole3 ≠ southPole3 := fun h ↦ by
  have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.val 2) h; norm_num at h2

end Poles

end HopfMap

/-! ### 3. Canonical homeomorphism `CP¹ ≃ₜ S²` and stereographic charts -/

namespace TauCeti.ComplexProjectiveSpace

open HopfMap

private lemma norm_sq_fin2 (v : EuclideanSpace ℂ (Fin 2)) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma conj_mul_self_eq_norm_sq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']; push_cast; rfl

/-- Two unit vectors in `S³` have the same image under `hopfSphereMap` iff they project to the
same point of `CP¹`. -/
theorem hopfSphereMap_eq_iff (v w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfSphereMap v = hopfSphereMap w ↔ mk 1 v = mk 1 w := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv1 : ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 = 1 := by
      rw [← norm_sq_fin2, mem_sphere_zero_iff_norm.1 v.property, one_pow]
    have hw1 : ‖w.val 0‖ ^ 2 + ‖w.val 1‖ ^ 2 = 1 := by
      rw [← norm_sq_fin2, mem_sphere_zero_iff_norm.1 w.property, one_pow]
    rw [Subtype.ext_iff, coe_hopfSphereMap, coe_hopfSphereMap, PiLp.ext_iff] at h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [hopfVec_apply_zero, hopfVec_apply_one, hopfVec_apply_two] at h0 h1 h2
    have hcross : starRingEnd ℂ (v.val 0) * v.val 1 = starRingEnd ℂ (w.val 0) * w.val 1 :=
      Complex.ext (by linarith) (by linarith)
    have hnorm0_sq : ‖v.val 0‖ ^ 2 = ‖w.val 0‖ ^ 2 := by linarith
    have hnorm0 : ‖v.val 0‖ = ‖w.val 0‖ := by
      nlinarith [norm_nonneg (v.val 0), norm_nonneg (w.val 0)]
    have hnorm1 : ‖v.val 1‖ = ‖w.val 1‖ := by
      nlinarith [norm_nonneg (v.val 1), norm_nonneg (w.val 1)]
    rw [mk_eq_mk_iff]
    by_cases hv0 : v.val 0 = 0
    · have hw0 : w.val 0 = 0 := norm_eq_zero.1 (by rw [← hnorm0, hv0, norm_zero])
      have hv1_norm : ‖v.val 1‖ = 1 := by
        have : ‖v.val 1‖ ^ 2 = 1 := by simpa [hv0] using hv1
        nlinarith [norm_nonneg (v.val 1)]
      have hw1_norm : ‖w.val 1‖ = 1 := by rwa [← hnorm1]
      have hw1_ne : w.val 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hw1_norm]; exact one_ne_zero)
      refine ⟨⟨v.val 1 / w.val 1, mem_sphere_zero_iff_norm.2 (by simp [hv1_norm, hw1_norm])⟩,
        Subtype.ext <| PiLp.ext fun i ↦ ?_⟩
      fin_cases i <;> simp [Sphere.coe_sphere_smul, hv0, hw0, div_mul_cancel₀ _ hw1_ne]
    · have hw0 : w.val 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [← hnorm0]; exact norm_ne_zero_iff.2 hv0)
      refine ⟨⟨v.val 0 / w.val 0, mem_sphere_zero_iff_norm.2
        (by simp [hnorm0, norm_ne_zero_iff.2 hw0])⟩, Subtype.ext <| PiLp.ext fun i ↦ ?_⟩
      fin_cases i
      · simp [Sphere.coe_sphere_smul, div_mul_cancel₀ _ hw0]
      · simp only [Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul]
        apply mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hv0)
        calc starRingEnd ℂ (v.val 0) * (v.val 0 / w.val 0 * w.val 1)
            = (starRingEnd ℂ (v.val 0) * v.val 0) / w.val 0 * w.val 1 := by ring
          _ = ((‖w.val 0‖ ^ 2 : ℝ) : ℂ) / w.val 0 * w.val 1 := by
            rw [conj_mul_self_eq_norm_sq, hnorm0_sq]
          _ = (starRingEnd ℂ (w.val 0) * w.val 0) / w.val 0 * w.val 1 := by
            rw [conj_mul_self_eq_norm_sq]
          _ = starRingEnd ℂ (v.val 0) * v.val 1 := by rw [mul_div_cancel_right₀ _ hw0, hcross]
  · obtain ⟨c, hc⟩ := (mk_eq_mk_iff 1 v w).1 h; rw [← hc, hopfSphereMap_smul]

section Homeomorph

/-- Descent of `hopfSphereMap : S³ → S²` along `mk 1 : S³ → CP¹`. -/
def cpOneToSphere : ComplexProjectiveSpace 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ComplexProjectiveSpace.lift 1 hopfSphereMap hopfSphereMap_smul

/-- Unfolding identity for `cpOneToSphere` as a quotient lift. -/
theorem cpOneToSphere_def :
    cpOneToSphere = ComplexProjectiveSpace.lift 1 hopfSphereMap hopfSphereMap_smul := (rfl)

@[simp, grind =] theorem cpOneToSphere_mk (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    cpOneToSphere (mk 1 v) = hopfSphereMap v :=
  ComplexProjectiveSpace.lift_mk 1 hopfSphereMap hopfSphereMap_smul v

/-- The descended Hopf map `cpOneToSphere : CP¹ → S²` is continuous. -/
@[fun_prop] theorem continuous_cpOneToSphere : Continuous cpOneToSphere :=
  (isOpenQuotientMap_mk 1).isQuotientMap.continuous_iff.2 <|
    continuous_hopfSphereMap.congr fun v ↦ (cpOneToSphere_mk v).symm

/-- The descended Hopf map `cpOneToSphere : CP¹ → S²` is injective. -/
theorem injective_cpOneToSphere : Function.Injective cpOneToSphere := by
  intro p q hpq
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using ComplexProjectiveSpace.inductionOn with | h w => ?_
  rwa [cpOneToSphere_mk, cpOneToSphere_mk, hopfSphereMap_eq_iff] at hpq

/-- The descended Hopf map `cpOneToSphere : CP¹ → S²` is surjective. -/
theorem surjective_cpOneToSphere : Function.Surjective cpOneToSphere := fun y ↦ by
  obtain ⟨v, rfl⟩ := surjective_hopfSphereMap y; exact ⟨mk 1 v, cpOneToSphere_mk v⟩

/-- The descended Hopf map `cpOneToSphere : CP¹ → S²` is bijective. -/
theorem bijective_cpOneToSphere : Function.Bijective cpOneToSphere :=
  ⟨injective_cpOneToSphere, surjective_cpOneToSphere⟩

/-- Canonical homeomorphism `CP¹ ≃ₜ S²` induced by descending `hopfSphereMap`. -/
def cpOneHomeomorphSphere : ComplexProjectiveSpace 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  continuous_cpOneToSphere.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective cpOneToSphere bijective_cpOneToSphere)

theorem cpOneHomeomorphSphere_apply (p : ComplexProjectiveSpace 1) :
    cpOneHomeomorphSphere p = cpOneToSphere p := (rfl)

@[simp, grind =] theorem cpOneHomeomorphSphere_mk (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    cpOneHomeomorphSphere (mk 1 v) = hopfSphereMap v := cpOneToSphere_mk v

/-- `cpOneHomeomorphSphere` maps the base point `[e₀]` of `CP¹` to `southPole3 = (0, 0, -1)`. -/
@[simp, grind =] theorem cpOneHomeomorphSphere_basePoint :
    cpOneHomeomorphSphere (basePoint 1) = southPole3 := by
  rw [basePoint_def, cpOneHomeomorphSphere_mk]; ext i; fin_cases i <;> simp [hopfVec_def]

/-- `cpOneHomeomorphSphere` maps `[e₁]` of `CP¹` to `northPole3 = (0, 0, 1)`. -/
theorem cpOneHomeomorphSphere_mk_single_one :
    cpOneHomeomorphSphere (mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩) = northPole3 := by
  rw [cpOneHomeomorphSphere_mk]; ext i; fin_cases i <;> simp [hopfVec_def]

theorem cpOneHomeomorphSphere_eq_northPole_iff (p : ComplexProjectiveSpace 1) :
    cpOneHomeomorphSphere p = northPole3 ↔ p = mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩ := by
  rw [← cpOneHomeomorphSphere_mk_single_one, cpOneHomeomorphSphere.injective.eq_iff]

theorem cpOneHomeomorphSphere_eq_southPole_iff (p : ComplexProjectiveSpace 1) :
    cpOneHomeomorphSphere p = southPole3 ↔ p = basePoint 1 := by
  rw [← cpOneHomeomorphSphere_basePoint, cpOneHomeomorphSphere.injective.eq_iff]

end Homeomorph

/-! ### 4. Compatibility with `affineChart` and `stereographic` -/

section StereographicCompatibility

private lemma mk_eq_single_one_iff (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    mk 1 v = mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩ ↔ v.val 0 = 0 := by
  rw [← cpOneHomeomorphSphere_eq_northPole_iff, cpOneHomeomorphSphere_mk]
  have hv1 : ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 = 1 := by
    rw [← norm_sq_fin2, mem_sphere_zero_iff_norm.1 v.property, one_pow]
  refine ⟨fun h ↦ ?_, fun hv0 ↦ ?_⟩
  · have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.val 2) h
    simp only [coe_hopfSphereMap, hopfVec_apply_two, coe_northPole3, PiLp.single_apply,
      ↓reduceIte] at h2
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
  · have hnorm1 : ‖v.val 1‖ ^ 2 = 1 := by simpa [hv0] using hv1
    ext i; fin_cases i <;> simp [hopfVec_def, hv0, hnorm1]

private lemma mk_eq_basePoint_iff (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    mk 1 v = basePoint 1 ↔ v.val 1 = 0 := by
  rw [← cpOneHomeomorphSphere_eq_southPole_iff, cpOneHomeomorphSphere_mk]
  have hv1 : ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 = 1 := by
    rw [← norm_sq_fin2, mem_sphere_zero_iff_norm.1 v.property, one_pow]
  refine ⟨fun h ↦ ?_, fun hv1_zero ↦ ?_⟩
  · have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.val 2) h
    simp only [coe_hopfSphereMap, hopfVec_apply_two, coe_southPole3, PiLp.single_apply,
      ↓reduceIte] at h2
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
  · have hnorm0 : ‖v.val 0‖ ^ 2 = 1 := by simpa [hv1_zero] using hv1
    ext i; fin_cases i <;> simp [hopfVec_def, hv1_zero, hnorm0]

private lemma re_add_mul_I_div (a b c : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ)).re = a / c := by
  rw [show ((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ) =
    ((a / c : ℝ) : ℂ) + ((b / c : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp

private lemma im_add_mul_I_div (a b c : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ)).im = b / c := by
  rw [show ((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ) =
    ((a / c : ℝ) : ℂ) + ((b / c : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp

/-- `affineOpen 0` corresponds under `cpOneHomeomorphSphere` to `S² \ {northPole3}`. -/
theorem mem_affineOpen_zero_iff_ne_northPole (p : ComplexProjectiveSpace 1) :
    p ∈ affineOpen 0 ↔ cpOneHomeomorphSphere p ≠ northPole3 := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [mk_mem_affineOpen_iff, not_iff_not, cpOneHomeomorphSphere_eq_northPole_iff,
    mk_eq_single_one_iff]

/-- `affineOpen 1` corresponds under `cpOneHomeomorphSphere` to `S² \ {southPole3}`. -/
theorem mem_affineOpen_one_iff_ne_southPole (p : ComplexProjectiveSpace 1) :
    p ∈ affineOpen 1 ↔ cpOneHomeomorphSphere p ≠ southPole3 := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [mk_mem_affineOpen_iff, not_iff_not, cpOneHomeomorphSphere_eq_southPole_iff,
    mk_eq_basePoint_iff]

/-- Complex stereographic projection from `northPole3` recovers `v 1 / v 0` away from `[e₁]`. -/
theorem hopfVec_stereo_north_complex {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : mk 1 v ≠ mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩) :
    ((hopfVec v.val 0 : ℂ) +
      Complex.I * (hopfVec v.val 1 : ℂ)) / ((1 : ℂ) - (hopfVec v.val 2 : ℂ)) =
      v.val 1 / v.val 0 := by
  have hv0 : v.val 0 ≠ 0 := mt (mk_eq_single_one_iff v).2 hv
  have hden : (1 : ℂ) - (hopfVec v.val 2 : ℂ) = 2 * (starRingEnd ℂ (v.val 0) * v.val 0) := by
    have hr := congrArg Complex.ofReal (one_sub_hopfVec_two v)
    push_cast at hr; rw [hr, conj_mul_self_eq_norm_sq]; push_cast; rfl
  rw [hopfVec_complex_add_mul_I, hden]; field_simp [hv0, (map_ne_zero (starRingEnd ℂ)).2 hv0]

/-- Real stereographic coordinate `0` from `northPole3` equals `(affineChart 0 (mk 1 v) 0).re`. -/
theorem hopfVec_div_one_sub_two_re {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : mk 1 v ≠ mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩) :
    hopfVec v.val 0 / (1 - hopfVec v.val 2) = (affineChart 0 (mk 1 v) 0).re := by
  have h := congrArg Complex.re (hopfVec_stereo_north_complex hv)
  rw [show (1 : ℂ) - (hopfVec v.val 2 : ℂ) = ((1 - hopfVec v.val 2 : ℝ) : ℂ) by push_cast; rfl,
    re_add_mul_I_div] at h
  rw [affineChart_apply, ratio_mk]; exact h

/-- Real stereographic coordinate `1` from `northPole3` equals `(affineChart 0 (mk 1 v) 0).im`. -/
theorem hopfVec_div_one_sub_two_im {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : mk 1 v ≠ mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩) :
    hopfVec v.val 1 / (1 - hopfVec v.val 2) = (affineChart 0 (mk 1 v) 0).im := by
  have h := congrArg Complex.im (hopfVec_stereo_north_complex hv)
  rw [show (1 : ℂ) - (hopfVec v.val 2 : ℂ) = ((1 - hopfVec v.val 2 : ℝ) : ℂ) by push_cast; rfl,
    im_add_mul_I_div] at h
  rw [affineChart_apply, ratio_mk]; exact h

/-- Intrinsic `CP¹`-level complex stereographic formula on `affineOpen 0`. -/
theorem cpOneHomeomorphSphere_stereo_north_complex {p : ComplexProjectiveSpace 1}
    (hp : p ∈ affineOpen 0) :
    let x : EuclideanSpace ℝ (Fin 3) := (cpOneHomeomorphSphere p : EuclideanSpace ℝ (Fin 3))
    ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / ((1 : ℂ) - (x 2 : ℂ)) = affineChart 0 p 0 := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  have hv : mk 1 v ≠ mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩ :=
    (cpOneHomeomorphSphere_eq_northPole_iff (mk 1 v)).not.1
      ((mem_affineOpen_zero_iff_ne_northPole (mk 1 v)).1 hp)
  simpa [affineChart_apply, ratio_mk] using hopfVec_stereo_north_complex hv

/-- Complex stereographic projection from `southPole3` recovers `starRingEnd ℂ (v 0 / v 1)` away
from `basePoint 1 = [e₀]`. -/
theorem hopfVec_stereo_south_complex {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : mk 1 v ≠ basePoint 1) :
    ((hopfVec v.val 0 : ℂ) + Complex.I * (hopfVec v.val 1 : ℂ)) / ((1 : ℂ) +
      (hopfVec v.val 2 : ℂ)) =
      starRingEnd ℂ (v.val 0 / v.val 1) := by
  have hv1 : v.val 1 ≠ 0 := mt (mk_eq_basePoint_iff v).2 hv
  have hden : (1 : ℂ) + (hopfVec v.val 2 : ℂ) = 2 * (starRingEnd ℂ (v.val 1) * v.val 1) := by
    have hr := congrArg Complex.ofReal (one_add_hopfVec_two v)
    push_cast at hr; rw [hr, conj_mul_self_eq_norm_sq]; push_cast; rfl
  rw [hopfVec_complex_add_mul_I, hden, map_div₀]
  field_simp [hv1, (map_ne_zero (starRingEnd ℂ)).2 hv1]

/-- Real stereographic coordinate `0` from `southPole3` equals `(affineChart 1 (mk 1 v) 0).re`. -/
theorem hopfVec_div_one_add_two_re {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : mk 1 v ≠ basePoint 1) :
    hopfVec v.val 0 / (1 + hopfVec v.val 2) = (affineChart 1 (mk 1 v) 0).re := by
  have h := congrArg Complex.re (hopfVec_stereo_south_complex hv)
  rw [show (1 : ℂ) + (hopfVec v.val 2 : ℂ) = ((1 + hopfVec v.val 2 : ℝ) : ℂ) by push_cast; rfl,
    re_add_mul_I_div, Complex.conj_re] at h
  rw [affineChart_apply, ratio_mk]; exact h

/-- Real stereographic coordinate `1` from `southPole3` equals
`-(affineChart 1 (mk 1 v) 0).im`. -/
theorem hopfVec_div_one_add_two_im {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : mk 1 v ≠ basePoint 1) :
    hopfVec v.val 1 / (1 + hopfVec v.val 2) = -(affineChart 1 (mk 1 v) 0).im := by
  have h := congrArg Complex.im (hopfVec_stereo_south_complex hv)
  rw [show (1 : ℂ) + (hopfVec v.val 2 : ℂ) = ((1 + hopfVec v.val 2 : ℝ) : ℂ) by push_cast; rfl,
    im_add_mul_I_div, Complex.conj_im] at h
  rw [affineChart_apply, ratio_mk]; exact h

/-- Intrinsic `CP¹`-level complex stereographic formula on `affineOpen 1`. -/
theorem cpOneHomeomorphSphere_stereo_south_complex {p : ComplexProjectiveSpace 1}
    (hp : p ∈ affineOpen 1) :
    let x : EuclideanSpace ℝ (Fin 3) := (cpOneHomeomorphSphere p : EuclideanSpace ℝ (Fin 3))
    ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / ((1 : ℂ) + (x 2 : ℂ)) =
      starRingEnd ℂ (affineChart 1 p 0) := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  have hv : mk 1 v ≠ basePoint 1 :=
    (cpOneHomeomorphSphere_eq_southPole_iff (mk 1 v)).not.1
      ((mem_affineOpen_one_iff_ne_southPole (mk 1 v)).1 hp)
  simpa [affineChart_apply, ratio_mk] using hopfVec_stereo_south_complex hv

private lemma coe_orthogonalProjectionOnto_orthogonal_singleton
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    ((ℝ ∙ n)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin 3)) = x - inner ℝ n x • n := by
  have hsplit : ((ℝ ∙ n).starProjection x : EuclideanSpace ℝ (Fin 3)) +
      ((ℝ ∙ n)ᗮ.starProjection x : EuclideanSpace ℝ (Fin 3)) = x :=
    (ℝ ∙ n).starProjection_add_starProjection_orthogonal x
  rw [Submodule.starProjection_unit_singleton ℝ hn x] at hsplit
  have hsub := eq_sub_of_add_eq' hsplit
  rw [Submodule.starProjection_apply] at hsub; exact hsub

private lemma stereographic_northPole3_vector (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((stereographic (norm_eq_of_mem_sphere northPole3) y : _) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![2 * y.val 0 / (1 - y.val 2), 2 * y.val 1 / (1 - y.val 2), 0] := by
  rw [stereographic_apply, Submodule.coe_smul_of_tower,
    coe_orthogonalProjectionOnto_orthogonal_singleton (norm_eq_of_mem_sphere northPole3)]
  have hinner : inner ℝ (northPole3 : EuclideanSpace ℝ (Fin 3)) y.val = y.val 2 := by
    rw [coe_northPole3, EuclideanSpace.inner_single_left]; simp
  rw [hinner]; refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [coe_northPole3, div_mul_eq_mul_div]

private lemma stereographic_southPole3_vector (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((stereographic (norm_eq_of_mem_sphere southPole3) y : _) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![2 * y.val 0 / (1 + y.val 2), 2 * y.val 1 / (1 + y.val 2), 0] := by
  rw [stereographic_apply, Submodule.coe_smul_of_tower,
    coe_orthogonalProjectionOnto_orthogonal_singleton (norm_eq_of_mem_sphere southPole3)]
  have hinner : inner ℝ (southPole3 : EuclideanSpace ℝ (Fin 3)) y.val = -y.val 2 := by
    rw [coe_southPole3, EuclideanSpace.inner_single_left]; simp
  rw [hinner, sub_neg_eq_add]
  refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [coe_southPole3, div_mul_eq_mul_div]

private lemma stereographic_northPole3_hopfSphereMap_eq
    {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : mk 1 v ≠ mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩) :
    ((stereographic (norm_eq_of_mem_sphere northPole3) (hopfSphereMap v) : _) :
      EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![2 * (affineChart 0 (mk 1 v) 0).re,
        2 * (affineChart 0 (mk 1 v) 0).im, 0] := by
  rw [stereographic_northPole3_vector]
  change WithLp.toLp 2 ![2 * hopfVec v.val 0 / (1 - hopfVec v.val 2),
    2 * hopfVec v.val 1 / (1 - hopfVec v.val 2), 0] = _
  simp_rw [mul_div_assoc, hopfVec_div_one_sub_two_re hv, hopfVec_div_one_sub_two_im hv]

private lemma stereographic_southPole3_hopfSphereMap_eq
    {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (hv : mk 1 v ≠ basePoint 1) :
    ((stereographic (norm_eq_of_mem_sphere southPole3) (hopfSphereMap v) : _) :
      EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![2 * (affineChart 1 (mk 1 v) 0).re,
        -2 * (affineChart 1 (mk 1 v) 0).im, 0] := by
  rw [stereographic_southPole3_vector]
  change WithLp.toLp 2 ![2 * hopfVec v.val 0 / (1 + hopfVec v.val 2),
    2 * hopfVec v.val 1 / (1 + hopfVec v.val 2), 0] = _
  simp_rw [mul_div_assoc, hopfVec_div_one_add_two_re hv, hopfVec_div_one_add_two_im hv]; ring_nf

theorem mem_stereographic_northPole3_source_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    y ∈ (stereographic (norm_eq_of_mem_sphere northPole3)).source ↔ y ≠ northPole3 := by
  rw [stereographic_source]; rfl

theorem mem_stereographic_southPole3_source_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    y ∈ (stereographic (norm_eq_of_mem_sphere southPole3)).source ↔ y ≠ southPole3 := by
  rw [stereographic_source]; rfl

/-- Coordinate `0` of `stereographic` at `northPole3` on `hopfSphereMap v` equals
`2 * (affineChart 0 (mk 1 v) 0).re` away from `[e₁]`. -/
theorem stereographic_northPole3_hopfSphereMap_apply_zero
    {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : mk 1 v ≠ mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩) :
    ((stereographic (norm_eq_of_mem_sphere northPole3) (hopfSphereMap v) : _) :
      EuclideanSpace ℝ (Fin 3)) 0 = 2 * (affineChart 0 (mk 1 v) 0).re := by
  rw [stereographic_northPole3_hopfSphereMap_eq hv]; rfl

/-- Coordinate `1` of `stereographic` at `northPole3` on `hopfSphereMap v` equals
`2 * (affineChart 0 (mk 1 v) 0).im` away from `[e₁]`. -/
theorem stereographic_northPole3_hopfSphereMap_apply_one
    {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : mk 1 v ≠ mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩) :
    ((stereographic (norm_eq_of_mem_sphere northPole3) (hopfSphereMap v) : _) :
      EuclideanSpace ℝ (Fin 3)) 1 = 2 * (affineChart 0 (mk 1 v) 0).im := by
  rw [stereographic_northPole3_hopfSphereMap_eq hv]; rfl

@[simp] theorem stereographic_northPole3_hopfSphereMap_apply_two
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ((stereographic (norm_eq_of_mem_sphere northPole3) (hopfSphereMap v) : _) :
      EuclideanSpace ℝ (Fin 3)) 2 = 0 := by rw [stereographic_northPole3_vector]; rfl

/-- Coordinate `0` of `stereographic` at `southPole3` on `hopfSphereMap v` equals
`2 * (affineChart 1 (mk 1 v) 0).re` away from `basePoint 1`. -/
theorem stereographic_southPole3_hopfSphereMap_apply_zero
    {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (hv : mk 1 v ≠ basePoint 1) :
    ((stereographic (norm_eq_of_mem_sphere southPole3) (hopfSphereMap v) : _) :
      EuclideanSpace ℝ (Fin 3)) 0 = 2 * (affineChart 1 (mk 1 v) 0).re := by
  rw [stereographic_southPole3_hopfSphereMap_eq hv]; rfl

/-- Coordinate `1` of `stereographic` at `southPole3` on `hopfSphereMap v` equals
`-2 * (affineChart 1 (mk 1 v) 0).im` away from `basePoint 1`. -/
theorem stereographic_southPole3_hopfSphereMap_apply_one
    {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (hv : mk 1 v ≠ basePoint 1) :
    ((stereographic (norm_eq_of_mem_sphere southPole3) (hopfSphereMap v) : _) :
      EuclideanSpace ℝ (Fin 3)) 1 = -2 * (affineChart 1 (mk 1 v) 0).im := by
  rw [stereographic_southPole3_hopfSphereMap_eq hv]; rfl

@[simp] theorem stereographic_southPole3_hopfSphereMap_apply_two
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ((stereographic (norm_eq_of_mem_sphere southPole3) (hopfSphereMap v) : _) :
      EuclideanSpace ℝ (Fin 3)) 2 = 0 := by rw [stereographic_southPole3_vector]; rfl

end StereographicCompatibility

/-! ### 4. Nontriviality and concrete witnesses `[e₀]`, `[e₁]`, `[1/√2, I/√2]` -/

section Witnesses

/-- Complex projective line `CP¹` is nontrivial, witnessed by `[e₀] ≠ [e₁]`. -/
theorem nontrivial_cpOne : Nontrivial (ComplexProjectiveSpace 1) :=
  ⟨⟨basePoint 1, mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩, fun h ↦ by
    have hmap := congrArg cpOneHomeomorphSphere h
    rw [cpOneHomeomorphSphere_basePoint, cpOneHomeomorphSphere_mk_single_one] at hmap
    exact northPole3_ne_southPole3 hmap.symm⟩⟩

/-- Concrete witness `[e₀] = basePoint 1`. -/
theorem basePoint_hopf_witness :
    basePoint 1 ∈ affineOpen 0 ∧ basePoint 1 ∉ affineOpen 1 ∧
      affineChart 0 (basePoint 1) 0 = 0 ∧ cpOneHomeomorphSphere (basePoint 1) = southPole3 ∧
      ((stereographic (norm_eq_of_mem_sphere northPole3)
        (cpOneHomeomorphSphere (basePoint 1)) : _) : EuclideanSpace ℝ (Fin 3)) = 0 := by
  refine ⟨?_, ?_, ?_, cpOneHomeomorphSphere_basePoint, ?_⟩
  · rw [mem_affineOpen_zero_iff_ne_northPole, cpOneHomeomorphSphere_basePoint]
    exact northPole3_ne_southPole3.symm
  · rw [mem_affineOpen_one_iff_ne_southPole, cpOneHomeomorphSphere_basePoint]; exact not_not.2 rfl
  · rw [basePoint_def, affineChart_apply, ratio_mk]; simp
  · rw [cpOneHomeomorphSphere_basePoint, southPole3_eq_neg_northPole3, stereographic_apply_neg]
    rfl

/-- Concrete witness `[e₁]`. -/
theorem single_one_hopf_witness :
    let p₁ : ComplexProjectiveSpace 1 := mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩
    p₁ ∉ affineOpen 0 ∧ p₁ ∈ affineOpen 1 ∧ affineChart 1 p₁ 0 = 0 ∧
      cpOneHomeomorphSphere p₁ = northPole3 ∧
      ((stereographic (norm_eq_of_mem_sphere southPole3)
        (cpOneHomeomorphSphere p₁) : _) : EuclideanSpace ℝ (Fin 3)) = 0 := by
  intro p₁
  refine ⟨?_, ?_, ?_, cpOneHomeomorphSphere_mk_single_one, ?_⟩
  · rw [mem_affineOpen_zero_iff_ne_northPole, cpOneHomeomorphSphere_mk_single_one]
    exact not_not.2 rfl
  · rw [mem_affineOpen_one_iff_ne_southPole, cpOneHomeomorphSphere_mk_single_one]
    exact northPole3_ne_southPole3
  · rw [affineChart_apply, ratio_mk]; simp
  · have hN : northPole3 = -southPole3 := by rw [southPole3_eq_neg_northPole3, neg_neg]
    rw [cpOneHomeomorphSphere_mk_single_one, hN, stereographic_apply_neg]; rfl

/-- Concrete equatorial witness `[1/√2, I/√2]`. -/
theorem equatorial_hopfSphereMap_witness :
    ∃ v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      v.val 0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ∧ v.val 1 = Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ∧
      mk 1 v ≠ basePoint 1 ∧ mk 1 v ≠ mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩ ∧
      mk 1 v ∈ affineOpen 0 ∧ mk 1 v ∈ affineOpen 1 ∧
      hopfSphereMap v = ⟨EuclideanSpace.single 1 1, by simp⟩ ∧
      affineChart 0 (mk 1 v) 0 = Complex.I ∧ affineChart 1 (mk 1 v) 0 = -Complex.I ∧
      ((stereographic (norm_eq_of_mem_sphere northPole3) (hopfSphereMap v) : _) :
        EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 2 ∧
      ((stereographic (norm_eq_of_mem_sphere southPole3) (hopfSphereMap v) : _) :
        EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 2 := by
  let w : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [w]; norm_num
    nlinarith [norm_nonneg w]
  let v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨w, mem_sphere_zero_iff_norm.2 hw_norm⟩
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hv0 : v.val 0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := rfl
  have hv1 : v.val 1 = Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := rfl
  have hprod : starRingEnd ℂ (v.val 0) * v.val 1 = Complex.I / 2 := by
    simp only [hv0, hv1, map_inv₀, Complex.conj_ofReal]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_cast
    field_simp [hsqrt_ne]; rw [hsq]
  have hhopf : hopfSphereMap v = ⟨EuclideanSpace.single 1 1, by simp⟩ := by
    ext i; fin_cases i
    · change hopfVec v.val 0 = (EuclideanSpace.single (𝕜 := ℝ) 1 1 : EuclideanSpace ℝ (Fin 3)) 0
      rw [hopfVec_apply_zero, hprod]; simp
    · change hopfVec v.val 1 = (EuclideanSpace.single (𝕜 := ℝ) 1 1 : EuclideanSpace ℝ (Fin 3)) 1
      rw [hopfVec_apply_one, hprod]; simp
    · change hopfVec v.val 2 = (EuclideanSpace.single (𝕜 := ℝ) 1 1 : EuclideanSpace ℝ (Fin 3)) 2
      rw [hopfVec_apply_two, hv0, hv1]; simp
  have hne_base : mk 1 v ≠ basePoint 1 := by
    rw [ne_eq, ← cpOneHomeomorphSphere_eq_southPole_iff, cpOneHomeomorphSphere_mk, hhopf]
    intro h; have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.val 1) h
    norm_num at h1
  have hne_single : mk 1 v ≠ mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩ := by
    rw [ne_eq, ← cpOneHomeomorphSphere_eq_northPole_iff, cpOneHomeomorphSphere_mk, hhopf]
    intro h; have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.val 1) h
    norm_num at h1
  have hinv : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 := inv_ne_zero hsqrt_ne
  have hchart0 : affineChart 0 (mk 1 v) 0 = Complex.I := by
    rw [affineChart_apply, ratio_mk]; change v.val 1 / v.val 0 = Complex.I
    rw [hv0, hv1, mul_div_cancel_right₀ _ hinv]
  have hchart1 : affineChart 1 (mk 1 v) 0 = -Complex.I := by
    rw [affineChart_apply, ratio_mk]; change v.val 0 / v.val 1 = -Complex.I
    rw [hv0, hv1]; field_simp [hinv]; simp
  have hstN : ((stereographic (norm_eq_of_mem_sphere northPole3) (hopfSphereMap v) : _) :
      EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 2 := by
    rw [stereographic_northPole3_hopfSphereMap_eq hne_single, hchart0]
    refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp
  have hstS : ((stereographic (norm_eq_of_mem_sphere southPole3) (hopfSphereMap v) : _) :
      EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 2 := by
    rw [stereographic_southPole3_hopfSphereMap_eq hne_base, hchart1]
    refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp
  refine ⟨v, hv0, hv1, hne_base, hne_single, ?_, ?_, hhopf, hchart0, hchart1, hstN, hstS⟩
  · rw [mem_affineOpen_zero_iff_ne_northPole, ne_eq, cpOneHomeomorphSphere_eq_northPole_iff]
    exact hne_single
  · rw [mem_affineOpen_one_iff_ne_southPole, ne_eq, cpOneHomeomorphSphere_eq_southPole_iff]
    exact hne_base

end Witnesses

end TauCeti.ComplexProjectiveSpace
