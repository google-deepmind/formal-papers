/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.MetricSphere
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.UpperHalfSpace

/-!
# Point-Stabilizer Transitivity and Isotropy Orbits on Hyperbolic Spheres

This module constructs the family of basepoint-fixing boundary inversions
`TauCeti.UpperHalfSpace.basePointInversion` on `TauCeti.UpperHalfSpace E` over an arbitrary real
inner product space `E`, proves that the Riemannian point stabilizer of any `p₀ : UpperHalfSpace E`
acts transitively on every hyperbolic metric sphere centered at `p₀`, identifies the isotropy
orbits of `p₀` with the concentric hyperbolic spheres `hyperbolicSphere p₀ R`, characterizes
isotropy-invariant subsets as unions of concentric hyperbolic spheres, proves concentricity
rigidity (`c = p₀`) for any positive-radius hyperbolic sphere invariant under the stabilizer of
`p₀`, and provides concrete positive and negative examples in the upper half-plane
`UpperHalfSpace ℝ`.

## Main definitions

* `TauCeti.UpperHalfSpace.basePointInversion`: involutive Riemannian inversion in the boundary
  sphere centered at `(b, 0)` of radius `√(‖b‖² + 1)`, fixing `(0, 1)`.

## Main results

* `TauCeti.UpperHalfSpace.basePointInversion_apply_basePoint`: every `basePointInversion b` fixes
  the canonical basepoint `(0, 1)`.
* `TauCeti.UpperHalfSpace.exists_isom_fix_and_map_of_hyperbolicDist_eq`: transitivity of the
  Riemannian point stabilizer of `p₀` on every hyperbolic sphere centered at `p₀`.
* `TauCeti.UpperHalfSpace.isotropyOrbit_eq_hyperbolicSphere`: the orbit of `q` under the
  Riemannian stabilizer of `p₀` is `hyperbolicSphere p₀ (hyperbolicDist q p₀)`.
* `TauCeti.UpperHalfSpace.subset_invariant_isotropy_iff_union_hyperbolicSphere`: a subset of
  `UpperHalfSpace E` is invariant under the stabilizer of `p₀` iff it contains every concentric
  sphere `hyperbolicSphere p₀ (hyperbolicDist q p₀)` through its elements.
* `TauCeti.UpperHalfSpace.eq_of_hyperbolicSphere_invariant_isotropy`,
  `TauCeti.UpperHalfSpace.hyperbolicSphere_invariant_isotropy_iff`: a positive-radius hyperbolic
  sphere `hyperbolicSphere c R` is invariant under the stabilizer of `p₀` iff `c = p₀`.
* `TauCeti.UpperHalfSpace.euclideanUpperSphere_zero_five_three`,
  `TauCeti.UpperHalfSpace.euclideanUpperSphere_zero_five_three_invariant`,
  `TauCeti.UpperHalfSpace.not_euclideanUpperSphere_one_five_three_invariant`:
  concrete upper half-plane (`ℍ²`) positive and negative examples.

## References

* John G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., Graduate Texts in
  Mathematics, vol. 149, Springer, 2006, `doi:10.1007/978-0-387-47322-2`.
* Alan F. Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics, vol. 91,
  Springer, 1983, `doi:10.1007/978-1-4612-1146-4`.
* Lars V. Ahlfors, *Möbius Transformations in Several Dimensions*, Ordway Professorship Lectures
  in Mathematics, University of Minnesota, 1981.
* Sigurdur Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies
  in Mathematics, vol. 34, American Mathematical Society, 2001, `doi:10.1090/gsm/034`.
* Keomkyo Seo, *Sphere-foliated minimal and constant mean curvature hypersurfaces in product
  spaces*, arXiv:1002.3897 (2010) (source licensed under CC BY 3.0).

## Tags

hyperbolic geometry, upper half-space, sphere isotropy, point stabilizer, boundary inversion
-/

public section

open Manifold Set
open scoped Manifold

noncomputable section

namespace TauCeti.UpperHalfSpace

/-! ### Basepoint-Fixing Boundary Inversions -/

section AuxPoints

variable (E : Type*) [NormedAddCommGroup E]

private def basePt : UpperHalfSpace E :=
  mk (WithLp.toLp 2 (0, 1)) (show 0 < (WithLp.toLp 2 ((0 : E), (1 : ℝ))).snd by simp)

private def northPoleExp (R : ℝ) : UpperHalfSpace E :=
  mk (WithLp.toLp 2 (0, Real.exp R))
    (show 0 < (WithLp.toLp 2 ((0 : E), Real.exp R)).snd by simp [Real.exp_pos])

variable {E}

private theorem fst_basePt : ((basePt E : UpperHalfSpace E) : WithLp 2 (E × ℝ)).fst = 0 := by
  simp [basePt]

private theorem height_basePt : height (basePt E) = 1 := by
  simp [basePt]

private theorem fst_northPoleExp (R : ℝ) :
    ((northPoleExp E R : UpperHalfSpace E) : WithLp 2 (E × ℝ)).fst = 0 := by
  simp [northPoleExp]

private theorem height_northPoleExp (R : ℝ) : height (northPoleExp E R) = Real.exp R := by
  simp [northPoleExp]

end AuxPoints

section Isotropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Riemannian inversion of `UpperHalfSpace E` in the Euclidean sphere centered at `(b, 0)` of
radius `√(‖b‖² + 1)`, which passes through and fixes the canonical basepoint `(0, 1)`. -/
@[expose] def basePointInversion (b : E) : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) :=
  inversion b (Real.sqrt (‖b‖ ^ 2 + 1)) (by positivity)

/-- Definitional unfolding of `basePointInversion`. -/
theorem basePointInversion_def (b : E) :
    basePointInversion b = inversion b (Real.sqrt (‖b‖ ^ 2 + 1)) (by positivity) :=
  rfl

@[simp]
theorem coe_basePointInversion_apply (b : E) (x : UpperHalfSpace E) :
    (basePointInversion b x : WithLp 2 (E × ℝ)) =
      EuclideanGeometry.inversion (WithLp.toLp 2 (b, 0)) (Real.sqrt (‖b‖ ^ 2 + 1)) x := by
  rw [basePointInversion_def, coe_inversion_apply]

@[simp]
theorem height_basePointInversion_apply (b : E) (x : UpperHalfSpace E) :
    height (basePointInversion b x) =
      (Real.sqrt (‖b‖ ^ 2 + 1) /
        dist (x : WithLp 2 (E × ℝ)) (WithLp.toLp 2 (b, 0))) ^ 2 * height x := by
  rw [basePointInversion_def, height_inversion_apply]

@[simp]
theorem basePointInversion_apply_self (b : E) (x : UpperHalfSpace E) :
    basePointInversion b (basePointInversion b x) = x := by
  rw [basePointInversion_def, inversion_apply_inversion_apply]

@[simp]
theorem basePointInversion_mul_self (b : E) :
    basePointInversion b * basePointInversion b = 1 := by
  rw [basePointInversion_def, inversion_mul_self]

@[simp]
theorem basePointInversion_inv (b : E) :
    (basePointInversion b)⁻¹ = basePointInversion b := by
  rw [basePointInversion_def, inversion_inv]

private theorem basePointInversion_apply_basePt (b : E) :
    basePointInversion b (basePt E) = basePt E := by
  apply ext
  rw [coe_basePointInversion_apply]
  have hcoe : ((basePt E : UpperHalfSpace E) : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (0, 1) :=
    coe_mk _ _
  rw [hcoe]
  have hdist : dist (WithLp.toLp 2 ((0 : E), (1 : ℝ))) (WithLp.toLp 2 (b, 0)) =
      Real.sqrt (‖b‖ ^ 2 + 1) := by
    refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [← hdist]
  exact EuclideanGeometry.inversion_dist_center _ _

/-- Every `basePointInversion b` fixes the canonical basepoint `(0, 1)`. -/
@[simp, grind =]
theorem basePointInversion_apply_basePoint (b : E) :
    basePointInversion b (mk (WithLp.toLp 2 (0, 1)) one_pos) =
      mk (WithLp.toLp 2 (0, 1)) one_pos :=
  basePointInversion_apply_basePt b

/-! ### Transitivity of Point Stabilizers on Hyperbolic Spheres -/

private theorem isom_inv_apply_eq_of_apply_eq
    (Φ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)) {a b : UpperHalfSpace E} (h : Φ a = b) :
    Φ⁻¹ b = a := by
  conv_lhs => rw [← h]
  rw [← RiemannianIsometry.mul_apply, inv_mul_cancel, RiemannianIsometry.one_apply]

private def basePtSimilarity (p₀ : UpperHalfSpace E) :
    Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) :=
  similarity (height p₀) (height_pos p₀) (.refl ℝ E) (p₀ : WithLp 2 (E × ℝ)).fst

private theorem basePtSimilarity_apply_basePt (p₀ : UpperHalfSpace E) :
    basePtSimilarity p₀ (basePt E) = p₀ := by
  apply ext_fst_height
  · simp [basePtSimilarity, fst_basePt]
  · simp [basePtSimilarity, height_basePt]

private theorem basePtSimilarity_inv_apply (p₀ : UpperHalfSpace E) :
    (basePtSimilarity p₀)⁻¹ p₀ = basePt E :=
  isom_inv_apply_eq_of_apply_eq (basePtSimilarity p₀) (basePtSimilarity_apply_basePt p₀)

private theorem basePt_norm_sq_eq_of_hyperbolicDist_eq {q : UpperHalfSpace E} {R : ℝ}
    (hq : hyperbolicDist q (basePt E) = R) :
    ‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 =
      (Real.exp R - height q) * (height q - Real.exp (-R)) := by
  have hcosh := congrArg Real.cosh hq
  rw [cosh_hyperbolicDist_eq, fst_basePt, height_basePt, sub_zero, mul_one] at hcosh
  have hy_ne : height q ≠ 0 := (height_pos q).ne'
  have hmul := congrArg (· * (2 * height q)) hcosh
  have hlhs : (1 + (‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (height q - 1) ^ 2) / (2 * height q)) *
      (2 * height q) = 2 * height q + ‖(q : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (height q - 1) ^ 2 := by
    field_simp [hy_ne]; ring
  rw [hlhs, Real.cosh_eq] at hmul
  have hexp_prod : Real.exp R * Real.exp (-R) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

private theorem exists_isom_fix_basePt_map_northPoleExp_of_fst_eq_zero
    {q : UpperHalfSpace E} {R : ℝ}
    (hq : hyperbolicDist q (basePt E) = R)
    (hx : (q : WithLp 2 (E × ℝ)).fst = 0) :
    ∃ Φ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E),
      Φ (basePt E) = basePt E ∧ Φ (northPoleExp E R) = q := by
  have hprod := basePt_norm_sq_eq_of_hyperbolicDist_eq hq
  rw [hx, norm_zero, zero_pow two_ne_zero] at hprod
  rcases mul_eq_zero.mp hprod.symm with hy1 | hy2
  · refine ⟨1, RiemannianIsometry.one_apply _, ?_⟩
    rw [RiemannianIsometry.one_apply]
    apply ext_fst_height
    · rw [fst_northPoleExp, hx]
    · rw [height_northPoleExp]
      linarith
  · refine ⟨basePointInversion 0, basePointInversion_apply_basePt 0, ?_⟩
    have hdist : dist ((northPoleExp E R : UpperHalfSpace E) : WithLp 2 (E × ℝ))
        (WithLp.toLp 2 (0, 0)) = Real.exp R := by
      refine (sq_eq_sq₀ dist_nonneg (Real.exp_pos R).le).mp ?_
      rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, fst_northPoleExp,
        WithLp.sub_snd, snd_coe, height_northPoleExp]
      simp [Real.norm_eq_abs]
    apply ext_fst_height
    · rw [coe_basePointInversion_apply, EuclideanGeometry.inversion]
      simp [fst_northPoleExp, hx]
    · rw [height_basePointInversion_apply, hdist, height_northPoleExp]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.sqrt_one]
      have hexp_ne : Real.exp R ≠ 0 := (Real.exp_pos R).ne'
      have hinv : (1 / Real.exp R) ^ 2 * Real.exp R = Real.exp (-R) := by
        rw [Real.exp_neg]
        field_simp [hexp_ne]
      linarith

private theorem exists_isom_fix_basePt_map_northPoleExp_of_fst_ne_zero
    {q : UpperHalfSpace E} {R : ℝ} (hR : 0 < R)
    (hq : hyperbolicDist q (basePt E) = R)
    (hx : (q : WithLp 2 (E × ℝ)).fst ≠ 0) :
    ∃ Φ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E),
      Φ (basePt E) = basePt E ∧ Φ (northPoleExp E R) = q := by
  -- Step 1: Decompose `x` as `r • u` (`‖u‖ = 1`) and verify `e^R - y > 0` and `y * e^R - 1 > 0`.
  let x := (q : WithLp 2 (E × ℝ)).fst
  let y := height q
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let u : E := r⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hru : r • u = x := by
    simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
  have hprod : r ^ 2 = (Real.exp R - y) * (y - Real.exp (-R)) :=
    basePt_norm_sq_eq_of_hyperbolicDist_eq hq
  have hexp_gt_one : 1 < Real.exp R := Real.one_lt_exp_iff.mpr hR
  have hexp_neg_lt_one : Real.exp (-R) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hR)
  have hy_lt : y < Real.exp R := by
    by_contra hge
    push Not at hge
    have h1 : Real.exp R - y ≤ 0 := by linarith
    have h2 : 0 < y - Real.exp (-R) := by linarith
    nlinarith [sq_pos_of_pos hr, mul_nonpos_of_nonpos_of_nonneg h1 h2.le]
  have hsub_pos : 0 < Real.exp R - y := sub_pos.mpr hy_lt
  have hexp_pos : 0 < Real.exp R := Real.exp_pos R
  have hr2_exp : r ^ 2 * Real.exp R = (Real.exp R - y) * (y * Real.exp R - 1) := by
    have hexp_prod : Real.exp (-R) * Real.exp R = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc r ^ 2 * Real.exp R
        = (Real.exp R - y) * ((y - Real.exp (-R)) * Real.exp R) := by rw [hprod]; ring
      _ = (Real.exp R - y) * (y * Real.exp R - Real.exp (-R) * Real.exp R) := by ring
      _ = (Real.exp R - y) * (y * Real.exp R - 1) := by rw [hexp_prod]
  have hy_exp_gt : 0 < y * Real.exp R - 1 := by
    have hpos_lhs : 0 < r ^ 2 * Real.exp R := by positivity
    rw [hr2_exp] at hpos_lhs
    exact (mul_pos_iff_of_pos_left hsub_pos).mp hpos_lhs
  -- Step 2: Choose the boundary inversion parameter `t` and compute its scale factor at `N_R`.
  let t := Real.sqrt (Real.exp R * (y * Real.exp R - 1) / (Real.exp R - y))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = Real.exp R * (y * Real.exp R - 1) / (Real.exp R - y) :=
    Real.sq_sqrt (by positivity)
  refine ⟨basePointInversion (t • u), basePointInversion_apply_basePt (t • u), ?_⟩
  have htu_norm : ‖t • u‖ ^ 2 = t ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu, mul_one]
  let S := Real.sqrt (‖t • u‖ ^ 2 + 1)
  let D := dist ((northPoleExp E R : UpperHalfSpace E) : WithLp 2 (E × ℝ))
    (WithLp.toLp 2 (t • u, 0))
  have hS_sq : S ^ 2 = t ^ 2 + 1 := by
    dsimp only [S]
    rw [Real.sq_sqrt (by positivity), htu_norm]
  have hD_sq : D ^ 2 = t ^ 2 + Real.exp R ^ 2 := by
    dsimp only [D]
    rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, fst_northPoleExp,
      WithLp.sub_snd, snd_coe, height_northPoleExp]
    simp [htu_norm, Real.norm_eq_abs]
  have hexp2_sub_pos : 0 < Real.exp R ^ 2 - 1 := by nlinarith
  have ht2_one : t ^ 2 + 1 = y * (Real.exp R ^ 2 - 1) / (Real.exp R - y) := by
    rw [ht_sq]; field_simp [hsub_pos.ne']; ring
  have ht2_exp2 : t ^ 2 + Real.exp R ^ 2 =
      Real.exp R * (Real.exp R ^ 2 - 1) / (Real.exp R - y) := by
    rw [ht_sq]; field_simp [hsub_pos.ne']; ring
  have hlam : (S / D) ^ 2 = y / Real.exp R := by
    rw [div_pow, hS_sq, hD_sq, ht2_one, ht2_exp2]
    field_simp [hsub_pos.ne', hexp_pos.ne', hexp2_sub_pos.ne']
  -- Step 3: Verify both coordinates of `basePointInversion (t • u) (northPoleExp E R) = q`.
  apply ext_fst_height
  · rw [coe_basePointInversion_apply, EuclideanGeometry.inversion]
    change ((S / D) ^ 2 • (((northPoleExp E R : UpperHalfSpace E) : WithLp 2 (E × ℝ)) -
      WithLp.toLp 2 (t • u, 0)) + WithLp.toLp 2 (t • u, 0)).fst = x
    rw [WithLp.add_fst, WithLp.smul_fst, WithLp.sub_fst, fst_northPoleExp, WithLp.toLp_fst,
      zero_sub, smul_neg, hlam, ← hru]
    have hcoef_pos : 0 < ((Real.exp R - y) / Real.exp R) * t := by positivity
    have hcoef_sq : (((Real.exp R - y) / Real.exp R) * t) ^ 2 = r ^ 2 := by
      rw [mul_pow, ht_sq]
      field_simp [hexp_pos.ne', hsub_pos.ne']
      linarith [hr2_exp]
    have hcoef : ((Real.exp R - y) / Real.exp R) * t = r :=
      (sq_eq_sq₀ hcoef_pos.le hr.le).mp hcoef_sq
    have hvec : -((y / Real.exp R) • (t • u)) + t • u =
        (((Real.exp R - y) / Real.exp R) * t) • u := by
      rw [smul_smul, ← neg_smul, ← add_smul]
      congr 1
      field_simp [hexp_pos.ne']
      ring
    rw [hvec, hcoef]
  · rw [height_basePointInversion_apply, height_northPoleExp]
    change (S / D) ^ 2 * Real.exp R = y
    rw [hlam]
    exact div_mul_cancel₀ y hexp_pos.ne'

private theorem exists_isom_fix_basePt_map_northPoleExp {q : UpperHalfSpace E} {R : ℝ}
    (hR : 0 < R) (hq : hyperbolicDist q (basePt E) = R) :
    ∃ Φ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E),
      Φ (basePt E) = basePt E ∧ Φ (northPoleExp E R) = q := by
  by_cases hx : (q : WithLp 2 (E × ℝ)).fst = 0
  · exact exists_isom_fix_basePt_map_northPoleExp_of_fst_eq_zero hq hx
  · exact exists_isom_fix_basePt_map_northPoleExp_of_fst_ne_zero hR hq hx

/-- **Transitivity of the Riemannian point stabilizer on hyperbolic spheres.**
For any center `p₀ : UpperHalfSpace E` and any two points `q₁, q₂ : UpperHalfSpace E` at equal
hyperbolic distance from `p₀`, there exists a smooth Riemannian self-isometry `Ψ` of
`UpperHalfSpace E` fixing `p₀` and mapping `q₁` to `q₂`. -/
theorem exists_isom_fix_and_map_of_hyperbolicDist_eq (p₀ q₁ q₂ : UpperHalfSpace E)
    (hd : hyperbolicDist q₁ p₀ = hyperbolicDist q₂ p₀) :
    ∃ Ψ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E), Ψ p₀ = p₀ ∧ Ψ q₁ = q₂ := by
  set R := hyperbolicDist q₁ p₀
  have hR_nonneg : 0 ≤ R := hyperbolicDist_nonneg q₁ p₀
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
  · have hq₁ : q₁ = p₀ := hyperbolicDist_eq_zero_iff.mp hR0.symm
    have hq₂ : q₂ = p₀ := hyperbolicDist_eq_zero_iff.mp (hd.symm.trans hR0.symm)
    refine ⟨1, RiemannianIsometry.one_apply p₀, ?_⟩
    rw [RiemannianIsometry.one_apply, hq₁, hq₂]
  · -- Step 1: Conjugate by `T = basePtSimilarity p₀` sending `(0, 1)` to `p₀`.
    let T := basePtSimilarity p₀
    have hTb : T (basePt E) = p₀ := basePtSimilarity_apply_basePt p₀
    have hTinv_p₀ : T⁻¹ p₀ = basePt E := basePtSimilarity_inv_apply p₀
    have hd₁ : hyperbolicDist (T⁻¹ q₁) (basePt E) = R := by
      rw [← hTinv_p₀, hyperbolicDist_isom_apply]
    have hd₂ : hyperbolicDist (T⁻¹ q₂) (basePt E) = R := by
      rw [← hTinv_p₀, hyperbolicDist_isom_apply, ← hd]
    -- Step 2: Compose stabilizer elements fixing `(0, 1)` and mapping `N_R` to `T⁻¹ qᵢ`.
    obtain ⟨Φ₁, hΦ₁_fix, hΦ₁_map⟩ := exists_isom_fix_basePt_map_northPoleExp hR_pos hd₁
    obtain ⟨Φ₂, hΦ₂_fix, hΦ₂_map⟩ := exists_isom_fix_basePt_map_northPoleExp hR_pos hd₂
    have hΦ₁_inv_fix : Φ₁⁻¹ (basePt E) = basePt E :=
      isom_inv_apply_eq_of_apply_eq Φ₁ hΦ₁_fix
    have hΦ₁_inv_map : Φ₁⁻¹ (T⁻¹ q₁) = northPoleExp E R :=
      isom_inv_apply_eq_of_apply_eq Φ₁ hΦ₁_map
    refine ⟨T * Φ₂ * Φ₁⁻¹ * T⁻¹, ?_, ?_⟩
    · rw [RiemannianIsometry.mul_apply, RiemannianIsometry.mul_apply,
        RiemannianIsometry.mul_apply, hTinv_p₀, hΦ₁_inv_fix, hΦ₂_fix, hTb]
    · rw [RiemannianIsometry.mul_apply, RiemannianIsometry.mul_apply,
        RiemannianIsometry.mul_apply, hΦ₁_inv_map, hΦ₂_map, ← RiemannianIsometry.mul_apply,
        mul_inv_cancel, RiemannianIsometry.one_apply]

/-! ### Exact Isotropy Orbit Characterization & Concentric Rigidity -/

/-- **Isotropy orbit characterization.**
The orbit of `q` under the Riemannian stabilizer of `p₀` in `Isom 𝓘(ℝ, WithLp 2 (E × ℝ))
(UpperHalfSpace E)` is the intrinsic hyperbolic sphere `hyperbolicSphere p₀ (hyperbolicDist q p₀)`.
-/
theorem isotropyOrbit_eq_hyperbolicSphere (p₀ q : UpperHalfSpace E) :
    {r : UpperHalfSpace E |
      ∃ Ψ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E), Ψ p₀ = p₀ ∧ Ψ q = r} =
      hyperbolicSphere p₀ (hyperbolicDist q p₀) := by
  ext r
  rw [mem_ofPred_eq, mem_hyperbolicSphere_iff]
  constructor
  · rintro ⟨Ψ, hfix, rfl⟩
    conv_lhs => rw [← hfix]
    exact hyperbolicDist_isom_apply Ψ q p₀
  · intro hd
    exact exists_isom_fix_and_map_of_hyperbolicDist_eq p₀ q r hd.symm

/-- **Isotropy-invariance criterion.**
A subset `S : Set (UpperHalfSpace E)` is invariant under every Riemannian self-isometry fixing `p₀`
if and only if it contains the concentric sphere `hyperbolicSphere p₀ (hyperbolicDist q p₀)` for
every `q ∈ S`. -/
theorem subset_invariant_isotropy_iff_union_hyperbolicSphere (p₀ : UpperHalfSpace E)
    (S : Set (UpperHalfSpace E)) :
    (∀ Ψ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E), Ψ p₀ = p₀ → ∀ q ∈ S, Ψ q ∈ S) ↔
      ∀ q ∈ S, hyperbolicSphere p₀ (hyperbolicDist q p₀) ⊆ S := by
  constructor
  · intro hinv q hq r hr
    rw [← isotropyOrbit_eq_hyperbolicSphere] at hr
    rcases hr with ⟨Ψ, hfix, rfl⟩
    exact hinv Ψ hfix q hq
  · intro hsub Ψ hfix q hq
    apply hsub q hq
    rw [← isotropyOrbit_eq_hyperbolicSphere]
    exact ⟨Ψ, hfix, rfl⟩

/-- **Concentric rigidity of isotropy-invariant spheres.**
If a positive-radius hyperbolic sphere `hyperbolicSphere c R` (`0 < R`) is invariant under all
Riemannian self-isometries fixing `p₀`, then `c = p₀`. -/
theorem eq_of_hyperbolicSphere_invariant_isotropy {p₀ c : UpperHalfSpace E} {R : ℝ} (hR : 0 < R)
    (hinv : ∀ Ψ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E),
      Ψ p₀ = p₀ → ∀ q ∈ hyperbolicSphere c R, Ψ q ∈ hyperbolicSphere c R) :
    c = p₀ := by
  -- Step 1: Every `Ψ` fixing `p₀` preserves `hyperbolicSphere c R` and hence fixes `c`.
  have hfix_center : ∀ Ψ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E),
      Ψ p₀ = p₀ → Ψ c = c := by
    intro Ψ hΨ
    have hΨ_inv : Ψ⁻¹ p₀ = p₀ := isom_inv_apply_eq_of_apply_eq Ψ hΨ
    have hsp : hyperbolicSphere (Ψ c) R = hyperbolicSphere c R := by
      rw [← image_isom_hyperbolicSphere]
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact hinv Ψ hΨ p hp
      · intro hq
        refine ⟨Ψ⁻¹ q, hinv Ψ⁻¹ hΨ_inv q hq, ?_⟩
        rw [← RiemannianIsometry.mul_apply, mul_inv_cancel, RiemannianIsometry.one_apply]
    exact ((hyperbolicSphere_eq_iff hR hR).mp hsp).1
  -- Step 2: Conjugate to the canonical basepoint `(0, 1)`; `w = T⁻¹ c` is fixed by the stabilizer.
  let T := basePtSimilarity p₀
  have hTb : T (basePt E) = p₀ := basePtSimilarity_apply_basePt p₀
  have hTinv_p₀ : T⁻¹ p₀ = basePt E := basePtSimilarity_inv_apply p₀
  let w := T⁻¹ c
  have hfix_w : ∀ Φ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E),
      Φ (basePt E) = basePt E → Φ w = w := by
    intro Φ hΦ
    have hconj_p₀ : (T * Φ * T⁻¹) p₀ = p₀ := by
      rw [RiemannianIsometry.mul_apply, RiemannianIsometry.mul_apply, hTinv_p₀, hΦ, hTb]
    have hconj_c := hfix_center (T * Φ * T⁻¹) hconj_p₀
    have happ := congrArg (⇑T⁻¹) hconj_c
    rw [RiemannianIsometry.mul_apply, RiemannianIsometry.mul_apply,
      ← RiemannianIsometry.mul_apply T⁻¹ T, inv_mul_cancel, RiemannianIsometry.one_apply] at happ
    exact happ
  -- Step 3: Horizontal reflection forces `w.fst = 0`, and unit inversion forces `height w = 1`.
  let negIso : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hneg_apply : ∀ v : E, negIso v = -v := fun _ ↦ rfl
  have hneg_bPt : similarity 1 one_pos negIso 0 (basePt E) = basePt E := by
    apply ext_fst_height
    · simp [fst_basePt, hneg_apply]
    · simp [height_basePt]
  have hw_neg := hfix_w (similarity 1 one_pos negIso 0) hneg_bPt
  have hw_fst : (w : WithLp 2 (E × ℝ)).fst = 0 := by
    have hf := congrArg (fun z : UpperHalfSpace E ↦ (z : WithLp 2 (E × ℝ)).fst) hw_neg
    simp only [coe_similarity_apply, hneg_apply, one_smul, add_zero, WithLp.toLp_fst] at hf
    have htwo : (2 : ℝ) • (w : WithLp 2 (E × ℝ)).fst = 0 := by
      rw [two_smul]
      nth_rw 1 [← hf]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hw_inv := hfix_w (basePointInversion 0) (basePointInversion_apply_basePt 0)
  have hw_ht : height w = 1 := by
    have hh := congrArg height hw_inv
    have hdist : dist (w : WithLp 2 (E × ℝ)) (WithLp.toLp 2 (0, 0)) = height w := by
      refine (sq_eq_sq₀ dist_nonneg (height_pos w).le).mp ?_
      rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
      simp [hw_fst, Real.norm_eq_abs, sq_abs]
    rw [height_basePointInversion_apply, hdist] at hh
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.sqrt_one] at hh
    have hpos : 0 < height w := height_pos w
    have hsq : height w ^ 2 = 1 := by
      field_simp [hpos.ne'] at hh
      linarith
    exact (sq_eq_sq₀ hpos.le zero_le_one).mp (by simpa using hsq)
  have hw_eq : w = basePt E := ext_fst_height (by rw [hw_fst, fst_basePt])
    (by rw [hw_ht, height_basePt])
  have hc : T w = T (basePt E) := congrArg (⇑T) hw_eq
  dsimp only [w] at hc
  rw [← RiemannianIsometry.mul_apply, mul_inv_cancel, RiemannianIsometry.one_apply, hTb] at hc
  exact hc

/-- Characterization of isotropy-invariant positive-radius hyperbolic spheres:
`hyperbolicSphere c R` (`0 < R`) is invariant under all Riemannian self-isometries fixing `p₀`
if and only if `c = p₀`. -/
theorem hyperbolicSphere_invariant_isotropy_iff {p₀ c : UpperHalfSpace E} {R : ℝ} (hR : 0 < R) :
    (∀ Ψ : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E),
      Ψ p₀ = p₀ → ∀ q ∈ hyperbolicSphere c R, Ψ q ∈ hyperbolicSphere c R) ↔ c = p₀ := by
  refine ⟨eq_of_hyperbolicSphere_invariant_isotropy hR, ?_⟩
  rintro hcp Ψ hΨ q hq
  subst hcp
  rw [mem_hyperbolicSphere_iff] at hq ⊢
  calc hyperbolicDist (Ψ q) c = hyperbolicDist (Ψ q) (Ψ c) := by rw [hΨ]
    _ = hyperbolicDist q c := hyperbolicDist_isom_apply Ψ q c
    _ = R := hq

end Isotropy

/-! ### Concrete Upper Half-Plane (`ℍ²`) Examples -/

section Benchmarks

private def benchPt (x y : ℝ) (hy : 0 < y) : UpperHalfSpace ℝ :=
  mk (WithLp.toLp 2 (x, y)) (show 0 < (WithLp.toLp 2 (x, y)).snd by simpa using hy)

private theorem euclideanUpperSphere_x_five_three (x : ℝ) :
    euclideanUpperSphere x 5 3 = hyperbolicSphere (benchPt x 4 (by norm_num)) (Real.log 2) := by
  rw [euclideanUpperSphere_eq_hyperbolicSphere x (by norm_num) (by norm_num)]
  have hsqrt : Real.sqrt ((5 : ℝ) ^ 2 - 3 ^ 2) = 4 := by
    rw [show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog : (1 / 2 : ℝ) * Real.log ((5 + 3) / (5 - 3)) = Real.log 2 := by
    rw [show ((5 : ℝ) + 3) / (5 - 3) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hpt : mk (WithLp.toLp 2 (x, Real.sqrt ((5 : ℝ) ^ 2 - 3 ^ 2)))
      (by simpa using sqrt_sq_sub_sq_pos (by norm_num) (by norm_num)) =
      benchPt x 4 (by norm_num) := by
    apply ext_fst_height
    · simp [benchPt]
    · simp [benchPt, hsqrt]
  rw [hlog, hpt]

/-- **Positive `ℍ²` example.** In the upper half-plane `UpperHalfSpace ℝ`, the Euclidean circle
centered at `(0, 5)` of Euclidean radius `3` coincides with the hyperbolic circle centered at
`(0, 4)` of hyperbolic radius `log 2`. -/
theorem euclideanUpperSphere_zero_five_three :
    euclideanUpperSphere (0 : ℝ) 5 3 =
      hyperbolicSphere (mk (WithLp.toLp 2 ((0 : ℝ), (4 : ℝ))) (by norm_num)) (Real.log 2) :=
  euclideanUpperSphere_x_five_three 0

/-- Every Riemannian isometry of `UpperHalfSpace ℝ` fixing `(0, 4)` preserves the Euclidean circle
`euclideanUpperSphere 0 5 3`. -/
theorem euclideanUpperSphere_zero_five_three_invariant
    (Ψ : Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ))
    (hΨ : Ψ (mk (WithLp.toLp 2 ((0 : ℝ), (4 : ℝ))) (by norm_num)) =
      mk (WithLp.toLp 2 ((0 : ℝ), (4 : ℝ))) (by norm_num))
    {q : UpperHalfSpace ℝ} (hq : q ∈ euclideanUpperSphere (0 : ℝ) 5 3) :
    Ψ q ∈ euclideanUpperSphere (0 : ℝ) 5 3 := by
  rw [euclideanUpperSphere_zero_five_three] at hq ⊢
  exact (hyperbolicSphere_invariant_isotropy_iff (Real.log_pos (by norm_num))).mpr rfl Ψ hΨ q hq

/-- **Negative `ℍ²` example.** The horizontally shifted Euclidean circle
`euclideanUpperSphere 1 5 3` in `UpperHalfSpace ℝ` (which has hyperbolic center `(1, 4) ≠ (0, 4)`)
is not invariant under the Riemannian point stabilizer of `(0, 4)`. -/
theorem not_euclideanUpperSphere_one_five_three_invariant :
    ¬ (∀ Ψ : Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ),
      Ψ (mk (WithLp.toLp 2 ((0 : ℝ), (4 : ℝ))) (by norm_num)) =
        mk (WithLp.toLp 2 ((0 : ℝ), (4 : ℝ))) (by norm_num) →
      ∀ q ∈ euclideanUpperSphere (1 : ℝ) 5 3, Ψ q ∈ euclideanUpperSphere (1 : ℝ) 5 3) := by
  intro hinv
  rw [euclideanUpperSphere_x_five_three 1] at hinv
  have heq := eq_of_hyperbolicSphere_invariant_isotropy (Real.log_pos (by norm_num)) hinv
  have hfst := congrArg (fun z : UpperHalfSpace ℝ ↦ (z : WithLp 2 (ℝ × ℝ)).fst) heq
  change ((benchPt 1 4 (by norm_num) : UpperHalfSpace ℝ) : WithLp 2 (ℝ × ℝ)).fst =
    ((benchPt 0 4 (by norm_num) : UpperHalfSpace ℝ) : WithLp 2 (ℝ × ℝ)).fst at hfst
  simp [benchPt] at hfst

end Benchmarks

end TauCeti.UpperHalfSpace

end
