module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Hyperboloid Exponential and Logarithmic Maps

Intrinsic Riemannian exponential and logarithmic maps on the upper unit hyperboloid
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` and on the arbitrary-radius `r > 0` (curvature
  `-1 / r ^ 2`) Lorentz
hyperboloid `PaperLib.ScaledHyperboloid E r` over any real inner product space `E`.

## Main definitions

- `PaperLib.HyperboloidSpace.tangentNorm`, `PaperLib.HyperboloidSpace.exp`,
  `PaperLib.HyperboloidSpace.log`, `PaperLib.HyperboloidSpace.expEquiv`:
  Lorentzian tangent norm, geodesic exponential map, inverse logarithmic map, and exponential
  equivalence on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`.
- `PaperLib.ScaledHyperboloid`, `PaperLib.ScaledHyperboloid.origin`,
  `PaperLib.ScaledHyperboloid.toUnit`, `PaperLib.ScaledHyperboloid.lorentzDist`,
  `PaperLib.ScaledHyperboloid.tangent`, `PaperLib.ScaledHyperboloid.tangentNorm`,
  `PaperLib.ScaledHyperboloid.exp`, `PaperLib.ScaledHyperboloid.log`,
  `PaperLib.ScaledHyperboloid.expEquiv`:
  arbitrary-radius `r > 0` Lorentz hyperboloid, basepoint, scaling equivalence to
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`, intrinsic curvature-`-1 / r ^ 2` metric,
    tangent space,
  tangent norm, exponential and logarithmic maps, and exponential equivalence.

## Main results

- `PaperLib.HyperboloidSpace.val_exp_of_ne`, `PaperLib.HyperboloidSpace.exp_smul_unit`,
  `PaperLib.HyperboloidSpace.lorentzForm_exp_self`, `PaperLib.HyperboloidSpace.dist_self_exp`,
  `PaperLib.HyperboloidSpace.exp_eq_self_iff`, `PaperLib.HyperboloidSpace.lorentzIsometry_exp`:
  ambient closed-form exponential formula, geodesic-line compatibility, radial isometry, and
  Lorentz-isometry equivariance on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`.
- `PaperLib.HyperboloidSpace.lorentzForm_tangentProjection_self`,
  `PaperLib.HyperboloidSpace.tangentNorm_tangentProjection`,
  `PaperLib.HyperboloidSpace.val_log_of_ne`, `PaperLib.HyperboloidSpace.tangentNorm_log`,
  `PaperLib.HyperboloidSpace.exp_log`, `PaperLib.HyperboloidSpace.log_exp`,
  `PaperLib.HyperboloidSpace.val_exp_origin`, `PaperLib.HyperboloidSpace.val_log_origin`:
  projection norm formulas, mutual inverse identities, and origin coordinate evaluations on
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`.
- `PaperLib.ScaledHyperboloid.instNontrivial`,
  `PaperLib.ScaledHyperboloid.lorentzDist_eq_mul_dist_toUnit`,
  `PaperLib.ScaledHyperboloid.lorentzDist_self`, `PaperLib.ScaledHyperboloid.lorentzDist_nonneg`,
  `PaperLib.ScaledHyperboloid.lorentzDist_comm`, `PaperLib.ScaledHyperboloid.lorentzDist_triangle`,
  `PaperLib.ScaledHyperboloid.lorentzDist_eq_zero_iff`:
  nontriviality and intrinsic metric axioms on `PaperLib.ScaledHyperboloid E r`.
- `PaperLib.ScaledHyperboloid.val_exp_of_ne`, `PaperLib.ScaledHyperboloid.val_log_of_ne`,
  `PaperLib.ScaledHyperboloid.exp_log`, `PaperLib.ScaledHyperboloid.log_exp`,
  `PaperLib.ScaledHyperboloid.lorentzDist_exp`, `PaperLib.ScaledHyperboloid.tangentNorm_log`:
  scaled closed-form ambient formulas, mutual inverse laws, and radial distance preservation on
  `PaperLib.ScaledHyperboloid E r`.

## References

- J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Springer, 2006,
  DOI: `10.1007/978-0-387-47322-2`.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  DOI: `10.1007/978-3-662-12494-9`.
- M. Nickel and D. Kiela, *Learning Continuous Hierarchies in the Lorentz Model of Hyperbolic
  Geometry*, ICML 2018, `arXiv:1806.03417`.
* Sarang Patil, Zeyong Zhang, Yiran Huang, Tengfei Ma, Mengjia Xu, *Hyperbolic Large Language
  Models*, arXiv:2509.05757 (2025) (source licensed under CC BY 4.0).
-/

public section
open _root_.TauCeti PaperLib.Geometry.Hyperbolic

open Set
open TauCeti
open scoped InnerProductSpace

/-! ### Unit-curvature (`r = 1`) hyperboloid exponential and logarithmic maps -/

namespace PaperLib.HyperboloidSpace

section ExpLog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The intrinsic Riemannian norm `√(lorentzForm v v)` of a tangent vector
`v : Hyperboloid.tangent p.toHyperboloid`. -/
@[expose] noncomputable def tangentNorm (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) : ℝ :=
  Real.sqrt (lorentzForm (v : ℝ × E) v)

/-- Definitional unfolding of `PaperLib.HyperboloidSpace.tangentNorm`. -/
lemma tangentNorm_def (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    tangentNorm p v = Real.sqrt (lorentzForm (v : ℝ × E) v) := rfl

/-- Nonnegativity of `PaperLib.HyperboloidSpace.tangentNorm`. -/
theorem tangentNorm_nonneg (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    0 ≤ tangentNorm p v :=
  Real.sqrt_nonneg _

/-- Squared Lorentzian tangent norm equals `lorentzForm v v`. -/
theorem tangentNorm_sq (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    tangentNorm p v ^ 2 = lorentzForm (v : ℝ × E) v :=
  Real.sq_sqrt (Hyperboloid.lorentzForm_tangent_nonneg p.toHyperboloid v)

/-- The tangent norm vanishes if and only if the tangent vector is zero. -/
theorem tangentNorm_eq_zero_iff (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    tangentNorm p v = 0 ↔ v = 0 := by
  rw [tangentNorm_def, Real.sqrt_eq_zero (Hyperboloid.lorentzForm_tangent_nonneg p.toHyperboloid v)]
  refine ⟨fun h ↦ by_contra fun hv ↦ ?_, fun h ↦ by simp [h]⟩
  exact (Hyperboloid.lorentzForm_self_pos p.toHyperboloid v hv).ne' h

/-- Positivity of the tangent norm characterizes nonzero tangent vectors. -/
theorem tangentNorm_pos_iff (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    0 < tangentNorm p v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h hv ↦ h.2 ((tangentNorm_eq_zero_iff p v).mpr hv).symm,
    fun h ↦ ⟨tangentNorm_nonneg p v, fun h0 ↦ h ((tangentNorm_eq_zero_iff p v).mp h0.symm)⟩⟩

@[simp, grind =]
theorem tangentNorm_zero (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) : tangentNorm p 0
  = 0 := by
  simp [tangentNorm_def]

/-- Positive homogeneity of `PaperLib.HyperboloidSpace.tangentNorm` under scalar multiplication. -/
theorem tangentNorm_smul (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) (c : ℝ)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    tangentNorm p (c • v) = |c| * tangentNorm p v := by
  rw [tangentNorm_def, tangentNorm_def, Submodule.coe_smul_of_tower]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Symmetry of `PaperLib.HyperboloidSpace.tangentNorm` under negation. -/
theorem tangentNorm_neg (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    tangentNorm p (-v) = tangentNorm p v := by
  rw [← neg_one_smul ℝ v, tangentNorm_smul, abs_neg, abs_one, one_mul]

private lemma lorentzForm_unitTangent (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    {v : Hyperboloid.tangent p.toHyperboloid} (hv : v ≠ 0) :
    lorentzForm (((tangentNorm p v)⁻¹ • v : Hyperboloid.tangent p.toHyperboloid) : ℝ × E)
      ((tangentNorm p v)⁻¹ • v : Hyperboloid.tangent p.toHyperboloid) = 1 := by
  have hpos : 0 < tangentNorm p v := (tangentNorm_pos_iff p v).mpr hv
  rw [Submodule.coe_smul_of_tower]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← tangentNorm_sq p v]
  field_simp [hpos.ne']

/-- The **hyperboloid exponential map** `exp p v` sending a tangent vector
`v : Hyperboloid.tangent p.toHyperboloid` along the unit-speed geodesic ray from `p` for distance
`tangentNorm p v`. -/
noncomputable def exp (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E :=
  @dite _ (v = 0) (Classical.propDecidable _) (fun _ ↦ p)
    (fun hv ↦ PaperLib.Geometry.Hyperbolic.HyperboloidSpace.geodesicLine p ((tangentNorm p v)⁻¹ • v)
      (lorentzForm_unitTangent p hv) (tangentNorm p v))

/-- Definitional unfolding of `PaperLib.HyperboloidSpace.exp`. -/
lemma exp_def (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) (v : Hyperboloid.tangent
  p.toHyperboloid) :
    exp p v =
      @dite _ (v = 0) (Classical.propDecidable _) (fun _ ↦ p)
        (fun hv ↦ PaperLib.Geometry.Hyperbolic.HyperboloidSpace.geodesicLine p ((tangentNorm p
          v)⁻¹ • v)
          (by
            have hpos : 0 < tangentNorm p v := (tangentNorm_pos_iff p v).mpr hv
            rw [Submodule.coe_smul_of_tower]
            simp only [map_smul, smul_apply, smul_eq_mul]
            rw [← tangentNorm_sq p v]
            field_simp [hpos.ne'])
          (tangentNorm p v)) := by
  rw [exp]

@[simp, grind =]
theorem exp_zero (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) : exp p 0 = p :=
  dite_eq_left rfl

/-- Closed-form ambient formula for `PaperLib.HyperboloidSpace.exp` at a nonzero tangent vector. -/
theorem val_exp_of_ne (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    {v : Hyperboloid.tangent p.toHyperboloid} (hv : v ≠ 0) :
    ((exp p v).toHyperboloid : ℝ × E) =
      Real.cosh (tangentNorm p v) • (p.toHyperboloid : ℝ × E) +
        (Real.sinh (tangentNorm p v) / tangentNorm p v) • (v : ℝ × E) := by
  rw [exp, dite_eq_right hv, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_geodesicLine,
    Submodule.coe_smul_of_tower, smul_smul, div_eq_mul_inv]

/-- `PaperLib.HyperboloidSpace.exp` along a unit tangent direction coincides with
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace.geodesicLine` for all real parameters `t`. -/
theorem exp_smul_unit (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) (v :
  Hyperboloid.tangent p.toHyperboloid)
    (hv : lorentzForm (v : ℝ × E) v = 1) (t : ℝ) :
    exp p (t • v) = PaperLib.Geometry.Hyperbolic.HyperboloidSpace.geodesicLine p v hv t := by
  have hvn : tangentNorm p v = 1 := by rw [tangentNorm_def, hv, Real.sqrt_one]
  by_cases ht : t = 0
  · subst ht; simp
  · have hv0 : v ≠ 0 := by intro h; rw [h] at hv; simp at hv
    have htv : t • v ≠ 0 := smul_ne_zero ht hv0
    apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    rw [val_exp_of_ne p htv, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_geodesicLine,
      tangentNorm_smul, hvn,
      mul_one, Real.cosh_abs, Submodule.coe_smul_of_tower, smul_smul]
    congr 2
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [abs_of_neg hlt, Real.sinh_neg]
      field_simp [hlt.ne]
    · rw [abs_of_pos hgt]
      field_simp [hgt.ne']

/-- Lorentz pairing between `p` and `exp p v` equals `-Real.cosh (tangentNorm p v)`. -/
theorem lorentzForm_exp_self (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    lorentzForm (p.toHyperboloid : ℝ × E) (exp p v).toHyperboloid =
      -Real.cosh (tangentNorm p v) := by
  by_cases hv : v = 0
  · subst hv
    rw [exp_zero, tangentNorm_zero, Real.cosh_zero,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzForm_self_eq_neg_one]
  · have hpv := Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p.toHyperboloid v.property
    rw [val_exp_of_ne p hv, map_add, map_smul, map_smul,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzForm_self_eq_neg_one, hpv]
    simp

/-- Hyperbolic distance from `p` to `exp p v` equals `tangentNorm p v`. -/
@[simp, grind =]
theorem dist_self_exp (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    dist p (exp p v) = tangentNorm p v := by
  rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.dist_eq, Hyperboloid.hyperboloidDist_def,
    lorentzForm_exp_self,
    neg_neg, Real.arcosh_cosh (tangentNorm_nonneg p v)]

/-- The exponential map sends `v` back to the basepoint `p` if and only if `v = 0`. -/
@[simp]
theorem exp_eq_self_iff (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    exp p v = p ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ exp_zero p⟩
  have hd : dist p (exp p v) = 0 := by rw [h, dist_self]
  rw [dist_self_exp, tangentNorm_eq_zero_iff] at hd
  exact hd

/-- Any orthochronous Lorentz linear map sends `Hyperboloid.tangent p.toHyperboloid` into
`Hyperboloid.tangent (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry hq hL
  p).toHyperboloid`. -/
theorem lorentzMap_mem_tangent {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ u, minkowskiNormSq (L u) = minkowskiNormSq u)
    (hL : MapsTo L (futureCone E) (futureCone E))
    (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) (v : Hyperboloid.tangent
      p.toHyperboloid) :
    L (v : ℝ × E) ∈
      Hyperboloid.tangent (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry hq hL
        p).toHyperboloid := by
  have hzero :
      lorentzForm ((PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry hq hL
        p).toHyperboloid : ℝ × E)
        (L (v : ℝ × E)) = 0 := by
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry,
      Hyperboloid.lorentzForm_map_eq hq]
    exact Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p.toHyperboloid v.property
  rw [Hyperboloid.mem_tangent]
  rw [lorentzForm_apply, sub_eq_zero] at hzero
  exact hzero

/-- Any orthochronous Lorentz linear map preserves `PaperLib.HyperboloidSpace.tangentNorm`. -/
theorem tangentNorm_lorentzMap {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ u, minkowskiNormSq (L u) = minkowskiNormSq u)
    (hL : MapsTo L (futureCone E) (futureCone E))
    (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) (v : Hyperboloid.tangent
      p.toHyperboloid) :
    tangentNorm (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry hq hL p)
        ⟨L (v : ℝ × E), lorentzMap_mem_tangent hq hL p v⟩ =
      tangentNorm p v := by
  rw [tangentNorm_def, tangentNorm_def, Hyperboloid.lorentzForm_map_eq hq]

/-- Equivariance of `PaperLib.HyperboloidSpace.exp` under
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry`. -/
theorem lorentzIsometry_exp {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ u, minkowskiNormSq (L u) = minkowskiNormSq u)
    (hL : MapsTo L (futureCone E) (futureCone E))
    (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) (v : Hyperboloid.tangent
      p.toHyperboloid) :
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry hq hL (exp p v) =
      exp (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry hq hL p)
        ⟨L (v : ℝ × E), lorentzMap_mem_tangent hq hL p v⟩ := by
  by_cases hv : v = 0
  · subst hv
    have h0 : (⟨L ((0 : Hyperboloid.tangent p.toHyperboloid) : ℝ × E),
        lorentzMap_mem_tangent hq hL p 0⟩ :
        Hyperboloid.tangent
          (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry hq hL p).toHyperboloid)
            = 0 := by
      apply Subtype.ext; simp
    rw [exp_zero, h0, exp_zero]
  · have hLv : (⟨L (v : ℝ × E), lorentzMap_mem_tangent hq hL p v⟩ :
        Hyperboloid.tangent
          (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry hq hL p).toHyperboloid)
            ≠ 0 := by
      intro h
      apply hv
      rw [← tangentNorm_eq_zero_iff, ← tangentNorm_lorentzMap hq hL p v, h, tangentNorm_zero]
    apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry, val_exp_of_ne p hv,
      val_exp_of_ne _ hLv,
      tangentNorm_lorentzMap, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry,
        map_add, map_smul,
      map_smul]

/-- The **hyperboloid logarithmic map** `log p q` sending `q` to the tangent vector at `p`
pointing along the minimizing geodesic from `p` to `q` with norm `dist p q`. -/
noncomputable def log (p q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :
    Hyperboloid.tangent p.toHyperboloid :=
  @ite _ (q = p) (Classical.propDecidable _) 0
    ((dist p q /
        tangentNorm p (Hyperboloid.tangentProjection p.toHyperboloid q.toHyperboloid)) •
      Hyperboloid.tangentProjection p.toHyperboloid q.toHyperboloid)

/-- Definitional unfolding of `PaperLib.HyperboloidSpace.log`. -/
lemma log_def (p q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :
    log p q =
      @ite _ (q = p) (Classical.propDecidable _) 0
        ((dist p q /
            tangentNorm p (Hyperboloid.tangentProjection p.toHyperboloid q.toHyperboloid)) •
          Hyperboloid.tangentProjection p.toHyperboloid q.toHyperboloid) := by
  rw [log]

/-- Lorentz square of the tangent projection `Hyperboloid.tangentProjection p q` equals
`Real.sinh (dist p q) ^ 2`. -/
theorem lorentzForm_tangentProjection_self (p q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :
    lorentzForm (Hyperboloid.tangentProjection p.toHyperboloid q.toHyperboloid : ℝ × E)
        (Hyperboloid.tangentProjection p.toHyperboloid q.toHyperboloid) =
      Real.sinh (dist p q) ^ 2 := by
  rw [Hyperboloid.lorentzForm_tangentProjection_self,
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzForm_self_eq_neg_one,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.sinh_sq_dist]
  ring

/-- Tangent norm of `Hyperboloid.tangentProjection p q` equals `Real.sinh (dist p q)`. -/
@[simp, grind =]
theorem tangentNorm_tangentProjection (p q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :
    tangentNorm p (Hyperboloid.tangentProjection p.toHyperboloid q.toHyperboloid) =
      Real.sinh (dist p q) := by
  rw [tangentNorm_def, lorentzForm_tangentProjection_self,
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr dist_nonneg)]

@[simp, grind =]
theorem log_self (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) : log p p = 0 :=
  ite_eq_left rfl

/-- Closed-form ambient formula for `PaperLib.HyperboloidSpace.log p q` when `q ≠ p`. -/
theorem val_log_of_ne {p q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E} (hq : q ≠ p) :
    ((log p q : Hyperboloid.tangent p.toHyperboloid) : ℝ × E) =
      (dist p q / Real.sinh (dist p q)) •
        ((q.toHyperboloid : ℝ × E) +
          lorentzForm (p.toHyperboloid : ℝ × E) q.toHyperboloid • (p.toHyperboloid : ℝ × E)) := by
  rw [log, ite_eq_right hq, Submodule.coe_smul_of_tower, tangentNorm_tangentProjection,
    Hyperboloid.coe_tangentProjection]

/-- The tangent norm of `log p q` equals `dist p q`. -/
@[simp, grind =]
theorem tangentNorm_log (p q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :
    tangentNorm p (log p q) = dist p q := by
  by_cases hq : q = p
  · subst hq; simp
  · have hd : 0 < dist p q := dist_pos.mpr (Ne.symm hq)
    have hs : 0 < Real.sinh (dist p q) := Real.sinh_pos_iff.mpr hd
    rw [log, ite_eq_right hq, tangentNorm_smul, tangentNorm_tangentProjection,
      abs_of_pos (div_pos hd hs), div_mul_cancel₀ _ hs.ne']

/-- Right inverse identity `exp p (log p q) = q` on
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
@[simp, grind =]
theorem exp_log (p q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) : exp p (log p q) = q := by
  by_cases hq : q = p
  · subst hq; simp
  · have hd : 0 < dist p q := dist_pos.mpr (Ne.symm hq)
    have hs : 0 < Real.sinh (dist p q) := Real.sinh_pos_iff.mpr hd
    have hlog : log p q ≠ 0 := by
      intro h
      have htn := tangentNorm_log p q
      rw [h, tangentNorm_zero] at htn
      exact hd.ne' htn.symm
    apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    rw [val_exp_of_ne p hlog, tangentNorm_log, val_log_of_ne hq, smul_smul,
      show (Real.sinh (dist p q) / dist p q) * (dist p q / Real.sinh (dist p q)) = 1 by
        field_simp [hd.ne', hs.ne'],
      one_smul]
    have hcosh :
        lorentzForm (p.toHyperboloid : ℝ × E) q.toHyperboloid = -Real.cosh (dist p q) := by
      linarith [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist p q]
    rw [hcosh, neg_smul, add_add_neg_cancel'_right]

/-- Left inverse identity `log p (exp p v) = v` on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace
  E`. -/
@[simp, grind =]
theorem log_exp (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) (v : Hyperboloid.tangent
  p.toHyperboloid) :
    log p (exp p v) = v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hne : exp p v ≠ p := by simp [hv]
    have hn : 0 < tangentNorm p v := (tangentNorm_pos_iff p v).mpr hv
    have hs : 0 < Real.sinh (tangentNorm p v) := Real.sinh_pos_iff.mpr hn
    apply Subtype.ext
    rw [val_log_of_ne hne, dist_self_exp, lorentzForm_exp_self, val_exp_of_ne p hv,
      neg_smul, add_right_comm, add_neg_cancel, zero_add, smul_smul]
    have hc : (tangentNorm p v / Real.sinh (tangentNorm p v)) *
        (Real.sinh (tangentNorm p v) / tangentNorm p v) = 1 := by
      field_simp [hn.ne', hs.ne']
    rw [hc, one_smul]

/-- The Riemannian exponential equivalence
`Hyperboloid.tangent p.toHyperboloid ≃ PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` with
  inverse `log p`. -/
@[expose] noncomputable def expEquiv (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :
    Hyperboloid.tangent p.toHyperboloid ≃ PaperLib.Geometry.Hyperbolic.HyperboloidSpace E where
  toFun := exp p
  invFun := log p
  left_inv := log_exp p
  right_inv := exp_log p

@[simp, grind =]
theorem expEquiv_apply (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    expEquiv p v = exp p v := rfl

@[simp, grind =]
theorem expEquiv_symm_apply (p q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :
    (expEquiv p).symm q = log p q := rfl

/-- Explicit coordinate formula for `exp origin v` at
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin`. -/
theorem val_exp_origin
    (v : Hyperboloid.tangent
      (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin :
        PaperLib.Geometry.Hyperbolic.HyperboloidSpace E).toHyperboloid) :
    ((exp PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin v).toHyperboloid : ℝ × E) =
      (Real.cosh ‖(v : ℝ × E).2‖,
        (Real.sinh ‖(v : ℝ × E).2‖ / ‖(v : ℝ × E).2‖) • (v : ℝ × E).2) := by
  have hfst : (v : ℝ × E).1 = 0 := by
    have h := (Hyperboloid.mem_tangent
      (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin :
        PaperLib.Geometry.Hyperbolic.HyperboloidSpace E).toHyperboloid v.val).mp v.property
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin] at h; simpa using h.symm
  have hnorm : tangentNorm PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin v = ‖(v : ℝ ×
    E).2‖ := by
    rw [tangentNorm_def, lorentzForm_apply, hfst, real_inner_self_eq_norm_sq]
    simp [Real.sqrt_sq (norm_nonneg _)]
  by_cases hv : v = 0
  · subst hv; simp
  · rw [val_exp_of_ne PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin hv, hnorm,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin]
    apply Prod.ext
    · simp [hfst]
    · simp

/-- Explicit coordinate formula for `log origin q` at
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin`. -/
theorem val_log_origin (q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :
    ((log PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin q :
        Hyperboloid.tangent
          (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin :
            PaperLib.Geometry.Hyperbolic.HyperboloidSpace E).toHyperboloid) :
        ℝ × E) =
      (0, (Real.arcosh (q.toHyperboloid : ℝ × E).1 / ‖(q.toHyperboloid : ℝ × E).2‖) •
        (q.toHyperboloid : ℝ × E).2) := by
  by_cases hq : q = PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin
  · subst hq
    apply Prod.ext <;> simp
  · have hs : Real.sinh (dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin q) =
        ‖(q.toHyperboloid : ℝ × E).2‖ := by
      have hsq : Real.sinh (dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin q) ^ 2 =
          ‖(q.toHyperboloid : ℝ × E).2‖ ^ 2 := by
        have h := Real.cosh_sq_sub_sinh_sq (dist
          PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin q)
        rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist_origin_left] at h
        linarith [q.time_sq]
      exact (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr dist_nonneg) (norm_nonneg _)).mp hsq
    rw [val_log_of_ne hq, hs, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.dist_origin_left,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin, lorentzForm_apply]
    apply Prod.ext
    · simp [mul_comm]
    · simp

end ExpLog

end PaperLib.HyperboloidSpace

/-! ### Arbitrary-radius `r > 0` (curvature `-1 / r ^ 2`) Lorentz hyperboloid -/

namespace PaperLib

section Scaled

/-- The upper sheet of the **radius-`r` Lorentz hyperboloid**
`{(t, x) ∈ ℝ × E | t > 0, t² - ‖x‖² = r²}`, modeling hyperbolic space of curvature `-1 / r²`. -/
@[expose] def ScaledHyperboloid (E : Type*) [NormedAddCommGroup E] (r : ℝ) : Set (ℝ × E) :=
  {v | 0 < v.1 ∧ minkowskiNormSq v = r ^ 2}

/-- Definitional unfolding of `PaperLib.ScaledHyperboloid`. -/
lemma scaledHyperboloid_def (E : Type*) [NormedAddCommGroup E] (r : ℝ) :
    ScaledHyperboloid E r = {v | 0 < v.1 ∧ minkowskiNormSq v = r ^ 2} := rfl

variable {E : Type*} [NormedAddCommGroup E]

@[simp, grind =]
lemma mem_scaledHyperboloid {r : ℝ} {v : ℝ × E} :
    v ∈ ScaledHyperboloid E r ↔ 0 < v.1 ∧ minkowskiNormSq v = r ^ 2 :=
  Iff.rfl

namespace ScaledHyperboloid

/-- The time coordinate of every point on `PaperLib.ScaledHyperboloid E r` is strictly positive. -/
theorem time_pos {r : ℝ} (x : ScaledHyperboloid E r) : 0 < (x : ℝ × E).1 :=
  x.property.1

/-- The canonical timelike basepoint `(r, 0)` of `PaperLib.ScaledHyperboloid E r` for `0 < r`. -/
@[expose] def origin {r : ℝ} (hr : 0 < r) : ScaledHyperboloid E r :=
  ⟨(r, 0), hr, by simp [minkowskiNormSq_def]⟩

@[simp, grind =]
lemma val_origin {r : ℝ} (hr : 0 < r) :
    ((origin hr : ScaledHyperboloid E r) : ℝ × E) = (r, 0) := rfl

/-- Whenever `E` is a nontrivial real normed space, `PaperLib.ScaledHyperboloid E r` contains at
least two distinct points. -/
instance instNontrivial [NormedSpace ℝ E] [Nontrivial E] {r : ℝ} :
    Nontrivial (ScaledHyperboloid E r) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  by_cases hr : r = 0
  · subst hr
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨⟨(‖v‖, v), hvpos, by simp [minkowskiNormSq_def]⟩,
      ⟨(‖(2 : ℝ) • v‖, (2 : ℝ) • v), by simpa [norm_smul] using hvpos,
        by simp [minkowskiNormSq_def]⟩, fun h ↦ ?_⟩
    have hfst := congrArg (fun z : ScaledHyperboloid E 0 ↦ (z : ℝ × E).1) h
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_two' ℝ)] at hfst
    linarith
  · have hpos1 : 0 < |r| := abs_pos.mpr hr
    have hpos2 : 0 < r ^ 2 + ‖v‖ ^ 2 := by positivity
    refine ⟨⟨(|r|, 0), hpos1, by simp [minkowskiNormSq_def, sq_abs]⟩,
      ⟨(Real.sqrt (r ^ 2 + ‖v‖ ^ 2), v), Real.sqrt_pos.mpr hpos2,
        by simp [minkowskiNormSq_def, Real.sq_sqrt hpos2.le]⟩, fun h ↦ ?_⟩
    have hsnd := congrArg (fun z : ScaledHyperboloid E r ↦ (z : ℝ × E).2) h
    exact hv hsnd.symm

end ScaledHyperboloid

end Scaled

namespace ScaledHyperboloid

section ScaledMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On `PaperLib.ScaledHyperboloid E r`, the position vector has Lorentz square `-r ^ 2`. -/
@[grind =]
theorem lorentzForm_self_eq {r : ℝ} (x : ScaledHyperboloid E r) :
    lorentzForm (x : ℝ × E) x = -r ^ 2 := by
  rw [lorentzForm_self, (mem_scaledHyperboloid.mp x.property).2]

/-- Scaling bijection `x ↦ r⁻¹ • x` from `PaperLib.ScaledHyperboloid E r` to
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` for `0 < r`. -/
@[expose] noncomputable def toUnit {r : ℝ} (hr : 0 < r) :
    ScaledHyperboloid E r ≃ PaperLib.Geometry.Hyperbolic.HyperboloidSpace E where
  toFun x := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid ⟨r⁻¹ • (x : ℝ × E), by
    rw [mem_hyperboloid]
    refine ⟨by simpa [Prod.smul_fst] using mul_pos (inv_pos.mpr hr) (time_pos x), ?_⟩
    rw [minkowskiNormSq_smul, (mem_scaledHyperboloid.mp x.property).2, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]⟩
  invFun p := ⟨r • (p.toHyperboloid : ℝ × E), by
    rw [mem_scaledHyperboloid]
    refine ⟨by simpa [Prod.smul_fst] using mul_pos hr p.time_pos, ?_⟩
    rw [minkowskiNormSq_smul, p.minkowskiNormSq_eq_one, mul_one]⟩
  left_inv x := Subtype.ext (by simp [hr.ne'])
  right_inv p := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext (by simp [hr.ne'])

@[simp, grind =]
theorem val_toUnit {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) :
    ((toUnit hr x).toHyperboloid : ℝ × E) = r⁻¹ • (x : ℝ × E) := rfl

@[simp, grind =]
theorem val_toUnit_symm {r : ℝ} (hr : 0 < r) (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :
    ((toUnit hr).symm p : ℝ × E) = r • (p.toHyperboloid : ℝ × E) := rfl

@[simp, grind =]
theorem toUnit_origin {r : ℝ} (hr : 0 < r) :
    toUnit hr (origin hr : ScaledHyperboloid E r) =
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin := by
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [val_toUnit, val_origin, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin]
  ext <;> simp [hr.ne']

@[simp, grind =]
theorem toUnit_symm_origin {r : ℝ} (hr : 0 < r) :
    (toUnit hr).symm (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin :
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) =
      origin hr := by
  apply Subtype.ext
  rw [val_toUnit_symm, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin, val_origin]
  ext <;> simp

/-- Intrinsic curvature-`-1 / r ^ 2` Lorentzian distance
`r * Real.arcosh (-lorentzForm x y / r ^ 2)` on `PaperLib.ScaledHyperboloid E r`. -/
@[expose] noncomputable def lorentzDist (r : ℝ) (x y : ScaledHyperboloid E r) : ℝ :=
  r * Real.arcosh (-lorentzForm (x : ℝ × E) y / r ^ 2)

/-- Definitional unfolding of `PaperLib.ScaledHyperboloid.lorentzDist`. -/
lemma lorentzDist_def (r : ℝ) (x y : ScaledHyperboloid E r) :
    lorentzDist r x y = r * Real.arcosh (-lorentzForm (x : ℝ × E) y / r ^ 2) := rfl

/-- For `0 < r`, `lorentzDist r x y` equals `r * dist (toUnit hr x) (toUnit hr y)`. -/
theorem lorentzDist_eq_mul_dist_toUnit {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    lorentzDist r x y = r * dist (toUnit hr x) (toUnit hr y) := by
  rw [lorentzDist_def, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.dist_eq,
    Hyperboloid.hyperboloidDist_def,
    val_toUnit, val_toUnit]
  simp only [map_smul, smul_apply, smul_eq_mul]
  congr 2
  field_simp [hr.ne']

@[simp, grind =]
theorem lorentzDist_self (r : ℝ) (x : ScaledHyperboloid E r) : lorentzDist r x x = 0 := by
  by_cases hr : r = 0
  · subst hr; simp [lorentzDist_def]
  · rw [lorentzDist_def, lorentzForm_self_eq, neg_neg, div_self (pow_ne_zero 2 hr),
      Real.arcosh_zero, mul_zero]

/-- Nonnegativity of `PaperLib.ScaledHyperboloid.lorentzDist` for `0 ≤ r`. -/
theorem lorentzDist_nonneg {r : ℝ} (hr : 0 ≤ r) (x y : ScaledHyperboloid E r) :
    0 ≤ lorentzDist r x y := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [lorentzDist_def]
  · rw [lorentzDist_eq_mul_dist_toUnit hpos]
    exact mul_nonneg hpos.le dist_nonneg

/-- Symmetry of `PaperLib.ScaledHyperboloid.lorentzDist`. -/
theorem lorentzDist_comm (r : ℝ) (x y : ScaledHyperboloid E r) :
    lorentzDist r x y = lorentzDist r y x := by
  rw [lorentzDist_def, lorentzDist_def, lorentzForm_comm]

/-- Triangle inequality for `PaperLib.ScaledHyperboloid.lorentzDist` when `0 ≤ r`. -/
theorem lorentzDist_triangle {r : ℝ} (hr : 0 ≤ r) (x y z : ScaledHyperboloid E r) :
    lorentzDist r x z ≤ lorentzDist r x y + lorentzDist r y z := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [lorentzDist_def]
  · rw [lorentzDist_eq_mul_dist_toUnit hpos, lorentzDist_eq_mul_dist_toUnit hpos,
      lorentzDist_eq_mul_dist_toUnit hpos, ← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hpos.le

/-- For `0 < r`, `lorentzDist r x y = 0` if and only if `x = y`. -/
@[simp]
theorem lorentzDist_eq_zero_iff {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    lorentzDist r x y = 0 ↔ x = y := by
  rw [lorentzDist_eq_mul_dist_toUnit hr, mul_eq_zero, or_iff_right hr.ne', dist_eq_zero,
    Equiv.apply_eq_iff_eq]

/-- Hyperbolic cosine of `lorentzDist r x y / r` recovers `-lorentzForm x y / r ^ 2`. -/
theorem cosh_lorentzDist_div {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    Real.cosh (lorentzDist r x y / r) = -lorentzForm (x : ℝ × E) y / r ^ 2 := by
  rw [lorentzDist_eq_mul_dist_toUnit hr, mul_div_cancel_left₀ _ hr.ne',
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist, val_toUnit, val_toUnit]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [hr.ne']

/-- Reversed Lorentzian Cauchy–Schwarz inequality on `PaperLib.ScaledHyperboloid E r`:
`lorentzForm x y ≤ -r ^ 2` for `0 < r`. -/
theorem lorentzForm_le_neg_sq {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    lorentzForm (x : ℝ × E) y ≤ -r ^ 2 := by
  have h1 : 1 ≤ Real.cosh (lorentzDist r x y / r) := Real.one_le_cosh _
  rw [cosh_lorentzDist_div hr, one_le_div (sq_pos_of_pos hr)] at h1
  linarith

/-- The tangent hyperplane `(lorentzForm x).ker` at `x : ScaledHyperboloid E r`. -/
@[expose] noncomputable def tangent {r : ℝ} (x : ScaledHyperboloid E r) : Submodule ℝ (ℝ × E) :=
  (lorentzForm (x : ℝ × E)).ker

/-- A tangent vector at `x` is Lorentz-orthogonal to `x`. -/
theorem lorentzForm_eq_zero_of_mem_tangent {r : ℝ} {x : ScaledHyperboloid E r} {v : ℝ × E}
    (hv : v ∈ tangent x) : lorentzForm (x : ℝ × E) v = 0 :=
  (LinearMap.mem_ker).mp hv

@[simp, grind =]
theorem mem_tangent {r : ℝ} (x : ScaledHyperboloid E r) (v : ℝ × E) :
    v ∈ tangent x ↔ ⟪(x : ℝ × E).2, v.2⟫_ℝ = (x : ℝ × E).1 * v.1 := by
  simp [tangent, sub_eq_zero]

/-- The intrinsic Riemannian norm `√(lorentzForm v v)` of a tangent vector
`v : ScaledHyperboloid.tangent x`. -/
@[expose] noncomputable def tangentNorm {r : ℝ} (x : ScaledHyperboloid E r) (v : tangent x) : ℝ :=
  Real.sqrt (lorentzForm (v : ℝ × E) v)

/-- Definitional unfolding of `PaperLib.ScaledHyperboloid.tangentNorm`. -/
lemma tangentNorm_def {r : ℝ} (x : ScaledHyperboloid E r) (v : tangent x) :
    tangentNorm x v = Real.sqrt (lorentzForm (v : ℝ × E) v) := rfl

/-- Nonnegativity of `PaperLib.ScaledHyperboloid.tangentNorm`. -/
theorem tangentNorm_nonneg {r : ℝ} (x : ScaledHyperboloid E r) (v : tangent x) :
    0 ≤ tangentNorm x v :=
  Real.sqrt_nonneg _

private noncomputable def tangentToUnit {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) :
    tangent x ≃ₗ[ℝ] Hyperboloid.tangent (toUnit hr x).toHyperboloid where
  toFun v := ⟨r⁻¹ • (v : ℝ × E), by
    have hzero : lorentzForm ((toUnit hr x).toHyperboloid : ℝ × E) (r⁻¹ • (v : ℝ × E)) = 0 := by
      rw [val_toUnit]
      simp only [map_smul, smul_apply, smul_eq_mul, lorentzForm_eq_zero_of_mem_tangent v.property,
        mul_zero]
    rw [Hyperboloid.mem_tangent]
    rw [lorentzForm_apply, sub_eq_zero] at hzero
    exact hzero⟩
  invFun w := ⟨r • (w : ℝ × E), by
    rw [tangent, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hw := Hyperboloid.lorentzForm_eq_zero_of_mem_tangent (toUnit hr x).toHyperboloid w.property
    rw [val_toUnit, map_smul, smul_apply, smul_eq_mul] at hw
    have hw0 : lorentzForm (x : ℝ × E) (w : ℝ × E) = 0 := by
      rcases mul_eq_zero.mp hw with hinv | h0
      · exact absurd (inv_eq_zero.mp hinv) hr.ne'
      · exact h0
    rw [map_smul, smul_eq_mul, hw0, mul_zero]⟩
  left_inv v := Subtype.ext (by simp [hr.ne'])
  right_inv w := Subtype.ext (by simp [hr.ne'])
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (smul_comm _ _ _)

private lemma coe_tangentToUnit {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r)
    (v : tangent x) :
    ((tangentToUnit hr x v : Hyperboloid.tangent (toUnit hr x).toHyperboloid) : ℝ × E) =
      r⁻¹ • (v : ℝ × E) := rfl

private lemma coe_tangentToUnit_symm {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r)
    (w : Hyperboloid.tangent (toUnit hr x).toHyperboloid) :
    ((tangentToUnit hr x).symm w : ℝ × E) = r • (w : ℝ × E) := rfl

private lemma tangentNorm_tangentToUnit {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r)
    (v : tangent x) :
    HyperboloidSpace.tangentNorm (toUnit hr x) (tangentToUnit hr x v) = tangentNorm x v / r := by
  rw [HyperboloidSpace.tangentNorm_def, tangentNorm_def, coe_tangentToUnit]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg r⁻¹),
    Real.sqrt_sq (inv_nonneg.mpr hr.le), inv_mul_eq_div]

/-- Squared Lorentzian tangent norm on `PaperLib.ScaledHyperboloid E r` equals `lorentzForm v v`
when `0 < r`. -/
theorem tangentNorm_sq {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) (v : tangent x) :
    tangentNorm x v ^ 2 = lorentzForm (v : ℝ × E) v := by
  have hnonneg : 0 ≤ lorentzForm (v : ℝ × E) v := by
    have h1 := Hyperboloid.lorentzForm_tangent_nonneg (toUnit hr x).toHyperboloid
      (tangentToUnit hr x v)
    rw [coe_tangentToUnit] at h1
    simp only [map_smul, smul_apply, smul_eq_mul] at h1
    rw [← mul_assoc] at h1
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  rw [tangentNorm_def, Real.sq_sqrt hnonneg]

/-- On `PaperLib.ScaledHyperboloid E r` with `0 < r`, the tangent norm vanishes if and only if
the tangent vector is zero. -/
theorem tangentNorm_eq_zero_iff {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r)
    (v : tangent x) :
    tangentNorm x v = 0 ↔ v = 0 := by
  have h :
      tangentNorm x v = r * HyperboloidSpace.tangentNorm (toUnit hr x) (tangentToUnit hr x v) := by
    rw [tangentNorm_tangentToUnit, mul_div_cancel₀ _ hr.ne']
  rw [h, mul_eq_zero, or_iff_right hr.ne', HyperboloidSpace.tangentNorm_eq_zero_iff,
    map_eq_zero_iff _ (tangentToUnit hr x).injective]

@[simp, grind =]
theorem tangentNorm_zero {r : ℝ} (x : ScaledHyperboloid E r) : tangentNorm x 0 = 0 := by
  simp [tangentNorm_def]

/-- Positive homogeneity of `PaperLib.ScaledHyperboloid.tangentNorm` under scalar
multiplication. -/
theorem tangentNorm_smul {r : ℝ} (x : ScaledHyperboloid E r) (c : ℝ) (v : tangent x) :
    tangentNorm x (c • v) = |c| * tangentNorm x v := by
  rw [tangentNorm_def, tangentNorm_def, Submodule.coe_smul_of_tower]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Symmetry of `PaperLib.ScaledHyperboloid.tangentNorm` under negation. -/
theorem tangentNorm_neg {r : ℝ} (x : ScaledHyperboloid E r) (v : tangent x) :
    tangentNorm x (-v) = tangentNorm x v := by
  rw [← neg_one_smul ℝ v, tangentNorm_smul, abs_neg, abs_one, one_mul]

/-- The **scaled hyperboloid exponential map** at radius `r > 0` (curvature `-1 / r ^ 2`),
transferred from `PaperLib.HyperboloidSpace.exp` via `PaperLib.ScaledHyperboloid.toUnit`. -/
noncomputable def exp {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) (v : tangent x) :
    ScaledHyperboloid E r :=
  (toUnit hr).symm (HyperboloidSpace.exp (toUnit hr x) (tangentToUnit hr x v))

/-- Definitional unfolding of `PaperLib.ScaledHyperboloid.exp`. -/
lemma exp_def {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) (v : tangent x) :
    exp hr x v =
      (toUnit hr).symm
        (HyperboloidSpace.exp (toUnit hr x)
          ⟨r⁻¹ • (v : ℝ × E), by
            have hzero :
                lorentzForm ((toUnit hr x).toHyperboloid : ℝ × E) (r⁻¹ • (v : ℝ × E)) = 0 := by
              rw [val_toUnit]
              simp only [map_smul, smul_apply, smul_eq_mul,
                lorentzForm_eq_zero_of_mem_tangent v.property, mul_zero]
            rw [Hyperboloid.mem_tangent]
            rw [lorentzForm_apply, sub_eq_zero] at hzero
            exact hzero⟩) := by
  rw [exp]; rfl

/-- The **scaled hyperboloid logarithmic map** at radius `r > 0` (curvature `-1 / r ^ 2`),
transferred from `PaperLib.HyperboloidSpace.log` via `PaperLib.ScaledHyperboloid.toUnit`. -/
noncomputable def log {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) : tangent x :=
  (tangentToUnit hr x).symm (HyperboloidSpace.log (toUnit hr x) (toUnit hr y))

/-- Definitional unfolding of `PaperLib.ScaledHyperboloid.log`. -/
lemma log_def {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    log hr x y =
      ⟨r • (HyperboloidSpace.log (toUnit hr x) (toUnit hr y) : ℝ × E), by
        rw [tangent, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        have hw := Hyperboloid.lorentzForm_eq_zero_of_mem_tangent (toUnit hr x).toHyperboloid
          (HyperboloidSpace.log (toUnit hr x) (toUnit hr y)).property
        rw [val_toUnit, map_smul, smul_apply, smul_eq_mul] at hw
        have hw0 :
            lorentzForm (x : ℝ × E)
              (HyperboloidSpace.log (toUnit hr x) (toUnit hr y) : ℝ × E) = 0 := by
          rcases mul_eq_zero.mp hw with hinv | h0
          · exact absurd (inv_eq_zero.mp hinv) hr.ne'
          · exact h0
        rw [map_smul, smul_eq_mul, hw0, mul_zero]⟩ := by
  rw [log]; rfl

@[simp, grind =]
theorem exp_zero {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) : exp hr x 0 = x := by
  simp [exp]

@[simp, grind =]
theorem log_self {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) : log hr x x = 0 := by
  simp [log]

/-- Closed-form ambient formula for `PaperLib.ScaledHyperboloid.exp` at a nonzero tangent vector. -/
theorem val_exp_of_ne {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) {v : tangent x}
    (hv : v ≠ 0) :
    (exp hr x v : ℝ × E) =
      Real.cosh (tangentNorm x v / r) • (x : ℝ × E) +
        (r * Real.sinh (tangentNorm x v / r) / tangentNorm x v) • (v : ℝ × E) := by
  have hv1 : tangentToUnit hr x v ≠ 0 := by
    intro h
    exact hv ((map_eq_zero_iff _ (tangentToUnit hr x).injective).mp h)
  have hnorm : tangentNorm x v ≠ 0 := mt (tangentNorm_eq_zero_iff hr x v).mp hv
  rw [exp, val_toUnit_symm, HyperboloidSpace.val_exp_of_ne _ hv1, tangentNorm_tangentToUnit,
    val_toUnit, coe_tangentToUnit, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1; field_simp [hr.ne']
  · congr 1; field_simp [hr.ne', hnorm]

/-- Closed-form ambient formula for `PaperLib.ScaledHyperboloid.log` at distinct points `y ≠ x`. -/
theorem val_log_of_ne {r : ℝ} (hr : 0 < r) {x y : ScaledHyperboloid E r} (hy : y ≠ x) :
    (log hr x y : ℝ × E) =
      (lorentzDist r x y /
          Real.sqrt (lorentzForm
            ((y : ℝ × E) + (lorentzForm (x : ℝ × E) y / r ^ 2) • (x : ℝ × E))
            ((y : ℝ × E) + (lorentzForm (x : ℝ × E) y / r ^ 2) • (x : ℝ × E)))) •
        ((y : ℝ × E) + (lorentzForm (x : ℝ × E) y / r ^ 2) • (x : ℝ × E)) := by
  have hy1 : toUnit hr y ≠ toUnit hr x := fun h ↦ hy ((toUnit hr).injective h)
  let Q : ℝ × E := (y : ℝ × E) + (lorentzForm (x : ℝ × E) y / r ^ 2) • (x : ℝ × E)
  have hproj : (y : ℝ × E) + (lorentzForm (x : ℝ × E) y / r ^ 2) • (x : ℝ × E) = Q := rfl
  have hunit_proj :
      ((toUnit hr y).toHyperboloid : ℝ × E) +
          lorentzForm ((toUnit hr x).toHyperboloid : ℝ × E) (toUnit hr y).toHyperboloid •
            ((toUnit hr x).toHyperboloid : ℝ × E) =
        r⁻¹ • Q := by
    rw [val_toUnit, val_toUnit]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [smul_smul, smul_add, smul_smul]
    congr 1
    congr 1
    field_simp [hr.ne']
  have hsinh_eq : Real.sinh (dist (toUnit hr x) (toUnit hr y)) =
      r⁻¹ * Real.sqrt (lorentzForm Q Q) := by
    rw [← HyperboloidSpace.tangentNorm_tangentProjection, HyperboloidSpace.tangentNorm_def,
      Hyperboloid.coe_tangentProjection, hunit_proj]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg r⁻¹), Real.sqrt_sq (inv_nonneg.mpr hr.le)]
  have hdist : dist (toUnit hr x) (toUnit hr y) = lorentzDist r x y / r := by
    rw [lorentzDist_eq_mul_dist_toUnit hr, mul_div_cancel_left₀ _ hr.ne']
  rw [log, coe_tangentToUnit_symm, HyperboloidSpace.val_log_of_ne hy1, hunit_proj, hsinh_eq,
    hdist, smul_smul, smul_smul, hproj]
  congr 1
  field_simp [hr.ne']

@[simp, grind =]
theorem exp_log {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    exp hr x (log hr x y) = y := by
  simp [exp, log]

@[simp, grind =]
theorem log_exp {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) (v : tangent x) :
    log hr x (exp hr x v) = v := by
  simp [exp, log]

/-- Distance from `x` to `exp hr x v` on `PaperLib.ScaledHyperboloid E r` equals
`tangentNorm x v`. -/
@[simp, grind =]
theorem lorentzDist_exp {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) (v : tangent x) :
    lorentzDist r x (exp hr x v) = tangentNorm x v := by
  rw [exp, lorentzDist_eq_mul_dist_toUnit hr, Equiv.apply_symm_apply,
    HyperboloidSpace.dist_self_exp, tangentNorm_tangentToUnit, mul_div_cancel₀ _ hr.ne']

/-- Tangent norm of `log hr x y` on `PaperLib.ScaledHyperboloid E r` equals `lorentzDist r x y`. -/
@[simp, grind =]
theorem tangentNorm_log {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    tangentNorm x (log hr x y) = lorentzDist r x y := by
  rw [← lorentzDist_exp hr x (log hr x y), exp_log]

/-- The scaled Riemannian exponential equivalence `tangent x ≃ ScaledHyperboloid E r` with inverse
`log hr x`. -/
@[expose] noncomputable def expEquiv {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) :
    tangent x ≃ ScaledHyperboloid E r where
  toFun := exp hr x
  invFun := log hr x
  left_inv := log_exp hr x
  right_inv := exp_log hr x

@[simp, grind =]
theorem expEquiv_apply {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) (v : tangent x) :
    expEquiv hr x v = exp hr x v := rfl

@[simp, grind =]
theorem expEquiv_symm_apply {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    (expEquiv hr x).symm y = log hr x y := rfl

-- Explicit witness on `E = ℝ` at radius `r = 2` exhibiting two distinct points on
-- `PaperLib.ScaledHyperboloid ℝ 2` and verifying `lorentzDist`, `tangentNorm`, `exp`, and `log`.
example :
    ∃ (hr : (0 : ℝ) < 2) (x₀ x₁ : ScaledHyperboloid ℝ 2) (v : tangent x₀),
      x₀ ≠ x₁ ∧ lorentzDist 2 x₀ x₁ = 2 ∧ tangentNorm x₀ v = 2 ∧
        exp hr x₀ v = x₁ ∧ log hr x₀ x₁ = v := by
  have hr : (0 : ℝ) < 2 := by norm_num
  let x₀ : ScaledHyperboloid ℝ 2 := origin hr
  have hx₁_mem : (2 * Real.cosh 1, 2 * Real.sinh 1) ∈ ScaledHyperboloid ℝ 2 := by
    rw [mem_scaledHyperboloid, minkowskiNormSq_def]
    refine ⟨mul_pos hr (Real.cosh_pos 1), ?_⟩
    rw [Real.norm_eq_abs, sq_abs]
    linear_combination 4 * Real.cosh_sq_sub_sinh_sq 1
  let x₁ : ScaledHyperboloid ℝ 2 := ⟨(2 * Real.cosh 1, 2 * Real.sinh 1), hx₁_mem⟩
  have hv_mem : ((0 : ℝ), (2 : ℝ)) ∈ tangent x₀ := by
    rw [mem_tangent, val_origin]; simp
  let v : tangent x₀ := ⟨(0, 2), hv_mem⟩
  have hne : x₀ ≠ x₁ := by
    intro h
    have hfst := congrArg (fun z : ScaledHyperboloid ℝ 2 ↦ (z : ℝ × ℝ).1) h
    have hcosh : (1 : ℝ) < Real.cosh 1 := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hexp2 : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
      rw [Real.cosh_eq]
      linarith
    simp only [x₀, x₁, val_origin] at hfst
    linarith
  have hdist : lorentzDist 2 x₀ x₁ = 2 := by
    rw [lorentzDist_def]
    have hl : lorentzForm (x₀ : ℝ × ℝ) x₁ = -4 * Real.cosh 1 := by
      simp [x₀, x₁, lorentzForm_apply]; ring
    rw [hl]
    have hdiv : -(-4 * Real.cosh 1) / (2 : ℝ) ^ 2 = Real.cosh 1 := by ring
    rw [hdiv, Real.arcosh_cosh (by positivity), mul_one]
  have htn : tangentNorm x₀ v = 2 := by
    rw [tangentNorm_def, lorentzForm_apply]
    simp [v]
  have hexp : exp hr x₀ v = x₁ := by
    have hv0 : v ≠ 0 := by
      intro h
      have hsnd := congrArg (fun w : tangent x₀ ↦ (w : ℝ × ℝ).2) h
      norm_num [v] at hsnd
    apply Subtype.ext
    rw [val_exp_of_ne hr x₀ hv0, htn, div_self hr.ne']
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, x₀, x₁, val_origin, v, mul_zero,
        add_zero]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, x₀, x₁, val_origin, v, mul_zero,
        zero_add]
      ring
  have hlog : log hr x₀ x₁ = v := by
    rw [← hexp, log_exp]
  exact ⟨hr, x₀, x₁, v, hne, hdist, htn, hexp, hlog⟩

end ScaledMetric

end ScaledHyperboloid

end PaperLib
