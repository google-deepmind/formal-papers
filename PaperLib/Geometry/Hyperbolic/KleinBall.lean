module

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicModels
public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon

/-!
# Hyperboloid Geodesics, the Beltrami–Klein Ball, and De Sitter Polarity

Metric geometry of the Lorentzian hyperboloid model `PaperLib.Geometry.Hyperbolic.HyperboloidSpace
  E`, the projective
Beltrami–Klein ball model `PaperLib.Geometry.Hyperbolic.KleinBall E`, the stereographic bridge to
`Metric.PoincareBall E`, and de Sitter hyperplane polarity and orthogonal projection over any real
inner product space `E`.

## Main declarations

- `PaperLib.Geometry.Hyperbolic.HyperboloidSpace`,
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.instMetricSpace`,
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry`,
    `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.geodesicLine`,
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.isIsometricLine_geodesicLine`,
    `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.midpoint`,
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.dist_midpoint_left`,
    `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.dist_midpoint_right`:
  hyperboloid metric space, unit-speed geodesic lines, and intrinsic metric midpoints.
- `PaperLib.Geometry.Hyperbolic.KleinBall`,
  `PaperLib.Geometry.Hyperbolic.KleinBall.instMetricSpace`, `TauCeti.hyperboloidToKlein`,
  `PaperLib.Geometry.Hyperbolic.KleinBall.radialLine`,
    `PaperLib.Geometry.Hyperbolic.KleinBall.isIsometricLine_radialLine`,
  `TauCeti.hyperboloidToPoincare`, `TauCeti.dist_hyperboloidToPoincare`,
  `TauCeti.poincareToKlein`, `TauCeti.dist_poincareToKlein`,
  `TauCeti.isDeltaHyperbolic_hyperboloidSpace`, `TauCeti.isDeltaHyperbolic_kleinBall`:
  Beltrami–Klein metric space, gnomonic isometry, stereographic distance doubling, and
  `(log 8)`-Gromov hyperbolicity.
- `PaperLib.Geometry.Hyperbolic.Hyperboloid.geodesicProj`,
  `TauCeti.Hyperboloid.sinh_hyperboloidDist_geodesicProj`,
  `PaperLib.Geometry.Hyperbolic.Hyperboloid.hyperboloidDist_geodesicProj`,
  `PaperLib.Geometry.Hyperbolic.Hyperboloid.hyperboloidDist_geodesicProj_le`,
  `TauCeti.Hyperboloid.hyperboloidDist_eq_hyperboloidDist_geodesicProj_iff`,
  `TauCeti.Hyperboloid.AreIntersectingPolar`, `TauCeti.Hyperboloid.AreAsymptoticPolar`,
  `TauCeti.Hyperboloid.AreUltraparallelPolar`, `TauCeti.Hyperboloid.polar_trichotomy`:
  orthogonal Lorentzian projection, unique foot minimization, polarity trichotomy, and witnesses.

## References

* Sarang Patil, Zeyong Zhang, Yiran Huang, Tengfei Ma, Mengjia Xu, *Hyperbolic Large Language
  Models*, arXiv:2509.05757 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped InnerProductSpace

namespace PaperLib.Geometry.Hyperbolic

open TauCeti

/-! ### The hyperboloid metric space, unit-speed geodesics, and intrinsic midpoints -/

/-- The upper unit hyperboloid as a standalone carrier for the Lorentzian hyperbolic metric. -/
@[expose] def HyperboloidSpace (E : Type*) [NormedAddCommGroup E] : Type _ := hyperboloid E

namespace HyperboloidSpace

section Basic
variable {E : Type*} [NormedAddCommGroup E]
/-- Reinterpret a point of `TauCeti.hyperboloid E` in
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
@[expose] def ofHyperboloid : hyperboloid E ≃ HyperboloidSpace E := Equiv.refl _

/-- Reinterpret a point of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` in
  `TauCeti.hyperboloid E`. -/
@[expose] def toHyperboloid : HyperboloidSpace E ≃ hyperboloid E := Equiv.refl _

lemma ofHyperboloid_def : (ofHyperboloid : hyperboloid E ≃ HyperboloidSpace E) = Equiv.refl _ := rfl

lemma toHyperboloid_def : (toHyperboloid : HyperboloidSpace E ≃ hyperboloid E) = Equiv.refl _ := rfl

@[simp, grind =] lemma toHyperboloid_ofHyperboloid (p : hyperboloid E) :
    toHyperboloid (ofHyperboloid p) = p := rfl

@[simp, grind =] lemma ofHyperboloid_toHyperboloid (p : HyperboloidSpace E) :
    ofHyperboloid (toHyperboloid p) = p := rfl

@[simp] lemma toHyperboloid_symm : (toHyperboloid (E := E)).symm = ofHyperboloid := rfl

@[simp] lemma ofHyperboloid_symm : (ofHyperboloid (E := E)).symm = toHyperboloid := rfl

@[grind =] lemma val_toHyperboloid_ofHyperboloid (p : hyperboloid E) :
    (toHyperboloid (ofHyperboloid p) : ℝ × E) = (p : ℝ × E) := rfl

@[ext] theorem ext {p q : HyperboloidSpace E}
    (h : (p.toHyperboloid : ℝ × E) = (q.toHyperboloid : ℝ × E)) : p = q :=
  toHyperboloid.injective (Subtype.ext h)

private lemma origin_mem_hyperboloid : ((1 : ℝ), (0 : E)) ∈ hyperboloid E := by
  rw [mem_hyperboloid, minkowskiNormSq_def]; simp

/-- The canonical timelike basepoint `(1, 0)` of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace
  E`. -/
def origin : HyperboloidSpace E := ofHyperboloid ⟨(1, 0), origin_mem_hyperboloid⟩

@[simp, grind =] lemma val_origin :
    ((origin : HyperboloidSpace E).toHyperboloid : ℝ × E) = (1, 0) := by
  simp [origin]

@[grind =] lemma fst_origin :
    ((origin : HyperboloidSpace E).toHyperboloid : ℝ × E).1 = 1 := by rw [val_origin]

@[grind =] lemma snd_origin :
    ((origin : HyperboloidSpace E).toHyperboloid : ℝ × E).2 = 0 := by rw [val_origin]

/-- The time coordinate of every point of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is
  strictly positive. -/
theorem time_pos (p : HyperboloidSpace E) : 0 < (p.toHyperboloid : ℝ × E).1 :=
  Hyperboloid.time_pos p.toHyperboloid

/-- The hyperboloid relation `t² = 1 + ‖x‖²` on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`.
-/
theorem time_sq (p : HyperboloidSpace E) :
    (p.toHyperboloid : ℝ × E).1 ^ 2 = 1 + ‖(p.toHyperboloid : ℝ × E).2‖ ^ 2 :=
  Hyperboloid.time_sq p.toHyperboloid

/-- Every point of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` has unit Minkowski square
  norm. -/
@[simp, grind =] theorem minkowskiNormSq_eq_one (p : HyperboloidSpace E) :
    minkowskiNormSq (p.toHyperboloid : ℝ × E) = 1 := (mem_hyperboloid.mp p.toHyperboloid.property).2

/-- Every point of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` lies in the open future light
  cone. -/
theorem mem_futureCone (p : HyperboloidSpace E) : (p.toHyperboloid : ℝ × E) ∈ futureCone E :=
  hyperboloid_subset_futureCone p.toHyperboloid.property

/-- The ambient sum of any two points on the hyperboloid lies in the open future light cone. -/
theorem add_mem_futureCone (p q : HyperboloidSpace E) :
    (p.toHyperboloid : ℝ × E) + (q.toHyperboloid : ℝ × E) ∈ futureCone E := by
  rw [TauCeti.mem_futureCone, Prod.fst_add, Prod.snd_add]
  linarith [TauCeti.mem_futureCone.mp p.mem_futureCone,
    TauCeti.mem_futureCone.mp q.mem_futureCone,
    norm_add_le (p.toHyperboloid : ℝ × E).2 (q.toHyperboloid : ℝ × E).2]

/-- Whenever `E` is nontrivial, `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` contains at
  least two points. -/
instance instNontrivial [Nontrivial E] : Nontrivial (HyperboloidSpace E) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨origin, ofHyperboloid (Hyperboloid.parametrization v), fun h ↦ hv ?_⟩
  simpa using (congrArg (fun q : HyperboloidSpace E ↦ (q.toHyperboloid : ℝ × E).2) h).symm
end Basic

section Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Intrinsic hyperbolic distance `arcosh (-lorentzForm p q)` on
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
noncomputable instance instDist : Dist (HyperboloidSpace E) where
  dist p q := Hyperboloid.hyperboloidDist p.toHyperboloid q.toHyperboloid

@[grind =] theorem dist_eq (p q : HyperboloidSpace E) :
    dist p q = Hyperboloid.hyperboloidDist p.toHyperboloid q.toHyperboloid := rfl

@[simp, grind =] theorem dist_ofHyperboloid (p q : hyperboloid E) :
    dist (ofHyperboloid p) (ofHyperboloid q) = Hyperboloid.hyperboloidDist p q := rfl

/-- The Lorentzian hyperboloid `MetricSpace` structure on
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
noncomputable instance instMetricSpace : MetricSpace (HyperboloidSpace E) where
  dist := dist
  dist_self p := Hyperboloid.hyperboloidDist_self p.toHyperboloid
  dist_comm p q := Hyperboloid.hyperboloidDist_comm p.toHyperboloid q.toHyperboloid
  dist_triangle p r q :=
    Hyperboloid.hyperboloidDist_triangle p.toHyperboloid r.toHyperboloid q.toHyperboloid
  eq_of_dist_eq_zero {p q} h :=
    toHyperboloid.injective ((Hyperboloid.hyperboloidDist_eq_zero_iff _ _).mp h)

/-- On `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`, the position vector has Lorentz square
  `-1`. -/
@[grind =] theorem lorentzForm_self_eq_neg_one (p : HyperboloidSpace E) :
    lorentzForm (p.toHyperboloid : ℝ × E) p.toHyperboloid = -1 :=
  Hyperboloid.lorentzForm_self_eq_neg_one p.toHyperboloid

/-- Hyperbolic cosine of the distance on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
@[simp, grind =] theorem cosh_dist (p q : HyperboloidSpace E) :
    Real.cosh (dist p q) = -lorentzForm (p.toHyperboloid : ℝ × E) q.toHyperboloid :=
  Hyperboloid.cosh_hyperboloidDist p.toHyperboloid q.toHyperboloid

/-- Squared hyperbolic sine of the distance on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
theorem sinh_sq_dist (p q : HyperboloidSpace E) :
    Real.sinh (dist p q) ^ 2 = lorentzForm (p.toHyperboloid : ℝ × E) q.toHyperboloid ^ 2 - 1 :=
  Hyperboloid.sinh_sq_hyperboloidDist p.toHyperboloid q.toHyperboloid

/-- Hyperbolic cosine of the distance from `origin` to `p` equals the time coordinate of `p`. -/
@[grind =] theorem cosh_dist_origin_left (p : HyperboloidSpace E) :
    Real.cosh (dist origin p) = (p.toHyperboloid : ℝ × E).1 := by
  rw [cosh_dist, val_origin, lorentzForm_apply]; simp

/-- Hyperbolic cosine of the distance from `p` to `origin` equals the time coordinate of `p`. -/
@[grind =] theorem cosh_dist_origin_right (p : HyperboloidSpace E) :
    Real.cosh (dist p origin) = (p.toHyperboloid : ℝ × E).1 := by
  rw [dist_comm, cosh_dist_origin_left]

/-- Distance from `origin` to `p` is `arcosh` of the time coordinate of `p`. -/
theorem dist_origin_left (p : HyperboloidSpace E) :
    dist origin p = Real.arcosh (p.toHyperboloid : ℝ × E).1 := by
  rw [← cosh_dist_origin_left, Real.arcosh_cosh dist_nonneg]

/-- The self-map of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` induced by a continuous
  linear map preserving
`TauCeti.minkowskiNormSq` and `TauCeti.futureCone E`. -/
@[expose] def lorentzIsometry {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) (p : HyperboloidSpace E) : HyperboloidSpace E :=
  ofHyperboloid (hyperboloidMap hq hL p.toHyperboloid)

lemma lorentzIsometry_def {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) (p : HyperboloidSpace E) :
    lorentzIsometry hq hL p = ofHyperboloid (hyperboloidMap hq hL p.toHyperboloid) := rfl

@[simp, grind =] lemma toHyperboloid_lorentzIsometry {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) (p : HyperboloidSpace E) :
    (lorentzIsometry hq hL p).toHyperboloid = hyperboloidMap hq hL p.toHyperboloid := rfl

@[grind =] lemma val_lorentzIsometry {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) (p : HyperboloidSpace E) :
    ((lorentzIsometry hq hL p).toHyperboloid : ℝ × E) = L p.toHyperboloid := by
  rw [toHyperboloid_lorentzIsometry, coe_hyperboloidMap_apply]

/-- `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry` preserves hyperbolic distance.
-/
@[simp, grind =] theorem dist_lorentzIsometry {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) (p q : HyperboloidSpace E) :
    dist (lorentzIsometry hq hL p) (lorentzIsometry hq hL q) = dist p q :=
  Hyperboloid.hyperboloidDist_hyperboloidMap hq hL p.toHyperboloid q.toHyperboloid

/-- Every orthochronous Lorentz linear map induces an isometry of
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
theorem isometry_lorentzIsometry {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) : Isometry (lorentzIsometry hq hL) :=
  Isometry.of_dist_eq (dist_lorentzIsometry hq hL)

private theorem geodesicLine_mem_hyperboloid (p : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) (hv : lorentzForm (v : ℝ × E) v = 1) (t : ℝ) :
    Real.cosh t • (p.toHyperboloid : ℝ × E) + Real.sinh t • (v : ℝ × E) ∈ hyperboloid E := by
  have hpv := Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p.toHyperboloid v.property
  have hvp : lorentzForm (v : ℝ × E) p.toHyperboloid = 0 := by rw [lorentzForm_comm, hpv]
  have hself := lorentzForm_self
    (Real.cosh t • (p.toHyperboloid : ℝ × E) + Real.sinh t • (v : ℝ × E))
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    lorentzForm_self_eq_neg_one, hpv, hvp, hv] at hself
  refine mem_hyperboloid.mpr ⟨?_, by linarith [Real.cosh_sq_sub_sinh_sq t]⟩
  have hcs := real_inner_mul_inner_self_le (p.toHyperboloid : ℝ × E).2 (v : ℝ × E).2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    (Hyperboloid.mem_tangent p.toHyperboloid v.val).mp v.property] at hcs
  have hvv : ‖(v : ℝ × E).2‖ ^ 2 - (v : ℝ × E).1 ^ 2 = 1 := by
    have h := hv; rw [lorentzForm_apply, real_inner_self_eq_norm_sq] at h
    linarith [sq (v : ℝ × E).1]
  have hlt : (Real.sinh t * (v : ℝ × E).1) ^ 2 <
      (Real.cosh t * (p.toHyperboloid : ℝ × E).1) ^ 2 := by
    have hv1 : (v : ℝ × E).1 ^ 2 ≤ (p.toHyperboloid : ℝ × E).1 ^ 2 - 1 := by nlinarith [p.time_sq]
    nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t, sq_nonneg (Real.sinh t)]
  have habs := (sq_lt_sq.mp hlt).trans_eq (abs_of_pos (mul_pos (Real.cosh_pos t) p.time_pos))
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  linarith [neg_abs_le (Real.sinh t * (v : ℝ × E).1)]

/-- The unit-speed **hyperboloid geodesic line** `t ↦ cosh t • p + sinh t • v` through
`p : HyperboloidSpace E` in the unit tangent direction `v ∈ tangent p.toHyperboloid`. -/
noncomputable def geodesicLine (p : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) (hv : lorentzForm (v : ℝ × E) v = 1) (t : ℝ) :
    HyperboloidSpace E :=
  ofHyperboloid ⟨Real.cosh t • (p.toHyperboloid : ℝ × E) + Real.sinh t • (v : ℝ × E),
    geodesicLine_mem_hyperboloid p v hv t⟩

@[simp, grind =] theorem val_geodesicLine (p : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) (hv : lorentzForm (v : ℝ × E) v = 1) (t : ℝ) :
    ((geodesicLine p v hv t).toHyperboloid : ℝ × E) =
      Real.cosh t • (p.toHyperboloid : ℝ × E) + Real.sinh t • (v : ℝ × E) := by simp [geodesicLine]

/-- Evaluation of `geodesicLine p v hv` at `0` recovers the basepoint `p`. -/
@[simp, grind =] theorem geodesicLine_zero (p : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) (hv : lorentzForm (v : ℝ × E) v = 1) :
    geodesicLine p v hv 0 = p := by apply ext; simp

/-- Lorentz pairing between two points along a unit-speed geodesic line equals `-cosh(s - t)`. -/
theorem lorentzForm_geodesicLine (p : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) (hv : lorentzForm (v : ℝ × E) v = 1) (s t : ℝ) :
    lorentzForm ((geodesicLine p v hv s).toHyperboloid : ℝ × E)
      (geodesicLine p v hv t).toHyperboloid = -Real.cosh (s - t) := by
  have hpv := Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p.toHyperboloid v.property
  have hvp : lorentzForm (v : ℝ × E) p.toHyperboloid = 0 := by rw [lorentzForm_comm, hpv]
  rw [val_geodesicLine, val_geodesicLine, Real.cosh_sub]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    lorentzForm_self_eq_neg_one, hpv, hvp, hv]; ring

/-- Distance between two points along `geodesicLine p v hv` equals `|s - t|`. -/
@[simp, grind =] theorem dist_geodesicLine (p : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) (hv : lorentzForm (v : ℝ × E) v = 1) (s t : ℝ) :
    dist (geodesicLine p v hv s) (geodesicLine p v hv t) = |s - t| := by
  rw [dist_eq, Hyperboloid.hyperboloidDist_def, lorentzForm_geodesicLine, neg_neg,
    ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]

/-- Every `geodesicLine p v hv` is a unit-speed isometric line in
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
theorem isIsometricLine_geodesicLine (p : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) (hv : lorentzForm (v : ℝ × E) v = 1) :
    Metric.IsIsometricLine (geodesicLine p v hv) :=
  Metric.isIsometricLine_iff.mpr (dist_geodesicLine p v hv)

/-- Every `geodesicLine p v hv` restricts on `[0, ∞)` to an isometric ray. -/
theorem isIsometricRay_geodesicLine (p : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) (hv : lorentzForm (v : ℝ × E) v = 1) :
    Metric.IsIsometricRay (geodesicLine p v hv) :=
  (isIsometricLine_geodesicLine p v hv).isIsometricRay

private lemma one_add_cosh_eq_two_mul_cosh_half_sq (x : ℝ) :
    1 + Real.cosh x = 2 * Real.cosh (x / 2) ^ 2 := by
  have h1 := Real.cosh_two_mul (x / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h1
  linarith [Real.cosh_sq_sub_sinh_sq (x / 2)]

/-- The Minkowski square norm of the chord sum `p + q` is `(2 * cosh (dist p q / 2)) ^ 2`. -/
theorem minkowskiNormSq_add (p q : HyperboloidSpace E) :
    minkowskiNormSq ((p.toHyperboloid : ℝ × E) + (q.toHyperboloid : ℝ × E)) =
      (2 * Real.cosh (dist p q / 2)) ^ 2 := by
  have hself := lorentzForm_self ((p.toHyperboloid : ℝ × E) + (q.toHyperboloid : ℝ × E))
  simp only [map_add, add_apply, lorentzForm_self_eq_neg_one] at hself
  linarith [lorentzForm_comm (q.toHyperboloid : ℝ × E) p.toHyperboloid, cosh_dist p q,
    one_add_cosh_eq_two_mul_cosh_half_sq (dist p q)]

/-- Square root of the Minkowski square norm of `p + q`. -/
@[simp, grind =] theorem sqrt_minkowskiNormSq_add (p q : HyperboloidSpace E) :
    Real.sqrt (minkowskiNormSq ((p.toHyperboloid : ℝ × E) + (q.toHyperboloid : ℝ × E))) =
      2 * Real.cosh (dist p q / 2) := by rw [minkowskiNormSq_add, Real.sqrt_sq (by positivity)]

/-- The intrinsic **hyperbolic midpoint** of `p, q : HyperboloidSpace E`, defined by radially
normalizing `(p : ℝ × E) + q` onto the upper unit hyperboloid. -/
noncomputable def midpoint (p q : HyperboloidSpace E) : HyperboloidSpace E :=
  ofHyperboloid ⟨hyperboloidNormalize ((p.toHyperboloid : ℝ × E) + (q.toHyperboloid : ℝ × E)),
    hyperboloidNormalize_mem (add_mem_futureCone p q)⟩

@[simp, grind =] theorem val_midpoint (p q : HyperboloidSpace E) :
    ((midpoint p q).toHyperboloid : ℝ × E) =
      hyperboloidNormalize ((p.toHyperboloid : ℝ × E) + (q.toHyperboloid : ℝ × E)) := by
  simp [midpoint]

/-- Symmetry of the intrinsic hyperbolic midpoint. -/
theorem midpoint_comm (p q : HyperboloidSpace E) : midpoint p q = midpoint q p := by
  apply ext; simp [add_comm]

/-- Hyperbolic cosine of the distance from `p` to `midpoint p q` equals `cosh (dist p q / 2)`. -/
theorem cosh_dist_midpoint_left (p q : HyperboloidSpace E) :
    Real.cosh (dist p (midpoint p q)) = Real.cosh (dist p q / 2) := by
  rw [cosh_dist, val_midpoint, hyperboloidNormalize_def, sqrt_minkowskiNormSq_add]
  simp only [map_add, map_smul, smul_eq_mul, lorentzForm_self_eq_neg_one]
  field_simp [(by positivity : (2 * Real.cosh (dist p q / 2)) ≠ 0)]
  linarith [cosh_dist p q, one_add_cosh_eq_two_mul_cosh_half_sq (dist p q)]

/-- The distance from `p` to `midpoint p q` is half the distance from `p` to `q`. -/
@[simp, grind =] theorem dist_midpoint_left (p q : HyperboloidSpace E) :
    dist p (midpoint p q) = dist p q / 2 := by
  rw [dist_eq, Hyperboloid.hyperboloidDist_def, ← cosh_dist, cosh_dist_midpoint_left,
    Real.arcosh_cosh (by positivity)]

/-- The distance from `midpoint p q` to `q` is half the distance from `p` to `q`. -/
@[simp, grind =] theorem dist_midpoint_right (p q : HyperboloidSpace E) :
    dist (midpoint p q) q = dist p q / 2 := by
  rw [midpoint_comm, dist_comm, dist_midpoint_left, dist_comm]

/-- Idempotence of the intrinsic hyperbolic midpoint. -/
@[simp, grind =] theorem midpoint_self (p : HyperboloidSpace E) : midpoint p p = p := by
  apply eq_of_dist_eq_zero; rw [dist_comm, dist_midpoint_left, dist_self, zero_div]
end Metric

end HyperboloidSpace

/-! ### The Beltrami–Klein ball, gnomonic isometry, and stereographic equivalence -/
/-- The **Beltrami–Klein ball** `B_E(0, 1)` with the projective Cayley–Klein hyperbolic metric. -/
@[expose] def KleinBall (E : Type*) [SeminormedAddCommGroup E] : Type _ := Metric.ball (0 : E) 1

namespace KleinBall

section Basic
variable {E : Type*} [SeminormedAddCommGroup E]
/-- Reinterpret a point of `Metric.ball (0 : E) 1` in `PaperLib.Geometry.Hyperbolic.KleinBall E`. -/
@[expose] def ofBall : Metric.ball (0 : E) 1 ≃ KleinBall E := Equiv.refl _

/-- Reinterpret a point of `PaperLib.Geometry.Hyperbolic.KleinBall E` in `Metric.ball (0 : E) 1`. -/
@[expose] def toBall : KleinBall E ≃ Metric.ball (0 : E) 1 := Equiv.refl _

lemma ofBall_def : (ofBall : Metric.ball (0 : E) 1 ≃ KleinBall E) = Equiv.refl _ := rfl

lemma toBall_def : (toBall : KleinBall E ≃ Metric.ball (0 : E) 1) = Equiv.refl _ := rfl

@[simp, grind =] lemma toBall_ofBall (u : Metric.ball (0 : E) 1) : toBall (ofBall u) = u := rfl

@[simp, grind =] lemma ofBall_toBall (u : KleinBall E) : ofBall (toBall u) = u := rfl

@[simp] lemma toBall_symm : (KleinBall.toBall (E := E)).symm = KleinBall.ofBall := rfl

@[simp] lemma ofBall_symm : (KleinBall.ofBall (E := E)).symm = KleinBall.toBall := rfl

@[grind =] lemma val_toBall_ofBall (u : Metric.ball (0 : E) 1) :
    (toBall (ofBall u)).val = u.val := rfl

@[ext] theorem ext {u v : KleinBall E} (h : u.toBall.val = v.toBall.val) : u = v :=
  toBall.injective (Subtype.ext h)

/-- The canonical Euclidean center `0` of `PaperLib.Geometry.Hyperbolic.KleinBall E`. -/
@[expose] def origin : KleinBall E := ofBall ⟨0, by simp⟩

lemma origin_def : (origin : KleinBall E) = ofBall ⟨0, by simp⟩ := rfl

@[simp, grind =] lemma val_origin : (origin : KleinBall E).toBall.val = 0 := rfl

/-- Every point of `PaperLib.Geometry.Hyperbolic.KleinBall E` has Euclidean norm strictly less
  than `1`. -/
theorem norm_lt_one (u : KleinBall E) : ‖u.toBall.val‖ < 1 := mem_ball_zero_iff.mp u.toBall.property

/-- On `PaperLib.Geometry.Hyperbolic.KleinBall E`, the projective defect `1 - ‖u‖²` is strictly
  positive. -/
theorem one_sub_norm_sq_pos (u : KleinBall E) : 0 < 1 - ‖u.toBall.val‖ ^ 2 := by
  nlinarith [u.norm_lt_one, norm_nonneg u.toBall.val]
end Basic

/-- When `E` is a nontrivial real normed space, `PaperLib.Geometry.Hyperbolic.KleinBall E` has at
  least two points. -/
instance instNontrivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    Nontrivial (KleinBall E) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : E := (2 * ‖v‖)⁻¹ • v
  have hw_norm : ‖w‖ = 2⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]; field_simp [hnorm.ne']
  refine ⟨origin, ofBall ⟨w, by rw [mem_ball_zero_iff, hw_norm]; norm_num⟩, fun h ↦ ?_⟩
  have hval : (0 : E) = w := congrArg (fun z : KleinBall E ↦ z.toBall.val) h
  rw [← hval, norm_zero] at hw_norm; norm_num at hw_norm

section DistAndRadial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The Cayley–Klein distance `arcosh ((1 - ⟪u, v⟫_ℝ) / √((1 - ‖u‖²) * (1 - ‖v‖²)))` on
`PaperLib.Geometry.Hyperbolic.KleinBall E`. -/
noncomputable instance instDist : Dist (KleinBall E) where
  dist u v := Real.arcosh ((1 - ⟪u.toBall.val, v.toBall.val⟫_ℝ) /
    Real.sqrt ((1 - ‖u.toBall.val‖ ^ 2) * (1 - ‖v.toBall.val‖ ^ 2)))

/-- Explicit Cayley–Klein distance formula on `PaperLib.Geometry.Hyperbolic.KleinBall E`. -/
@[grind =] theorem dist_eq (u v : KleinBall E) :
    dist u v = Real.arcosh ((1 - ⟪u.toBall.val, v.toBall.val⟫_ℝ) /
      Real.sqrt ((1 - ‖u.toBall.val‖ ^ 2) * (1 - ‖v.toBall.val‖ ^ 2))) := rfl

private theorem radialLine_mem_ball {e : E} (he : ‖e‖ = 1) (s : ℝ) :
    Real.tanh s • e ∈ Metric.ball (0 : E) 1 := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, he, mul_one]; exact Real.abs_tanh_lt_one s

/-- The **radial diameter line** `s ↦ tanh s • e` in `PaperLib.Geometry.Hyperbolic.KleinBall E`
  for `‖e‖ = 1`. -/
noncomputable def radialLine {e : E} (he : ‖e‖ = 1) (s : ℝ) : KleinBall E :=
  ofBall ⟨Real.tanh s • e, radialLine_mem_ball he s⟩

@[simp, grind =] theorem val_radialLine {e : E} (he : ‖e‖ = 1) (s : ℝ) :
    (radialLine he s).toBall.val = Real.tanh s • e := by simp [radialLine]

@[simp, grind =] theorem radialLine_zero {e : E} (he : ‖e‖ = 1) : radialLine he 0 = origin := by
  apply ext; simp
end DistAndRadial

end KleinBall

section GnomonicAndStereographic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma gnomonic_mem_ball (p : HyperboloidSpace E) :
    ((p.toHyperboloid : ℝ × E).1)⁻¹ • (p.toHyperboloid : ℝ × E).2 ∈ Metric.ball (0 : E) 1 := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos p.time_pos,
    inv_mul_lt_iff₀ p.time_pos, mul_one]
  exact TauCeti.mem_futureCone.mp p.mem_futureCone

private lemma kleinLift_mem_hyperboloid (w : KleinBall E) :
    ((Real.sqrt (1 - ‖w.toBall.val‖ ^ 2))⁻¹,
      (Real.sqrt (1 - ‖w.toBall.val‖ ^ 2))⁻¹ • w.toBall.val) ∈ hyperboloid E := by
  have hw := w.one_sub_norm_sq_pos
  have hs : 0 < Real.sqrt (1 - ‖w.toBall.val‖ ^ 2) := Real.sqrt_pos.mpr hw
  rw [mem_hyperboloid, minkowskiNormSq_def]
  refine ⟨inv_pos.mpr hs, ?_⟩
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
  rw [mul_pow, inv_pow, Real.sq_sqrt hw.le]; field_simp [hw.ne']

private lemma kleinLift_gnomonic (p : HyperboloidSpace E) :
    HyperboloidSpace.ofHyperboloid
      ⟨_, kleinLift_mem_hyperboloid (KleinBall.ofBall ⟨_, gnomonic_mem_ball p⟩)⟩ = p := by
  have ht := p.time_pos
  have h1 : 1 - ‖((p.toHyperboloid : ℝ × E).1)⁻¹ • (p.toHyperboloid : ℝ × E).2‖ ^ 2 =
      ((p.toHyperboloid : ℝ × E).1 ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, mul_pow, inv_pow]
    field_simp [ht.ne']; linarith [p.time_sq]
  have hsqrt : Real.sqrt
      (1 - ‖((p.toHyperboloid : ℝ × E).1)⁻¹ • (p.toHyperboloid : ℝ × E).2‖ ^ 2) =
      ((p.toHyperboloid : ℝ × E).1)⁻¹ := by rw [h1, Real.sqrt_inv, Real.sqrt_sq ht.le]
  exact HyperboloidSpace.ext (Prod.ext (by simp [hsqrt]) (by simp [hsqrt, smul_smul, ht.ne']))

private lemma gnomonic_kleinLift (w : KleinBall E) :
    KleinBall.ofBall
      ⟨_, gnomonic_mem_ball (HyperboloidSpace.ofHyperboloid ⟨_, kleinLift_mem_hyperboloid w⟩)⟩ =
      w := by
  apply KleinBall.ext; simp [smul_smul, (Real.sqrt_pos.mpr w.one_sub_norm_sq_pos).ne']

private lemma neg_lorentzForm_kleinLift (u v : KleinBall E) :
    -lorentzForm
      ((Real.sqrt (1 - ‖u.toBall.val‖ ^ 2))⁻¹, (Real.sqrt (1 -
          ‖u.toBall.val‖ ^ 2))⁻¹ • u.toBall.val)
      ((Real.sqrt (1 - ‖v.toBall.val‖ ^ 2))⁻¹, (Real.sqrt (1 -
          ‖v.toBall.val‖ ^ 2))⁻¹ • v.toBall.val) =
      (1 - ⟪u.toBall.val, v.toBall.val⟫_ℝ) /
        Real.sqrt ((1 - ‖u.toBall.val‖ ^ 2) * (1 - ‖v.toBall.val‖ ^ 2)) := by
  have hu := u.one_sub_norm_sq_pos; have hv := v.one_sub_norm_sq_pos
  rw [lorentzForm_apply, real_inner_smul_left, real_inner_smul_right, Real.sqrt_mul hu.le]
  field_simp [(Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr hv).ne']; ring

private lemma dist_kleinLift (u v : KleinBall E) :
    dist (HyperboloidSpace.ofHyperboloid ⟨_, kleinLift_mem_hyperboloid u⟩)
      (HyperboloidSpace.ofHyperboloid ⟨_, kleinLift_mem_hyperboloid v⟩) = dist u v := by
  rw [HyperboloidSpace.dist_ofHyperboloid, Hyperboloid.hyperboloidDist_def,
    neg_lorentzForm_kleinLift, KleinBall.dist_eq]
namespace KleinBall
/-- The `MetricSpace` structure on `PaperLib.Geometry.Hyperbolic.KleinBall E` for the Cayley–Klein
  distance. -/
noncomputable instance instMetricSpace : MetricSpace (KleinBall E) where
  dist := dist
  dist_self u := by rw [← dist_kleinLift, dist_self]
  dist_comm u v := by rw [← dist_kleinLift u v, ← dist_kleinLift v u, dist_comm]
  dist_triangle u w v := by
    rw [← dist_kleinLift u v, ← dist_kleinLift u w, ← dist_kleinLift w v]
    exact dist_triangle _ _ _
  eq_of_dist_eq_zero {u v} h := by
    rw [← dist_kleinLift] at h
    have hg := congrArg (fun p : HyperboloidSpace E ↦
      ofBall ⟨_, gnomonic_mem_ball p⟩) (eq_of_dist_eq_zero h)
    exact (gnomonic_kleinLift u).symm.trans (hg.trans (gnomonic_kleinLift v))
end KleinBall
/-- The **gnomonic radial projection** isometry `Π_K : HyperboloidSpace E ≃ᵢ KleinBall E` sending
`(t, x)` to `t⁻¹ • x`, with inverse `w ↦ ((√(1 - ‖w‖²))⁻¹, (√(1 - ‖w‖²))⁻¹ • w)`. -/
noncomputable def hyperboloidToKlein : HyperboloidSpace E ≃ᵢ KleinBall E where
  toFun p := KleinBall.ofBall ⟨_, gnomonic_mem_ball p⟩
  invFun w := HyperboloidSpace.ofHyperboloid ⟨_, kleinLift_mem_hyperboloid w⟩
  left_inv := kleinLift_gnomonic
  right_inv := gnomonic_kleinLift
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    have hd := dist_kleinLift (KleinBall.ofBall ⟨_, gnomonic_mem_ball p⟩)
      (KleinBall.ofBall ⟨_, gnomonic_mem_ball q⟩)
    rw [kleinLift_gnomonic p, kleinLift_gnomonic q] at hd; exact hd.symm

@[simp, grind =] theorem val_hyperboloidToKlein (p : HyperboloidSpace E) :
    (hyperboloidToKlein p).toBall.val =
      ((p.toHyperboloid : ℝ × E).1)⁻¹ • (p.toHyperboloid : ℝ × E).2 := by simp [hyperboloidToKlein]

@[simp, grind =] theorem val_hyperboloidToKlein_symm (w : KleinBall E) :
    ((hyperboloidToKlein.symm w).toHyperboloid : ℝ × E) =
      ((Real.sqrt (1 - ‖w.toBall.val‖ ^ 2))⁻¹,
        (Real.sqrt (1 - ‖w.toBall.val‖ ^ 2))⁻¹ • w.toBall.val) := by
  change ((HyperboloidSpace.ofHyperboloid ⟨_, kleinLift_mem_hyperboloid w⟩).toHyperboloid :
    ℝ × E) = _; rfl

@[simp, grind =] theorem hyperboloidToKlein_origin :
    hyperboloidToKlein (HyperboloidSpace.origin : HyperboloidSpace E) = KleinBall.origin := by
  apply KleinBall.ext; simp

/-- Hyperbolic cosine of the Cayley–Klein distance on `PaperLib.Geometry.Hyperbolic.KleinBall E`. -/
@[simp, grind =] theorem KleinBall.cosh_dist (u v : KleinBall E) :
    Real.cosh (dist u v) = (1 - ⟪u.toBall.val, v.toBall.val⟫_ℝ) /
      Real.sqrt ((1 - ‖u.toBall.val‖ ^ 2) * (1 - ‖v.toBall.val‖ ^ 2)) := by
  rw [← hyperboloidToKlein.symm.isometry.dist_eq u v, HyperboloidSpace.cosh_dist,
    val_hyperboloidToKlein_symm, val_hyperboloidToKlein_symm, neg_lorentzForm_kleinLift]

private lemma hyperboloidToKlein_origin_geodesicLine {e : E} (he : ‖e‖ = 1) :
    ∃ (v : Hyperboloid.tangent (HyperboloidSpace.origin : HyperboloidSpace E).toHyperboloid)
      (hv : lorentzForm (v : ℝ × E) v = 1),
      ∀ s : ℝ, hyperboloidToKlein (HyperboloidSpace.geodesicLine HyperboloidSpace.origin v hv s) =
        KleinBall.radialLine he s := by
  have hmem : ((0 : ℝ), e) ∈
      Hyperboloid.tangent (HyperboloidSpace.origin : HyperboloidSpace E).toHyperboloid := by
    rw [Hyperboloid.mem_tangent, HyperboloidSpace.val_origin]; simp
  have hv : lorentzForm ((0 : ℝ), e) ((0 : ℝ), e) = 1 := by
    rw [lorentzForm_apply, real_inner_self_eq_norm_sq, he]; norm_num
  refine ⟨⟨(0, e), hmem⟩, hv, fun s ↦ KleinBall.ext ?_⟩
  rw [val_hyperboloidToKlein, HyperboloidSpace.val_geodesicLine, HyperboloidSpace.val_origin,
    KleinBall.val_radialLine]
  simp [Real.tanh_eq_sinh_div_cosh, div_eq_inv_mul, smul_smul]

/-- Distance along `KleinBall.radialLine he` equals `|s - t|`. -/
@[simp, grind =] theorem KleinBall.dist_radialLine {e : E} (he : ‖e‖ = 1) (s t : ℝ) :
    dist (KleinBall.radialLine he s) (KleinBall.radialLine he t) = |s - t| := by
  obtain ⟨v, hv, hline⟩ := hyperboloidToKlein_origin_geodesicLine he
  rw [← hline s, ← hline t, hyperboloidToKlein.isometry.dist_eq,
    HyperboloidSpace.dist_geodesicLine]

/-- Every radial diameter chord `s ↦ tanh s • e` (`‖e‖ = 1`) is an isometric line in
`PaperLib.Geometry.Hyperbolic.KleinBall E`. -/
theorem KleinBall.isIsometricLine_radialLine {e : E} (he : ‖e‖ = 1) :
    Metric.IsIsometricLine (KleinBall.radialLine he) :=
  Metric.isIsometricLine_iff.mpr (KleinBall.dist_radialLine he)

private lemma stereographic_mem_ball (p : HyperboloidSpace E) :
    (1 + (p.toHyperboloid : ℝ × E).1)⁻¹ • (p.toHyperboloid : ℝ × E).2 ∈ Metric.ball (0 : E) 1 := by
  have h1t : 0 < 1 + (p.toHyperboloid : ℝ × E).1 := by linarith [p.time_pos]
  have hsq : ‖(p.toHyperboloid : ℝ × E).2‖ ^ 2 < (1 + (p.toHyperboloid : ℝ × E).1) ^ 2 := by
    nlinarith [p.time_pos, p.time_sq]
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1t,
    inv_mul_lt_iff₀ h1t, mul_one]
  exact (sq_lt_sq₀ (norm_nonneg _) h1t.le).mp hsq

private lemma poincareLift_mem_hyperboloid (u : Metric.PoincareBall E) :
    ((1 + ‖u.toBall.val‖ ^ 2) / (1 - ‖u.toBall.val‖ ^ 2),
      (2 / (1 - ‖u.toBall.val‖ ^ 2)) • u.toBall.val) ∈ hyperboloid E := by
  have hu : 0 < 1 - ‖u.toBall.val‖ ^ 2 := by
    simpa only [Metric.PoincareBall.val_toBall] using u.one_sub_norm_sq_pos
  rw [mem_hyperboloid, minkowskiNormSq_def]
  refine ⟨div_pos (by positivity) hu, ?_⟩
  simp only [norm_smul, Real.norm_eq_abs]
  rw [abs_div, abs_of_pos (zero_lt_two' ℝ), abs_of_pos hu, mul_pow]; field_simp [hu.ne']; ring

/-- The **hyperboloid stereographic projection** `Π_P : HyperboloidSpace E ≃ Metric.PoincareBall E`
sending `(t, x)` to `(1 + t)⁻¹ • x`, with inverse
`u ↦ ((1 + ‖u‖²) / (1 - ‖u‖²), (2 / (1 - ‖u‖²)) • u)`. -/
noncomputable def hyperboloidToPoincare : HyperboloidSpace E ≃ Metric.PoincareBall E where
  toFun p := Metric.PoincareBall.ofBall ⟨_, stereographic_mem_ball p⟩
  invFun u := HyperboloidSpace.ofHyperboloid ⟨_, poincareLift_mem_hyperboloid u⟩
  left_inv p := by
    have ht := p.time_pos
    have h1t : (1 + (p.toHyperboloid : ℝ × E).1) ≠ 0 := by positivity
    have hnorm : ‖(1 + (p.toHyperboloid : ℝ × E).1)⁻¹ • (p.toHyperboloid : ℝ × E).2‖ ^ 2 =
        ((p.toHyperboloid : ℝ × E).1 - 1) / (1 + (p.toHyperboloid : ℝ × E).1) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity), mul_pow, inv_pow]
      field_simp [h1t]; linarith [p.time_sq]
    have h1sub : 1 - ‖(1 + (p.toHyperboloid : ℝ × E).1)⁻¹ • (p.toHyperboloid : ℝ × E).2‖ ^ 2 =
        2 / (1 + (p.toHyperboloid : ℝ × E).1) := by rw [hnorm]; field_simp [h1t]; ring
    have h1add : 1 + ‖(1 + (p.toHyperboloid : ℝ × E).1)⁻¹ • (p.toHyperboloid : ℝ × E).2‖ ^ 2 =
        2 * (p.toHyperboloid : ℝ × E).1 / (1 + (p.toHyperboloid : ℝ × E).1) := by
      rw [hnorm]; field_simp [h1t]; ring
    apply HyperboloidSpace.ext; apply Prod.ext
    · simp only [HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
        Metric.PoincareBall.toBall_ofBall, h1add, h1sub]; field_simp [h1t]
    · simp only [HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
        Metric.PoincareBall.toBall_ofBall, h1sub, smul_smul]
      have hc : 2 / (2 / (1 + (p.toHyperboloid : ℝ × E).1)) *
          (1 + (p.toHyperboloid : ℝ × E).1)⁻¹ = 1 := by field_simp [h1t]
      rw [hc, one_smul]
  right_inv u := by
    have hu : 0 < 1 - ‖u.toBall.val‖ ^ 2 := by
      simpa only [Metric.PoincareBall.val_toBall] using u.one_sub_norm_sq_pos
    apply Metric.PoincareBall.toBall.injective; apply Subtype.ext
    simp only [Metric.PoincareBall.toBall_ofBall, HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
      smul_smul]
    have hsum : 1 + (1 + ‖u.toBall.val‖ ^ 2) / (1 - ‖u.toBall.val‖ ^ 2) =
        2 / (1 - ‖u.toBall.val‖ ^ 2) := by field_simp [hu.ne']; ring
    rw [hsum, inv_mul_cancel₀ (by positivity), one_smul]

@[simp, grind =] theorem val_hyperboloidToPoincare (p : HyperboloidSpace E) :
    (hyperboloidToPoincare p).val =
      (1 + (p.toHyperboloid : ℝ × E).1)⁻¹ • (p.toHyperboloid : ℝ × E).2 := by
  simp [hyperboloidToPoincare]

@[simp, grind =] theorem val_hyperboloidToPoincare_symm (u : Metric.PoincareBall E) :
    ((hyperboloidToPoincare.symm u).toHyperboloid : ℝ × E) =
      ((1 + ‖u.toBall.val‖ ^ 2) / (1 - ‖u.toBall.val‖ ^ 2),
        (2 / (1 - ‖u.toBall.val‖ ^ 2)) • u.toBall.val) := by simp [hyperboloidToPoincare]

/-- The **Poincaré-to-Klein radial equivalence** `Φ_PK : Metric.PoincareBall E ≃ KleinBall E`,
defined as `hyperboloidToPoincare.symm.trans hyperboloidToKlein`. -/
@[expose] noncomputable def poincareToKlein : Metric.PoincareBall E ≃ KleinBall E :=
  hyperboloidToPoincare.symm.trans hyperboloidToKlein.toEquiv

lemma poincareToKlein_def :
    (poincareToKlein : Metric.PoincareBall E ≃ KleinBall E) =
      hyperboloidToPoincare.symm.trans hyperboloidToKlein.toEquiv := rfl

/-- Explicit radial formula `Φ_PK(u) = (2 / (1 + ‖u‖²)) • u` for `TauCeti.poincareToKlein`. -/
@[simp, grind =] theorem poincareToKlein_apply_eq (u : Metric.PoincareBall E) :
    (poincareToKlein u).toBall.val = (2 / (1 + ‖u.toBall.val‖ ^ 2)) • u.toBall.val := by
  have hu : 0 < 1 - ‖u.toBall.val‖ ^ 2 := by
    simpa only [Metric.PoincareBall.val_toBall] using u.one_sub_norm_sq_pos
  change (hyperboloidToKlein (hyperboloidToPoincare.symm u)).toBall.val = _
  rw [val_hyperboloidToKlein, val_hyperboloidToPoincare_symm, smul_smul]
  congr 1; field_simp [hu.ne', (by positivity : (1 + ‖u.toBall.val‖ ^ 2) ≠ 0)]

/-- Explicit inverse formula `Φ_PK⁻¹(w) = (1 + √(1 - ‖w‖²))⁻¹ • w` for `TauCeti.poincareToKlein`. -/
@[simp, grind =] theorem poincareToKlein_symm_apply_eq (w : KleinBall E) :
    (poincareToKlein.symm w).val =
      (1 + Real.sqrt (1 - ‖w.toBall.val‖ ^ 2))⁻¹ • w.toBall.val := by
  have hs : 0 < Real.sqrt (1 - ‖w.toBall.val‖ ^ 2) := Real.sqrt_pos.mpr w.one_sub_norm_sq_pos
  change (hyperboloidToPoincare (hyperboloidToKlein.symm w)).val = _
  rw [val_hyperboloidToPoincare, val_hyperboloidToKlein_symm, smul_smul]
  congr 1; field_simp [hs.ne', (by positivity : 1 + Real.sqrt (1 - ‖w.toBall.val‖ ^ 2) ≠ 0)]; ring

private lemma dist_hyperboloidToPoincare_symm (u v : Metric.PoincareBall E) :
    dist (hyperboloidToPoincare.symm u) (hyperboloidToPoincare.symm v) = 2 * dist u v := by
  have hu : 0 < 1 - ‖u.toBall.val‖ ^ 2 := by
    simpa only [Metric.PoincareBall.val_toBall] using u.one_sub_norm_sq_pos
  have hv : 0 < 1 - ‖v.toBall.val‖ ^ 2 := by
    simpa only [Metric.PoincareBall.val_toBall] using v.one_sub_norm_sq_pos
  have hpair : -lorentzForm ((hyperboloidToPoincare.symm u).toHyperboloid : ℝ × E)
      (hyperboloidToPoincare.symm v).toHyperboloid =
      1 + 2 * (‖u.toBall.val - v.toBall.val‖ ^ 2 /
        ((1 - ‖u.toBall.val‖ ^ 2) * (1 - ‖v.toBall.val‖ ^ 2))) := by
    rw [val_hyperboloidToPoincare_symm, val_hyperboloidToPoincare_symm, lorentzForm_apply,
      real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    field_simp [hu.ne', hv.ne']; ring
  have hsinh : Real.sinh (dist u v) ^ 2 =
      ‖u.toBall.val - v.toBall.val‖ ^ 2 / ((1 - ‖u.toBall.val‖ ^ 2) * (1 -
          ‖v.toBall.val‖ ^ 2)) := by
    rw [Metric.PoincareBall.dist_eq, Real.sinh_arsinh, div_pow, dist_eq_norm,
      ← Metric.PoincareBall.val_toBall u, ← Metric.PoincareBall.val_toBall v,
      Real.sq_sqrt (by positivity)]
  have hcosh2 : Real.cosh (2 * dist u v) = 1 + 2 * Real.sinh (dist u v) ^ 2 := by
    linarith [Real.cosh_two_mul (dist u v), Real.cosh_sq_sub_sinh_sq (dist u v)]
  rw [HyperboloidSpace.dist_eq, Hyperboloid.hyperboloidDist_def, hpair, ← hsinh, ← hcosh2,
    Real.arcosh_cosh (by positivity)]

/-- Stereographic curvature-normalization identity
`dist p q = 2 * dist (hyperboloidToPoincare p) (hyperboloidToPoincare q)`. -/
theorem dist_hyperboloidToPoincare (p q : HyperboloidSpace E) :
    dist p q = 2 * dist (hyperboloidToPoincare p) (hyperboloidToPoincare q) := by
  simpa using dist_hyperboloidToPoincare_symm (hyperboloidToPoincare p) (hyperboloidToPoincare q)

/-- Distance-doubling law `dist (poincareToKlein u) (poincareToKlein v) = 2 * dist u v`. -/
@[simp, grind =] theorem dist_poincareToKlein (u v : Metric.PoincareBall E) :
    dist (poincareToKlein u) (poincareToKlein v) = 2 * dist u v := by
  change dist (hyperboloidToKlein (hyperboloidToPoincare.symm u))
    (hyperboloidToKlein (hyperboloidToPoincare.symm v)) = 2 * dist u v
  rw [hyperboloidToKlein.isometry.dist_eq, dist_hyperboloidToPoincare_symm]

/-- `hyperboloidToPoincare` is a `(1 / 2, 0)`-rough similarity to `Metric.PoincareBall E`. -/
theorem isRoughSimilarity_hyperboloidToPoincare :
    Metric.IsRoughSimilarity (hyperboloidToPoincare (E := E)) (1 / 2) 0 := by
  refine Metric.isRoughSimilarity_iff.mpr ⟨by norm_num, le_rfl, fun p q ↦ ?_⟩
  have h0 : dist (hyperboloidToPoincare p) (hyperboloidToPoincare q) - 1 / 2 * dist p q = 0 := by
    linarith [dist_hyperboloidToPoincare p q]
  rw [h0, abs_zero]

variable (E) in
/-- For every real inner product space `E`, `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is
  `(log 8)`-hyperbolic. -/
theorem isDeltaHyperbolic_hyperboloidSpace :
    Metric.IsDeltaHyperbolic (HyperboloidSpace E) (Real.log 8) := by
  convert (isRoughSimilarity_hyperboloidToPoincare (E := E)).isDeltaHyperbolic
    (Metric.isDeltaHyperbolic_poincareBall E) using 1; ring
namespace HyperboloidSpace
/-- `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is a Gromov hyperbolic space. -/
instance instIsGromovHyperbolicSpace :
    Metric.IsGromovHyperbolicSpace (HyperboloidSpace E) :=
  (isDeltaHyperbolic_hyperboloidSpace E).isGromovHyperbolicSpace
end HyperboloidSpace
variable (E) in
/-- For every real inner product space `E`, `PaperLib.Geometry.Hyperbolic.KleinBall E` is `(log
  8)`-hyperbolic. -/
theorem isDeltaHyperbolic_kleinBall :
    Metric.IsDeltaHyperbolic (KleinBall E) (Real.log 8) :=
  (hyperboloidToKlein (E := E)).symm.isometry.isDeltaHyperbolic
    (isDeltaHyperbolic_hyperboloidSpace E)
namespace KleinBall
/-- `PaperLib.Geometry.Hyperbolic.KleinBall E` is a Gromov hyperbolic space. -/
instance instIsGromovHyperbolicSpace :
    Metric.IsGromovHyperbolicSpace (KleinBall E) :=
  (isDeltaHyperbolic_kleinBall E).isGromovHyperbolicSpace
end KleinBall
end GnomonicAndStereographic

/-! ### De Sitter orthogonal projection and polar mutual-position trichotomy -/

namespace Hyperboloid
open TauCeti.Hyperboloid

section Polarity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem geodesicProj_mem_hyperboloid {u : ℝ × E} (hu : IsSpacelikeUnit u)
    (p : hyperboloid E) :
    (Real.sqrt (1 + lorentzForm (p : ℝ × E) u ^ 2))⁻¹ •
      ((p : ℝ × E) - lorentzForm (p : ℝ × E) u • u) ∈ hyperboloid E := by
  have huu := isSpacelikeUnit_iff.mp hu
  let t : ℝ := lorentzForm (p : ℝ × E) u
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hw_mink : minkowskiNormSq ((p : ℝ × E) - t • u) = 1 + t ^ 2 := by
    have hself := lorentzForm_self ((p : ℝ × E) - t • u)
    have hup : lorentzForm u p = t := by rw [lorentzForm_comm]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      lorentzForm_self_eq_neg_one, huu, hup] at hself
    dsimp only [t] at hself ⊢; linarith
  refine mem_hyperboloid.mpr ⟨?_, by
    rw [minkowskiNormSq_smul, hw_mink, inv_pow, Real.sq_sqrt (by positivity),
      inv_mul_cancel₀ (by positivity)]⟩
  have hu_norm : ‖u.2‖ ^ 2 = 1 + u.1 ^ 2 := by
    have h := huu; rw [lorentzForm_apply, real_inner_self_eq_norm_sq] at h; linarith [sq u.1]
  have hw0 : ((p : ℝ × E) - t • u).1 =
      (p : ℝ × E).1 * ‖u.2‖ ^ 2 - ⟪(p : ℝ × E).2, u.2⟫_ℝ * u.1 := by
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, t, lorentzForm_apply]
    linear_combination (p : ℝ × E).1 * hu_norm.symm
  have hcs : ⟪(p : ℝ × E).2, u.2⟫_ℝ ^ 2 ≤ ‖(p : ℝ × E).2‖ ^ 2 * ‖u.2‖ ^ 2 := by
    have h := real_inner_mul_inner_self_le (p : ℝ × E).2 u.2
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    linarith [sq ⟪(p : ℝ × E).2, u.2⟫_ℝ]
  have hlt : (⟪(p : ℝ × E).2, u.2⟫_ℝ * u.1) ^ 2 < ((p : ℝ × E).1 * ‖u.2‖ ^ 2) ^ 2 :=
    calc (⟪(p : ℝ × E).2, u.2⟫_ℝ * u.1) ^ 2 = ⟪(p : ℝ × E).2, u.2⟫_ℝ ^ 2 * u.1 ^ 2 := by ring
      _ ≤ (‖(p : ℝ × E).2‖ ^ 2 * ‖u.2‖ ^ 2) * u.1 ^ 2 :=
          mul_le_mul_of_nonneg_right hcs (sq_nonneg u.1)
      _ ≤ (‖(p : ℝ × E).2‖ ^ 2 * ‖u.2‖ ^ 2) * ‖u.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < ((1 + ‖(p : ℝ × E).2‖ ^ 2) * ‖u.2‖ ^ 2) * ‖u.2‖ ^ 2 := by nlinarith [sq_nonneg u.1]
      _ = ((p : ℝ × E).1 * ‖u.2‖ ^ 2) ^ 2 := by rw [← time_sq p]; ring
  have habs := (sq_lt_sq.mp hlt).trans_eq
    (abs_of_pos (mul_pos (time_pos p) (by linarith [sq_nonneg u.1])))
  simp only [Prod.smul_fst, smul_eq_mul]
  exact mul_pos (inv_pos.mpr hs_pos)
    (by rw [hw0]; linarith [le_abs_self (⟪(p : ℝ × E).2, u.2⟫_ℝ * u.1)])

/-- The **orthogonal Lorentzian projection** `π_u(p) = (p - ⟪p, u⟫_L u) / √(1 + ⟪p, u⟫_L²)` of
`p : hyperboloid E` onto `hyperboloidGeodesic u` for a unit spacelike normal `u`. -/
noncomputable def geodesicProj {u : ℝ × E} (hu : IsSpacelikeUnit u) (p : hyperboloid E) :
    hyperboloid E :=
  ⟨(Real.sqrt (1 + lorentzForm (p : ℝ × E) u ^ 2))⁻¹ •
      ((p : ℝ × E) - lorentzForm (p : ℝ × E) u • u), geodesicProj_mem_hyperboloid hu p⟩

@[simp, grind =] theorem coe_geodesicProj {u : ℝ × E} (hu : IsSpacelikeUnit u)
    (p : hyperboloid E) :
    (geodesicProj hu p : ℝ × E) = (Real.sqrt (1 + lorentzForm (p : ℝ × E) u ^ 2))⁻¹ •
      ((p : ℝ × E) - lorentzForm (p : ℝ × E) u • u) := by simp [geodesicProj]

/-- The orthogonal projection `geodesicProj hu p` lies on `hyperboloidGeodesic u`. -/
theorem geodesicProj_mem_hyperboloidGeodesic {u : ℝ × E} (hu : IsSpacelikeUnit u)
    (p : hyperboloid E) : geodesicProj hu p ∈ hyperboloidGeodesic u := by
  rw [mem_hyperboloidGeodesic, coe_geodesicProj]; simp [isSpacelikeUnit_iff.mp hu]

/-- Lorentz pairing between `p` and its orthogonal foot `geodesicProj hu p`. -/
theorem lorentzForm_self_geodesicProj {u : ℝ × E} (hu : IsSpacelikeUnit u) (p : hyperboloid E) :
    lorentzForm (p : ℝ × E) (geodesicProj hu p) =
      -Real.sqrt (1 + lorentzForm (p : ℝ × E) u ^ 2) := by
  rw [coe_geodesicProj]; simp only [map_sub, map_smul, smul_eq_mul, lorentzForm_self_eq_neg_one]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + lorentzForm (p : ℝ × E) u ^ 2)).ne']
  linarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + lorentzForm (p : ℝ × E) u ^ 2)]

/-- Hyperbolic cosine of the distance from `p` to `geodesicProj hu p`. -/
@[grind =] theorem cosh_hyperboloidDist_geodesicProj {u : ℝ × E} (hu : IsSpacelikeUnit u)
    (p : hyperboloid E) :
    Real.cosh (hyperboloidDist p (geodesicProj hu p)) =
      Real.sqrt (1 + lorentzForm (p : ℝ × E) u ^ 2) := by
  rw [cosh_hyperboloidDist, lorentzForm_self_geodesicProj, neg_neg]

/-- Exact distance formula `hyperboloidDist p (geodesicProj hu p) = arsinh |lorentzForm p u|`. -/
@[simp, grind =] theorem hyperboloidDist_geodesicProj {u : ℝ × E} (hu : IsSpacelikeUnit u)
    (p : hyperboloid E) :
    hyperboloidDist p (geodesicProj hu p) = Real.arsinh |lorentzForm (p : ℝ × E) u| := by
  have hcosh : Real.sqrt (1 + lorentzForm (p : ℝ × E) u ^ 2) =
      Real.cosh (Real.arsinh |lorentzForm (p : ℝ × E) u|) := by rw [Real.cosh_arsinh, sq_abs]
  rw [hyperboloidDist_def, lorentzForm_self_geodesicProj, neg_neg, hcosh,
    Real.arcosh_cosh (Real.arsinh_nonneg_iff.mpr (abs_nonneg _))]

/-- Exact sine formula `sinh (hyperboloidDist p (geodesicProj hu p)) = |lorentzForm p u|`. -/
@[grind =] theorem sinh_hyperboloidDist_geodesicProj {u : ℝ × E} (hu : IsSpacelikeUnit u)
    (p : hyperboloid E) :
    Real.sinh (hyperboloidDist p (geodesicProj hu p)) = |lorentzForm (p : ℝ × E) u| := by
  rw [hyperboloidDist_geodesicProj, Real.sinh_arsinh]

private lemma neg_lorentzForm_eq_mul_geodesicProj {u : ℝ × E} (hu : IsSpacelikeUnit u)
    (p : hyperboloid E) {q : hyperboloid E} (hq : q ∈ hyperboloidGeodesic u) :
    -lorentzForm (p : ℝ × E) q =
      Real.sqrt (1 + lorentzForm (p : ℝ × E) u ^ 2) *
        (-lorentzForm (geodesicProj hu p : ℝ × E) q) := by
  have hs : Real.sqrt (1 + lorentzForm (p : ℝ × E) u ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hp_decomp : (p : ℝ × E) =
      Real.sqrt (1 + lorentzForm (p : ℝ × E) u ^ 2) • (geodesicProj hu p : ℝ × E) +
        lorentzForm (p : ℝ × E) u • u := by
    rw [coe_geodesicProj, smul_smul, mul_inv_cancel₀ hs, one_smul, sub_add_cancel]
  have huq : lorentzForm u q = 0 := by rw [lorentzForm_comm, mem_hyperboloidGeodesic.mp hq]
  conv_lhs => rw [hp_decomp]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, huq, mul_zero, add_zero]; ring

/-- **Perpendicular foot minimization**: `geodesicProj hu p` minimizes hyperbolic distance from `p`
to `hyperboloidGeodesic u`. -/
theorem hyperboloidDist_geodesicProj_le {u : ℝ × E} (hu : IsSpacelikeUnit u) (p : hyperboloid E)
    {q : hyperboloid E} (hq : q ∈ hyperboloidGeodesic u) :
    hyperboloidDist p (geodesicProj hu p) ≤ hyperboloidDist p q := by
  have hs_ge : 1 ≤ Real.sqrt (1 + lorentzForm (p : ℝ × E) u ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (lorentzForm (p : ℝ × E) u)])
  have h1 := one_le_neg_lorentzForm (geodesicProj hu p) q
  have hle : -lorentzForm (p : ℝ × E) (geodesicProj hu p) ≤ -lorentzForm (p : ℝ × E) q := by
    rw [lorentzForm_self_geodesicProj, neg_neg, neg_lorentzForm_eq_mul_geodesicProj hu p hq]
    nlinarith
  rw [hyperboloidDist_def, hyperboloidDist_def]
  exact (Real.arcosh_le_arcosh
    (by linarith [one_le_neg_lorentzForm p (geodesicProj hu p)])
    (by linarith [one_le_neg_lorentzForm p q])).mpr hle

/-- **Unique closest-point characterization**: for `q ∈ hyperboloidGeodesic u`,
`hyperboloidDist p q = hyperboloidDist p (geodesicProj hu p) ↔ q = geodesicProj hu p`. -/
theorem hyperboloidDist_eq_hyperboloidDist_geodesicProj_iff {u : ℝ × E} (hu : IsSpacelikeUnit u)
    (p : hyperboloid E) {q : hyperboloid E} (hq : q ∈ hyperboloidGeodesic u) :
    hyperboloidDist p q = hyperboloidDist p (geodesicProj hu p) ↔ q = geodesicProj hu p := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hcosh := congrArg Real.cosh h
  rw [cosh_hyperboloidDist, cosh_hyperboloidDist_geodesicProj,
    neg_lorentzForm_eq_mul_geodesicProj hu p hq] at hcosh
  have hs_pos : 0 < Real.sqrt (1 + lorentzForm (p : ℝ × E) u ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  exact ((lorentzForm_eq_neg_one_iff (geodesicProj hu p) q).mp (by nlinarith)).symm

/-- Two ambient vectors `u, v : ℝ × E` are **intersecting polar normals** if both are unit spacelike
and `|lorentzForm u v| < 1`. -/
@[expose] def AreIntersectingPolar (u v : ℝ × E) : Prop :=
  IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ |lorentzForm u v| < 1

lemma areIntersectingPolar_def (u v : ℝ × E) :
    AreIntersectingPolar u v =
      (IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ |lorentzForm u v| < 1) := rfl

@[grind =] theorem areIntersectingPolar_iff {u v : ℝ × E} :
    AreIntersectingPolar u v ↔ IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ |lorentzForm u v| < 1 :=
  Iff.rfl

/-- Two ambient vectors `u, v : ℝ × E` are **asymptotic polar normals** if both are unit spacelike
and `|lorentzForm u v| = 1`. -/
@[expose] def AreAsymptoticPolar (u v : ℝ × E) : Prop :=
  IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ |lorentzForm u v| = 1

lemma areAsymptoticPolar_def (u v : ℝ × E) :
    AreAsymptoticPolar u v =
      (IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ |lorentzForm u v| = 1) := rfl

@[grind =] theorem areAsymptoticPolar_iff {u v : ℝ × E} :
    AreAsymptoticPolar u v ↔ IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ |lorentzForm u v| = 1 :=
  Iff.rfl

/-- Two ambient vectors `u, v : ℝ × E` are **ultraparallel polar normals** if both are unit
spacelike and `1 < |lorentzForm u v|`. -/
@[expose] def AreUltraparallelPolar (u v : ℝ × E) : Prop :=
  IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ 1 < |lorentzForm u v|

lemma areUltraparallelPolar_def (u v : ℝ × E) :
    AreUltraparallelPolar u v =
      (IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ 1 < |lorentzForm u v|) := rfl

@[grind =] theorem areUltraparallelPolar_iff {u v : ℝ × E} :
    AreUltraparallelPolar u v ↔ IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ 1 < |lorentzForm u v| :=
  Iff.rfl

/-- Intersecting polar normals are symmetric. -/
theorem AreIntersectingPolar.symm {u v : ℝ × E} (h : AreIntersectingPolar u v) :
    AreIntersectingPolar v u := ⟨h.2.1, h.1, by rw [lorentzForm_comm]; exact h.2.2⟩

/-- Asymptotic polar normals are symmetric. -/
theorem AreAsymptoticPolar.symm {u v : ℝ × E} (h : AreAsymptoticPolar u v) :
    AreAsymptoticPolar v u := ⟨h.2.1, h.1, by rw [lorentzForm_comm]; exact h.2.2⟩

/-- Ultraparallel polar normals are symmetric. -/
theorem AreUltraparallelPolar.symm {u v : ℝ × E} (h : AreUltraparallelPolar u v) :
    AreUltraparallelPolar v u := ⟨h.2.1, h.1, by rw [lorentzForm_comm]; exact h.2.2⟩

/-- Intersecting and asymptotic polar relations are mutually exclusive. -/
theorem not_areAsymptoticPolar_of_areIntersectingPolar {u v : ℝ × E}
    (h : AreIntersectingPolar u v) : ¬ AreAsymptoticPolar u v := fun ha ↦ h.2.2.ne ha.2.2

/-- Intersecting and ultraparallel polar relations are mutually exclusive. -/
theorem not_areUltraparallelPolar_of_areIntersectingPolar {u v : ℝ × E}
    (h : AreIntersectingPolar u v) : ¬ AreUltraparallelPolar u v :=
  fun hu ↦ not_lt.mpr hu.2.2.le h.2.2

/-- Asymptotic and ultraparallel polar relations are mutually exclusive. -/
theorem not_areUltraparallelPolar_of_areAsymptoticPolar {u v : ℝ × E}
    (h : AreAsymptoticPolar u v) : ¬ AreUltraparallelPolar u v := fun hu ↦ hu.2.2.ne' h.2.2

/-- **De Sitter polarity trichotomy**: any two unit spacelike normals `u, v : ℝ × E` are either
intersecting, asymptotic, or ultraparallel polar normals. -/
theorem polar_trichotomy {u v : ℝ × E} (hu : IsSpacelikeUnit u) (hv : IsSpacelikeUnit v) :
    AreIntersectingPolar u v ∨ AreAsymptoticPolar u v ∨ AreUltraparallelPolar u v := by
  rcases lt_trichotomy |lorentzForm u v| 1 with hlt | heq | hgt
  · exact Or.inl ⟨hu, hv, hlt⟩
  · exact Or.inr (Or.inl ⟨hu, hv, heq⟩)
  · exact Or.inr (Or.inr ⟨hu, hv, hgt⟩)

/-- **Ultraparallel disjointness**: if `u` and `v` are ultraparallel polar normals, then their
totally geodesic hypersurfaces `hyperboloidGeodesic u` and `hyperboloidGeodesic v` are disjoint. -/
theorem disjoint_hyperboloidGeodesic_of_areUltraparallelPolar {u v : ℝ × E}
    (h : AreUltraparallelPolar u v) : Disjoint (hyperboloidGeodesic u) (hyperboloidGeodesic v) := by
  refine disjoint_left.mpr fun p hpu hpv ↦ ?_
  have hle := abs_lorentzForm_le_neg_lorentzForm_of_mem_geodesic h.1 h.2.1 hpu hpv
  rw [lorentzForm_self_eq_neg_one, neg_neg] at hle; linarith [h.2.2]
end Polarity

section PlanarWitnesses

private lemma lorentzForm_plane (x y : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm x y = x.2 0 * y.2 0 + x.2 1 * y.2 1 - x.1 * y.1 := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Explicit planar witness in `ℝ × EuclideanSpace ℝ (Fin 2)` for `AreIntersectingPolar` by two
distinct unit spacelike normals: `u = (0, (1, 0))` and `v = (0, (0, 1))`. -/
theorem exists_areIntersectingPolar :
    ∃ u v : ℝ × EuclideanSpace ℝ (Fin 2), u ≠ v ∧ AreIntersectingPolar u v := by
  refine ⟨(0, WithLp.toLp 2 ![1, 0]), (0, WithLp.toLp 2 ![0, 1]), fun huv ↦ ?_, ?_⟩
  · have h0 := congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 2) ↦ w.2 0) huv; simp at h0
  · rw [areIntersectingPolar_iff, isSpacelikeUnit_iff, isSpacelikeUnit_iff]
    simp only [lorentzForm_plane, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num

/-- Explicit planar witness in `ℝ × EuclideanSpace ℝ (Fin 2)` for `AreAsymptoticPolar` by two
distinct unit spacelike normals: `u = (0, (1, 0))` and `v = (1, (1, 1))`. -/
theorem exists_areAsymptoticPolar :
    ∃ u v : ℝ × EuclideanSpace ℝ (Fin 2), u ≠ v ∧ AreAsymptoticPolar u v := by
  refine ⟨(0, WithLp.toLp 2 ![1, 0]), (1, WithLp.toLp 2 ![1, 1]), fun huv ↦ ?_, ?_⟩
  · have h1 := congrArg Prod.fst huv; norm_num at h1
  · rw [areAsymptoticPolar_iff, isSpacelikeUnit_iff, isSpacelikeUnit_iff]
    simp only [lorentzForm_plane, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num

/-- Explicit planar witness in `ℝ × EuclideanSpace ℝ (Fin 2)` for `AreUltraparallelPolar` by two
distinct unit spacelike normals: `u = (0, (1, 0))` and `v = (4/3, (5/3, 0))`. -/
theorem exists_areUltraparallelPolar :
    ∃ u v : ℝ × EuclideanSpace ℝ (Fin 2), u ≠ v ∧ AreUltraparallelPolar u v := by
  refine ⟨(0, WithLp.toLp 2 ![1, 0]), (4 / 3, WithLp.toLp 2 ![5 / 3, 0]), fun huv ↦ ?_, ?_⟩
  · have h1 := congrArg Prod.fst huv; norm_num at h1
  · rw [areUltraparallelPolar_iff, isSpacelikeUnit_iff, isSpacelikeUnit_iff]
    simp only [lorentzForm_plane, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num

/-- Explicit planar negative witness for `AreIntersectingPolar` among distinct unit normals. -/
theorem exists_not_areIntersectingPolar :
    ∃ u v : ℝ × EuclideanSpace ℝ (Fin 2),
      u ≠ v ∧ IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ ¬ AreIntersectingPolar u v :=
  let ⟨u, v, hne, hasy⟩ := exists_areAsymptoticPolar
  ⟨u, v, hne, hasy.1, hasy.2.1, fun h ↦ not_areAsymptoticPolar_of_areIntersectingPolar h hasy⟩

/-- Explicit planar negative witness for `AreAsymptoticPolar` among distinct unit normals. -/
theorem exists_not_areAsymptoticPolar :
    ∃ u v : ℝ × EuclideanSpace ℝ (Fin 2),
      u ≠ v ∧ IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ ¬ AreAsymptoticPolar u v :=
  let ⟨u, v, hne, hint⟩ := exists_areIntersectingPolar
  ⟨u, v, hne, hint.1, hint.2.1, not_areAsymptoticPolar_of_areIntersectingPolar hint⟩

/-- Explicit planar negative witness for `AreUltraparallelPolar` among distinct unit normals. -/
theorem exists_not_areUltraparallelPolar :
    ∃ u v : ℝ × EuclideanSpace ℝ (Fin 2),
      u ≠ v ∧ IsSpacelikeUnit u ∧ IsSpacelikeUnit v ∧ ¬ AreUltraparallelPolar u v :=
  let ⟨u, v, hne, hint⟩ := exists_areIntersectingPolar
  ⟨u, v, hne, hint.1, hint.2.1, not_areUltraparallelPolar_of_areIntersectingPolar hint⟩
end PlanarWitnesses

end Hyperboloid

end PaperLib.Geometry.Hyperbolic
