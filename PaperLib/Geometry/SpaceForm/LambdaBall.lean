module

public import PaperLib.Geometry.SpaceForm.ModelMetric
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Unified $\lambda$-Balls, Metric Inradius, and Carathéodory Touching Lemmas in Space Forms

Unified $\lambda$-balls across all three constant-curvature space forms ($\mathbb{R}^n$,
$\mathbb{S}^n(c)$ for $c > 0$, and $\mathbb{H}^n(c)$ for $c < 0$), their three hyperbolic
regimes (geodesic balls, horoballs, equidistant regions), geodesic ball closures, metric
inradius and existence of inscribed balls, and the Carathéodory touching lemmas for maximal
inscribed balls.

## Main declarations

* Euclidean & spherical $\lambda$-balls: `SpaceForm.euclideanLambdaRadius`,
  `SpaceForm.euclideanLambdaBall`, `SpaceForm.curvatureCosine_zero_euclideanLambdaRadius`,
  `SpaceForm.sphereLambdaRadius`, `SpaceForm.sphereLambdaRadius_pos`,
  `SpaceForm.sphereLambdaRadius_lt_pi_div_two_sqrt`, `SpaceForm.curvatureCosine_sphereLambdaRadius`,
  `SpaceForm.sphereLambdaBall`, `SpaceForm.mem_sphereLambdaBall_iff_inner`,
  `SpaceForm.isSphereConvex_sphereLambdaBall`, `SpaceForm.isSphereConvexBody_sphereLambdaBall`,
  `SpaceForm.SphereSpace.ofLinearIsometryEquiv_sphereLambdaBall`.
* Hyperbolic $\lambda$-balls (three regimes & Lorentz invariance):
  `SpaceForm.IsHyperbolicLambdaParam`, `SpaceForm.hyperbolicLambdaBall`,
  `SpaceForm.isClosed_hyperbolicLambdaBall`, `SpaceForm.isHyperbolicConvex_hyperbolicLambdaBall`,
  `SpaceForm.hyperbolicLambdaRadius`, `SpaceForm.equidistantRadius`,
  `SpaceForm.curvatureCosine_hyperbolicLambdaRadius`, `SpaceForm.frontier_hyperbolicLambdaBall`,
  `SpaceForm.hyperbolicLambdaBall_eq_closedBall`, `SpaceForm.closedBall_eq_hyperbolicLambdaBall`,
  `SpaceForm.hyperbolicLambdaBall_horoball_iff`, `SpaceForm.hyperbolicLambdaBall_equidistant_iff`,
  `SpaceForm.HyperbolicSpace.isHyperbolicLambdaParam_ofLorentz`,
  `SpaceForm.HyperbolicSpace.ofLorentz_image_hyperbolicLambdaBall`.
* Metric inradius, ball closures, and inscribed balls: `SpaceForm.inradius`,
  `SpaceForm.inradius_nonneg`, `SpaceForm.inradius_mono`,
  `SpaceForm.le_inradius_of_closedBall_subset`, `SpaceForm.inradius_image_isometryEquiv`,
  `SpaceForm.bddAbove_inradius_set_of_ne_univ`, `SpaceForm.exists_inscribed_openBall`,
  `SpaceForm.exists_inscribed_ball`, `SpaceForm.closure_ball_eq_closedBall_sphereSpace`,
  `SpaceForm.closure_ball_eq_closedBall_hyperbolicSpace`.
* Carathéodory touching lemmas & non-vacuity witnesses:
  `SpaceForm.exists_finset_not_subset_openHemisphere`, `SpaceForm.exists_finset_touching_euclidean`,
  `SpaceForm.sphereEquatorialLift`, `SpaceForm.sphereNorthExp`,
  `SpaceForm.exists_finset_touching_sphere`, `SpaceForm.hyperbolicOriginExp`,
  `SpaceForm.exists_finset_touching_hyperbolic`, `SpaceForm.sphereLambdaBall_witness`,
  `SpaceForm.hyperbolicLambdaBall_three_regimes_witness`,
  `SpaceForm.inradius_closedBall_hyperbolic_witness`.

## References

* Kostiantyn Drach, Kateryna Tatarko, *A complete solution to the reverse isoperimetric problem
  for $λ$-convex bodies*, arXiv:2610.40291 (2026) (source licensed under CC BY 4.0).
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace SpaceForm

/-! ### Unified $\lambda$-Balls Across All Space Forms -/

/-- Radius `1 / λ` of a Euclidean $\lambda$-ball. -/
def euclideanLambdaRadius (lam : ℝ) : ℝ := 1 / lam

theorem euclideanLambdaRadius_def (lam : ℝ) : euclideanLambdaRadius lam = 1 / lam := by rfl

/-- Closed Euclidean $\lambda$-ball of radius `1 / λ` around `z`. -/
def euclideanLambdaBall {n : ℕ} (lam : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall z (euclideanLambdaRadius lam)

theorem euclideanLambdaBall_def {n : ℕ} (lam : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    euclideanLambdaBall lam z = Metric.closedBall z (euclideanLambdaRadius lam) := by rfl

@[simp, grind =] theorem mem_euclideanLambdaBall {n : ℕ} {lam : ℝ}
    {z x : EuclideanSpace ℝ (Fin n)} : x ∈ euclideanLambdaBall lam z ↔ dist x z ≤ 1 / lam := Iff.rfl

/-- Curvature-ODE characterization `cn_0(R_λ) = λ * sn_0(R_λ)` for `euclideanLambdaRadius`. -/
theorem curvatureCosine_zero_euclideanLambdaRadius {lam : ℝ} (hlam : lam ≠ 0) :
    TauCeti.curvatureCosine 0 (euclideanLambdaRadius lam) =
      lam * TauCeti.curvatureSine 0 (euclideanLambdaRadius lam) := by
  rw [TauCeti.curvatureCosine_zero_left, TauCeti.curvatureSine_zero_left,
    euclideanLambdaRadius_def, mul_one_div_cancel hlam]

/-- Radius `arctan(√c / λ) / √c` of a spherical $\lambda$-ball in curvature `c > 0`. -/
def sphereLambdaRadius (c lam : ℝ) : ℝ := Real.arctan (Real.sqrt c / lam) / Real.sqrt c

theorem sphereLambdaRadius_def (c lam : ℝ) :
    sphereLambdaRadius c lam = Real.arctan (Real.sqrt c / lam) / Real.sqrt c := by rfl

/-- For `0 < c` and `0 < lam`, `sphereLambdaRadius c lam` is strictly positive. -/
theorem sphereLambdaRadius_pos {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    0 < sphereLambdaRadius c lam :=
  div_pos (Real.arctan_pos.mpr (div_pos (Real.sqrt_pos.mpr hc) hlam)) (Real.sqrt_pos.mpr hc)

/-- For `0 < c`, `sphereLambdaRadius c lam < π / (2 √c)`. -/
theorem sphereLambdaRadius_lt_pi_div_two_sqrt {c lam : ℝ} (hc : 0 < c) :
    sphereLambdaRadius c lam < Real.pi / (2 * Real.sqrt c) := by
  have hs := Real.sqrt_pos.mpr hc
  rw [sphereLambdaRadius_def, div_lt_iff₀ hs,
    show Real.pi / (2 * Real.sqrt c) * Real.sqrt c = Real.pi / 2 by field_simp [hs.ne']]
  exact Real.arctan_lt_pi_div_two _

/-- Curvature-ODE characterization `cn_c(R_λ) = λ * sn_c(R_λ)` for `sphereLambdaRadius c lam`. -/
theorem curvatureCosine_sphereLambdaRadius {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    TauCeti.curvatureCosine c (sphereLambdaRadius c lam) =
      lam * TauCeti.curvatureSine c (sphereLambdaRadius c lam) := by
  have hs := Real.sqrt_pos.mpr hc
  have hp : 0 < Real.sqrt (1 + (Real.sqrt c / lam) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [TauCeti.curvatureCosine_of_pos hc, TauCeti.curvatureSine_of_pos hc, sphereLambdaRadius_def,
    mul_div_cancel₀ _ hs.ne', Real.cos_arctan, Real.sin_arctan]
  field_simp [hp.ne', hs.ne', hlam.ne']

/-- Closed spherical $\lambda$-ball of radius `sphereLambdaRadius c lam` around `z`. -/
def sphereLambdaBall {n : ℕ} (c lam : ℝ) (z : SphereSpace n c) : Set (SphereSpace n c) :=
  Metric.closedBall z (sphereLambdaRadius c lam)

theorem sphereLambdaBall_def {n : ℕ} (c lam : ℝ) (z : SphereSpace n c) :
    sphereLambdaBall c lam z = Metric.closedBall z (sphereLambdaRadius c lam) := by rfl

@[simp, grind =] theorem mem_sphereLambdaBall {n : ℕ} {c lam : ℝ} {z x : SphereSpace n c} :
    x ∈ sphereLambdaBall c lam z ↔ dist x z ≤ sphereLambdaRadius c lam := Iff.rfl

private lemma sphereSpace_sqrt_mul_dist_mem_Icc {n : ℕ} {c : ℝ} (hc : 0 < c)
    (x y : SphereSpace n c) : Real.sqrt c * dist x y ∈ Icc 0 Real.pi :=
  have hs := Real.sqrt_pos.mpr hc
  ⟨mul_nonneg hs.le dist_nonneg, (mul_le_mul_of_nonneg_left
    (SphereSpace.dist_le_pi_div_sqrt hc x y) hs.le).trans_eq (mul_div_cancel₀ _ hs.ne')⟩

/-- Linear half-space characterization of a spherical $\lambda$-ball. -/
theorem mem_sphereLambdaBall_iff_inner {n : ℕ} {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {z x : SphereSpace n c} : x ∈ sphereLambdaBall c lam z ↔ lam / Real.sqrt c ≤
      ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
        Real.sqrt (1 + lam ^ 2 / c) • (z.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ := by
  have hs := Real.sqrt_pos.mpr hc
  have hR : Real.sqrt c * sphereLambdaRadius c lam ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hs.le (sphereLambdaRadius_pos hc hlam).le, (mul_le_mul_of_nonneg_left
      ((sphereLambdaRadius_lt_pi_div_two_sqrt (lam := lam) hc).trans_le
        (div_le_div_of_nonneg_left Real.pi_pos.le hs (by linarith))).le
      hs.le).trans_eq (mul_div_cancel₀ _ hs.ne')⟩
  have hcos : Real.cos (Real.sqrt c * sphereLambdaRadius c lam) =
      (lam / Real.sqrt c) / Real.sqrt (1 + lam ^ 2 / c) := by
    rw [sphereLambdaRadius_def, mul_div_cancel₀ _ hs.ne', Real.cos_arctan]
    have hsq : 1 + (Real.sqrt c / lam) ^ 2 = (1 + lam ^ 2 / c) * (c / lam ^ 2) := by
      rw [div_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne', hlam.ne']; ring
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_div hc.le, Real.sqrt_sq hlam.le]
    have hp : 0 < Real.sqrt (1 + lam ^ 2 / c) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hs.ne', hlam.ne', hp.ne']
  rw [sphereLambdaBall_def, mem_closedBall, ← mul_le_mul_iff_right₀ hs,
    ← Real.strictAntiOn_cos.le_iff_ge hR (sphereSpace_sqrt_mul_dist_mem_Icc hc x z),
    SphereSpace.cos_sqrt_mul_dist hc, hcos, real_inner_smul_right,
    div_le_iff₀ (Real.sqrt_pos.mpr (by positivity)), mul_comm (Real.sqrt (1 + lam ^ 2 / c))]

/-- Every spherical $\lambda$-ball for `0 < c`, `0 < lam` is geodesically convex. -/
theorem isSphereConvex_sphereLambdaBall {n : ℕ} {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (z : SphereSpace n c) : IsSphereConvex (sphereLambdaBall c lam z) :=
  isSphereConvex_closedBall hc (sphereLambdaRadius_pos hc hlam).le
    (sphereLambdaRadius_lt_pi_div_two_sqrt hc) z

/-- Every spherical $\lambda$-ball for `0 < c`, `0 < lam` is a spherical convex body. -/
theorem isSphereConvexBody_sphereLambdaBall {n : ℕ} {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (z : SphereSpace n c) : IsSphereConvexBody (sphereLambdaBall c lam z) :=
  isSphereConvexBody_closedBall hc (sphereLambdaRadius_pos hc hlam)
    (sphereLambdaRadius_lt_pi_div_two_sqrt hc) z

/-- `SphereSpace.ofLinearIsometryEquiv e` maps spherical $\lambda$-balls to $\lambda$-balls. -/
theorem SphereSpace.ofLinearIsometryEquiv_sphereLambdaBall {n : ℕ} {c lam : ℝ}
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z : SphereSpace n c) : SphereSpace.ofLinearIsometryEquiv e '' sphereLambdaBall c lam z =
      sphereLambdaBall c lam (SphereSpace.ofLinearIsometryEquiv e z) := by
  ext x; simp [sphereLambdaBall_def]

section HyperbolicLambda

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => ℝ × EuclideanSpace ℝ (Fin n)

/-- Admissible ambient parameter `w : ℝ × E` for a hyperbolic $\lambda$-ball. -/
def IsHyperbolicLambdaParam (c lam : ℝ) (w : M) : Prop :=
  TauCeti.minkowskiNormSq w = (lam / Real.sqrt (-c)) ^ 2 - 1 ∧ (Real.sqrt (-c) ≤ lam → 0 < w.1)

theorem isHyperbolicLambdaParam_iff {c lam : ℝ} {w : M} : IsHyperbolicLambdaParam c lam w ↔
    TauCeti.minkowskiNormSq w = (lam / Real.sqrt (-c)) ^ 2 - 1 ∧
      (Real.sqrt (-c) ≤ lam → 0 < w.1) := Iff.rfl

/-- Closed hyperbolic $\lambda$-ball defined by `-lorentzForm p w ≤ λ / √(-c)`. -/
def hyperbolicLambdaBall (c lam : ℝ) (w : M) : Set (HyperbolicSpace n c) :=
  {p | -TauCeti.lorentzForm (p.toHyperboloid : M) w ≤ lam / Real.sqrt (-c)}

theorem hyperbolicLambdaBall_def (c lam : ℝ) (w : M) : hyperbolicLambdaBall c lam w =
    {p | -TauCeti.lorentzForm (p.toHyperboloid : M) w ≤ lam / Real.sqrt (-c)} := by rfl

@[simp, grind =] theorem mem_hyperbolicLambdaBall {c lam : ℝ} {w : M} {p : HyperbolicSpace n c} :
    p ∈ hyperbolicLambdaBall c lam w ↔
      -TauCeti.lorentzForm (p.toHyperboloid : M) w ≤ lam / Real.sqrt (-c) := Iff.rfl

/-- Every hyperbolic $\lambda$-ball is closed in `HyperbolicSpace n c`. -/
theorem isClosed_hyperbolicLambdaBall (c lam : ℝ) (w : M) :
    IsClosed (hyperbolicLambdaBall c lam w) :=
  isClosed_le (TauCeti.lorentzForm.continuous₂.comp
    ((HyperbolicSpace.continuous_coe_toHyperboloid n c).prodMk continuous_const)).neg
    continuous_const

/-- Every hyperbolic $\lambda$-ball for `c < 0`, `0 < lam` is geodesically convex. -/
theorem isHyperbolicConvex_hyperbolicLambdaBall {c lam : ℝ} (hc : c < 0) (hlam : 0 < lam) (w : M) :
    IsHyperbolicConvex (hyperbolicLambdaBall c lam w) := by
  rw [isHyperbolicConvex_iff]; intro p hp q hq r hr
  rcases mem_hyperbolicGeodesicSegment.mp hr with ⟨a, b, ha, hb, hreq⟩
  rw [mem_hyperbolicLambdaBall] at hp hq ⊢
  have hab : a + b ≤ 1 := by
    have hrr := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one r.toHyperboloid; rw [hreq] at hrr
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one,
      TauCeti.lorentzForm_comm (q.toHyperboloid : M) p.toHyperboloid] at hrr
    nlinarith [TauCeti.Hyperboloid.one_le_neg_lorentzForm p.toHyperboloid q.toHyperboloid,
      mul_nonneg ha hb, sq_nonneg (a + b - 1)]
  have hlpos : 0 ≤ lam / Real.sqrt (-c) :=
    div_nonneg hlam.le (Real.sqrt_pos.mpr (neg_pos.mpr hc)).le
  rw [hreq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, neg_add]; nlinarith

/-- Radius `artanh(√(-c) / λ) / √(-c)` of a hyperbolic geodesic $\lambda$-ball (`√(-c) < λ`). -/
def hyperbolicLambdaRadius (c lam : ℝ) : ℝ := Real.artanh (Real.sqrt (-c) / lam) / Real.sqrt (-c)

theorem hyperbolicLambdaRadius_def (c lam : ℝ) :
    hyperbolicLambdaRadius c lam = Real.artanh (Real.sqrt (-c) / lam) / Real.sqrt (-c) := by rfl

/-- Characteristic equidistant radius `artanh(λ / √(-c)) / √(-c)` for `0 < λ < √(-c)`. -/
def equidistantRadius (c lam : ℝ) : ℝ := Real.artanh (lam / Real.sqrt (-c)) / Real.sqrt (-c)

theorem equidistantRadius_def (c lam : ℝ) :
    equidistantRadius c lam = Real.artanh (lam / Real.sqrt (-c)) / Real.sqrt (-c) := by rfl

private lemma cosh_artanh_div_eq {a b s : ℝ} (ha : 0 < a) (hb : a < b) (hs : 0 < s)
    (hsq : s ^ 2 = (b / a) ^ 2 - 1) : Real.cosh (Real.artanh (a / b)) = (b / a) / s := by
  have hb0 : 0 < b := ha.trans hb
  rw [Real.cosh_artanh ⟨by linarith [div_pos ha hb0], (div_lt_one hb0).mpr hb⟩]
  have h1 : 1 - (a / b) ^ 2 = s ^ 2 / (b / a) ^ 2 := by rw [hsq]; field_simp [ha.ne', hb0.ne']
  rw [h1, Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.le,
    Real.sqrt_sq (div_nonneg hb0.le ha.le), one_div, inv_div]

/-- Curvature-ODE characterization `cn_c(R_λ) = λ * sn_c(R_λ)` for `hyperbolicLambdaRadius`. -/
theorem curvatureCosine_hyperbolicLambdaRadius {c lam : ℝ} (hc : c < 0)
    (hlam : Real.sqrt (-c) < lam) : TauCeti.curvatureCosine c (hyperbolicLambdaRadius c lam) =
      lam * TauCeti.curvatureSine c (hyperbolicLambdaRadius c lam) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have hx : Real.sqrt (-c) / lam ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos hs (hs.trans hlam)], (div_lt_one (hs.trans hlam)).mpr hlam⟩
  rw [TauCeti.curvatureCosine_of_neg hc, TauCeti.curvatureSine_of_neg hc,
    hyperbolicLambdaRadius_def, mul_div_cancel₀ _ hs.ne', Real.cosh_artanh hx, Real.sinh_artanh hx]
  have h1 : 0 < 1 - (Real.sqrt (-c) / lam) ^ 2 := by
    nlinarith [hx.1, hx.2, sq_nonneg (Real.sqrt (-c) / lam)]
  field_simp [(Real.sqrt_pos.mpr h1).ne', hs.ne', (hs.trans hlam).ne']

/-- **Frontier of a hyperbolic $\lambda$-ball**: `frontier (hyperbolicLambdaBall c lam w)` is
the exact level set `{-lorentzForm p w = λ / √(-c)}`. -/
theorem frontier_hyperbolicLambdaBall {c lam : ℝ} (hc : c < 0) (hlam : 0 < lam) {w : M}
    (hw : IsHyperbolicLambdaParam c lam w) :
    frontier (hyperbolicLambdaBall c lam w) =
      {p | -TauCeti.lorentzForm (p.toHyperboloid : M) w = lam / Real.sqrt (-c)} := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  set μ := lam / Real.sqrt (-c); have hμ : 0 < μ := div_pos hlam hs
  rw [(isClosed_hyperbolicLambdaBall c lam w).frontier_eq]
  ext p; simp only [Set.mem_sdiff, mem_hyperbolicLambdaBall, mem_ofPred_eq]
  refine ⟨fun ⟨hle, hnot⟩ ↦ le_antisymm hle ?_, fun heq ↦ ⟨heq.le, fun hint ↦ ?_⟩⟩
  · by_contra hlt; push Not at hlt
    exact hnot (interior_maximal (fun _ h ↦ mem_hyperbolicLambdaBall.mpr (le_of_lt h))
      (isOpen_lt (TauCeti.lorentzForm.continuous₂.comp
        ((HyperbolicSpace.continuous_coe_toHyperboloid n c).prodMk continuous_const)).neg
        continuous_const) hlt)
  · rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨ε, hε, hball⟩
    set v₀ : M := w - μ • (p.val.toHyperboloid : M)
    have hpw : TauCeti.lorentzForm (p.val.toHyperboloid : M) w = -μ := by
      rw [← HyperbolicSpace.toHyperboloid_def]; linarith
    have hww : TauCeti.lorentzForm w w = -(μ ^ 2 - 1) := by rw [TauCeti.lorentzForm_self, hw.1]
    have hwp : TauCeti.lorentzForm w (p.val.toHyperboloid : M) = -μ :=
      (TauCeti.lorentzForm_comm _ _).trans hpw
    have hpv : TauCeti.lorentzForm (p.val.toHyperboloid : M) v₀ = 0 := by
      simp only [v₀, map_sub, map_smul, smul_eq_mul,
        TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one, hpw]; ring
    have hv_norm : TauCeti.lorentzForm v₀ v₀ = 1 := by
      simp only [v₀, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hww, hwp, hpw,
        TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one]; ring
    have hv_tan : v₀ ∈ TauCeti.Hyperboloid.tangent p.val.toHyperboloid := by
      rw [TauCeti.Hyperboloid.mem_tangent]; rw [TauCeti.lorentzForm_apply] at hpv; linarith
    let t := -(min (ε * Real.sqrt (-c) / 2) 1)
    have ht_neg : t < 0 := by linarith [lt_min (div_pos (mul_pos hε hs) two_pos) one_pos]
    let v : TauCeti.Hyperboloid.tangent p.val.toHyperboloid := ⟨v₀, hv_tan⟩
    let q : HyperbolicSpace n c := ⟨HyperboloidSpace.geodesicLine p.val v hv_norm t⟩
    have hqp : dist q p < ε := by
      rw [HyperbolicSpace.dist_eq_of_neg hc, div_lt_iff₀ hs]
      have h1 := HyperboloidSpace.dist_geodesicLine p.val v hv_norm t 0
      rw [HyperboloidSpace.geodesicLine_zero, sub_zero] at h1
      change dist q.val p.val < _; rw [h1, abs_of_neg ht_neg]
      linarith [min_le_left (ε * Real.sqrt (-c) / 2) 1, mul_pos hε hs]
    have hq_mem : -TauCeti.lorentzForm (q.val.toHyperboloid : M) w ≤ μ := by
      rw [← HyperbolicSpace.toHyperboloid_def]; exact mem_hyperbolicLambdaBall.mp (hball hqp)
    have hv₀w : TauCeti.lorentzForm v₀ w = 1 := by
      simp only [v₀, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hww, hpw]; ring
    have hqw : -TauCeti.lorentzForm (q.val.toHyperboloid : M) w =
        Real.cosh t * μ - Real.sinh t := by
      change -TauCeti.lorentzForm
        ((HyperboloidSpace.geodesicLine p.val v hv_norm t).toHyperboloid : M) w = _
      rw [HyperboloidSpace.val_geodesicLine, map_add, map_smul, map_smul, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hpw, hv₀w]; ring
    nlinarith [Real.one_le_cosh t, Real.sinh_neg_iff.mpr ht_neg]

private lemma hyperbolicLambdaBall_eq_closedBall_of_smul {c lam s : ℝ} (hc : c < 0)
    (hlam : Real.sqrt (-c) < lam) (hs_pos : 0 < s)
    (hsq : s ^ 2 = (lam / Real.sqrt (-c)) ^ 2 - 1) {w : M} {z : HyperbolicSpace n c}
    (hwz : w = s • (z.toHyperboloid : M)) :
    hyperbolicLambdaBall c lam w = Metric.closedBall z (hyperbolicLambdaRadius c lam) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have hR_eq : Real.sqrt (-c) * hyperbolicLambdaRadius c lam = Real.artanh (Real.sqrt (-c) / lam) :=
    by rw [hyperbolicLambdaRadius_def, mul_div_cancel₀ _ hs.ne']
  have hR_nn : 0 ≤ hyperbolicLambdaRadius c lam := div_nonneg (by
    simpa [Real.artanh_zero] using Real.strictMonoOn_artanh.monotoneOn
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1) 1)
      ⟨by linarith [div_pos hs (hs.trans hlam)], (div_lt_one (hs.trans hlam)).mpr hlam⟩
      (div_nonneg hs.le (hs.trans hlam).le)) hs.le
  ext p; simp only [mem_hyperbolicLambdaBall, mem_closedBall]
  have hl : -TauCeti.lorentzForm (p.toHyperboloid : M) w =
      s * Real.cosh (Real.sqrt (-c) * dist p z) := by
    rw [hwz, map_smul, smul_eq_mul, neg_mul_eq_mul_neg, HyperbolicSpace.cosh_sqrt_neg_mul_dist hc]
  rw [hl, ← le_div_iff₀' hs_pos, ← cosh_artanh_div_eq hs hlam hs_pos hsq, ← hR_eq,
    Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hs.le dist_nonneg),
    abs_of_nonneg (mul_nonneg hs.le hR_nn), mul_le_mul_iff_right₀ hs]

/-- **Regime 1 of hyperbolic $\lambda$-balls (Geodesic ball, `√(-c) < λ`)**. -/
theorem hyperbolicLambdaBall_eq_closedBall {c lam : ℝ} (hc : c < 0)
    (hlam : Real.sqrt (-c) < lam) {w : M} (hw : IsHyperbolicLambdaParam c lam w) :
    ∃ z : HyperbolicSpace n c,
      hyperbolicLambdaBall c lam w = Metric.closedBall z (hyperbolicLambdaRadius c lam) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc); have hw1 : 0 < w.1 := hw.2 hlam.le
  have hmu : 1 < lam / Real.sqrt (-c) := (one_lt_div hs).mpr hlam
  have hm_pos : 0 < TauCeti.minkowskiNormSq w := by rw [hw.1]; nlinarith
  have hcone : w ∈ TauCeti.futureCone E := TauCeti.mem_futureCone.mpr
    ((sq_lt_sq₀ (norm_nonneg _) hw1.le).mp
      (by rw [TauCeti.minkowskiNormSq_def] at hm_pos; linarith))
  let z : HyperbolicSpace n c := ⟨HyperboloidSpace.ofHyperboloid
    ⟨TauCeti.hyperboloidNormalize w, TauCeti.hyperboloidNormalize_mem hcone⟩⟩
  set s := Real.sqrt (TauCeti.minkowskiNormSq w); have hs_pos : 0 < s := Real.sqrt_pos.mpr hm_pos
  refine ⟨z, hyperbolicLambdaBall_eq_closedBall_of_smul hc hlam hs_pos
    (by dsimp only [s]; rw [Real.sq_sqrt hm_pos.le, hw.1]) ?_⟩
  rw [HyperbolicSpace.toHyperboloid_def]; change w = s • TauCeti.hyperboloidNormalize w
  rw [TauCeti.hyperboloidNormalize_def, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]

/-- Conversely, every closed metric ball of radius `hyperbolicLambdaRadius c lam` (`√(-c) < λ`)
is a `hyperbolicLambdaBall`. -/
theorem closedBall_eq_hyperbolicLambdaBall {c lam : ℝ} (hc : c < 0)
    (hlam : Real.sqrt (-c) < lam) (z : HyperbolicSpace n c) :
    ∃ w : M, IsHyperbolicLambdaParam c lam w ∧
      hyperbolicLambdaBall c lam w = Metric.closedBall z (hyperbolicLambdaRadius c lam) := by
  have hmu : 1 < lam / Real.sqrt (-c) := (one_lt_div (Real.sqrt_pos.mpr (neg_pos.mpr hc))).mpr hlam
  set s := Real.sqrt ((lam / Real.sqrt (-c)) ^ 2 - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  refine ⟨s • (z.toHyperboloid : M), ⟨?_, fun _ ↦ by
      rw [Prod.smul_fst, smul_eq_mul, HyperbolicSpace.toHyperboloid_def]
      exact mul_pos hs_pos z.val.time_pos⟩,
    hyperbolicLambdaBall_eq_closedBall_of_smul hc hlam hs_pos (Real.sq_sqrt (by nlinarith)) rfl⟩
  rw [TauCeti.minkowskiNormSq_smul, HyperbolicSpace.toHyperboloid_def,
    HyperboloidSpace.minkowskiNormSq_eq_one, mul_one, Real.sq_sqrt (by nlinarith)]

/-- **Regime 2 of hyperbolic $\lambda$-balls (Horoball, `λ = √(-c)`)**. -/
theorem hyperbolicLambdaBall_horoball_iff {c : ℝ} (hc : c < 0) {w : M}
    (hw : IsHyperbolicLambdaParam c (Real.sqrt (-c)) w) (p : HyperbolicSpace n c) :
    (0 < w.1 ∧ ‖w.2‖ = w.1) ∧ (p ∈ hyperbolicLambdaBall c (Real.sqrt (-c)) w ↔
      Real.log ((p.toHyperboloid : M).1 - ⟪(p.toHyperboloid : M).2, w.1⁻¹ • w.2⟫) /
        Real.sqrt (-c) ≤ -Real.log w.1 / Real.sqrt (-c)) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc); have hw1 : 0 < w.1 := hw.2 le_rfl
  have hnull : TauCeti.minkowskiNormSq w = 0 := by rw [hw.1, div_self hs.ne', one_pow, sub_self]
  have hnorm : ‖w.2‖ = w.1 := by
    rw [TauCeti.minkowskiNormSq_def, sub_eq_zero] at hnull
    exact (sq_eq_sq₀ (norm_nonneg _) hw1.le).mp hnull.symm
  refine ⟨⟨hw1, hnorm⟩, ?_⟩
  rw [mem_hyperbolicLambdaBall, div_self hs.ne', TauCeti.lorentzForm_apply, neg_sub]
  have hlin : (p.toHyperboloid : M).1 * w.1 - ⟪(p.toHyperboloid : M).2, w.2⟫ =
      w.1 * ((p.toHyperboloid : M).1 - ⟪(p.toHyperboloid : M).2, w.1⁻¹ • w.2⟫) := by
    rw [real_inner_smul_right]; field_simp [hw1.ne']
  have hpos_diff : 0 < (p.toHyperboloid : M).1 - ⟪(p.toHyperboloid : M).2, w.1⁻¹ • w.2⟫ := by
    have hcs := real_inner_le_norm (p.toHyperboloid : M).2 (w.1⁻¹ • w.2)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw1.le), hnorm,
      inv_mul_cancel₀ hw1.ne', mul_one] at hcs
    rw [HyperbolicSpace.toHyperboloid_def] at hcs ⊢
    linarith [TauCeti.mem_futureCone.mp p.val.mem_futureCone]
  rw [hlin, div_le_div_iff_of_pos_right hs, Real.log_le_iff_le_exp hpos_diff,
    Real.exp_neg, Real.exp_log hw1, mul_comm w.1, ← le_div_iff₀ hw1, one_div]

/-- **Regime 3 of hyperbolic $\lambda$-balls (Equidistant region, `0 < λ < √(-c)`)**. -/
theorem hyperbolicLambdaBall_equidistant_iff {c lam : ℝ} (hc : c < 0) (hlam0 : 0 < lam)
    (hlam : lam < Real.sqrt (-c)) {w : M} (hw : IsHyperbolicLambdaParam c lam w) :
    ∃ (u : M) (hu : TauCeti.Hyperboloid.IsSpacelikeUnit u),
      ∀ p : HyperbolicSpace n c, p ∈ hyperbolicLambdaBall c lam w ↔
        0 ≤ TauCeti.lorentzForm (p.toHyperboloid : M) u ∨
          dist p ⟨HyperboloidSpace.ofHyperboloid
              (PaperLib.Geometry.Hyperbolic.Hyperboloid.geodesicProj hu p.toHyperboloid)⟩ ≤
            equidistantRadius c lam := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc); set μ := lam / Real.sqrt (-c)
  have hμ0 : 0 < μ := div_pos hlam0 hs; have hμ1 : μ < 1 := (div_lt_one hs).mpr hlam
  set α := Real.sqrt (1 - μ ^ 2); have hα : 0 < α := Real.sqrt_pos.mpr (by nlinarith)
  have hu : TauCeti.Hyperboloid.IsSpacelikeUnit (α⁻¹ • w) := by
    rw [TauCeti.Hyperboloid.isSpacelikeUnit_iff, TauCeti.lorentzForm_self,
      TauCeti.minkowskiNormSq_smul, hw.1]; change -(α⁻¹ ^ 2 * (μ ^ 2 - 1)) = 1
    rw [inv_pow, Real.sq_sqrt (by nlinarith)]; field_simp [show 1 - μ ^ 2 ≠ 0 by nlinarith]; ring
  refine ⟨α⁻¹ • w, hu, fun p ↦ ?_⟩
  have h_eq : -TauCeti.lorentzForm (p.toHyperboloid : M) w =
      α * (-TauCeti.lorentzForm (p.toHyperboloid : M) (α⁻¹ • w)) := by
    rw [map_smul, smul_eq_mul, neg_mul_eq_mul_neg, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  have hdist : dist p ⟨HyperboloidSpace.ofHyperboloid
      (PaperLib.Geometry.Hyperbolic.Hyperboloid.geodesicProj hu p.toHyperboloid)⟩ =
      Real.arsinh |TauCeti.lorentzForm (p.toHyperboloid : M) (α⁻¹ • w)| / Real.sqrt (-c) := by
    rw [HyperbolicSpace.dist_eq_of_neg hc, HyperboloidSpace.dist_eq,
      HyperboloidSpace.toHyperboloid_ofHyperboloid, ← HyperbolicSpace.toHyperboloid_def,
      PaperLib.Geometry.Hyperbolic.Hyperboloid.hyperboloidDist_geodesicProj hu p.toHyperboloid]
  have hsinh_eq : Real.sinh (Real.sqrt (-c) * equidistantRadius c lam) = μ / α := by
    rw [equidistantRadius_def, mul_div_cancel₀ _ hs.ne', Real.sinh_artanh ⟨by linarith, hμ1⟩]
  rw [mem_hyperbolicLambdaBall, h_eq, hdist, div_le_iff₀ hs]
  set t := TauCeti.lorentzForm (p.toHyperboloid : M) (α⁻¹ • w)
  rcases le_or_gt 0 t with ht | ht
  · exact ⟨fun _ ↦ Or.inl ht, fun _ ↦ by change α * (-t) ≤ μ; nlinarith⟩
  · have hiff : Real.arsinh (-t) ≤ Real.sqrt (-c) * equidistantRadius c lam ↔ α * (-t) ≤ μ := by
      rw [← Real.sinh_le_sinh, Real.sinh_arsinh, hsinh_eq, le_div_iff₀ hα, mul_comm α]
    rw [abs_of_neg ht, mul_comm _ (Real.sqrt (-c)), hiff]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ absurd h' ht.not_ge) id⟩

/-- Orthochronous Lorentz isometries preserve admissible hyperbolic $\lambda$-ball parameters
for `c < 0`. -/
theorem HyperbolicSpace.isHyperbolicLambdaParam_ofLorentz {c lam : ℝ} (hc : c < 0)
    (L : M ≃L[ℝ] M) (hq : ∀ v, TauCeti.minkowskiNormSq (L v) = TauCeti.minkowskiNormSq v)
    (hL : MapsTo L (TauCeti.futureCone E) (TauCeti.futureCone E)) {w : M}
    (hw : IsHyperbolicLambdaParam c lam w) : IsHyperbolicLambdaParam c lam (L w) := by
  refine ⟨(hq w).trans hw.1, fun hlam ↦ ?_⟩
  have hmu : 1 ≤ lam / Real.sqrt (-c) := (one_le_div (Real.sqrt_pos.mpr (neg_pos.mpr hc))).mpr hlam
  have hmn : 0 ≤ TauCeti.minkowskiNormSq w := by rw [hw.1]; nlinarith
  have hw1 : 0 < w.1 := hw.2 hlam
  have hnw : ‖w.2‖ ≤ w.1 :=
    (sq_le_sq₀ (norm_nonneg _) hw1.le).mp (by rw [TauCeti.minkowskiNormSq_def] at hmn; linarith)
  have hLe0_pos : 0 < (L (1, 0)).1 :=
    (norm_nonneg _).trans_lt (TauCeti.mem_futureCone.mp (hL (by rw [TauCeti.mem_futureCone]; simp)))
  have hfut : ∀ t : ℝ, 0 < t → 0 < (L w).1 + t * (L (1, 0)).1 := fun t ht ↦ by
    have hmem : w + t • ((1 : ℝ), (0 : E)) ∈ TauCeti.futureCone E := by
      rw [TauCeti.mem_futureCone]; change ‖w.2 + t • (0 : E)‖ < w.1 + t * 1
      rw [smul_zero, add_zero, mul_one]; linarith
    have hpos := (norm_nonneg _).trans_lt (TauCeti.mem_futureCone.mp (hL hmem))
    rwa [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hpos
  by_contra hle; push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have hpos := hfut (-(L w).1 / (L (1, 0)).1) (div_pos (neg_pos.mpr hlt) hLe0_pos)
    rw [div_mul_cancel₀ _ hLe0_pos.ne', add_neg_cancel] at hpos; exact lt_irrefl 0 hpos
  · have hLmn : 0 ≤ TauCeti.minkowskiNormSq (L w) := (hq w) ▸ hmn
    rw [TauCeti.minkowskiNormSq_def, heq, zero_pow two_ne_zero, zero_sub] at hLmn
    have hw0 : w = 0 := L.injective ((Prod.ext heq (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg _))))).trans (map_zero L).symm)
    rw [hw0] at hw1; exact lt_irrefl 0 hw1

/-- `HyperbolicSpace.ofLorentz` maps hyperbolic $\lambda$-balls to $\lambda$-balls. -/
theorem HyperbolicSpace.ofLorentz_image_hyperbolicLambdaBall {c lam : ℝ} (L : M ≃L[ℝ] M)
    (hq : ∀ v, TauCeti.minkowskiNormSq (L v) = TauCeti.minkowskiNormSq v)
    (hL : MapsTo L (TauCeti.futureCone E) (TauCeti.futureCone E)) (w : M) :
    HyperbolicSpace.ofLorentz L hq hL '' hyperbolicLambdaBall c lam w =
      hyperbolicLambdaBall c lam (L w) := by
  set Φ := HyperbolicSpace.ofLorentz (c := c) L hq hL
  have hbil : ∀ u v : M, TauCeti.lorentzForm (L u) (L v) = TauCeti.lorentzForm u v := fun u v ↦ by
    have h1 := congrArg Neg.neg (hq (u + v))
    have h2 := congrArg Neg.neg (hq u); have h3 := congrArg Neg.neg (hq v)
    rw [← TauCeti.lorentzForm_self, ← TauCeti.lorentzForm_self] at h2 h3
    rw [map_add, ← TauCeti.lorentzForm_self, ← TauCeti.lorentzForm_self] at h1
    simp only [map_add, add_apply] at h1
    linarith [TauCeti.lorentzForm_comm (L v) (L u), TauCeti.lorentzForm_comm v u]
  ext p; refine ⟨?_, fun hp ↦ ⟨Φ.symm p, ?_, Φ.apply_symm_apply p⟩⟩
  · rintro ⟨q, hq_mem, rfl⟩
    rw [mem_hyperbolicLambdaBall, HyperbolicSpace.coe_toHyperboloid_ofLorentz, hbil]; exact hq_mem
  · rw [mem_hyperbolicLambdaBall]
    have h1 := HyperbolicSpace.coe_toHyperboloid_ofLorentz L hq hL (Φ.symm p)
    rw [Φ.apply_symm_apply p] at h1
    have h2 := hbil ((Φ.symm p).toHyperboloid : M) w; rw [← h1] at h2; rwa [← h2]

end HyperbolicLambda

/-! ### Metric Inradius, Geodesic Ball Closures, and Existence of Inscribed Balls -/

section Inradius

variable {X : Type*} [PseudoMetricSpace X]

/-- The metric inradius of `K`: supremum of radii `r ≥ 0` of closed metric balls in `K`. -/
def inradius (K : Set X) : ℝ := sSup {r : ℝ | 0 ≤ r ∧ ∃ x : X, Metric.closedBall x r ⊆ K}

theorem inradius_def (K : Set X) :
    inradius K = sSup {r : ℝ | 0 ≤ r ∧ ∃ x : X, Metric.closedBall x r ⊆ K} := by rfl

/-- `inradius K` is always nonnegative. -/
theorem inradius_nonneg (K : Set X) : 0 ≤ inradius K := Real.sSup_nonneg fun _ hr ↦ hr.1

/-- Monotonicity of `inradius` when the target set has bounded admissible radii. -/
theorem inradius_mono {K L : Set X} (hKL : K ⊆ L)
    (hLb : BddAbove {r : ℝ | 0 ≤ r ∧ ∃ x : X, Metric.closedBall x r ⊆ L}) :
    inradius K ≤ inradius L := by
  by_cases hK : {r : ℝ | 0 ≤ r ∧ ∃ x : X, Metric.closedBall x r ⊆ K}.Nonempty
  · exact csSup_le_csSup hLb hK fun r ⟨hr, x, hx⟩ ↦ ⟨hr, x, hx.trans hKL⟩
  · rw [inradius_def, Set.not_nonempty_iff_eq_empty.mp hK, Real.sSup_empty]; exact inradius_nonneg L

/-- Any closed ball of radius `r ≥ 0` contained in `K` bounds `inradius K` below. -/
theorem le_inradius_of_closedBall_subset {K : Set X} {x : X} {r : ℝ} (hr : 0 ≤ r)
    (hsub : Metric.closedBall x r ⊆ K)
    (hbdd : BddAbove {s : ℝ | 0 ≤ s ∧ ∃ y : X, Metric.closedBall y s ⊆ K}) :
    r ≤ inradius K := le_csSup hbdd ⟨hr, x, hsub⟩

/-- Isometries preserve `inradius`. -/
theorem inradius_image_isometryEquiv {Y : Type*} [PseudoMetricSpace Y] (Φ : X ≃ᵢ Y) (K : Set X) :
    inradius (Φ '' K) = inradius K := by
  simp only [inradius_def]; congr 1; ext r; constructor
  · rintro ⟨hr, y, hy⟩; refine ⟨hr, Φ.symm y, fun x hx ↦ ?_⟩
    rcases hy (show Φ x ∈ Metric.closedBall y r by
      rw [mem_closedBall, ← Φ.symm.dist_eq, Φ.symm_apply_apply]; exact mem_closedBall.mp hx) with
      ⟨x', hx', hxx'⟩; rwa [← Φ.injective hxx']
  · rintro ⟨hr, x, hx⟩; refine ⟨hr, Φ x, fun y hy ↦ ⟨Φ.symm y, hx (by
      rw [mem_closedBall, ← Φ.dist_eq, Φ.apply_symm_apply]; exact mem_closedBall.mp hy),
      Φ.apply_symm_apply y⟩⟩

/-- If `K` is bounded and omits `z₀ ∉ K`, then `{r ≥ 0 | ∃ x, closedBall x r ⊆ K}` is bounded above
(by `diam (insert z₀ K)`). -/
theorem bddAbove_inradius_set_of_ne_univ {K : Set X} (hKb : Bornology.IsBounded K) {z₀ : X}
    (hz₀ : z₀ ∉ K) : BddAbove {r : ℝ | 0 ≤ r ∧ ∃ x : X, Metric.closedBall x r ⊆ K} := by
  refine ⟨Metric.diam (insert z₀ K), fun r ⟨hr, x, hx⟩ ↦ ?_⟩
  by_contra hgt; push Not at hgt
  exact hz₀ (hx (mem_closedBall.mpr ((Metric.dist_le_diam_of_mem (hKb.insert z₀) (mem_insert _ _)
    (mem_insert_of_mem _ (hx (mem_closedBall_self hr)))).trans hgt.le)))

end Inradius

/-- **Existence of an inscribed open ball** for a nonempty compact set in any metric space. -/
theorem exists_inscribed_openBall {X : Type*} [MetricSpace X] {K : Set X}
    (hKc : IsCompact K) (hKne : K.Nonempty) : ∃ o ∈ K, Metric.ball o (inradius K) ⊆ K := by
  set S := {r : ℝ | 0 ≤ r ∧ ∃ x : X, Metric.closedBall x r ⊆ K}
  have hSne : S.Nonempty := by rcases hKne with ⟨x₀, hx₀⟩; exact ⟨0, le_rfl, x₀, by simpa using hx₀⟩
  by_cases hbdd : BddAbove S
  · have hseq : ∀ k : ℕ, ∃ x ∈ K, Metric.closedBall x (inradius K - 1 / ((k : ℝ) + 1)) ⊆ K :=
      fun k ↦ by
        rcases exists_lt_of_lt_csSup hSne (show inradius K - 1 / ((k : ℝ) + 1) < sSup S by
          rw [inradius_def]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]) with
          ⟨r, ⟨hr0, x, hx⟩, hrlt⟩
        exact ⟨x, hx (mem_closedBall_self hr0), (closedBall_subset_closedBall hrlt.le).trans hx⟩
    choose x hxK hxball using hseq
    obtain ⟨o, hoK, φ, hφ, hlim⟩ := hKc.tendsto_subseq hxK
    refine ⟨o, hoK, fun y hy ↦ ?_⟩
    set ε := inradius K - dist y o; have hε : 0 < ε := sub_pos.mpr (mem_ball.mp hy)
    have h1 := (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)
    have h2 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hφ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε))
    rcases (h1.and h2).exists with ⟨k, hk1, hk2⟩; dsimp only [comp_apply] at hk1 hk2
    refine hxball (φ k) (mem_closedBall.mpr ?_)
    have htri := dist_triangle y o (x (φ k)); rw [dist_comm o (x (φ k))] at htri; linarith
  · rcases hKne with ⟨x₀, hx₀⟩
    exact ⟨x₀, hx₀, by
      rw [inradius_def, Real.sSup_of_not_bddAbove hbdd, Metric.ball_zero]; exact empty_subset _⟩

/-- **Existence of an inscribed closed ball** in any metric space where closed balls are closures
of open balls (in particular Euclidean, spherical, and hyperbolic spaces). -/
theorem exists_inscribed_ball {X : Type*} [MetricSpace X] {K : Set X}
    (hKc : IsCompact K) (hKne : K.Nonempty)
    (hclosure : ∀ o : X, closure (Metric.ball o (inradius K)) = Metric.closedBall o (inradius K)) :
    ∃ o ∈ K, Metric.closedBall o (inradius K) ⊆ K := by
  obtain ⟨o, hoK, hball⟩ := exists_inscribed_openBall hKc hKne
  exact ⟨o, hoK, (hclosure o) ▸ closure_minimal hball hKc.isClosed⟩

section BallClosures

variable {n : ℕ}
local notation "E₁" => EuclideanSpace ℝ (Fin (n + 1))
local notation "M" => ℝ × EuclideanSpace ℝ (Fin n)

private lemma tendsto_inv_add_two : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
    fun k ↦ by dsimp only [comp_apply]; push_cast; ring_nf

private lemma tendsto_convex_inv_add_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] (p o : V) :
    Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / ((k : ℝ) + 2)) • p + ((1 : ℝ) / ((k : ℝ) + 2)) • o)
      atTop (𝓝 p) := by
  simpa only [sub_zero, one_smul, zero_smul, add_zero] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_add_two).smul_const p).add
      (tendsto_inv_add_two.smul_const o)

private lemma tendsto_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {u : ℕ → X} {a : X} (hu : Tendsto (fun k ↦ h (u k)) atTop (𝓝 (h a))) :
    Tendsto u atTop (𝓝 a) := by
  have h1 := (h.symm.continuous.tendsto _).comp hu
  rw [Homeomorph.symm_apply_apply] at h1; exact h1.congr fun k ↦ h.symm_apply_apply (u k)

/-- In `SphereSpace n c` (`0 < c`), for `0 < r < π / √c`, the closure of an open ball equals
the corresponding closed ball. -/
theorem closure_ball_eq_closedBall_sphereSpace {c r : ℝ} (hc : 0 < c) (hr0 : 0 < r)
    (hr : r < Real.pi / Real.sqrt c) (o : SphereSpace n c) :
    closure (Metric.ball o r) = Metric.closedBall o r := by
  refine subset_antisymm closure_ball_subset_closedBall fun p hp ↦ ?_
  rcases (mem_closedBall.mp hp).lt_or_eq with hlt | heq
  · exact subset_closure (mem_ball.mpr hlt)
  · have hs := Real.sqrt_pos.mpr hc; have hθ0 : 0 < Real.sqrt c * r := mul_pos hs hr0
    have hθpi : Real.sqrt c * r < Real.pi := by rwa [← lt_div_iff₀' hs]
    set c₀ := ⟪(p.val : E₁), (o.val : E₁)⟫
    have hc₀ : c₀ = Real.cos (Real.sqrt c * r) := by rw [← heq, SphereSpace.cos_sqrt_mul_dist hc]
    have hc₀_lt : c₀ < 1 := hc₀ ▸ Real.cos_zero ▸
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
    have hc₀_gt : -1 < c₀ := hc₀ ▸ Real.cos_pi ▸
      Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθpi
    let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 2)
    let v : ℕ → E₁ := fun k ↦ (1 - t k) • (p.val : E₁) + t k • (o.val : E₁)
    have ht0 : ∀ k, 0 < t k := fun k ↦ by dsimp only [t]; positivity
    have ht1 : ∀ k, t k < 1 := fun k ↦ by dsimp only [t]; rw [div_lt_one (by positivity)]; linarith
    have hvsq : ∀ k, ‖v k‖ ^ 2 = (1 - t k) ^ 2 + 2 * t k * (1 - t k) * c₀ + t k ^ 2 := fun k ↦ by
      dsimp only [v]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ht1 k).le),
        Real.norm_of_nonneg (ht0 k).le, p.norm_val, o.norm_val, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right]; ring
    have hvpos : ∀ k, 0 < ‖v k‖ := fun k ↦ norm_pos_iff.mpr fun h0 ↦ by
      have := hvsq k; rw [h0, norm_zero, zero_pow two_ne_zero] at this
      nlinarith [sq_nonneg (1 - 2 * t k), mul_pos (ht0 k) (sub_pos.mpr (ht1 k))]
    let seq : ℕ → SphereSpace n c := fun k ↦ ⟨⟨‖v k‖⁻¹ • v k, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hvpos k).le),
        inv_mul_cancel₀ (hvpos k).ne']⟩⟩
    have hmem : ∀ k, seq k ∈ Metric.ball o r := fun k ↦ by
      rw [mem_ball, ← mul_lt_mul_iff_right₀ hs]
      refine (Real.strictAntiOn_cos.lt_iff_gt ⟨hθ0.le, hθpi.le⟩
        (sphereSpace_sqrt_mul_dist_mem_Icc hc _ _)).mp ?_
      rw [SphereSpace.cos_sqrt_mul_dist hc, ← hc₀]
      have hin : ⟪((seq k).val : E₁), (o.val : E₁)⟫ = ‖v k‖⁻¹ * ((1 - t k) * c₀ + t k) := by
        change ⟪‖v k‖⁻¹ • v k, _⟫ = _
        simp only [v, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, o.norm_val,
          one_pow, mul_one]; rfl
      rw [hin, lt_inv_mul_iff₀ (hvpos k), mul_comm]
      have hid : ((1 - t k) * c₀ + t k) ^ 2 - (c₀ * ‖v k‖) ^ 2 =
          t k * (1 - c₀ ^ 2) * (t k + 2 * (1 - t k) * c₀) := by rw [mul_pow, hvsq k]; ring
      have h1mc : 0 < 1 - c₀ ^ 2 := by nlinarith
      rcases le_or_gt 0 c₀ with hc0 | hc0
      · have hpos := mul_pos (mul_pos (ht0 k) h1mc)
          (by nlinarith [ht0 k, ht1 k] : 0 < t k + 2 * (1 - t k) * c₀)
        exact (sq_lt_sq₀ (mul_nonneg hc0 (hvpos k).le)
          (by nlinarith [ht0 k, ht1 k])).mp (by linarith)
      · rcases le_or_gt 0 ((1 - t k) * c₀ + t k) with hL | hL
        · exact (mul_neg_of_neg_of_pos hc0 (hvpos k)).trans_le hL
        · have hlt' := mul_neg_of_pos_of_neg (mul_pos (ht0 k) h1mc)
            (by nlinarith [ht1 k] : t k + 2 * (1 - t k) * c₀ < 0)
          linarith [(sq_lt_sq₀ (by linarith) (by nlinarith [hvpos k])).mp
            (show (-((1 - t k) * c₀ + t k)) ^ 2 < (-(c₀ * ‖v k‖)) ^ 2 by nlinarith)]
    have hv_lim := tendsto_convex_inv_add_two (p.val : E₁) (o.val : E₁)
    refine mem_closure_of_tendsto (tendsto_of_homeomorph (SphereSpace.toSphereHomeomorph n c) ?_)
      (Eventually.of_forall hmem)
    simp only [SphereSpace.toSphereHomeomorph_apply]; rw [tendsto_subtype_rng]
    simpa only [p.norm_val, inv_one, one_smul] using
      (hv_lim.norm.inv₀ (by rw [p.norm_val]; exact one_ne_zero)).smul hv_lim

/-- In `HyperbolicSpace n c` (`c < 0`), for `0 < r`, the closure of an open ball equals the
corresponding closed ball. -/
theorem closure_ball_eq_closedBall_hyperbolicSpace {c r : ℝ} (hc : c < 0) (hr0 : 0 < r)
    (o : HyperbolicSpace n c) : closure (Metric.ball o r) = Metric.closedBall o r := by
  refine subset_antisymm closure_ball_subset_closedBall fun p hp ↦ ?_
  rcases (mem_closedBall.mp hp).lt_or_eq with hlt | heq
  · exact subset_closure (mem_ball.mpr hlt)
  · have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc); set C := Real.cosh (Real.sqrt (-c) * r)
    have hC : 1 < C := Real.one_lt_cosh.mpr (mul_pos hs hr0).ne'
    have hpo : TauCeti.lorentzForm (p.toHyperboloid : M) (o.toHyperboloid : M) = -C := by
      have h := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p o; rw [heq] at h; linarith
    let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 2)
    let v : ℕ → M := fun k ↦ (1 - t k) • (p.toHyperboloid : M) + t k • (o.toHyperboloid : M)
    have ht0 : ∀ k, 0 < t k := fun k ↦ by dsimp only [t]; positivity
    have ht1 : ∀ k, t k < 1 := fun k ↦ by dsimp only [t]; rw [div_lt_one (by positivity)]; linarith
    have hv_cone : ∀ k, v k ∈ TauCeti.futureCone (EuclideanSpace ℝ (Fin n)) := fun k ↦ by
      rw [TauCeti.mem_futureCone]
      have htri := norm_add_le ((1 - t k) • (p.toHyperboloid : M).2) (t k • (o.toHyperboloid : M).2)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ht1 k).le),
        Real.norm_of_nonneg (ht0 k).le] at htri
      change ‖(1 - t k) • _ + t k • _‖ < (1 - t k) * _ + t k * _
      rw [HyperbolicSpace.toHyperboloid_def, HyperbolicSpace.toHyperboloid_def] at htri ⊢
      nlinarith [ht0 k, ht1 k, TauCeti.mem_futureCone.mp p.val.mem_futureCone,
        TauCeti.mem_futureCone.mp o.val.mem_futureCone]
    let seq : ℕ → HyperbolicSpace n c := fun k ↦ ⟨HyperboloidSpace.ofHyperboloid
      ⟨TauCeti.hyperboloidNormalize (v k), TauCeti.hyperboloidNormalize_mem (hv_cone k)⟩⟩
    have hmn : ∀ k, TauCeti.minkowskiNormSq (v k) =
        (1 - t k) ^ 2 + 2 * t k * (1 - t k) * C + t k ^ 2 := fun k ↦ by
      have h := TauCeti.lorentzForm_self (v k)
      simp only [v, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one,
        TauCeti.lorentzForm_comm (o.toHyperboloid : M) p.toHyperboloid, hpo] at h; linarith
    have hmem : ∀ k, seq k ∈ Metric.ball o r := fun k ↦ by
      rw [mem_ball, ← mul_lt_mul_iff_right₀ hs]
      have hms_pos := TauCeti.minkowskiNormSq_pos (hv_cone k)
      have hcosh_lt : Real.cosh (Real.sqrt (-c) * dist (seq k) o) < C := by
        rw [HyperbolicSpace.cosh_sqrt_neg_mul_dist hc, HyperbolicSpace.toHyperboloid_def]
        change -TauCeti.lorentzForm (TauCeti.hyperboloidNormalize (v k)) _ < C
        rw [TauCeti.hyperboloidNormalize_def, map_smul, smul_apply, smul_eq_mul,
          neg_mul_eq_mul_neg, inv_mul_lt_iff₀ (Real.sqrt_pos.mpr hms_pos)]
        have hvo : -TauCeti.lorentzForm (v k) (o.toHyperboloid : M) = (1 - t k) * C + t k := by
          simp only [v, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
            TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one, hpo]; ring
        rw [hvo]; refine (sq_lt_sq₀ (by nlinarith [ht0 k, ht1 k]) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt hms_pos.le, hmn k]
        have hid : ((1 - t k) ^ 2 + 2 * t k * (1 - t k) * C + t k ^ 2) * C ^ 2 -
            ((1 - t k) * C + t k) ^ 2 = t k * (C ^ 2 - 1) * (t k + 2 * (1 - t k) * C) := by ring
        linarith [mul_pos (mul_pos (ht0 k) (by nlinarith : 0 < C ^ 2 - 1))
          (by nlinarith [ht0 k, ht1 k] : 0 < t k + 2 * (1 - t k) * C)]
      have hlt := Real.cosh_lt_cosh.mp hcosh_lt
      rwa [abs_of_nonneg (mul_nonneg hs.le dist_nonneg),
        abs_of_nonneg (mul_nonneg hs.le hr0.le)] at hlt
    have hv_lim := tendsto_convex_inv_add_two (p.toHyperboloid : M) (o.toHyperboloid : M)
    have hmn_lim : Tendsto (fun k ↦ TauCeti.minkowskiNormSq (v k)) atTop (𝓝 1) := by
      have h1 : (p.toHyperboloid : M).1 ^ 2 - ‖(p.toHyperboloid : M).2‖ ^ 2 = 1 := by
        rw [← TauCeti.minkowskiNormSq_def, HyperbolicSpace.toHyperboloid_def]
        exact p.val.minkowskiNormSq_eq_one
      simp_rw [TauCeti.minkowskiNormSq_def]
      exact h1 ▸ (((continuous_fst.tendsto _ |>.comp hv_lim).pow 2).sub
        (((continuous_snd.tendsto _ |>.comp hv_lim).norm).pow 2))
    refine mem_closure_of_tendsto (tendsto_of_homeomorph (HyperbolicSpace.homeomorphEuclidean n c)
      ?_) (Eventually.of_forall hmem)
    have hval : (fun k ↦ HyperbolicSpace.homeomorphEuclidean n c (seq k)) =
        fun k ↦ (Real.sqrt (TauCeti.minkowskiNormSq (v k)))⁻¹ • (v k).2 := funext fun k ↦ by
      rw [HyperbolicSpace.homeomorphEuclidean_apply, HyperbolicSpace.toHyperboloid_def]
      change (TauCeti.hyperboloidNormalize (v k)).2 = _; rw [TauCeti.hyperboloidNormalize_def]; rfl
    rw [hval, HyperbolicSpace.homeomorphEuclidean_apply]
    simpa only [comp_apply, Real.sqrt_one, inv_one, one_smul] using
      ((Real.continuous_sqrt.tendsto 1 |>.comp hmn_lim).inv₀
        (by rw [Real.sqrt_one]; exact one_ne_zero)).smul (continuous_snd.tendsto _ |>.comp hv_lim)

end BallClosures

/-! ### Carathéodory Touching Lemmas -/

section Caratheodory

private lemma dist_eq_of_mem_closedBall_sdiff_interior {X : Type*} [MetricSpace X] {K : Set X}
    {o x : X} {r : ℝ} (hball : Metric.closedBall o r ⊆ K)
    (hx : x ∈ Metric.closedBall o r \ interior K) : dist x o = r :=
  le_antisymm (mem_closedBall.mp hx.1) <| not_lt.mp fun hlt ↦ hx.2
    (interior_maximal (Metric.ball_subset_closedBall.trans hball) isOpen_ball (mem_ball.mpr hlt))

private lemma closedBall_subset_image_isometry {X : Type*} [MetricSpace X] (Φ : X ≃ᵢ X)
    {K : Set X} {o o' : X} {r : ℝ} (ho : Φ o = o') (hball : Metric.closedBall o r ⊆ K) :
    Metric.closedBall o' r ⊆ Φ '' K := fun y hy ↦ ⟨Φ.symm y, hball (by
  rw [mem_closedBall, ← Φ.dist_eq, Φ.apply_symm_apply, ho]; exact mem_closedBall.mp hy),
  Φ.apply_symm_apply y⟩

private lemma symm_mem_frontier_of_mem_frontier_image {X : Type*} [MetricSpace X]
    (Φ : X ≃ᵢ X) {K : Set X} {x : X} (hx : x ∈ frontier (Φ '' K)) : Φ.symm x ∈ frontier K := by
  have hfr : x ∈ frontier (Φ.toHomeomorph '' K) := hx
  rw [← Φ.toHomeomorph.image_frontier] at hfr
  rcases hfr with ⟨y, hy, hyx⟩; have hyx' : Φ y = x := hyx; rwa [← hyx', Φ.symm_apply_apply]

private lemma touching_contradiction_of_shift {X : Type*} [MetricSpace X] [ProperSpace X]
    {K : Set X} {o : X} {r : ℝ} (hKc : IsCompact K) (hr : 0 < r)
    (hball : Metric.closedBall o r ⊆ K) (hmax : r = inradius K)
    (center : ℕ → X) (hcenter : Tendsto center atTop (𝓝 o))
    (hstep : ∀ (x : ℕ → X) (x₀ : X) (φ : ℕ → ℕ), StrictMono φ →
      (∀ k, x k ∈ Metric.closedBall (center k) (r + 1 / ((k : ℝ) + 1) ^ 2)) →
      Tendsto (x ∘ φ) atTop (𝓝 x₀) → x₀ ∈ Metric.closedBall o r \ interior K →
      ∃ j, x (φ j) ∈ Metric.closedBall o r) : False := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : X, z₀ ∉ K := by
    by_contra h; push Not at h
    have hnb : ¬ BddAbove {s : ℝ | 0 ≤ s ∧ ∃ y : X, Metric.closedBall y s ⊆ K} := fun ⟨M, hM⟩ ↦
      by linarith [le_max_left (M + 1) 0, hM ⟨le_max_right (M + 1) 0, o, fun y _ ↦ h y⟩]
    rw [inradius_def, Real.sSup_of_not_bddAbove hnb] at hmax; linarith
  have hsub : ∃ k : ℕ, Metric.closedBall (center k) (r + 1 / ((k : ℝ) + 1) ^ 2) ⊆ K := by
    by_contra hno; push Not at hno; choose x hxball hxnK using fun k ↦ Set.not_subset.mp (hno k)
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hcenter 1 one_pos).exists_forall_of_atTop
    have hbdd : ∀ k, x (k + N) ∈ Metric.closedBall o (r + 2) := fun k ↦ mem_closedBall.mpr (by
      have h1 : (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) (k + N)]
      linarith [dist_triangle (x (k + N)) (center (k + N)) o,
        mem_closedBall.mp (hxball (k + N)), hN (k + N) (Nat.le_add_left N k)])
    obtain ⟨x₀, _, ψ, hψ, hlim⟩ := (isCompact_closedBall o (r + 2)).tendsto_subseq hbdd
    let φ : ℕ → ℕ := fun j ↦ ψ j + N
    have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N
    have hx₀_ball : x₀ ∈ Metric.closedBall o r := by
      have hsq : Tendsto (fun j ↦ (1 : ℝ) / ((φ j : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
        have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).pow 2
        rw [zero_pow two_ne_zero] at h; exact h.congr fun j ↦ by simp
      exact le_of_tendsto_of_tendsto (hlim.dist (hcenter.comp hφ.tendsto_atTop))
        (by simpa only [add_zero] using (tendsto_const_nhds (x := r)).add hsq)
        (Eventually.of_forall fun j ↦ mem_closedBall.mp (hxball (φ j)))
    have hx₀_nint : x₀ ∉ interior K := fun hint ↦ by
      rcases (hlim.eventually (isOpen_interior.mem_nhds hint)).exists with ⟨j, hj⟩
      exact hxnK (φ j) (interior_subset hj)
    obtain ⟨j, hj⟩ := hstep x x₀ φ hφ hxball hlim ⟨hx₀_ball, hx₀_nint⟩; exact hxnK (φ j) (hball hj)
  rcases hsub with ⟨k, hk⟩
  have hle := le_inradius_of_closedBall_subset (by positivity) hk
    (bddAbove_inradius_set_of_ne_univ hKc.isBounded hz₀)
  linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) ^ 2 by positivity]

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "E₁" => EuclideanSpace ℝ (Fin (n + 1))
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
local notation "M" => ℝ × EuclideanSpace ℝ (Fin n)

private lemma isCompact_sphere_preimage {X : Type*} [TopologicalSpace X] {f : S₁ → X}
    (hf : Continuous f) {K : Set X} : IsCompact {q : S₁ | f q ∈ frontier K} := by
  have : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  exact isCompact_univ.of_isClosed_subset (isClosed_frontier.preimage hf) (subset_univ _)

private lemma tendsto_inv_add_one_comp {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun j ↦ (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop

private def mkUnitSphere {v : E} {s : ℝ} (hs : 0 < s) (hv : ‖v‖ = s) : S₁ := ⟨s⁻¹ • v, by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), hv,
    inv_mul_cancel₀ hs.ne']⟩

/-- **Abstract Carathéodory hemisphere-blocking lemma**: if a compact set `S` on the unit sphere in
`ℝⁿ` (`n ≥ 1`) is not contained in any open hemisphere, then `S` contains a nonempty finite subset
`Q` of cardinality `≤ n + 1` not contained in any open hemisphere. -/
theorem exists_finset_not_subset_openHemisphere (hn : 1 ≤ n) {S : Set S₁} (hSc : IsCompact S)
    (hS : ∀ u : S₁, ¬ S ⊆ Metric.openHemisphere (u : E)) :
    ∃ Q : Finset S₁, (Q : Set S₁) ⊆ S ∧ Q.Nonempty ∧ Q.card ≤ n + 1 ∧
      ∀ u : S₁, ¬ (Q : Set S₁) ⊆ Metric.openHemisphere (u : E) := by
  classical
  have h0_mem : (0 : E) ∈ convexHull ℝ (Subtype.val '' S) := by
    by_contra h0
    obtain ⟨f, t, hft0, hft⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      (hSc.image continuous_subtypeVal).convexHull.isClosed h0
    simp only [map_zero] at hft0; set v := (InnerProductSpace.toDual ℝ E).symm f
    have hfv : ∀ x : E, f x = ⟪v, x⟫ := fun x ↦
      (InnerProductSpace.toDual_symm_apply (x := x) (y := f)).symm
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ by
      rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · exact hS ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩ (empty_subset _)
      · have hpos := hft (x₀ : _) (subset_convexHull ℝ _ (mem_image_of_mem _ hx₀))
        rw [hfv, hv0, inner_zero_left] at hpos; linarith
    refine hS (mkUnitSphere hvn rfl) fun x hx ↦ Metric.mem_openHemisphere.mpr ?_
    have hpos := hft (x : _) (subset_convexHull ℝ _ (mem_image_of_mem _ hx))
    rw [hfv] at hpos; change 0 < ⟪(x : E), ‖v‖⁻¹ • v⟫
    rw [real_inner_smul_right, real_inner_comm]; exact mul_pos (inv_pos.mpr hvn) (hft0.trans hpos)
  obtain ⟨ι, _, z, w, hzs, haff, hw_pos, hw_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_mem
  choose g hgS hgval using fun i : ι ↦ (hzs (mem_range_self i) : ∃ s ∈ S, (s : E) = z i)
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have : IsEmpty ι := Finset.univ_eq_empty_iff.mp h; simp at hw_sum
  refine ⟨Finset.univ.image g, fun s hs ↦ ?_, hne.image g, ?_, fun u hu ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hs) with ⟨i, _, rfl⟩; exact hgS i
  · calc (Finset.univ.image g).card ≤ Fintype.card ι := Finset.card_image_le
      _ ≤ Module.finrank ℝ E + 1 :=
          haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      _ = n + 1 := by rw [finrank_euclideanSpace_fin]
  · have hpos_sum : 0 < ∑ i : ι, w i * ⟪(g i : E), (u : _)⟫ :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hw_pos i) (Metric.mem_openHemisphere.mp
        (hu (Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ i)))))) hne
    have hzero : ∑ i : ι, w i * ⟪(g i : E), (u : _)⟫ = 0 := by
      have := congrArg (fun x : E ↦ ⟪x, (u : _)⟫) hcomb
      simp only [inner_zero_left, sum_inner, real_inner_smul_left] at this
      simpa only [hgval] using this
    linarith

/-- **Carathéodory Touching Lemma in $\mathbb{R}^n$**: if `closedBall o r ⊆ K` is a maximal
inscribed ball (`r = inradius K > 0`) of a compact set `K ⊆ ℝⁿ` (`n ≥ 1`), then there exists a
nonempty finite set `Q ⊆ S^{n-1}` of cardinality `≤ n + 1` of unit touching directions
(`o + r • q ∈ frontier K`) not contained in any open hemisphere. -/
theorem exists_finset_touching_euclidean (hn : 1 ≤ n) {K : Set E} (hKc : IsCompact K) {o : E}
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall o r ⊆ K) (hmax : r = inradius K) :
    ∃ Q : Finset S₁, (∀ q ∈ Q, o + r • (q : E) ∈ frontier K) ∧ Q.Nonempty ∧ Q.card ≤ n + 1 ∧
      ∀ u : S₁, ¬ (Q : Set S₁) ⊆ Metric.openHemisphere (u : E) := by
  let S : Set S₁ := {q | o + r • (q : E) ∈ frontier K}
  have hSc : IsCompact S := isCompact_sphere_preimage (f := fun q : S₁ ↦ o + r • (q : E))
    (by fun_prop)
  have hS : ∀ u : S₁, ¬ S ⊆ Metric.openHemisphere (u : E) := fun u hu ↦ by
    have hcenter : Tendsto (fun k : ℕ ↦ o + (-(1 / ((k : ℝ) + 1))) • (u : E)) atTop (𝓝 o) := by
      simpa only [neg_zero, zero_smul, add_zero] using (tendsto_const_nhds (x := o)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.smul_const (u : E))
    refine touching_contradiction_of_shift hKc hr hball hmax _ hcenter fun x x₀ φ hφ hxball hlim
      hx₀ ↦ ?_
    have hnorm₀ : ‖x₀ - o‖ = r := by
      simpa [dist_eq_norm] using dist_eq_of_mem_closedBall_sdiff_interior hball hx₀
    let q₀ : S₁ := mkUnitSphere hr hnorm₀
    have hq₀S : q₀ ∈ S := by
      change o + r • (r⁻¹ • (x₀ - o)) ∈ frontier K
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      exact ⟨subset_closure (hball hx₀.1), hx₀.2⟩
    have hpos₀ : 0 < ⟪x₀ - o, (u : E)⟫ := by
      have h := Metric.mem_openHemisphere.mp (hu hq₀S)
      change 0 < ⟪r⁻¹ • (x₀ - o), (u : E)⟫ at h
      rw [real_inner_smul_left] at h; exact (mul_pos_iff_of_pos_left (inv_pos.mpr hr)).mp h
    set α := ⟪x₀ - o, (u : E)⟫
    have h1 : ∀ᶠ j in atTop, α / 2 < ⟪x (φ j) - o, (u : E)⟫ :=
      (((continuous_id.sub continuous_const).inner continuous_const).continuousAt.tendsto.comp
        hlim).eventually (lt_mem_nhds (half_lt_self hpos₀))
    have h2 := (tendsto_inv_add_one_comp hφ).eventually
      (gt_mem_nhds (lt_min one_pos (show 0 < α / (2 * r + 2) by positivity)))
    rcases (h1.and h2).exists with ⟨j, hj_in, hj_t⟩
    set t := (1 : ℝ) / ((φ j : ℝ) + 1); have ht : 0 < t := by positivity
    have ht1 : t < 1 := hj_t.trans_le (min_le_left _ _)
    have hta : t < α / (2 * r + 2) := hj_t.trans_le (min_le_right _ _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [dist_eq_norm, sub_add_eq_sub_sub, neg_smul, sub_neg_eq_add] using
        mem_closedBall.mp (hxball (φ j))) 2
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.le, norm_eq_of_mem_sphere u, mul_one,
      real_inner_smul_right, ← one_div_pow] at hsq
    change ‖x (φ j) - o‖ ^ 2 + 2 * (t * ⟪x (φ j) - o, (u : E)⟫) + t ^ 2 ≤ (r + t ^ 2) ^ 2 at hsq
    have hsmall : (2 * r + 1) * t ^ 2 < t * α := by
      have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hta ht)
        (by positivity : 0 < 2 * r + 2)
      rw [show t * (α / (2 * r + 2)) * (2 * r + 2) = t * α by
        field_simp [show (2 * r + 2 : ℝ) ≠ 0 by positivity]] at hmul; nlinarith
    have hlt4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t, show t ^ 2 ≤ 1 by nlinarith]
    exact ⟨j, mem_closedBall.mpr (by
      rw [dist_eq_norm]; exact (sq_le_sq₀ (norm_nonneg _) hr.le).mp (by nlinarith))⟩
  obtain ⟨Q, hQS, hQne, hQcard, hQhemi⟩ := exists_finset_not_subset_openHemisphere hn hSc hS
  exact ⟨Q, fun q hq ↦ hQS hq, hQne, hQcard, hQhemi⟩

/-- Canonical equatorial embedding `ℝⁿ → ℝⁿ⁺¹` orthogonal to `SphereSpace.northPole`. -/
def sphereEquatorialLift (v : E) : E₁ := WithLp.toLp 2 (Fin.snoc (fun i ↦ v i) 0)

theorem sphereEquatorialLift_def (v : E) :
    sphereEquatorialLift v = WithLp.toLp 2 (Fin.snoc (fun i ↦ v i) 0) := by rfl

/-- `sphereEquatorialLift v` is orthogonal to `SphereSpace.northPole`. -/
theorem inner_sphereEquatorialLift_northPole {c : ℝ} (v : E) :
    ⟪sphereEquatorialLift v, ((SphereSpace.northPole : SphereSpace n c).val : E₁)⟫ = 0 := by
  simp [sphereEquatorialLift_def, PiLp.inner_apply, EuclideanSpace.single, Fin.snoc_last]

@[simp, grind =] theorem inner_sphereEquatorialLift (u v : E) :
    ⟪sphereEquatorialLift u, sphereEquatorialLift v⟫ = ⟪u, v⟫ := by
  simp [sphereEquatorialLift_def, PiLp.inner_apply, Fin.sum_univ_castSucc]

@[simp, grind =] theorem norm_sphereEquatorialLift (v : E) : ‖sphereEquatorialLift v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_sphereEquatorialLift]

private lemma sphere_unit_comb_norm {a b : E₁} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (θ : ℝ) : Real.cos θ • a + Real.sin θ • b ∈ Metric.sphere (0 : E₁) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ha, hb,
    mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hab]
  linarith [Real.sin_sq_add_cos_sq θ]

/-- Spherical geodesic exponential at `northPole`: moves distance `r` along unit tangent `q`. -/
def sphereNorthExp (c r : ℝ) (q : S₁) : SphereSpace n c :=
  ⟨⟨Real.cos (Real.sqrt c * r) • ((SphereSpace.northPole : SphereSpace n c).val : E₁) +
    Real.sin (Real.sqrt c * r) • sphereEquatorialLift (q : E),
    sphere_unit_comb_norm (SphereSpace.northPole : SphereSpace n c).norm_val
      (by simp [norm_eq_of_mem_sphere q])
      (by rw [real_inner_comm]; exact inner_sphereEquatorialLift_northPole (c := c) _) _⟩⟩

@[simp, grind =] theorem coe_val_sphereNorthExp (c r : ℝ) (q : S₁) :
    ((sphereNorthExp c r q).val : E₁) = Real.cos (Real.sqrt c * r) •
      EuclideanSpace.single (Fin.last n) 1 +
      Real.sin (Real.sqrt c * r) • sphereEquatorialLift (q : E) := by
  simp only [sphereNorthExp, SphereSpace.coe_val_northPole]

private lemma sphere_touching_shift_step {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hrpi : r < Real.pi / Real.sqrt c) {K' : Set (SphereSpace n c)}
    (hball' : Metric.closedBall SphereSpace.northPole r ⊆ K') (u : S₁)
    (hu : {q : S₁ | sphereNorthExp c r q ∈ frontier K'} ⊆ Metric.openHemisphere (u : E))
    (center : ℕ → SphereSpace n c)
    (hcenter_val : ∀ k, ((center k).val : E₁) =
      Real.cos (-((1 : ℝ) / ((k : ℝ) + 1))) • ((SphereSpace.northPole : SphereSpace n c).val : E₁) +
      Real.sin (-((1 : ℝ) / ((k : ℝ) + 1))) • sphereEquatorialLift (u : E))
    (x : ℕ → SphereSpace n c) (x₀ : SphereSpace n c) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hxball : ∀ k, x k ∈ Metric.closedBall (center k) (r + 1 / ((k : ℝ) + 1) ^ 2))
    (hx_lim : Tendsto (x ∘ φ) atTop (𝓝 x₀))
    (hx₀ : x₀ ∈ Metric.closedBall SphereSpace.northPole r \ interior K') :
    ∃ j, x (φ j) ∈ Metric.closedBall SphereSpace.northPole r := by
  have hs := Real.sqrt_pos.mpr hc
  have hθpi : Real.sqrt c * r < Real.pi := by rwa [← lt_div_iff₀' hs]
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs hr) hθpi
  set eu := sphereEquatorialLift (u : E); set np : SphereSpace n c := SphereSpace.northPole
  have heu_orth : ⟪(np.val : E₁), eu⟫ = 0 := by
    rw [real_inner_comm]; exact inner_sphereEquatorialLift_northPole _
  have hx_last : (x₀.val : E₁) (Fin.last n) = Real.cos (Real.sqrt c * r) := by
    have hcos := SphereSpace.cos_sqrt_mul_dist hc x₀ np
    rw [dist_eq_of_mem_closedBall_sdiff_interior hball' hx₀, SphereSpace.coe_val_northPole,
      PiLp.inner_apply] at hcos; simpa [EuclideanSpace.single] using hcos.symm
  let y : E := WithLp.toLp 2 fun j ↦ (x₀.val : E₁) j.castSucc
  have hy_norm : ‖y‖ = Real.sin (Real.sqrt c * r) := by
    have hsum : ∑ i : Fin (n + 1), ((x₀.val : E₁) i) ^ 2 = 1 := by
      have := congrArg (· ^ 2) (EuclideanSpace.norm_eq (x₀.val : E₁) ▸ x₀.norm_val)
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at this
      simpa only [Real.norm_eq_abs, sq_abs] using this
    rw [Fin.sum_univ_castSucc, hx_last] at hsum
    refine (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have : ∑ j : Fin n, ‖y j‖ ^ 2 = ∑ j : Fin n, ((x₀.val : E₁) j.castSucc) ^ 2 := by
      congr 1; ext j; simp [y, Real.norm_eq_abs, sq_abs]
    rw [this]; linarith [Real.sin_sq_add_cos_sq (Real.sqrt c * r)]
  let q : S₁ := mkUnitSphere hsin_pos hy_norm
  have hqx : sphereNorthExp c r q = x₀ := by
    apply SphereSpace.ext; apply Subtype.ext; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [coe_val_sphereNorthExp, sphereEquatorialLift_def, Fin.snoc_last, hx_last]
    · simp [coe_val_sphereNorthExp, sphereEquatorialLift_def, Fin.snoc_castSucc, q, mkUnitSphere, y,
        mul_inv_cancel_left₀ hsin_pos.ne']
  have hpos₀ : 0 < ⟪(x₀.val : E₁), eu⟫ := by
    have hqpos := Metric.mem_openHemisphere.mp (hu (show sphereNorthExp c r q ∈ frontier K' from
      hqx.symm ▸ ⟨subset_closure (hball' hx₀.1), hx₀.2⟩))
    rw [← hqx, coe_val_sphereNorthExp, ← SphereSpace.coe_val_northPole (c := c), inner_add_left,
      real_inner_smul_left, real_inner_smul_left, heu_orth, mul_zero, zero_add,
      inner_sphereEquatorialLift]; exact mul_pos hsin_pos hqpos
  set α := ⟪(x₀.val : E₁), eu⟫
  have h1 : ∀ᶠ j in atTop, α / 2 < ⟪((x (φ j)).val : E₁), eu⟫ := by
    simpa only [comp_apply, SphereSpace.toSphereHomeomorph_apply] using
      ((((continuous_subtypeVal.comp (SphereSpace.toSphereHomeomorph n c).continuous).inner
        continuous_const).continuousAt.tendsto.comp hx_lim).eventually (lt_mem_nhds
        (by rw [comp_apply, SphereSpace.toSphereHomeomorph_apply]; exact half_lt_self hpos₀)))
  have h2 := (tendsto_inv_add_one_comp hφ).eventually (gt_mem_nhds (lt_min
    (show (0 : ℝ) < Real.pi / 4 by positivity)
    (lt_min (by linarith [mul_pos hs (sub_pos.mpr hrpi)] :
      0 < Real.sqrt c * (Real.pi / Real.sqrt c - r) / 2)
      (show 0 < α / (4 * (Real.sqrt c + 1)) by positivity))))
  have h3 : ∀ᶠ j in atTop, ((1 : ℝ) / ((φ j : ℝ) + 1)) ^ 2 < (Real.pi / Real.sqrt c - r) / 2 := by
    have h := (tendsto_inv_add_one_comp hφ).pow 2; rw [zero_pow two_ne_zero] at h
    exact h.eventually (gt_mem_nhds (half_pos (sub_pos.mpr hrpi)))
  rcases (h1.and (h2.and h3)).exists with ⟨j, hj_in, hj_t, hj_sq⟩
  set t := (1 : ℝ) / ((φ j : ℝ) + 1); have ht_pos : 0 < t := by positivity
  have ht_le_pi4 : t ≤ Real.pi / 4 := (hj_t.trans_le (min_le_left _ _)).le
  have ht_lt_αs : t < α / (4 * (Real.sqrt c + 1)) :=
    (hj_t.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hcos_ge : Real.cos (Real.sqrt c * (r + t ^ 2)) ≤
      Real.cos t * ⟪((x (φ j)).val : E₁), (np.val : E₁)⟫ -
      Real.sin t * ⟪((x (φ j)).val : E₁), eu⟫ := by
    have hle := Real.strictAntiOn_cos.antitoneOn (sphereSpace_sqrt_mul_dist_mem_Icc hc _ _)
      ⟨mul_nonneg hs.le (by positivity), (mul_le_mul_of_nonneg_left
        (show r + t ^ 2 ≤ Real.pi / Real.sqrt c by linarith) hs.le).trans_eq
        (mul_div_cancel₀ _ hs.ne')⟩
      (mul_le_mul_of_nonneg_left ((mem_closedBall.mp (hxball (φ j))).trans_eq (by simp [t])) hs.le)
    rw [SphereSpace.cos_sqrt_mul_dist hc, hcenter_val, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, Real.cos_neg, Real.sin_neg] at hle; linarith
  have h1mc : 1 - Real.cos t ≤ t ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hsin_lb : t / 2 ≤ Real.sin t := by
    have hj := Real.mul_le_sin ht_pos.le (by linarith [Real.pi_pos])
    have : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_lt_four]
    nlinarith
  have hcos_lip : Real.cos (Real.sqrt c * r) - Real.cos (Real.sqrt c * (r + t ^ 2)) ≤
      Real.sqrt c * t ^ 2 := by
    have h := Real.lipschitzWith_cos.dist_le_mul (Real.sqrt c * r) (Real.sqrt c * (r + t ^ 2))
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      show Real.sqrt c * r - Real.sqrt c * (r + t ^ 2) = -(Real.sqrt c * t ^ 2) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hs.le (sq_nonneg t))] at h; exact (le_abs_self _).trans h
  have hxn_abs : |⟪((x (φ j)).val : E₁), (np.val : E₁)⟫| ≤ 1 := by
    simpa [(x (φ j)).norm_val, np.norm_val] using
      abs_real_inner_le_norm ((x (φ j)).val : E₁) (np.val : E₁)
  have hsmall : Real.sqrt c * t ^ 2 + t ^ 2 / 2 < t * α / 4 := by
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht_lt_αs ht_pos)
      (by positivity : 0 < Real.sqrt c + 1)
    rw [show t * (α / (4 * (Real.sqrt c + 1))) * (Real.sqrt c + 1) = t * α / 4 by
      field_simp [show Real.sqrt c + 1 ≠ 0 by positivity]] at hmul; nlinarith
  refine ⟨j, mem_closedBall.mpr ?_⟩; rw [← mul_le_mul_iff_right₀ hs]
  refine (Real.strictAntiOn_cos.le_iff_ge ⟨mul_nonneg hs.le hr.le, hθpi.le⟩
    (sphereSpace_sqrt_mul_dist_mem_Icc hc _ _)).mp ?_
  rw [SphereSpace.cos_sqrt_mul_dist hc]; have := (abs_le.mp hxn_abs).1
  nlinarith [Real.cos_le_one t]

/-- **Carathéodory Touching Lemma in `SphereSpace n c`** (`0 < c`, `1 ≤ n`): if
`closedBall o r ⊆ K` is a maximal inscribed ball (`0 < r = inradius K < π / √c`) of a compact set
`K ⊆ SphereSpace n c`, then after moving `o` to `northPole` via an isometry `Φ`, there exists a
nonempty finite set `Q ⊆ S^{n-1}` of cardinality `≤ n + 1` of unit touching directions
(`Φ.symm (sphereNorthExp c r q) ∈ frontier K`) not contained in any open hemisphere. -/
theorem exists_finset_touching_sphere (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) {K : Set (SphereSpace n c)}
    (hKc : IsCompact K) {o : SphereSpace n c} {r : ℝ} (hr : 0 < r)
    (hrpi : r < Real.pi / Real.sqrt c) (hball : Metric.closedBall o r ⊆ K) (hmax : r = inradius K) :
    ∃ (Φ : SphereSpace n c ≃ᵢ SphereSpace n c), Φ o = SphereSpace.northPole ∧
      ∃ Q : Finset S₁, (∀ q ∈ Q, Φ.symm (sphereNorthExp c r q) ∈ frontier K) ∧
        Q.Nonempty ∧ Q.card ≤ n + 1 ∧ ∀ u : S₁, ¬ (Q : Set S₁) ⊆ Metric.openHemisphere (u : E) := by
  obtain ⟨e, he⟩ := SphereSpace.exists_isometry_to_northPole o
  set Φ := SphereSpace.ofLinearIsometryEquiv e; set K' := Φ '' K
  have hK'c : IsCompact K' := hKc.image Φ.continuous
  have hball' := closedBall_subset_image_isometry Φ he hball
  have hmax' : r = inradius K' := hmax.trans (inradius_image_isometryEquiv Φ K).symm
  let S : Set S₁ := {q | sphereNorthExp c r q ∈ frontier K'}
  have hcont_lift : Continuous (sphereEquatorialLift (n := n)) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsub : sphereEquatorialLift u - sphereEquatorialLift v = sphereEquatorialLift (u - v) :=
        by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [sphereEquatorialLift_def]
      rw [hsub, norm_sphereEquatorialLift]).continuous
  have hcont_exp : Continuous (sphereNorthExp (n := n) c r) := by
    have hval : Continuous
        (fun q : S₁ ↦ SphereSpace.toSphereHomeomorph n c (sphereNorthExp c r q)) := by
      simp only [SphereSpace.toSphereHomeomorph_apply]
      have hc' : Continuous (fun q : S₁ ↦ ((sphereNorthExp c r q).val : E₁)) :=
        (continuous_const.add ((continuous_const_smul (Real.sin (Real.sqrt c * r))).comp
          (hcont_lift.comp continuous_subtypeVal))).congr
            fun q ↦ (coe_val_sphereNorthExp c r q).symm
      exact (hc'.subtype_mk fun q ↦
          (sphereNorthExp c r q).val.property).congr fun _ ↦ Subtype.ext rfl
    exact ((SphereSpace.toSphereHomeomorph n c).symm.continuous.comp hval).congr
      fun q ↦ (SphereSpace.toSphereHomeomorph n c).symm_apply_apply (sphereNorthExp c r q)
  have hSc : IsCompact S := isCompact_sphere_preimage hcont_exp
  have hS : ∀ u : S₁, ¬ S ⊆ Metric.openHemisphere (u : E) := fun u hu ↦ by
    set eu := sphereEquatorialLift (u : E); set np : SphereSpace n c := SphereSpace.northPole
    have heu_orth : ⟪(np.val : E₁), eu⟫ = 0 := by
      rw [real_inner_comm]; exact inner_sphereEquatorialLift_northPole _
    let center (k : ℕ) : SphereSpace n c :=
      let t := (1 : ℝ) / ((k : ℝ) + 1)
      ⟨⟨Real.cos (-t) • (np.val : E₁) + Real.sin (-t) • eu,
        sphere_unit_comb_norm np.norm_val (by simp [eu, norm_eq_of_mem_sphere u]) heu_orth (-t)⟩⟩
    have hcenter : Tendsto center atTop (𝓝 np) := by
      have h1 : Tendsto (fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      refine tendsto_of_homeomorph (SphereSpace.toSphereHomeomorph n c) ?_
      simp only [SphereSpace.toSphereHomeomorph_apply]; rw [tendsto_subtype_rng]
      simpa only [comp_apply, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero] using
        ((Real.continuous_cos.tendsto 0 |>.comp h1).smul_const (np.val : E₁)).add
          ((Real.continuous_sin.tendsto 0 |>.comp h1).smul_const eu)
    exact touching_contradiction_of_shift hK'c hr hball' hmax' center hcenter
      (sphere_touching_shift_step hc hr hrpi hball' u hu center (fun _ ↦ rfl))
  obtain ⟨Q, hQS, hQne, hQcard, hQhemi⟩ := exists_finset_not_subset_openHemisphere hn hSc hS
  exact ⟨Φ, he, Q, fun q hq ↦ symm_mem_frontier_of_mem_frontier_image Φ (hQS hq),
    hQne, hQcard, hQhemi⟩

/-- Hyperbolic geodesic exponential at `origin`: moves distance `r` along unit tangent `q`. -/
def hyperbolicOriginExp (c r : ℝ) (q : S₁) : HyperbolicSpace n c :=
  ⟨HyperboloidSpace.ofHyperboloid
    ⟨(Real.cosh (Real.sqrt (-c) * r), Real.sinh (Real.sqrt (-c) * r) • (q : E)), by
      rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]; refine ⟨Real.cosh_pos _, ?_⟩
      dsimp only; rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere q, mul_one, sq_abs]
      linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-c) * r)]⟩⟩

@[simp, grind =] theorem coe_toHyperboloid_hyperbolicOriginExp (c r : ℝ) (q : S₁) :
    ((hyperbolicOriginExp c r q).toHyperboloid : M) =
      (Real.cosh (Real.sqrt (-c) * r), Real.sinh (Real.sqrt (-c) * r) • (q : E)) := by
  simp only [hyperbolicOriginExp, HyperbolicSpace.toHyperboloid_def,
    HyperboloidSpace.toHyperboloid_ofHyperboloid]

private lemma hyperbolic_touching_shift_step {c r : ℝ} (hc : c < 0) (hr : 0 < r)
    {K' : Set (HyperbolicSpace n c)} (hball' : Metric.closedBall HyperbolicSpace.origin r ⊆ K')
    (u : S₁)
    (hu : {q : S₁ | hyperbolicOriginExp c r q ∈ frontier K'} ⊆ Metric.openHemisphere (u : E))
    (center : ℕ → HyperbolicSpace n c)
    (hcenter_val : ∀ k, ((center k).toHyperboloid : M) =
      (Real.cosh ((1 : ℝ) / ((k : ℝ) + 1)), (-Real.sinh ((1 : ℝ) / ((k : ℝ) + 1))) • (u : E)))
    (p : ℕ → HyperbolicSpace n c) (p₀ : HyperbolicSpace n c) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hpball : ∀ k, p k ∈ Metric.closedBall (center k) (r + 1 / ((k : ℝ) + 1) ^ 2))
    (hp_lim : Tendsto (p ∘ φ) atTop (𝓝 p₀))
    (hp₀ : p₀ ∈ Metric.closedBall HyperbolicSpace.origin r \ interior K') :
    ∃ j, p (φ j) ∈ Metric.closedBall HyperbolicSpace.origin r := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc); have hθ0 : 0 < Real.sqrt (-c) * r := mul_pos hs hr
  have hsinh_pos : 0 < Real.sinh (Real.sqrt (-c) * r) := Real.sinh_pos_iff.mpr hθ0
  have hp1 : (p₀.toHyperboloid : M).1 = Real.cosh (Real.sqrt (-c) * r) := by
    have hcosh := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p₀ HyperbolicSpace.origin
    rw [dist_eq_of_mem_closedBall_sdiff_interior hball' hp₀,
      HyperbolicSpace.coe_toHyperboloid_origin, TauCeti.lorentzForm_apply] at hcosh
    simp only [inner_zero_right, mul_one, zero_sub, neg_neg] at hcosh; exact hcosh.symm
  have hp2_norm : ‖(p₀.toHyperboloid : M).2‖ = Real.sinh (Real.sqrt (-c) * r) := by
    have hsq := p₀.val.time_sq; rw [← HyperbolicSpace.toHyperboloid_def, hp1] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) hsinh_pos.le).mp
      (by linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-c) * r)])
  let q : S₁ := mkUnitSphere hsinh_pos hp2_norm
  have hqp : hyperbolicOriginExp c r q = p₀ := by
    apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
      coe_toHyperboloid_hyperbolicOriginExp]; refine Prod.ext hp1.symm ?_
    change Real.sinh (Real.sqrt (-c) * r) • ((Real.sinh (Real.sqrt (-c) * r))⁻¹ • _) = _
    rw [smul_smul, mul_inv_cancel₀ hsinh_pos.ne', one_smul]
  have hpos₀ : 0 < ⟪(p₀.toHyperboloid : M).2, (u : E)⟫ := by
    have h := Metric.mem_openHemisphere.mp (hu (show hyperbolicOriginExp c r q ∈ frontier K' from
      hqp.symm ▸ ⟨subset_closure (hball' hp₀.1), hp₀.2⟩))
    change 0 < ⟪(Real.sinh (Real.sqrt (-c) * r))⁻¹ • _, (u : E)⟫ at h
    rw [real_inner_smul_left] at h; exact (mul_pos_iff_of_pos_left (inv_pos.mpr hsinh_pos)).mp h
  set α := ⟪(p₀.toHyperboloid : M).2, (u : E)⟫; set M₀ := Real.cosh (Real.sqrt (-c) * (r + 1)) + 1
  have hM : 0 < M₀ := by positivity [Real.cosh_pos (Real.sqrt (-c) * (r + 1))]
  have h1 : ∀ᶠ j in atTop, α / 2 < ⟪((p (φ j)).toHyperboloid : M).2, (u : E)⟫ := by
    simpa only [comp_apply, HyperbolicSpace.homeomorphEuclidean_apply] using
      ((((HyperbolicSpace.homeomorphEuclidean n c).continuous.inner
        continuous_const).continuousAt.tendsto.comp hp_lim).eventually
        (lt_mem_nhds (by rw [HyperbolicSpace.homeomorphEuclidean_apply]; exact half_lt_self hpos₀)))
  have h2 := (tendsto_inv_add_one_comp hφ).eventually
    (gt_mem_nhds (lt_min one_pos (show 0 < α / (4 * (Real.sqrt (-c) * M₀ + 1)) by positivity)))
  rcases (h1.and h2).exists with ⟨j, hj_in, hj_t⟩
  set t := (1 : ℝ) / ((φ j : ℝ) + 1); have ht_pos : 0 < t := by positivity
  have ht_lt_1 : t < 1 := hj_t.trans_le (min_le_left _ _)
  have ht_lt_α : t < α / (4 * (Real.sqrt (-c) * M₀ + 1)) := hj_t.trans_le (min_le_right _ _)
  have hcosh_le : Real.cosh t * ((p (φ j)).toHyperboloid : M).1 +
      Real.sinh t * ⟪((p (φ j)).toHyperboloid : M).2, (u : E)⟫ ≤
      Real.cosh (Real.sqrt (-c) * (r + t ^ 2)) := by
    have hle : Real.cosh (Real.sqrt (-c) * dist (p (φ j)) (center (φ j))) ≤
        Real.cosh (Real.sqrt (-c) * (r + t ^ 2)) := Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (mul_nonneg hs.le dist_nonneg),
        abs_of_nonneg (mul_nonneg hs.le (by positivity))]
      exact mul_le_mul_of_nonneg_left ((mem_closedBall.mp (hpball (φ j))).trans_eq (by simp [t]))
        hs.le)
    rw [HyperbolicSpace.cosh_sqrt_neg_mul_dist hc, hcenter_val, TauCeti.lorentzForm_apply,
      real_inner_smul_right] at hle; linarith
  have hcosh_diff : Real.cosh (Real.sqrt (-c) * (r + t ^ 2)) - Real.cosh (Real.sqrt (-c) * r) ≤
      Real.sqrt (-c) * M₀ * t ^ 2 := by
    obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope Real.cosh Real.sinh
      (show Real.sqrt (-c) * r < Real.sqrt (-c) * (r + t ^ 2) by nlinarith [sq_pos_of_pos ht_pos])
      Real.continuous_cosh.continuousOn (fun v _ ↦ Real.hasDerivAt_cosh v)
    rw [show Real.sqrt (-c) * (r + t ^ 2) - Real.sqrt (-c) * r = Real.sqrt (-c) * t ^ 2 by ring,
      eq_div_iff (by positivity)] at hd
    have hsinh_le : Real.sinh ξ ≤ M₀ := by
      have h2 : Real.cosh ξ ≤ Real.cosh (Real.sqrt (-c) * (r + 1)) := Real.cosh_le_cosh.mpr (by
        rw [abs_of_pos (hθ0.trans hξ.1), abs_of_pos (by positivity)]
        nlinarith [hξ.2, show t ^ 2 < 1 by nlinarith])
      dsimp only [M₀]; linarith [Real.sinh_lt_cosh ξ]
    nlinarith [show 0 < Real.sqrt (-c) * t ^ 2 by positivity]
  have hsinh_ge : t ≤ Real.sinh t := by
    obtain ⟨ξ, _, hd⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh ht_pos
      Real.continuous_sinh.continuousOn (fun v _ ↦ Real.hasDerivAt_sinh v)
    rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hd
    nlinarith [Real.one_le_cosh ξ]
  have hcosh_p : ((p (φ j)).toHyperboloid : M).1 ≤ Real.cosh (Real.sqrt (-c) * r) := by
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht_lt_α ht_pos)
      (by positivity : 0 < Real.sqrt (-c) * M₀ + 1)
    rw [show t * (α / (4 * (Real.sqrt (-c) * M₀ + 1))) * (Real.sqrt (-c) * M₀ + 1) =
      t * α / 4 by field_simp [show Real.sqrt (-c) * M₀ + 1 ≠ 0 by positivity]] at hmul
    have htp : 0 < ((p (φ j)).toHyperboloid : M).1 :=
      HyperbolicSpace.toHyperboloid_def _ ▸ (p (φ j)).val.time_pos
    nlinarith [Real.one_le_cosh t]
  refine ⟨j, mem_closedBall.mpr ?_⟩; rw [← mul_le_mul_iff_right₀ hs]
  have hcosh := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc (p (φ j)) HyperbolicSpace.origin
  rw [HyperbolicSpace.coe_toHyperboloid_origin, TauCeti.lorentzForm_apply] at hcosh
  simp only [inner_zero_right, mul_one, zero_sub, neg_neg] at hcosh
  have hle := Real.cosh_le_cosh.mp (hcosh.trans_le hcosh_p)
  rwa [abs_of_nonneg (mul_nonneg hs.le dist_nonneg), abs_of_nonneg (mul_nonneg hs.le hr.le)] at hle

/-- **Carathéodory Touching Lemma in `HyperbolicSpace n c`** (`c < 0`, `1 ≤ n`): if
`closedBall o r ⊆ K` is a maximal inscribed ball (`0 < r = inradius K`) of a compact set
`K ⊆ HyperbolicSpace n c`, then after moving `o` to `origin` via an isometry `Φ`, there exists a
nonempty finite set `Q ⊆ S^{n-1}` of cardinality `≤ n + 1` of unit touching directions
(`Φ.symm (hyperbolicOriginExp c r q) ∈ frontier K`) not contained in any open hemisphere. -/
theorem exists_finset_touching_hyperbolic (hn : 1 ≤ n) {c : ℝ} (hc : c < 0)
    {K : Set (HyperbolicSpace n c)} (hKc : IsCompact K) {o : HyperbolicSpace n c} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall o r ⊆ K) (hmax : r = inradius K) :
    ∃ (Φ : HyperbolicSpace n c ≃ᵢ HyperbolicSpace n c), Φ o = HyperbolicSpace.origin ∧
      ∃ Q : Finset S₁, (∀ q ∈ Q, Φ.symm (hyperbolicOriginExp c r q) ∈ frontier K) ∧
        Q.Nonempty ∧ Q.card ≤ n + 1 ∧ ∀ u : S₁, ¬ (Q : Set S₁) ⊆ Metric.openHemisphere (u : E) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  obtain ⟨L, hq, hL, he⟩ := HyperbolicSpace.exists_isometry_to_origin o
  set Φ := HyperbolicSpace.ofLorentz (c := c) L hq hL; set K' := Φ '' K
  have hK'c : IsCompact K' := hKc.image Φ.continuous
  have hball' := closedBall_subset_image_isometry Φ he hball
  have hmax' : r = inradius K' := hmax.trans (inradius_image_isometryEquiv Φ K).symm
  have hsinh_pos : 0 < Real.sinh (Real.sqrt (-c) * r) := Real.sinh_pos_iff.mpr (mul_pos hs hr)
  let S : Set S₁ := {q | hyperbolicOriginExp c r q ∈ frontier K'}
  have hcont_exp : Continuous (hyperbolicOriginExp (n := n) c r) := by
    have heq : (hyperbolicOriginExp (n := n) c r) = fun q : S₁ ↦
        (HyperbolicSpace.homeomorphEuclidean n c).symm
          (Real.sinh (Real.sqrt (-c) * r) • (q : E)) := by
      funext q; apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
      rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
        coe_toHyperboloid_hyperbolicOriginExp, HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]
      refine Prod.ext ?_ rfl
      rw [norm_smul, Real.norm_of_nonneg hsinh_pos.le, norm_eq_of_mem_sphere q, mul_one,
        ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos _).le]
    rw [heq]; exact (HyperbolicSpace.homeomorphEuclidean n c).symm.continuous.comp
      ((continuous_const_smul (Real.sinh (Real.sqrt (-c) * r))).comp continuous_subtypeVal)
  have hSc : IsCompact S := isCompact_sphere_preimage hcont_exp
  have hS : ∀ u : S₁, ¬ S ⊆ Metric.openHemisphere (u : E) := fun u hu ↦ by
    let center (k : ℕ) : HyperbolicSpace n c :=
      let t := (1 : ℝ) / ((k : ℝ) + 1)
      ⟨HyperboloidSpace.ofHyperboloid ⟨(Real.cosh t, (-Real.sinh t) • (u : E)), by
        rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]; refine ⟨Real.cosh_pos _, ?_⟩
        dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_neg, norm_eq_of_mem_sphere u, mul_one,
          sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq t]⟩⟩
    have hcenter_val : ∀ k, ((center k).toHyperboloid : M) =
        (Real.cosh ((1 : ℝ) / ((k : ℝ) + 1)), (-Real.sinh ((1 : ℝ) / ((k : ℝ) + 1))) • (u : E)) :=
      fun _ ↦ by simp only [center, HyperbolicSpace.toHyperboloid_def,
        HyperboloidSpace.toHyperboloid_ofHyperboloid]
    have hcenter : Tendsto center atTop (𝓝 HyperbolicSpace.origin) := by
      refine tendsto_of_homeomorph (HyperbolicSpace.homeomorphEuclidean n c) ?_
      rw [HyperbolicSpace.homeomorphEuclidean_apply, HyperbolicSpace.coe_toHyperboloid_origin]
      have hf : (fun k : ℕ ↦ HyperbolicSpace.homeomorphEuclidean n c (center k)) =
          fun k : ℕ ↦ (-Real.sinh ((1 : ℝ) / ((k : ℝ) + 1))) • (u : E) :=
        funext fun k ↦ by rw [HyperbolicSpace.homeomorphEuclidean_apply, hcenter_val]
      rw [hf]; simpa only [comp_apply, Real.sinh_zero, neg_zero, zero_smul] using
        ((Real.continuous_sinh.tendsto 0 |>.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).neg).smul_const (u : E)
    exact touching_contradiction_of_shift hK'c hr hball' hmax' center hcenter
      (hyperbolic_touching_shift_step hc hr hball' u hu center hcenter_val)
  obtain ⟨Q, hQS, hQne, hQcard, hQhemi⟩ := exists_finset_not_subset_openHemisphere hn hSc hS
  exact ⟨Φ, he, Q, fun q hq ↦ symm_mem_frontier_of_mem_frontier_image Φ (hQS hq),
    hQne, hQcard, hQhemi⟩

end Caratheodory

/-! ### Non-Vacuity Witnesses in `SphereSpace 2 1` and `HyperbolicSpace 2 (-1)` -/

/-- Non-vacuity witness: in `SphereSpace 2 1`, `sphereLambdaBall 1 1 northPole` contains
`northPole` and omits `-northPole`. -/
theorem sphereLambdaBall_witness :
    (SphereSpace.northPole : SphereSpace 2 1) ∈ sphereLambdaBall 1 1 SphereSpace.northPole ∧
      (-SphereSpace.northPole : SphereSpace 2 1) ∉ sphereLambdaBall 1 1 SphereSpace.northPole := by
  refine ⟨mem_closedBall_self (sphereLambdaRadius_pos zero_lt_one zero_lt_one).le, fun h ↦ ?_⟩
  rw [mem_sphereLambdaBall_iff_inner zero_lt_one zero_lt_one] at h
  simp [real_inner_smul_right] at h; linarith [Real.sqrt_nonneg (1 + 1 : ℝ)]

/-- Non-vacuity witness: in `HyperbolicSpace 2 (-1)`, all three $\lambda$-ball regimes (geodesic
ball for `λ = 2`, horoball for `λ = 1`, equidistant region for `λ = 1 / 2`) are realized by
concrete admissible parameters `w`, and `(0, 0)` is inadmissible for `λ = 1`. -/
theorem hyperbolicLambdaBall_three_regimes_witness :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsHyperbolicLambdaParam (-1 : ℝ) 2 (Real.sqrt 3, (0 : EuclideanSpace ℝ (Fin 2))) ∧
    IsHyperbolicLambdaParam (-1 : ℝ) 1 (1, e0) ∧
    IsHyperbolicLambdaParam (-1 : ℝ) (1 / 2) (0, (Real.sqrt 3 / 2) • e0) ∧
    ¬ IsHyperbolicLambdaParam (-1 : ℝ) 1 (0, (0 : EuclideanSpace ℝ (Fin 2))) ∧
    (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) ∈ hyperbolicLambdaBall (-1) 1 (1, e0) := by
  intro e0; have he0 : ‖e0‖ = 1 := by simp [e0]
  refine ⟨⟨?_, fun _ ↦ Real.sqrt_pos.mpr (by norm_num)⟩, ⟨?_, fun _ ↦ zero_lt_one⟩,
    ⟨?_, fun h ↦ absurd h (by norm_num)⟩, fun h ↦ lt_irrefl 0 (h.2 (by norm_num)), ?_⟩
  · rw [TauCeti.minkowskiNormSq_def]; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [TauCeti.minkowskiNormSq_def]; simp [he0]
  · rw [TauCeti.minkowskiNormSq_def, norm_smul, he0, mul_one, Real.norm_of_nonneg (by positivity)]
    norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [mem_hyperbolicLambdaBall, HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply]; simp

/-- Non-vacuity witness: in `HyperbolicSpace 2 (-1)`, the inradius of the closed unit ball around
`origin` equals `1`. -/
theorem inradius_closedBall_hyperbolic_witness :
    inradius (Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) 1) = 1 := by
  set o : HyperbolicSpace 2 (-1) := HyperbolicSpace.origin; set B := Metric.closedBall o 1
  have hne_univ : ∃ z₀ : HyperbolicSpace 2 (-1), z₀ ∉ B := by
    let q₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨hyperbolicOriginExp (-1) 2 q₀, fun h ↦ ?_⟩
    have hcosh := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0)
      (hyperbolicOriginExp (-1) 2 q₀) o
    rw [coe_toHyperboloid_hyperbolicOriginExp, HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply] at hcosh
    simp only [neg_neg, Real.sqrt_one, one_mul, inner_zero_right, mul_one, zero_sub] at hcosh
    have hle := Real.cosh_le_cosh.mp hcosh.ge
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg dist_nonneg] at hle
    linarith [mem_closedBall.mp h]
  have hbdd := bddAbove_inradius_set_of_ne_univ (isCompact_closedBall o 1).isBounded
    hne_univ.choose_spec
  refine le_antisymm (csSup_le ⟨0, le_rfl, o, Metric.closedBall_subset_closedBall zero_le_one⟩ ?_)
    (le_inradius_of_closedBall_subset zero_le_one subset_rfl hbdd)
  rintro r ⟨hr0, x, hx⟩; by_contra hgt; push Not at hgt
  let w := TauCeti.Hyperboloid.tangentLift x.val.toHyperboloid (EuclideanSpace.single 0 1)
  have hw_tan := TauCeti.Hyperboloid.tangentLift_mem x.val.toHyperboloid (EuclideanSpace.single 0 1)
  have hw_pos : 0 < TauCeti.lorentzForm w w :=
    TauCeti.Hyperboloid.lorentzForm_self_pos (p := x.val.toHyperboloid) ⟨w, hw_tan⟩ fun h0 ↦ by
      have h2 : w.2 = 0 := congrArg (fun a : TauCeti.Hyperboloid.tangent x.val.toHyperboloid ↦
        (a : ℝ × EuclideanSpace ℝ (Fin 2)).2) h0; simp [w] at h2
  let v₀ : TauCeti.Hyperboloid.tangent x.val.toHyperboloid :=
    (Real.sqrt (TauCeti.lorentzForm w w))⁻¹ • ⟨w, hw_tan⟩
  have hv₀_norm : TauCeti.lorentzForm (v₀ : ℝ × EuclideanSpace ℝ (Fin 2)) v₀ = 1 := by
    change TauCeti.lorentzForm ((Real.sqrt _)⁻¹ • w) ((Real.sqrt _)⁻¹ • w) = 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
  let g (s : ℝ) : HyperbolicSpace 2 (-1) :=
    ⟨HyperboloidSpace.geodesicLine x.val v₀ hv₀_norm s⟩
  have hd_line : ∀ s t : ℝ, dist (g s) (g t) = |s - t| := fun s t ↦ by
    rw [HyperbolicSpace.dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg, Real.sqrt_one,
      div_one]
    exact HyperboloidSpace.dist_geodesicLine x.val v₀ hv₀_norm s t
  have hx_eq : x = g 0 :=
    HyperbolicSpace.ext (HyperboloidSpace.geodesicLine_zero x.val v₀ hv₀_norm).symm
  have htri := dist_triangle (g r) o (g (-r))
  rw [hd_line, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity), dist_comm o] at htri
  linarith [mem_closedBall.mp (hx (mem_closedBall.mpr
      (by rw [hx_eq, hd_line, sub_zero, abs_of_nonneg hr0]))),
    mem_closedBall.mp (hx (mem_closedBall.mpr
      (by rw [hx_eq, hd_line, sub_zero, abs_neg, abs_of_nonneg hr0])))]

end SpaceForm

end
