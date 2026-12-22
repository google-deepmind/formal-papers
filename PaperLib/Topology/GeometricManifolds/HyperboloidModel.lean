module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Hyperboloid Graph Model of Hyperbolic Space

This module constructs hyperbolic `(m + 1)`-space `HypSpace m` in global hyperboloid graph
coordinates on `EuclideanSpace ℝ (Fin (m + 1))`, proves its smooth Riemannian isometry with the
upper half-space model `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))`, establishes the
explicit hyperboloid inner product formula `⟪u, v⟫ - ⟪x, u⟫ ⟪x, v⟫ / (1 + ‖x‖²)`, and deduces
topological properties, constant sectional curvature `-1`, and metric completeness.
-/

public section

open Bundle Manifold Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Real

noncomputable section

namespace TauCeti.Mostow

/-! ### Part 1: Hyperboloid Graph Coordinates and Upper Half-Space Diffeomorphism -/

/-- The time coordinate `√(1 + ‖x‖²)` on the upper sheet of the unit hyperboloid. -/
def hypTime {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

theorem hypTime_def {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hypTime x = Real.sqrt (1 + ‖x‖ ^ 2) := (rfl)

@[simp]
theorem hypTime_zero {m : ℕ} : hypTime (0 : EuclideanSpace ℝ (Fin (m + 1))) = 1 := by
  simp [hypTime]

theorem hypTime_pos {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : 0 < hypTime x :=
  Real.sqrt_pos.mpr (by positivity)

theorem hypTime_sq {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hypTime x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_lt_hypTime {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖x‖ < hypTime x := by
  have h1 : ‖x‖ ^ 2 < hypTime x ^ 2 := by rw [hypTime_sq]; linarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg x) (hypTime_pos x).le two_ne_zero).1 h1

theorem hypTime_add_zero_coord_pos {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    0 < hypTime x + x 0 := by
  have h0 : |x 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin (m + 1))
  linarith [neg_abs_le (x 0), norm_lt_hypTime x]

/-- The ambient hyperboloid lift `x ↦ (√(1 + ‖x‖²), x)` in `ℝ × ℝ^{m+1}`. -/
def hypLift {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
  (hypTime x, x)

@[simp]
theorem hypLift_fst {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (hypLift x).1 = hypTime x := (rfl)

@[simp]
theorem hypLift_snd {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (hypLift x).2 = x := (rfl)

@[simp]
theorem hypLift_zero {m : ℕ} : hypLift (0 : EuclideanSpace ℝ (Fin (m + 1))) = (1, 0) :=
  Prod.ext hypTime_zero rfl

theorem hypLift_eq_parametrization {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hypLift x = (Hyperboloid.parametrization x : ℝ × EuclideanSpace ℝ (Fin (m + 1))) := by
  rw [Hyperboloid.coe_parametrization]
  rfl

theorem hypLift_mem_hyperboloid {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hypLift x ∈ hyperboloid (EuclideanSpace ℝ (Fin (m + 1))) := by
  rw [hypLift_eq_parametrization]
  exact (Hyperboloid.parametrization x).property

theorem lorentzForm_hypLift_self {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    lorentzForm (hypLift x) (hypLift x) = -1 := by
  rw [hypLift_eq_parametrization]
  exact Hyperboloid.lorentzForm_self_eq_neg_one (Hyperboloid.parametrization x)

theorem one_le_neg_lorentzForm_hypLift {m : ℕ} (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    1 ≤ -lorentzForm (hypLift x) (hypLift y) := by
  rw [lorentzForm_apply, hypLift_fst, hypLift_snd, hypLift_fst, hypLift_snd, neg_sub]
  have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hsq : (1 + ‖x‖ * ‖y‖) ^ 2 ≤ (hypTime x * hypTime y) ^ 2 := by
    rw [mul_pow, hypTime_sq, hypTime_sq]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hle : 1 + ‖x‖ * ‖y‖ ≤ hypTime x * hypTime y := by
    nlinarith [mul_pos (hypTime_pos x) (hypTime_pos y), norm_nonneg x, norm_nonneg y]
  linarith

/-- The linear projection dropping coordinate `0` from `ℝ^{m+1}` to `ℝ^m`. -/
def hypTailCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin m ↦ x i.succ)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }

@[simp]
theorem hypTailCLM_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    hypTailCLM m x i = x i.succ := (rfl)

/-- The linear map assembling coordinate `0` and the tail `ℝ^m` into `ℝ^{m+1}`. -/
def hypConsCLM (m : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 (Fin.cons p.1 (fun i : Fin m ↦ p.2 i))
      map_add' := fun p q ↦ by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c p ↦ by
        ext i; refine Fin.cases ?_ ?_ i <;> simp }

@[simp]
theorem hypConsCLM_zero {m : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    hypConsCLM m (a, y) 0 = a := (rfl)

@[simp]
theorem hypConsCLM_succ {m : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    hypConsCLM m (a, y) i.succ = y i := (rfl)

@[simp]
theorem hypTailCLM_hypConsCLM {m : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    hypTailCLM m (hypConsCLM m (a, y)) = y := by
  ext i
  simp

theorem hypConsCLM_apply_self {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hypConsCLM m (x 0, hypTailCLM m x) = x := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem norm_sq_split {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖x‖ ^ 2 = x 0 ^ 2 + ‖hypTailCLM m x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ,
    hypTailCLM_apply]

theorem inner_split {m : ℕ} (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + ⟪hypTailCLM m x, hypTailCLM m y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    hypTailCLM_apply, mul_comm]

theorem norm_sq_hypConsCLM {m : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖hypConsCLM m (a, y)‖ ^ 2 = a ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_sq_split, hypConsCLM_zero, hypTailCLM_hypConsCLM]

theorem inner_hypConsCLM {m : ℕ} (a b : ℝ) (y z : EuclideanSpace ℝ (Fin m)) :
    ⟪hypConsCLM m (a, y), hypConsCLM m (b, z)⟫_ℝ = a * b + ⟪y, z⟫_ℝ := by
  rw [inner_split, hypConsCLM_zero, hypConsCLM_zero, hypTailCLM_hypConsCLM, hypTailCLM_hypConsCLM]

/-- Coordinate map from hyperboloid graph coordinates `ℝ^{m+1}` to upper half-space `ℍ^{m+1}`. -/
def hypToUpperFun (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    UpperHalfSpace (EuclideanSpace ℝ (Fin m)) :=
  UpperHalfSpace.mk
    (WithLp.toLp 2 ((hypTime x + x 0)⁻¹ • hypTailCLM m x, (hypTime x + x 0)⁻¹))
    (by simpa using inv_pos.mpr (hypTime_add_zero_coord_pos x))

/-- Ambient formula for the inverse map from `WithLp 2 (ℝ^m × ℝ)` to `ℝ^{m+1}`. -/
def upperToHypAmbient (m : ℕ) (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  hypConsCLM m ((1 - ‖p.fst‖ ^ 2 - p.snd ^ 2) / (2 * p.snd), p.snd⁻¹ • p.fst)

/-- Inverse coordinate map from upper half-space `ℍ^{m+1}` to hyperboloid graph coordinates. -/
def upperToHypFun (m : ℕ) (p : UpperHalfSpace (EuclideanSpace ℝ (Fin m))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  upperToHypAmbient m (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))

theorem hypTime_upperToHypAmbient {m : ℕ} (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))
    (hp : 0 < p.snd) :
    hypTime (upperToHypAmbient m p) = (1 + ‖p.fst‖ ^ 2 + p.snd ^ 2) / (2 * p.snd) := by
  have hne : p.snd ≠ 0 := hp.ne'
  rw [hypTime, upperToHypAmbient, norm_sq_hypConsCLM, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), mul_pow]
  have hid : 1 + ((1 - ‖p.fst‖ ^ 2 - p.snd ^ 2) / (2 * p.snd)) ^ 2 + (p.snd⁻¹ ^ 2 * ‖p.fst‖ ^ 2) =
      ((1 + ‖p.fst‖ ^ 2 + p.snd ^ 2) / (2 * p.snd)) ^ 2 := by
    field_simp
    ring
  rw [← add_assoc, hid, Real.sqrt_sq (by positivity)]

theorem upperToHypFun_hypToUpperFun {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    upperToHypFun m (hypToUpperFun m x) = x := by
  set s := hypTime x + x 0
  have hs : 0 < s := hypTime_add_zero_coord_pos x
  have hsne : s ≠ 0 := hs.ne'
  have hsq : hypTime x ^ 2 = 1 + x 0 ^ 2 + ‖hypTailCLM m x‖ ^ 2 := by
    rw [hypTime_sq, norm_sq_split, add_assoc]
  have hcoe : (hypToUpperFun m x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) =
      WithLp.toLp 2 (s⁻¹ • hypTailCLM m x, s⁻¹) :=
    UpperHalfSpace.coe_mk _ _
  rw [upperToHypFun, hcoe, upperToHypAmbient]
  have hfst : (WithLp.toLp 2 (s⁻¹ • hypTailCLM m x, s⁻¹)).fst = s⁻¹ • hypTailCLM m x := rfl
  have hsnd : (WithLp.toLp 2 (s⁻¹ • hypTailCLM m x, s⁻¹)).snd = s⁻¹ := rfl
  rw [hfst, hsnd, inv_inv, smul_smul, mul_inv_cancel₀ hsne, one_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow]
  have h0 : (1 - s⁻¹ ^ 2 * ‖hypTailCLM m x‖ ^ 2 - s⁻¹ ^ 2) / (2 * s⁻¹) = x 0 := by
    have hdiff : s ^ 2 - ‖hypTailCLM m x‖ ^ 2 - 1 = 2 * s * x 0 := by
      have : s = hypTime x + x 0 := rfl
      nlinarith
    field_simp [hsne]
    nlinarith
  rw [h0, hypConsCLM_apply_self]

theorem hypToUpperFun_upperToHypFun {m : ℕ} (p : UpperHalfSpace (EuclideanSpace ℝ (Fin m))) :
    hypToUpperFun m (upperToHypFun m p) = p := by
  set q : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := UpperHalfSpace.coe p
  have hq : 0 < q.snd := by
    rw [UpperHalfSpace.snd_coe]
    exact UpperHalfSpace.height_pos p
  have hne : q.snd ≠ 0 := hq.ne'
  have ht := hypTime_upperToHypAmbient q hq
  have hx0 : upperToHypFun m p 0 = (1 - ‖q.fst‖ ^ 2 - q.snd ^ 2) / (2 * q.snd) := by
    simp [upperToHypFun, upperToHypAmbient, q]
  have htail : hypTailCLM m (upperToHypFun m p) = q.snd⁻¹ • q.fst := by
    ext i
    simp [upperToHypFun, upperToHypAmbient, q]
  have hsum : hypTime (upperToHypFun m p) + upperToHypFun m p 0 = q.snd⁻¹ := by
    rw [hx0, upperToHypFun, ht]
    field_simp [hne]
    ring
  apply UpperHalfSpace.ext
  have hcoe : (hypToUpperFun m (upperToHypFun m p) :
      WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) =
      WithLp.toLp 2 ((hypTime (upperToHypFun m p) + upperToHypFun m p 0)⁻¹ •
        hypTailCLM m (upperToHypFun m p),
        (hypTime (upperToHypFun m p) + upperToHypFun m p 0)⁻¹) :=
    UpperHalfSpace.coe_mk _ _
  rw [hcoe, hsum, inv_inv, htail, smul_smul, mul_inv_cancel₀ hne, one_smul]
  exact (WithLp.ext_iff 2).2 (Prod.ext rfl rfl)

theorem contDiff_hypTime {m : ℕ} :
    ContDiff ℝ ∞ (hypTime (m := m)) := by
  have hinner : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ 1 + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_id.norm_sq ℝ)
  exact hinner.sqrt fun x ↦ by positivity

theorem contMDiff_hypToUpperFun (m : ℕ) :
    ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) ∞ (hypToUpperFun m) := by
  rw [← UpperHalfSpace.contMDiff_coe_comp_iff, contMDiff_iff_contDiff]
  have hs : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ hypTime x + x 0) :=
    contDiff_hypTime.add (EuclideanSpace.proj (0 : Fin (m + 1)) :
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff
  have hsinv : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (hypTime x + x 0)⁻¹) :=
    hs.inv fun x ↦ (hypTime_add_zero_coord_pos x).ne'
  have h1 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (hypTime x + x 0)⁻¹ • hypTailCLM m x) :=
    hsinv.smul (hypTailCLM m).contDiff
  have hfun : UpperHalfSpace.coe ∘ hypToUpperFun m =
      (fun p ↦ WithLp.toLp 2 p) ∘
        fun x ↦ ((hypTime x + x 0)⁻¹ • hypTailCLM m x, (hypTime x + x 0)⁻¹) := by
    funext x
    exact UpperHalfSpace.coe_mk _ _
  rw [hfun]
  exact (WithLp.linearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin m) × ℝ)).symm.toContinuousLinearEquiv.contDiff.comp (h1.prodMk hsinv)

theorem contMDiff_upperToHypFun (m : ℕ) :
    ContMDiff 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) (𝓡 (m + 1)) ∞ (upperToHypFun m) := by
  intro p
  set q : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := UpperHalfSpace.coe p
  have hq : q.snd ≠ 0 := by
    rw [UpperHalfSpace.snd_coe]
    exact (UpperHalfSpace.height_pos p).ne'
  have hfst : ContDiffAt ℝ ∞
      (fun r : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ r.fst) q :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).contDiff.contDiffAt
  have hsnd : ContDiffAt ℝ ∞
      (fun r : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ r.snd) q :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).contDiff.contDiffAt
  have hcoord0 : ContDiffAt ℝ ∞
      (fun r : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦
        (1 - ‖r.fst‖ ^ 2 - r.snd ^ 2) / (2 * r.snd)) q :=
    ((contDiffAt_const.sub (hfst.norm_sq ℝ)).sub (hsnd.pow 2)).div
      (contDiffAt_const.mul hsnd) (mul_ne_zero two_ne_zero hq)
  have htail : ContDiffAt ℝ ∞
      (fun r : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ r.snd⁻¹ • r.fst) q :=
    (hsnd.inv hq).smul hfst
  have hamb : ContDiffAt ℝ ∞ (upperToHypAmbient m) q :=
    (hypConsCLM m).contDiff.contDiffAt.comp q (hcoord0.prodMk htail)
  exact hamb.contMDiffAt.comp p (UpperHalfSpace.contMDiff_coe.of_le le_top p)

/-- Smooth diffeomorphism between hyperboloid graph coordinates and `UpperHalfSpace ℝ^m`. -/
def hypToUpperDiffeo (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₘ^∞⟮𝓡 (m + 1),
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))⟯ UpperHalfSpace (EuclideanSpace ℝ (Fin m)) where
  toFun := hypToUpperFun m
  invFun := upperToHypFun m
  left_inv := upperToHypFun_hypToUpperFun
  right_inv := hypToUpperFun_upperToHypFun
  contMDiff_toFun := contMDiff_hypToUpperFun m
  contMDiff_invFun := contMDiff_upperToHypFun m

@[simp]
theorem coe_hypToUpperDiffeo (m : ℕ) : ⇑(hypToUpperDiffeo m) = hypToUpperFun m := (rfl)

@[simp]
theorem coe_hypToUpperDiffeo_symm (m : ℕ) : ⇑(hypToUpperDiffeo m).symm = upperToHypFun m := (rfl)

/-- The hyperboloid Riemannian metric on `EuclideanSpace ℝ (Fin (m + 1))`, pulled back from
`UpperHalfSpace (EuclideanSpace ℝ (Fin m))`. -/
def hypMetric (m : ℕ) :
    ContMDiffRiemannianMetric (𝓡 (m + 1)) ∞ (EuclideanSpace ℝ (Fin (m + 1)))
      (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ TangentSpace (𝓡 (m + 1)) x) :=
  (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin m))).metric.pullback
    (hypToUpperDiffeo m) (hypToUpperDiffeo m).contMDiff
    fun x ↦ ((hypToUpperDiffeo m).isInvertible_mfderiv (by simp) (x := x)).bijective.1

/-- Hyperbolic `(m + 1)`-space in global hyperboloid graph coordinates `ℝ^{m+1}`. -/
abbrev HypSpace (m : ℕ) := WithMetric (hypMetric m)

/-- The origin `0` of `HypSpace m`, corresponding to `(1, 0)` on the unit hyperboloid. -/
def hypOrigin (m : ℕ) : HypSpace m :=
  WithMetric.toWithMetric (hypMetric m) 0

@[simp]
theorem ofWithMetric_hypOrigin (m : ℕ) : (hypOrigin m).ofWithMetric = 0 := (rfl)

/-- The canonical smooth Riemannian isometry from `HypSpace m` to `UpperHalfSpace ℝ^m`. -/
def hypToUpperIso (m : ℕ) :
    RiemannianIsometry (𝓡 (m + 1)) 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))
      (HypSpace m) (UpperHalfSpace (EuclideanSpace ℝ (Fin m))) where
  toDiffeomorph := (WithMetric.diffeomorph (hypMetric m) ∞).trans (hypToUpperDiffeo m)
  inner_mfderiv' x v w := by
    have hcomp : ⇑((WithMetric.diffeomorph (hypMetric m) ∞).trans (hypToUpperDiffeo m)) =
        ⇑(hypToUpperDiffeo m) ∘ WithMetric.ofWithMetric := by
      funext y
      simp [Diffeomorph.coe_trans, WithMetric.coe_diffeomorph]
    have hmd : MDifferentiableAt (𝓡 (m + 1))
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))
        (hypToUpperDiffeo m) x.ofWithMetric :=
      (hypToUpperDiffeo m).contMDiff.mdifferentiableAt (by simp)
    rw [hcomp, WithMetric.inner_def,
      mfderiv_comp_apply x hmd (WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt,
      mfderiv_comp_apply x hmd (WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt]
    have hpb := Bundle.ContMDiffRiemannianMetric.pullback_inner
      (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin m))).metric
      (hypToUpperDiffeo m) (hypToUpperDiffeo m).contMDiff
      (fun y ↦ ((hypToUpperDiffeo m).isInvertible_mfderiv (by simp) (x := y)).bijective.1)
      x.ofWithMetric (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) WithMetric.ofWithMetric x v)
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) WithMetric.ofWithMetric x w)
    have hrm : ∀ (p : UpperHalfSpace (EuclideanSpace ℝ (Fin m)))
        (a b : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) p),
        inner ℝ a b =
          (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin m))).metric.inner p a b := by
      intro p a b
      have h1 : inner ℝ a b = UpperHalfSpace.riemannianMetric.inner p a b := rfl
      have h2 := congrArg (fun g ↦ g.inner p a b)
        (UpperHalfSpace.hyperbolicMetric_toRiemannianMetric (E := EuclideanSpace ℝ (Fin m)))
      exact h1.trans h2.symm
    exact (hrm _ _ _).trans hpb.symm

/-! ### Part 2: Explicit Inner Product Formula, Topology, Curvature, and Completeness -/

/-- Explicit Fréchet derivative of `upperToHypAmbient m` at `q` with `q.snd ≠ 0`. -/
private theorem hasFDerivAt_upperToHypAmbient {m : ℕ}
    (q : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) (hq : q.snd ≠ 0) :
    HasFDerivAt (upperToHypAmbient m)
      (hypConsCLM m |>.comp
        ((((-q.snd⁻¹) •
              ((innerSL ℝ q.fst).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ))) +
            (-(1 - ‖q.fst‖ ^ 2 + q.snd ^ 2) / (2 * q.snd ^ 2)) •
              WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ) |>.prod
          ((q.snd⁻¹ • WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ) -
            (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).smulRight
              ((q.snd ^ 2)⁻¹ • q.fst))))
      q := by
  have hfst : HasFDerivAt (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ p.fst)
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ) q :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ p.snd)
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ) q :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).hasFDerivAt
  have hnorm : HasFDerivAt (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ ‖p.fst‖ ^ 2)
      ((2 • innerSL ℝ q.fst).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ)) q :=
    (hasStrictFDerivAt_norm_sq q.fst).hasFDerivAt.comp q hfst
  have hnum := ((hasFDerivAt_const (1 : ℝ) q).sub hnorm).sub (hsnd.pow 2)
  have hden : HasFDerivAt (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ 2 * p.snd)
      ((2 : ℝ) • WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ) q :=
    hsnd.const_mul 2
  have hdenInv : HasFDerivAt (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ (2 * p.snd)⁻¹)
      ((-((2 * q.snd) ^ 2)⁻¹) • ((2 : ℝ) • WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ)) q :=
    (hasDerivAt_inv (mul_ne_zero two_ne_zero hq)).comp_hasFDerivAt q hden
  have hcoord0 : HasFDerivAt
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦
        (1 - ‖p.fst‖ ^ 2 - p.snd ^ 2) / (2 * p.snd))
      (((-q.snd⁻¹) •
            ((innerSL ℝ q.fst).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ))) +
          (-(1 - ‖q.fst‖ ^ 2 + q.snd ^ 2) / (2 * q.snd ^ 2)) •
            WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ) q := by
    have hmul : HasFDerivAt
        (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦
          (1 - ‖p.fst‖ ^ 2 - p.snd ^ 2) * (2 * p.snd)⁻¹)
        (((-q.snd⁻¹) •
              ((innerSL ℝ q.fst).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ))) +
            (-(1 - ‖q.fst‖ ^ 2 + q.snd ^ 2) / (2 * q.snd ^ 2)) •
              WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ) q := by
      refine (hnum.mul hdenInv).congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply,
        innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        add_apply, sub_apply, smul_apply, zero_apply, Pi.sub_apply]
      field_simp [hq]
      ring
    simpa only [div_eq_mul_inv] using hmul
  have hinv : HasFDerivAt (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ p.snd⁻¹)
      ((-(q.snd ^ 2)⁻¹) • WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ) q :=
    (hasDerivAt_inv hq).comp_hasFDerivAt q hsnd
  have htail : HasFDerivAt
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ p.snd⁻¹ • p.fst)
      ((q.snd⁻¹ • WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ) -
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).smulRight ((q.snd ^ 2)⁻¹ • q.fst)) q := by
    refine (hinv.smul hfst).congr_fderiv ?_
    ext w i
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  exact (hypConsCLM m).hasFDerivAt.comp q (hcoord0.prodMk htail)

/-- Explicit Lorentz-form computation of the pullback metric along `upperToHypAmbient`. -/
private theorem lorentzForm_tangentLift_fderiv_upperToHyp {m : ℕ}
    (p : UpperHalfSpace (EuclideanSpace ℝ (Fin m)))
    (w₁ w₂ : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    let q : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := UpperHalfSpace.coe p
    let x := upperToHypAmbient m q
    let L := fderiv ℝ (upperToHypAmbient m) q
    lorentzForm (Hyperboloid.tangentLift (Hyperboloid.parametrization x) (L w₁))
        (Hyperboloid.tangentLift (Hyperboloid.parametrization x) (L w₂)) =
      ⟪w₁, w₂⟫_ℝ / UpperHalfSpace.height p ^ 2 := by
  intro q x L
  have hq : 0 < q.snd := by
    rw [UpperHalfSpace.snd_coe]
    exact UpperHalfSpace.height_pos p
  have hne : q.snd ≠ 0 := hq.ne'
  have hL : L = _ := (hasFDerivAt_upperToHypAmbient q hne).fderiv
  have ht : hypTime x = (1 + ‖q.fst‖ ^ 2 + q.snd ^ 2) / (2 * q.snd) :=
    hypTime_upperToHypAmbient q hq
  -- Evaluate `L w` explicitly in coordinates `(a, y)` and compute `⟪x, L w⟫ / t`.
  have hLw : ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ),
      L w = hypConsCLM m
        (-(⟪q.fst, w.fst⟫_ℝ / q.snd) -
            (1 - ‖q.fst‖ ^ 2 + q.snd ^ 2) / (2 * q.snd ^ 2) * w.snd,
          q.snd⁻¹ • w.fst - (w.snd / q.snd ^ 2) • q.fst) := by
    intro w
    rw [hL]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1
    refine Prod.ext ?_ ?_
    · ring
    · simp only [smul_smul, div_eq_mul_inv]
  have hdt : ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ),
      ⟪x, L w⟫_ℝ / hypTime x =
        ⟪q.fst, w.fst⟫_ℝ / q.snd -
          (1 + ‖q.fst‖ ^ 2 - q.snd ^ 2) / (2 * q.snd ^ 2) * w.snd := by
    intro w
    rw [hLw w]
    change ⟪hypConsCLM m ((1 - ‖q.fst‖ ^ 2 - q.snd ^ 2) / (2 * q.snd), q.snd⁻¹ • q.fst), _⟫_ℝ /
      hypTime x = _
    rw [inner_hypConsCLM, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, ht]
    simp only [conj_trivial]
    have hpos : 1 + ‖q.fst‖ ^ 2 + q.snd ^ 2 ≠ 0 := by positivity
    field_simp [hne, hpos]
    ring
  rw [Hyperboloid.lorentzForm_tangentLift, Hyperboloid.coe_parametrization]
  change ⟪L w₁, L w₂⟫_ℝ - ⟪x, L w₁⟫_ℝ * ⟪x, L w₂⟫_ℝ / hypTime x ^ 2 = _
  rw [show ⟪x, L w₁⟫_ℝ * ⟪x, L w₂⟫_ℝ / hypTime x ^ 2 =
      (⟪x, L w₁⟫_ℝ / hypTime x) * (⟪x, L w₂⟫_ℝ / hypTime x) by ring,
    hdt w₁, hdt w₂, hLw w₁, hLw w₂, inner_hypConsCLM]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm w₁.fst q.fst,
    real_inner_comm w₂.fst q.fst]
  have hw : ⟪w₁, w₂⟫_ℝ = ⟪w₁.fst, w₂.fst⟫_ℝ + w₁.snd * w₂.snd := by
    rw [WithLp.prod_inner_apply]
    simp [mul_comm]
  rw [hw, ← UpperHalfSpace.snd_coe]
  change _ = (⟪w₁.fst, w₂.fst⟫_ℝ + w₁.snd * w₂.snd) / q.snd ^ 2
  field_simp [hne]
  ring

/-- The hyperboloid metric in graph coordinates is `⟪u, v⟫ - ⟪x, u⟫ ⟪x, v⟫ / (1 + ‖x‖²)`. -/
theorem hypMetric_inner {m : ℕ} (x u v : EuclideanSpace ℝ (Fin (m + 1))) :
    (hypMetric m).inner x u v =
      ⟪u, v⟫_ℝ - ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ / (1 + ‖x‖ ^ 2) := by
  let P := WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)
  set Φ := hypToUpperDiffeo m
  set p := Φ x
  have hΨ : ∀ w : TangentSpace 𝓘(ℝ, P) p,
      mfderiv 𝓘(ℝ, P) (𝓡 (m + 1)) Φ.symm p w =
        fderiv ℝ (upperToHypAmbient m) (UpperHalfSpace.coe p)
          (tangentSpaceCastModel 𝓘(ℝ, P) p w) := by
    intro w
    have hmd : MDifferentiableAt 𝓘(ℝ, P) (𝓡 (m + 1)) Φ.symm p :=
      Φ.symm.contMDiff.mdifferentiableAt (by simp)
    have hcast := hmd.tangentSpaceCastModel_mfderiv_apply w
    have hev : writtenInExtChartAt 𝓘(ℝ, P) (𝓡 (m + 1)) p Φ.symm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, P) p p)]
        upperToHypAmbient m := by
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, P)) p] with z hz
      dsimp only [writtenInExtChartAt, Function.comp_apply, Φ]
      rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
        coe_hypToUpperDiffeo_symm, upperToHypFun]
      congr 1
      have hch : UpperHalfSpace.coe ((extChartAt 𝓘(ℝ, P) p).symm z) =
          extChartAt 𝓘(ℝ, P) p ((extChartAt 𝓘(ℝ, P) p).symm z) := by
        simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_apply,
          OpenPartialHomeomorph.toFun_eq_coe, ModelWithCorners.toPartialEquiv_coe,
          modelWithCornersSelf_coe, id_eq]
        exact (UpperHalfSpace.chartAt_apply p _).symm
      rw [hch, (extChartAt 𝓘(ℝ, P) p).right_inv hz]
    have hex : extChartAt 𝓘(ℝ, P) p p = UpperHalfSpace.coe p := by
      simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_apply,
        OpenPartialHomeomorph.toFun_eq_coe, ModelWithCorners.toPartialEquiv_coe,
        modelWithCornersSelf_coe, id_eq]
      exact UpperHalfSpace.chartAt_apply p p
    have hfder : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, P) (𝓡 (m + 1)) p Φ.symm)
        (extChartAt 𝓘(ℝ, P) p p) = fderiv ℝ (upperToHypAmbient m) (UpperHalfSpace.coe p) := by
      rw [hev.fderiv_eq, hex]
    rw [hfder] at hcast
    exact hcast
  set w₁ := mfderiv (𝓡 (m + 1)) 𝓘(ℝ, P) Φ x u
  set w₂ := mfderiv (𝓡 (m + 1)) 𝓘(ℝ, P) Φ x v
  have hu : mfderiv 𝓘(ℝ, P) (𝓡 (m + 1)) Φ.symm p w₁ = u :=
    Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x u
  have hv : mfderiv 𝓘(ℝ, P) (𝓡 (m + 1)) Φ.symm p w₂ = v :=
    Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x v
  have hpx : upperToHypAmbient m (UpperHalfSpace.coe p) = x :=
    upperToHypFun_hypToUpperFun x
  have hlor := lorentzForm_tangentLift_fderiv_upperToHyp p
    (tangentSpaceCastModel 𝓘(ℝ, P) p w₁) (tangentSpaceCastModel 𝓘(ℝ, P) p w₂)
  dsimp only at hlor
  rw [← hΨ w₁, ← hΨ w₂, hu, hv, hpx] at hlor
  have hpb : (hypMetric m).inner x u v =
      (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin m))).metric.inner p w₁ w₂ :=
    Bundle.ContMDiffRiemannianMetric.pullback_inner
      (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin m))).metric
      (hypToUpperDiffeo m) (hypToUpperDiffeo m).contMDiff
      (fun y ↦ ((hypToUpperDiffeo m).isInvertible_mfderiv (by simp) (x := y)).bijective.1)
      x u v
  have hinner_eq :
      (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin m))).metric.inner p w₁ w₂ =
        UpperHalfSpace.riemannianMetric.inner p w₁ w₂ :=
    congrArg (fun g ↦ g.inner p w₁ w₂)
      (UpperHalfSpace.hyperbolicMetric_toRiemannianMetric (E := EuclideanSpace ℝ (Fin m)))
  rw [hpb, hinner_eq, UpperHalfSpace.riemannianMetric_inner, ← hlor,
    Hyperboloid.lorentzForm_tangentLift, Hyperboloid.coe_parametrization]
  change ⟪u, v⟫_ℝ - ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ / hypTime x ^ 2 = _
  rw [hypTime_sq]

/-- The Riemannian inner product on `HypSpace m` in hyperboloid graph coordinates. -/
theorem hypSpace_inner_def {m : ℕ} (x : HypSpace m)
    (u v : TangentSpace (𝓡 (m + 1)) x) :
    inner ℝ u v =
      ⟪tangentSpaceCastModel (𝓡 (m + 1)) x u, tangentSpaceCastModel (𝓡 (m + 1)) x v⟫_ℝ -
        ⟪x.ofWithMetric, tangentSpaceCastModel (𝓡 (m + 1)) x u⟫_ℝ *
          ⟪x.ofWithMetric, tangentSpaceCastModel (𝓡 (m + 1)) x v⟫_ℝ /
            (1 + ‖x.ofWithMetric‖ ^ 2) := by
  rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply]
  exact hypMetric_inner x.ofWithMetric
    (tangentSpaceCastModel (𝓡 (m + 1)) x u) (tangentSpaceCastModel (𝓡 (m + 1)) x v)

theorem hypSpace_inner_eq_lorentzForm {m : ℕ} (x : HypSpace m)
    (u v : TangentSpace (𝓡 (m + 1)) x) :
    inner ℝ u v =
      lorentzForm
        (Hyperboloid.tangentLift (Hyperboloid.parametrization x.ofWithMetric)
          (tangentSpaceCastModel (𝓡 (m + 1)) x u))
        (Hyperboloid.tangentLift (Hyperboloid.parametrization x.ofWithMetric)
          (tangentSpaceCastModel (𝓡 (m + 1)) x v)) := by
  rw [hypSpace_inner_def, Hyperboloid.lorentzForm_tangentLift, Hyperboloid.coe_parametrization]
  change _ = ⟪tangentSpaceCastModel (𝓡 (m + 1)) x u, tangentSpaceCastModel (𝓡 (m + 1)) x v⟫_ℝ -
    ⟪x.ofWithMetric, tangentSpaceCastModel (𝓡 (m + 1)) x u⟫_ℝ *
      ⟪x.ofWithMetric, tangentSpaceCastModel (𝓡 (m + 1)) x v⟫_ℝ / hypTime x.ofWithMetric ^ 2
  rw [hypTime_sq]

@[simp]
theorem hypSpace_inner_hypOrigin {m : ℕ}
    (u v : TangentSpace (𝓡 (m + 1)) (hypOrigin m)) :
    inner ℝ u v =
      ⟪tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) u,
        tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) v⟫_ℝ := by
  rw [hypSpace_inner_def]
  simp

@[simp]
theorem hypSpace_norm_hypOrigin {m : ℕ}
    (u : TangentSpace (𝓡 (m + 1)) (hypOrigin m)) :
    ‖u‖ = ‖tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) u‖ := by
  rw [norm_eq_sqrt_real_inner, hypSpace_inner_hypOrigin, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem hypSpace_norm_le_euclid {m : ℕ} (x : HypSpace m)
    (u : TangentSpace (𝓡 (m + 1)) x) :
    ‖u‖ ≤ ‖tangentSpaceCastModel (𝓡 (m + 1)) x u‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ‖tangentSpaceCastModel (𝓡 (m + 1)) x u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := u), hypSpace_inner_def, real_inner_self_eq_norm_sq]
    have hsub : 0 ≤ ⟪x.ofWithMetric, tangentSpaceCastModel (𝓡 (m + 1)) x u⟫_ℝ *
        ⟪x.ofWithMetric, tangentSpaceCastModel (𝓡 (m + 1)) x u⟫_ℝ /
          (1 + ‖x.ofWithMetric‖ ^ 2) := by
      rw [← sq]
      positivity
    linarith
  nlinarith [norm_nonneg u, norm_nonneg (tangentSpaceCastModel (𝓡 (m + 1)) x u)]

theorem euclid_norm_div_hypTime_le_hypSpace_norm {m : ℕ} (x : HypSpace m)
    (u : TangentSpace (𝓡 (m + 1)) x) :
    ‖tangentSpaceCastModel (𝓡 (m + 1)) x u‖ / hypTime x.ofWithMetric ≤ ‖u‖ := by
  have hsq : (‖tangentSpaceCastModel (𝓡 (m + 1)) x u‖ / hypTime x.ofWithMetric) ^ 2 ≤
      ‖u‖ ^ 2 := by
    rw [div_pow, ← real_inner_self_eq_norm_sq (x := u), hypSpace_inner_eq_lorentzForm]
    have hbound := Hyperboloid.norm_snd_sq_div_le_lorentzForm_self
      (Hyperboloid.parametrization x.ofWithMetric)
      ⟨Hyperboloid.tangentLift (Hyperboloid.parametrization x.ofWithMetric)
        (tangentSpaceCastModel (𝓡 (m + 1)) x u),
        Hyperboloid.tangentLift_mem _ _⟩
    simpa only [Hyperboloid.tangentLift_apply, Hyperboloid.coe_parametrization,
      hypTime] using hbound
  nlinarith [norm_nonneg u, div_nonneg (norm_nonneg (tangentSpaceCastModel (𝓡 (m + 1)) x u))
    (hypTime_pos x.ofWithMetric).le]

instance instT3SpaceHypSpace (m : ℕ) : T3Space (HypSpace m) :=
  (WithMetric.homeomorph (hypMetric m)).symm.t3Space

instance instSecondCountableHypSpace (m : ℕ) : SecondCountableTopology (HypSpace m) :=
  (WithMetric.homeomorph (hypMetric m)).isInducing.secondCountableTopology

instance instContractibleSpaceHypSpace (m : ℕ) : ContractibleSpace (HypSpace m) :=
  (WithMetric.homeomorph (hypMetric m)).contractibleSpace

instance instConnectedSpaceHypSpace (m : ℕ) : ConnectedSpace (HypSpace m) :=
  (WithMetric.homeomorph (hypMetric m)).connectedSpace_iff.mpr inferInstance

instance instSimplyConnectedSpaceHypSpace (m : ℕ) : SimplyConnectedSpace (HypSpace m) :=
  SimplyConnectedSpace.ofContractible (HypSpace m)

/-- `HypSpace m` has constant sectional curvature `-1`. -/
theorem hypSpace_hasConstantSectionalCurvature (m : ℕ) :
    (CovariantDerivative.leviCivitaConnection (𝓡 (m + 1))
      (HypSpace m)).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (m + 1))) (-1) :=
  ((hypToUpperIso m).hasConstantSectionalCurvature_iff (-1)).1
    (UpperHalfSpace.hasConstantSectionalCurvature (E := EuclideanSpace ℝ (Fin m)))

/-- `HypSpace m` is metrically complete for its Riemannian distance. -/
theorem hypSpace_completeSpace_of_riemannianMetric (m : ℕ) :
    @CompleteSpace (HypSpace m)
      ((MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)).toUniformSpace) := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin m))) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin m)))
  let _ : CompleteSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin m))) :=
    UpperHalfSpace.completeSpace_of_riemannianMetric
  exact ((hypToUpperIso m : HypSpace m ≃ᵢ UpperHalfSpace (EuclideanSpace ℝ (Fin m))).symm
    ).completeSpace_iff.mp inferInstance

end TauCeti.Mostow

end
