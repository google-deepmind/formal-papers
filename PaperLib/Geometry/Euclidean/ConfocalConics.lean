module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Confocal Planar Conics, Mutual Intersections, and Distance Critical Points

Develops the focus-eccentricity polar geometry of coplanar conics in `EuclideanSpace ℝ (Fin 2)`
sharing a common focus at the origin, periodic parameterizations on `AddCircle (2 * Real.pi)`,
mutual intersection bounds, and the critical-point set of the squared Euclidean distance:

1. **Focus-eccentricity polar carrier and periodic torus parameterization**:
   `ConfocalPlanarConic` parameterized by periapsis distance `q`, scalar eccentricity `e`, and
   argument of periapsis `argPeri`, domain predicates (`IsNondegenerate`, `IsElliptic`,
   `IsCircular`, `IsNonCircularElliptic`), semi-latus rectum `param`, Laplace--Runge--Lenz
   eccentricity vector `eccVec`, polar position `pos`, focus-eccentricity identity
   `norm_pos_add_inner_eccVec`, and `2π`-periodic torus lift `torusPos` on
   `AddCircle (2 * Real.pi)`.
2. **Squared distance critical points and confocal ellipse intersection bound**:
   squared Euclidean distance `distSq`, coordinatewise critical-point predicate `IsCriticalPoint`
   and its periodic torus quotient `torusCriticalPoints`, torus intersection locus
   `torusIntersections`, containment `torusIntersections_subset_torusCriticalPoints`, and the sharp
   bound `finite_and_ncard_torusIntersections_le_two` (at most `2` intersection points on
   `(ℝ / 2πℤ)²` for geometrically distinct confocal ellipses, following Gronchi and Tommei,
   *Discrete and Continuous Dynamical Systems - Series B* 7 (2007), Section 7.1).
3. **Ten-critical-point conjecture and hypothesis-sharpness witnesses**:
   `ConfocalEllipsesTenCriticalPointsConjecture` (refining Albouy, Cabral, and Santos, *Celestial
   Mechanics and Dynamical Astronomy* 113 (2012), Problem 8; Gronchi, Baù, and Grassi, *Celestial
   Mechanics and Dynamical Astronomy* 135 (2023), Section 7) together with unconditional sharpness
   witnesses `infinite_torusIntersections_self` and
   `infinite_torusCriticalPoints_concentric_circles`.

## Main declarations

* `EuclideanGeometry.ConfocalPlanarConic`,
  `EuclideanGeometry.ConfocalPlanarConic.IsNondegenerate`,
  `EuclideanGeometry.ConfocalPlanarConic.IsElliptic`,
  `EuclideanGeometry.ConfocalPlanarConic.IsCircular`,
  `EuclideanGeometry.ConfocalPlanarConic.IsNonCircularElliptic`.
* `EuclideanGeometry.ConfocalPlanarConic.param`, `EuclideanGeometry.ConfocalPlanarConic.eccVec`,
  `EuclideanGeometry.ConfocalPlanarConic.pos`,
  `EuclideanGeometry.ConfocalPlanarConic.norm_pos_add_inner_eccVec`,
  `EuclideanGeometry.ConfocalPlanarConic.torusPos`,
  `EuclideanGeometry.ConfocalPlanarConic.torusPos_coe`.
* `EuclideanGeometry.ConfocalPlanarConic.distSq`,
  `EuclideanGeometry.ConfocalPlanarConic.IsCriticalPoint`,
  `EuclideanGeometry.ConfocalPlanarConic.isCriticalPoint_of_coe_eq`,
  `EuclideanGeometry.ConfocalPlanarConic.torusCriticalPoints`,
  `EuclideanGeometry.ConfocalPlanarConic.torusIntersections`,
  `EuclideanGeometry.ConfocalPlanarConic.torusIntersections_subset_torusCriticalPoints`,
  `EuclideanGeometry.ConfocalPlanarConic.finite_and_ncard_torusIntersections_le_two`.
* `EuclideanGeometry.ConfocalEllipsesTenCriticalPointsConjecture`,
  `EuclideanGeometry.ConfocalEllipsesTenCriticalPointsConjecture.ncard_le_ten`,
  `EuclideanGeometry.infinite_torusIntersections_self`,
  `EuclideanGeometry.exists_isElliptic_infinite_torusIntersections`,
  `EuclideanGeometry.infinite_torusCriticalPoints_concentric_circles`,
  `EuclideanGeometry.exists_isCircular_infinite_torusCriticalPoints`.

## References

* Giovanni F. Gronchi, Giulio Baù, Clara Grassi, *Revisiting the computation of the critical
  points of the Keplerian distance*, arXiv:2305.13900 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace EuclideanGeometry

/-- Positivity of `2 * Real.pi` as a scoped `Fact` instance for `AddCircle (2 * Real.pi)`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Section 1: Confocal Planar Conic Carrier and Focus-Eccentricity Polar API -/

/-- Focus-eccentricity polar parameters of a planar conic in `ℝ²` with focus at the origin:
periapsis distance `q`, scalar eccentricity `e`, and argument of periapsis `argPeri`. -/
@[ext]
structure ConfocalPlanarConic : Type where
  /-- Periapsis distance from the common focus at the origin. -/
  q : ℝ
  /-- Scalar eccentricity of the conic. -/
  e : ℝ
  /-- Argument of periapsis (angle in radians of the periapsis ray). -/
  argPeri : ℝ

namespace ConfocalPlanarConic

/-- A planar conic has non-degenerate polar parameters when `0 < q` and `0 ≤ e`. -/
def IsNondegenerate (c : ConfocalPlanarConic) : Prop :=
  0 < c.q ∧ 0 ≤ c.e

@[simp, grind =]
theorem isNondegenerate_iff (c : ConfocalPlanarConic) :
    c.IsNondegenerate ↔ 0 < c.q ∧ 0 ≤ c.e := by
  rfl

/-- A planar conic is elliptic (including circles) when `0 < q` and `0 ≤ e < 1`. -/
def IsElliptic (c : ConfocalPlanarConic) : Prop :=
  0 < c.q ∧ 0 ≤ c.e ∧ c.e < 1

@[simp, grind =]
theorem isElliptic_iff (c : ConfocalPlanarConic) :
    c.IsElliptic ↔ 0 < c.q ∧ 0 ≤ c.e ∧ c.e < 1 := by
  rfl

/-- A planar conic is circular when `0 < q` and `e = 0`. -/
def IsCircular (c : ConfocalPlanarConic) : Prop :=
  0 < c.q ∧ c.e = 0

@[simp, grind =]
theorem isCircular_iff (c : ConfocalPlanarConic) : c.IsCircular ↔ 0 < c.q ∧ c.e = 0 := by
  rfl

/-- A planar conic is a non-circular ellipse when `0 < q` and `0 < e < 1`. -/
def IsNonCircularElliptic (c : ConfocalPlanarConic) : Prop :=
  0 < c.q ∧ 0 < c.e ∧ c.e < 1

@[simp, grind =]
theorem isNonCircularElliptic_iff (c : ConfocalPlanarConic) :
    c.IsNonCircularElliptic ↔ 0 < c.q ∧ 0 < c.e ∧ c.e < 1 := by
  rfl

/-- Every elliptic conic has non-degenerate polar parameters. -/
theorem IsElliptic.isNondegenerate {c : ConfocalPlanarConic}
    (hc : c.IsElliptic) : c.IsNondegenerate :=
  ⟨hc.1, hc.2.1⟩

/-- Every circular conic is elliptic. -/
theorem IsCircular.isElliptic {c : ConfocalPlanarConic} (hc : c.IsCircular) : c.IsElliptic :=
  ⟨hc.1, hc.2.ge, by linarith [hc.2]⟩

/-- Every circular conic has non-degenerate polar parameters. -/
theorem IsCircular.isNondegenerate {c : ConfocalPlanarConic}
    (hc : c.IsCircular) : c.IsNondegenerate :=
  hc.isElliptic.isNondegenerate

/-- Every non-circular ellipse is elliptic. -/
theorem IsNonCircularElliptic.isElliptic {c : ConfocalPlanarConic}
    (hc : c.IsNonCircularElliptic) : c.IsElliptic :=
  ⟨hc.1, hc.2.1.le, hc.2.2⟩

/-- Every non-circular ellipse has non-degenerate polar parameters. -/
theorem IsNonCircularElliptic.isNondegenerate {c : ConfocalPlanarConic}
    (hc : c.IsNonCircularElliptic) : c.IsNondegenerate :=
  hc.isElliptic.isNondegenerate

/-- For an elliptic conic `c`, the polar denominator `1 + c.e * cos f` is strictly positive for
every true anomaly `f : ℝ`. -/
theorem IsElliptic.one_add_e_mul_cos_pos {c : ConfocalPlanarConic}
    (hc : c.IsElliptic) (f : ℝ) : 0 < 1 + c.e * Real.cos f := by
  rcases hc with ⟨_, he0, he1⟩
  have hcos : -1 ≤ Real.cos f := Real.neg_one_le_cos f
  nlinarith

/-- Semi-latus rectum `p = q (1 + e)` of the planar conic `c`. -/
def param (c : ConfocalPlanarConic) : ℝ :=
  c.q * (1 + c.e)

/-- Definitional unfolding of `ConfocalPlanarConic.param`. -/
theorem param_def (c : ConfocalPlanarConic) : c.param = c.q * (1 + c.e) := by
  rfl

/-- A non-degenerate conic has strictly positive semi-latus rectum `param`. -/
theorem IsNondegenerate.param_pos {c : ConfocalPlanarConic}
    (hc : c.IsNondegenerate) : 0 < c.param := by
  rcases hc with ⟨hq, he⟩
  exact mul_pos hq (by linarith)

/-- Planar Laplace--Runge--Lenz (eccentricity) vector `(e cos ω, e sin ω)` in `ℝ²`, pointing from
the origin focus toward periapsis with Euclidean norm `|e|`. -/
def eccVec (c : ConfocalPlanarConic) : EuclideanSpace ℝ (Fin 2) :=
  !₂[c.e * Real.cos c.argPeri, c.e * Real.sin c.argPeri]

/-- Definitional unfolding of `ConfocalPlanarConic.eccVec`. -/
theorem eccVec_def (c : ConfocalPlanarConic) :
    c.eccVec = !₂[c.e * Real.cos c.argPeri, c.e * Real.sin c.argPeri] := by
  rfl

@[simp, grind =]
theorem eccVec_zero (c : ConfocalPlanarConic) : c.eccVec 0 = c.e * Real.cos c.argPeri := by
  rfl

@[simp, grind =]
theorem eccVec_one (c : ConfocalPlanarConic) : c.eccVec 1 = c.e * Real.sin c.argPeri := by
  rfl

private lemma norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_unit_dir (θ : ℝ) :
    ‖(!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_fin_two]
    change Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 ^ 2
    rw [Real.cos_sq_add_sin_sq, one_pow]
  nlinarith [norm_nonneg (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))]

/-- The Euclidean norm of `c.eccVec` equals `|c.e|`. -/
theorem norm_eccVec_eq_abs_e (c : ConfocalPlanarConic) : ‖c.eccVec‖ = |c.e| := by
  have hsq : ‖c.eccVec‖ ^ 2 = |c.e| ^ 2 := by
    rw [norm_sq_fin_two, eccVec_zero, eccVec_one, sq_abs]
    calc
      (c.e * Real.cos c.argPeri) ^ 2 + (c.e * Real.sin c.argPeri) ^ 2
          = c.e ^ 2 * (Real.cos c.argPeri ^ 2 + Real.sin c.argPeri ^ 2) := by ring
      _ = c.e ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg c.eccVec, abs_nonneg c.e]

/-- Polar position vector `r(f) (cos(f + ω), sin(f + ω))` in `ℝ²` at true anomaly `f : ℝ`, where
`r(f) = param / (1 + e cos f)`. -/
def pos (c : ConfocalPlanarConic) (f : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (c.param / (1 + c.e * Real.cos f)) • !₂[Real.cos (f + c.argPeri), Real.sin (f + c.argPeri)]

/-- Definitional unfolding of `ConfocalPlanarConic.pos`. -/
theorem pos_def (c : ConfocalPlanarConic) (f : ℝ) :
    c.pos f =
      (c.param / (1 + c.e * Real.cos f)) •
        !₂[Real.cos (f + c.argPeri), Real.sin (f + c.argPeri)] := by
  rfl

@[simp, grind =]
theorem pos_zero (c : ConfocalPlanarConic) (f : ℝ) :
    c.pos f 0 = c.param / (1 + c.e * Real.cos f) * Real.cos (f + c.argPeri) := by
  rfl

@[simp, grind =]
theorem pos_one (c : ConfocalPlanarConic) (f : ℝ) :
    c.pos f 1 = c.param / (1 + c.e * Real.cos f) * Real.sin (f + c.argPeri) := by
  rfl

/-- Radial distance formula `‖c.pos f‖ = c.param / (1 + c.e * cos f)` on the positive-denominator
branch when `0 ≤ c.q` and `0 ≤ c.e`. -/
theorem norm_pos_eq {c : ConfocalPlanarConic} {f : ℝ}
    (hq : 0 ≤ c.q) (he : 0 ≤ c.e) (hden : 0 < 1 + c.e * Real.cos f) :
    ‖c.pos f‖ = c.param / (1 + c.e * Real.cos f) := by
  have hparam : 0 ≤ c.param := mul_nonneg hq (by linarith)
  have hr : 0 ≤ c.param / (1 + c.e * Real.cos f) := div_nonneg hparam hden.le
  rw [pos_def, norm_smul, norm_unit_dir, mul_one, Real.norm_of_nonneg hr]

/-- For a non-degenerate conic on its positive-denominator branch, the position vector is strictly
away from the origin focus (`0 < ‖c.pos f‖`). -/
theorem IsNondegenerate.norm_pos_pos {c : ConfocalPlanarConic} (hc : c.IsNondegenerate) {f : ℝ}
    (hden : 0 < 1 + c.e * Real.cos f) : 0 < ‖c.pos f‖ := by
  rw [norm_pos_eq hc.1.le hc.2 hden]
  exact div_pos hc.param_pos hden

/-- For an elliptic conic, `0 < ‖c.pos f‖` for every true anomaly `f : ℝ`. -/
theorem IsElliptic.norm_pos_pos {c : ConfocalPlanarConic} (hc : c.IsElliptic) (f : ℝ) :
    0 < ‖c.pos f‖ :=
  hc.isNondegenerate.norm_pos_pos (hc.one_add_e_mul_cos_pos f)

/-- Focus-eccentricity polar identity `‖r‖ + ⟪r, e_vec⟫ = p` characterizing the positive-radius
conic branch with focus at the origin. -/
theorem norm_pos_add_inner_eccVec {c : ConfocalPlanarConic} {f : ℝ}
    (hq : 0 ≤ c.q) (he : 0 ≤ c.e) (hden : 0 < 1 + c.e * Real.cos f) :
    ‖c.pos f‖ + inner ℝ (c.pos f) c.eccVec = c.param := by
  rw [norm_pos_eq hq he hden, inner_fin_two, pos_zero, pos_one, eccVec_zero, eccVec_one]
  set r := c.param / (1 + c.e * Real.cos f)
  have htrig :
      Real.cos (f + c.argPeri) * Real.cos c.argPeri +
        Real.sin (f + c.argPeri) * Real.sin c.argPeri = Real.cos f := by
    rw [← Real.cos_sub, add_sub_cancel_right]
  calc
    r + (r * Real.cos (f + c.argPeri) * (c.e * Real.cos c.argPeri) +
          r * Real.sin (f + c.argPeri) * (c.e * Real.sin c.argPeri))
        = r + r * c.e *
            (Real.cos (f + c.argPeri) * Real.cos c.argPeri +
              Real.sin (f + c.argPeri) * Real.sin c.argPeri) := by ring
    _ = r * (1 + c.e * Real.cos f) := by rw [htrig]; ring
    _ = c.param := div_mul_cancel₀ c.param hden.ne'

private lemma coe_toCircle_real (θ : ℝ) :
    (AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) : ℂ) = Complex.exp (θ * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]

private lemma toCircle_real_re (θ : ℝ) :
    (AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) : ℂ).re = Real.cos θ := by
  rw [coe_toCircle_real, Complex.exp_ofReal_mul_I_re]

private lemma toCircle_real_im (θ : ℝ) :
    (AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) : ℂ).im = Real.sin θ := by
  rw [coe_toCircle_real, Complex.exp_ofReal_mul_I_im]

/-- Periodic polar position on `AddCircle (2 * Real.pi)` of the planar conic `c`. -/
def torusPos (c : ConfocalPlanarConic) (u : AddCircle (2 * Real.pi)) :
    EuclideanSpace ℝ (Fin 2) :=
  (c.param / (1 + c.e * (AddCircle.toCircle u : ℂ).re)) •
    !₂[(AddCircle.toCircle (u + (c.argPeri : AddCircle (2 * Real.pi))) : ℂ).re,
       (AddCircle.toCircle (u + (c.argPeri : AddCircle (2 * Real.pi))) : ℂ).im]

/-- Definitional unfolding of `ConfocalPlanarConic.torusPos`. -/
theorem torusPos_def (c : ConfocalPlanarConic) (u : AddCircle (2 * Real.pi)) :
    c.torusPos u =
      (c.param / (1 + c.e * (AddCircle.toCircle u : ℂ).re)) •
        !₂[(AddCircle.toCircle (u + (c.argPeri : AddCircle (2 * Real.pi))) : ℂ).re,
           (AddCircle.toCircle (u + (c.argPeri : AddCircle (2 * Real.pi))) : ℂ).im] := by
  rfl

@[simp, grind =]
theorem torusPos_coe (c : ConfocalPlanarConic) (f : ℝ) :
    c.torusPos (f : AddCircle (2 * Real.pi)) = c.pos f := by
  rw [torusPos_def, pos_def, ← AddCircle.coe_add, toCircle_real_re, toCircle_real_re,
    toCircle_real_im]

/-- Squared Euclidean distance `‖c₁.pos f₁ - c₂.pos f₂‖ ^ 2` between true-anomaly positions on two
coplanar conics `c₁` and `c₂`. -/
def distSq (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) : ℝ :=
  ‖c₁.pos f₁ - c₂.pos f₂‖ ^ 2

/-- Definitional unfolding of `ConfocalPlanarConic.distSq`. -/
theorem distSq_def (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    distSq c₁ c₂ f₁ f₂ = ‖c₁.pos f₁ - c₂.pos f₂‖ ^ 2 := by
  rfl

/-- Nonnegativity of the squared Euclidean distance `distSq`. -/
theorem distSq_nonneg (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    0 ≤ distSq c₁ c₂ f₁ f₂ :=
  sq_nonneg _

/-- Coordinatewise critical-point predicate for `ConfocalPlanarConic.distSq` at `(f₁, f₂) ∈ ℝ²`,
requiring both partial derivatives to vanish. -/
def IsCriticalPoint (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) : Prop :=
  deriv (fun x ↦ distSq c₁ c₂ x f₂) f₁ = 0 ∧ deriv (fun y ↦ distSq c₁ c₂ f₁ y) f₂ = 0

@[simp, grind =]
theorem isCriticalPoint_iff (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    IsCriticalPoint c₁ c₂ f₁ f₂ ↔
      deriv (fun x ↦ distSq c₁ c₂ x f₂) f₁ = 0 ∧
        deriv (fun y ↦ distSq c₁ c₂ f₁ y) f₂ = 0 :=
  Iff.rfl

private lemma pos_eq_of_coe_eq (c : ConfocalPlanarConic) {a b : ℝ}
    (h : (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi))) :
    c.pos a = c.pos b := by
  rw [← torusPos_coe, h, torusPos_coe]

/-- Periodicity of `IsCriticalPoint` modulo `2 * Real.pi` in each true anomaly: `IsCriticalPoint`
depends only on the torus class `(↑f₁, ↑f₂) ∈ AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)`. -/
theorem isCriticalPoint_of_coe_eq {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ g₁ g₂ : ℝ}
    (h₁ : (f₁ : AddCircle (2 * Real.pi)) = (g₁ : AddCircle (2 * Real.pi)))
    (h₂ : (f₂ : AddCircle (2 * Real.pi)) = (g₂ : AddCircle (2 * Real.pi)))
    (hcrit : IsCriticalPoint c₁ c₂ f₁ f₂) :
    IsCriticalPoint c₁ c₂ g₁ g₂ := by
  have hshift₁ : ∀ x : ℝ, distSq c₁ c₂ (x + (g₁ - f₁)) g₂ = distSq c₁ c₂ x f₂ := by
    intro x
    have hx : ((x + (g₁ - f₁) : ℝ) : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, QuotientAddGroup.mk_sub, ← h₁, sub_self, add_zero]
    simp only [distSq_def, pos_eq_of_coe_eq c₁ hx, pos_eq_of_coe_eq c₂ h₂.symm]
  have hshift₂ : ∀ y : ℝ, distSq c₁ c₂ g₁ (y + (g₂ - f₂)) = distSq c₁ c₂ f₁ y := by
    intro y
    have hy : ((y + (g₂ - f₂) : ℝ) : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, QuotientAddGroup.mk_sub, ← h₂, sub_self, add_zero]
    simp only [distSq_def, pos_eq_of_coe_eq c₁ h₁.symm, pos_eq_of_coe_eq c₂ hy]
  have hd₁ : deriv (fun x ↦ distSq c₁ c₂ x g₂) g₁ = deriv (fun x ↦ distSq c₁ c₂ x f₂) f₁ := by
    have heq : f₁ + (g₁ - f₁) = g₁ := add_sub_cancel f₁ g₁
    rw [← heq, ← deriv_comp_add_const]
    exact congrArg (fun F ↦ deriv F f₁) (funext hshift₁)
  have hd₂ : deriv (fun y ↦ distSq c₁ c₂ g₁ y) g₂ = deriv (fun y ↦ distSq c₁ c₂ f₁ y) f₂ := by
    have heq : f₂ + (g₂ - f₂) = g₂ := add_sub_cancel f₂ g₂
    rw [← heq, ← deriv_comp_add_const]
    exact congrArg (fun F ↦ deriv F f₂) (funext hshift₂)
  exact ⟨hd₁.trans hcrit.1, hd₂.trans hcrit.2⟩

/-- Set of critical points of the squared Euclidean distance on the two-torus
`AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)`. -/
def torusCriticalPoints (c₁ c₂ : ConfocalPlanarConic) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {p | ∃ f₁ f₂ : ℝ,
    (f₁ : AddCircle (2 * Real.pi)) = p.1 ∧
    (f₂ : AddCircle (2 * Real.pi)) = p.2 ∧
    IsCriticalPoint c₁ c₂ f₁ f₂}

/-- Definitional unfolding of `ConfocalPlanarConic.torusCriticalPoints`. -/
theorem torusCriticalPoints_def (c₁ c₂ : ConfocalPlanarConic) :
    torusCriticalPoints c₁ c₂ =
      {p | ∃ f₁ f₂ : ℝ,
        (f₁ : AddCircle (2 * Real.pi)) = p.1 ∧
        (f₂ : AddCircle (2 * Real.pi)) = p.2 ∧
        IsCriticalPoint c₁ c₂ f₁ f₂} := by
  rfl

@[simp, grind =]
theorem mem_torusCriticalPoints_coe_iff (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    ((f₁ : AddCircle (2 * Real.pi)), (f₂ : AddCircle (2 * Real.pi))) ∈
      torusCriticalPoints c₁ c₂ ↔ IsCriticalPoint c₁ c₂ f₁ f₂ := by
  constructor
  · rintro ⟨g₁, g₂, hg₁, hg₂, hcrit⟩
    exact isCriticalPoint_of_coe_eq hg₁ hg₂ hcrit
  · intro hcrit
    exact ⟨f₁, f₂, rfl, rfl, hcrit⟩

/-! ### Section 2: Confocal Conic Mutual Intersections and Bound `≤ 2` -/

/-- Mutual intersection locus of `c₁` and `c₂` on the parameter two-torus
`AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)`. -/
def torusIntersections (c₁ c₂ : ConfocalPlanarConic) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {p | c₁.torusPos p.1 = c₂.torusPos p.2}

/-- Definitional unfolding of `ConfocalPlanarConic.torusIntersections`. -/
theorem torusIntersections_def (c₁ c₂ : ConfocalPlanarConic) :
    torusIntersections c₁ c₂ = {p | c₁.torusPos p.1 = c₂.torusPos p.2} := by
  rfl

@[simp, grind =]
theorem mem_torusIntersections_iff {c₁ c₂ : ConfocalPlanarConic}
    {p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)} :
    p ∈ torusIntersections c₁ c₂ ↔ c₁.torusPos p.1 = c₂.torusPos p.2 := by
  rfl

/-- Every mutual intersection point of `c₁` and `c₂` on `(ℝ / 2πℤ)²` is a critical point of the
squared Euclidean distance `distSq`, as `distSq ≥ 0` attains its global minimum `0` there. -/
theorem torusIntersections_subset_torusCriticalPoints (c₁ c₂ : ConfocalPlanarConic) :
    torusIntersections c₁ c₂ ⊆ torusCriticalPoints c₁ c₂ := by
  rintro ⟨u₁, u₂⟩ hmem
  induction u₁ using QuotientAddGroup.induction_on with | _ f₁ =>
  induction u₂ using QuotientAddGroup.induction_on with | _ f₂ =>
  rw [mem_torusIntersections_iff, torusPos_coe, torusPos_coe] at hmem
  rw [mem_torusCriticalPoints_coe_iff, isCriticalPoint_iff]
  have hzero : distSq c₁ c₂ f₁ f₂ = 0 := by
    simp [distSq_def, hmem]
  have hmin₁ : IsLocalMin (fun x ↦ distSq c₁ c₂ x f₂) f₁ :=
    Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hzero]; exact distSq_nonneg c₁ c₂ x f₂
  have hmin₂ : IsLocalMin (fun y ↦ distSq c₁ c₂ f₁ y) f₂ :=
    Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hzero]; exact distSq_nonneg c₁ c₂ f₁ y
  exact ⟨hmin₁.deriv_eq_zero, hmin₂.deriv_eq_zero⟩

private lemma finite_and_ncard_subset_pair {α : Type*} {s : Set α} (a b : α)
    (hsub : s ⊆ ({a, b} : Set α)) : s.Finite ∧ s.ncard ≤ 2 := by
  have hpair : ({a, b} : Set α).Finite := (Set.finite_singleton b).insert a
  refine ⟨hpair.subset hsub, (Set.ncard_le_ncard hsub hpair).trans ?_⟩
  exact (Set.ncard_insert_le a {b}).trans (by simp)

private lemma circle_line_finite_and_ncard_le_two {A B C : ℝ}
    (hABC : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    ({z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 = 1 ∧ A * z.1 + B * z.2 + C = 0}).Finite ∧
      ({z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 = 1 ∧ A * z.1 + B * z.2 + C = 0}).ncard ≤ 2 := by
  set S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 = 1 ∧ A * z.1 + B * z.2 + C = 0}
  by_cases hB : B ≠ 0
  · let a := A ^ 2 + B ^ 2
    let b := 2 * A * C
    let c := C ^ 2 - B ^ 2
    let r := Real.sqrt (b ^ 2 - 4 * a * c)
    let x₁ := (-b + r) / (2 * a)
    let x₂ := (-b - r) / (2 * a)
    refine finite_and_ncard_subset_pair (x₁, -(A * x₁ + C) / B) (x₂, -(A * x₂ + C) / B) ?_
    rintro ⟨x, y⟩ ⟨hcirc, hline⟩
    dsimp only at hcirc hline
    have hy : y = -(A * x + C) / B := by
      apply (eq_div_iff hB).mpr
      linarith
    have ha_pos : 0 < a := by positivity
    have h2a_ne : 2 * a ≠ 0 := by positivity
    have hquad : a * x ^ 2 + b * x + c = 0 := by
      have hBy : B * y = -(A * x + C) := by linarith
      have hBsq : B ^ 2 * (x ^ 2 + y ^ 2 - 1) = 0 := by rw [hcirc, sub_self, mul_zero]
      calc
        a * x ^ 2 + b * x + c
            = B ^ 2 * (x ^ 2 + y ^ 2 - 1) - ((B * y) ^ 2 - (-(A * x + C)) ^ 2) := by ring
        _ = 0 := by rw [hBsq, hBy, sub_self, sub_zero]
    have hcomp : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
      linear_combination 4 * a * hquad
    have hr_sq : r ^ 2 = b ^ 2 - 4 * a * c :=
      Real.sq_sqrt (by rw [← hcomp]; exact sq_nonneg _)
    have hsq_eq : (2 * a * x + b) ^ 2 = r ^ 2 := hcomp.trans hr_sq.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · left
      have hx : x = x₁ := (eq_div_iff h2a_ne).mpr (by linarith)
      exact Prod.ext hx (by rw [hy, hx])
    · right
      have hx : x = x₂ := (eq_div_iff h2a_ne).mpr (by linarith)
      exact Prod.ext hx (by rw [hy, hx])
  · push Not at hB
    by_cases hA : A ≠ 0
    · let x₀ := -C / A
      let r := Real.sqrt (1 - x₀ ^ 2)
      refine finite_and_ncard_subset_pair (x₀, r) (x₀, -r) ?_
      rintro ⟨x, y⟩ ⟨hcirc, hline⟩
      dsimp only at hcirc hline
      rw [hB, zero_mul, add_zero] at hline
      have hx : x = x₀ := (eq_div_iff hA).mpr (by linarith)
      have hy_sq : y ^ 2 = 1 - x₀ ^ 2 := by rw [← hx]; linarith
      have hr_sq : r ^ 2 = 1 - x₀ ^ 2 :=
        Real.sq_sqrt (by rw [← hy_sq]; exact sq_nonneg _)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy_sq.trans hr_sq.symm) with hy | hy
      · left; exact Prod.ext hx hy
      · right; exact Prod.ext hx hy
    · push Not at hA
      have hC : C ≠ 0 := by
        rcases hABC with h | h | h
        · exact absurd hA h
        · exact absurd hB h
        · exact h
      have hempty : S = ∅ := by
        ext ⟨x, y⟩
        simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hline
        rw [hA, hB, zero_mul, zero_mul, add_zero, zero_add] at hline
        exact hC hline
      rw [hempty]
      exact ⟨Set.finite_empty, by simp⟩

private lemma angle_eq_of_mem_torusIntersections {c₁ c₂ : ConfocalPlanarConic}
    (hc₁ : c₁.IsElliptic) (hc₂ : c₂.IsElliptic)
    {u₁ u₂ : AddCircle (2 * Real.pi)}
    (hmem : (u₁, u₂) ∈ torusIntersections c₁ c₂) :
    u₁ + (c₁.argPeri : AddCircle (2 * Real.pi)) =
      u₂ + (c₂.argPeri : AddCircle (2 * Real.pi)) := by
  induction u₁ using QuotientAddGroup.induction_on with | _ f₁ =>
  induction u₂ using QuotientAddGroup.induction_on with | _ f₂ =>
  rw [mem_torusIntersections_iff, torusPos_coe, torusPos_coe] at hmem
  have hd₁ : 0 < 1 + c₁.e * Real.cos f₁ := hc₁.one_add_e_mul_cos_pos f₁
  have hd₂ : 0 < 1 + c₂.e * Real.cos f₂ := hc₂.one_add_e_mul_cos_pos f₂
  have hr₁_pos : 0 < c₁.param / (1 + c₁.e * Real.cos f₁) :=
    div_pos hc₁.isNondegenerate.param_pos hd₁
  have hr_eq :
      c₁.param / (1 + c₁.e * Real.cos f₁) = c₂.param / (1 + c₂.e * Real.cos f₂) := by
    have hnorm := congrArg (‖·‖) hmem
    rwa [norm_pos_eq hc₁.1.le hc₁.2.1 hd₁, norm_pos_eq hc₂.1.le hc₂.2.1 hd₂] at hnorm
  have hcos : Real.cos (f₁ + c₁.argPeri) = Real.cos (f₂ + c₂.argPeri) := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmem
    simp only [pos_zero, ← hr_eq] at h0
    exact mul_left_cancel₀ hr₁_pos.ne' h0
  have hsin : Real.sin (f₁ + c₁.argPeri) = Real.sin (f₂ + c₂.argPeri) := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hmem
    simp only [pos_one, ← hr_eq] at h1
    exact mul_left_cancel₀ hr₁_pos.ne' h1
  apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
  apply Subtype.ext
  apply Complex.ext
  · rw [← AddCircle.coe_add, ← AddCircle.coe_add, toCircle_real_re, toCircle_real_re, hcos]
  · rw [← AddCircle.coe_add, ← AddCircle.coe_add, toCircle_real_im, toCircle_real_im, hsin]

/-- Two confocal coplanar ellipses with `(param₁, eccVec₁) ≠ (param₂, eccVec₂)` intersect in
finitely many points on `AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)`, and in at most `2`
points. -/
theorem finite_and_ncard_torusIntersections_le_two {c₁ c₂ : ConfocalPlanarConic}
    (hc₁ : c₁.IsElliptic) (hc₂ : c₂.IsElliptic)
    (hne : c₁.param ≠ c₂.param ∨ c₁.eccVec ≠ c₂.eccVec) :
    (torusIntersections c₁ c₂).Finite ∧ (torusIntersections c₁ c₂).ncard ≤ 2 := by
  let A := c₁.param * c₂.eccVec 0 - c₂.param * c₁.eccVec 0
  let B := c₁.param * c₂.eccVec 1 - c₂.param * c₁.eccVec 1
  let C := c₁.param - c₂.param
  have hABC : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
    by_contra! hzero
    rcases hzero with ⟨hA, hB, hC⟩
    have hp : c₁.param = c₂.param := sub_eq_zero.mp hC
    have hp_ne : c₁.param ≠ 0 := hc₁.isNondegenerate.param_pos.ne'
    have he0 : c₁.eccVec 0 = c₂.eccVec 0 := by
      have h : c₁.param * (c₂.eccVec 0 - c₁.eccVec 0) = 0 := by
        dsimp only [A] at hA
        linear_combination hA - c₁.eccVec 0 * hp
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp_ne)).symm
    have he1 : c₁.eccVec 1 = c₂.eccVec 1 := by
      have h : c₁.param * (c₂.eccVec 1 - c₁.eccVec 1) = 0 := by
        dsimp only [B] at hB
        linear_combination hB - c₁.eccVec 1 * hp
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp_ne)).symm
    have hecc : c₁.eccVec = c₂.eccVec := by
      ext i
      fin_cases i
      · exact he0
      · exact he1
    rcases hne with hne_p | hne_e
    · exact hne_p hp
    · exact hne_e hecc
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 = 1 ∧ A * z.1 + B * z.2 + C = 0}
  obtain ⟨hS_fin, hS_card⟩ := circle_line_finite_and_ncard_le_two hABC
  let φ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℝ × ℝ := fun p ↦
    ((AddCircle.toCircle (p.1 + (c₁.argPeri : AddCircle (2 * Real.pi))) : ℂ).re,
     (AddCircle.toCircle (p.1 + (c₁.argPeri : AddCircle (2 * Real.pi))) : ℂ).im)
  have hmaps : ∀ p ∈ torusIntersections c₁ c₂, φ p ∈ S := by
    rintro ⟨u₁, u₂⟩ hmem
    induction u₁ using QuotientAddGroup.induction_on with | _ f₁ =>
    induction u₂ using QuotientAddGroup.induction_on with | _ f₂ =>
    have hpos : c₁.pos f₁ = c₂.pos f₂ := by
      simpa only [mem_torusIntersections_iff, torusPos_coe] using hmem
    have hd₁ : 0 < 1 + c₁.e * Real.cos f₁ := hc₁.one_add_e_mul_cos_pos f₁
    have hd₂ : 0 < 1 + c₂.e * Real.cos f₂ := hc₂.one_add_e_mul_cos_pos f₂
    have hid₁ := norm_pos_add_inner_eccVec hc₁.1.le hc₁.2.1 hd₁
    have hid₂ := norm_pos_add_inner_eccVec hc₂.1.le hc₂.2.1 hd₂
    rw [← hpos] at hid₂
    rw [norm_pos_eq hc₁.1.le hc₁.2.1 hd₁, inner_fin_two, pos_zero, pos_one] at hid₁ hid₂
    set r := c₁.param / (1 + c₁.e * Real.cos f₁)
    have hr_ne : r ≠ 0 := (div_pos hc₁.isNondegenerate.param_pos hd₁).ne'
    have hx_re : (φ (↑f₁, ↑f₂)).1 = Real.cos (f₁ + c₁.argPeri) := by
      simp only [φ, ← AddCircle.coe_add, toCircle_real_re]
    have hy_im : (φ (↑f₁, ↑f₂)).2 = Real.sin (f₁ + c₁.argPeri) := by
      simp only [φ, ← AddCircle.coe_add, toCircle_real_im]
    refine ⟨?_, ?_⟩
    · rw [hx_re, hy_im, Real.cos_sq_add_sin_sq]
    · rw [hx_re, hy_im]
      have hlin :
          r * (A * Real.cos (f₁ + c₁.argPeri) + B * Real.sin (f₁ + c₁.argPeri) + C) = 0 := by
        dsimp only [A, B, C]
        linear_combination c₁.param * hid₂ - c₂.param * hid₁
      exact (mul_eq_zero.mp hlin).resolve_left hr_ne
  have hinj : Set.InjOn φ (torusIntersections c₁ c₂) := by
    rintro ⟨u₁, u₂⟩ hu ⟨v₁, v₂⟩ hv hφ
    have hzu_zv :
        AddCircle.toCircle (u₁ + (c₁.argPeri : AddCircle (2 * Real.pi))) =
          AddCircle.toCircle (v₁ + (c₁.argPeri : AddCircle (2 * Real.pi))) := by
      apply Subtype.ext
      exact Complex.ext (congrArg Prod.fst hφ) (congrArg Prod.snd hφ)
    have hu₁_eq : u₁ = v₁ := by
      have hadd := AddCircle.injective_toCircle Real.two_pi_pos.ne' hzu_zv
      exact add_right_cancel hadd
    have hu₂_eq : u₂ = v₂ := by
      have hang_u := angle_eq_of_mem_torusIntersections hc₁ hc₂ hu
      have hang_v := angle_eq_of_mem_torusIntersections hc₁ hc₂ hv
      rw [hu₁_eq, hang_v] at hang_u
      exact add_right_cancel hang_u.symm
    exact Prod.ext hu₁_eq hu₂_eq
  have himg_sub : φ '' torusIntersections c₁ c₂ ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    exact hmaps p hp
  refine ⟨Set.Finite.of_finite_image (hS_fin.subset himg_sub) hinj, ?_⟩
  exact (Set.ncard_le_ncard_of_injOn φ hmaps hinj hS_fin).trans hS_card

end ConfocalPlanarConic

/-! ### Section 3: Ten-Critical-Point Conjecture and Sharpness Witnesses -/

/-- Open conjecture (refining Albouy, Cabral, and Santos, *Celestial Mechanics and Dynamical
Astronomy* 113 (2012), Problem 8; Gronchi, Baù, and Grassi, *Celestial Mechanics and Dynamical
Astronomy* 135 (2023), Section 7) asserting that for any two geometrically distinct non-circular
confocal coplanar ellipses in `ℝ²`, the squared Euclidean distance has at most `10` critical
points on `(ℝ / 2πℤ)²`. -/
def ConfocalEllipsesTenCriticalPointsConjecture : Prop :=
  ∀ c₁ c₂ : ConfocalPlanarConic,
    c₁.IsNonCircularElliptic → c₂.IsNonCircularElliptic →
    (c₁.param ≠ c₂.param ∨ c₁.eccVec ≠ c₂.eccVec) →
    (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).Finite ∧
      (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).ncard ≤ 10

/-- Definitional unfolding of `ConfocalEllipsesTenCriticalPointsConjecture`. -/
theorem confocalEllipsesTenCriticalPointsConjecture_def :
    ConfocalEllipsesTenCriticalPointsConjecture =
      ∀ c₁ c₂ : ConfocalPlanarConic,
        c₁.IsNonCircularElliptic → c₂.IsNonCircularElliptic →
        (c₁.param ≠ c₂.param ∨ c₁.eccVec ≠ c₂.eccVec) →
        (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).Finite ∧
          (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).ncard ≤ 10 := by
  rfl

@[simp, grind =]
theorem confocalEllipsesTenCriticalPointsConjecture_iff :
    ConfocalEllipsesTenCriticalPointsConjecture ↔
      ∀ c₁ c₂ : ConfocalPlanarConic,
        c₁.IsNonCircularElliptic → c₂.IsNonCircularElliptic →
        (c₁.param ≠ c₂.param ∨ c₁.eccVec ≠ c₂.eccVec) →
        (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).Finite ∧
          (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).ncard ≤ 10 := by
  rfl

/-- Conditional consequence of `ConfocalEllipsesTenCriticalPointsConjecture` bounding the number
of squared-distance critical points on `(ℝ / 2πℤ)²` by `10` for any two geometrically distinct
non-circular confocal ellipses. -/
theorem ConfocalEllipsesTenCriticalPointsConjecture.ncard_le_ten
    (hconj : ConfocalEllipsesTenCriticalPointsConjecture)
    {c₁ c₂ : ConfocalPlanarConic}
    (hc₁ : c₁.IsNonCircularElliptic) (hc₂ : c₂.IsNonCircularElliptic)
    (hne : c₁.param ≠ c₂.param ∨ c₁.eccVec ≠ c₂.eccVec) :
    (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).Finite ∧
      (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).ncard ≤ 10 :=
  hconj c₁ c₂ hc₁ hc₂ hne

private lemma infinite_diag_addCircle_Ico :
    ((fun f : ℝ ↦ ((f : AddCircle (2 * Real.pi)), (f : AddCircle (2 * Real.pi)))) ''
      Set.Ico 0 (2 * Real.pi)).Infinite := by
  refine (Set.Ico_infinite Real.two_pi_pos).image fun x hx y hy hxy ↦ ?_
  have hcoe : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi)) :=
    congrArg Prod.fst hxy
  have hexp : Circle.exp x = Circle.exp y := by
    have hcirc := congrArg AddCircle.toCircle hcoe
    simpa only [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul] using hcirc
  exact Circle.exp_injOn_Ico (by linarith) hx hy hexp

/-- Any planar conic intersects itself along the entire diagonal of `(ℝ / 2πℤ)²`, hence has
infinitely many self-intersection points (and infinitely many critical points), showing that the
distinctness hypothesis `c₁.param ≠ c₂.param ∨ c₁.eccVec ≠ c₂.eccVec` is strictly necessary. -/
theorem infinite_torusIntersections_self (c : ConfocalPlanarConic) :
    (ConfocalPlanarConic.torusIntersections c c).Infinite := by
  refine infinite_diag_addCircle_Ico.mono ?_
  rintro _ ⟨f, _, rfl⟩
  simp

/-- Sharpness witness for geometric distinctness on non-circular ellipses: there exists a
non-circular confocal ellipse whose self-intersection set (and critical-point set) on
`(ℝ / 2πℤ)²` is infinite. -/
theorem exists_isElliptic_infinite_torusIntersections :
    ∃ c : ConfocalPlanarConic,
      c.IsNonCircularElliptic ∧
        (ConfocalPlanarConic.torusIntersections c c).Infinite ∧
        (ConfocalPlanarConic.torusCriticalPoints c c).Infinite := by
  refine ⟨⟨1, 1 / 2, 0⟩, by norm_num, infinite_torusIntersections_self _, ?_⟩
  exact (infinite_torusIntersections_self _).mono
    (ConfocalPlanarConic.torusIntersections_subset_torusCriticalPoints _ _)

/-- Two distinct concentric circles `c₁ = ⟨1, 0, 0⟩` and `c₂ = ⟨2, 0, 0⟩` (`c₁.IsCircular`,
`c₂.IsCircular`, `c₁.param ≠ c₂.param`) have infinitely many critical points on `(ℝ / 2πℤ)²`
along the diagonal `(↑f, ↑f)`, showing that positive eccentricity (`IsNonCircularElliptic`) is
strictly necessary in `ConfocalEllipsesTenCriticalPointsConjecture`. -/
theorem infinite_torusCriticalPoints_concentric_circles :
    (ConfocalPlanarConic.torusCriticalPoints ⟨1, 0, 0⟩ ⟨2, 0, 0⟩).Infinite := by
  let c₁ : ConfocalPlanarConic := ⟨1, 0, 0⟩
  let c₂ : ConfocalPlanarConic := ⟨2, 0, 0⟩
  have hpos₁ (x : ℝ) : c₁.pos x = !₂[Real.cos x, Real.sin x] := by
    simp [ConfocalPlanarConic.pos_def, ConfocalPlanarConic.param_def, c₁]
  have hpos₂ (y : ℝ) : c₂.pos y = (2 : ℝ) • !₂[Real.cos y, Real.sin y] := by
    simp [ConfocalPlanarConic.pos_def, ConfocalPlanarConic.param_def, c₂]
  have hdist_ge (x y : ℝ) : 1 ≤ ConfocalPlanarConic.distSq c₁ c₂ x y := by
    rw [ConfocalPlanarConic.distSq_def, hpos₁ x, hpos₂ y]
    have h := norm_sub_norm_le (c₂.pos y) (c₁.pos x)
    rw [hpos₂ y, norm_smul, hpos₁ x, ConfocalPlanarConic.norm_unit_dir,
      ConfocalPlanarConic.norm_unit_dir, norm_sub_rev] at h
    norm_num at h
    nlinarith
  have hdist_diag (f : ℝ) : ConfocalPlanarConic.distSq c₁ c₂ f f = 1 := by
    rw [ConfocalPlanarConic.distSq_def, hpos₁ f, hpos₂ f]
    have hsub :
        (!₂[Real.cos f, Real.sin f] : EuclideanSpace ℝ (Fin 2)) -
          (2 : ℝ) • !₂[Real.cos f, Real.sin f] =
        -!₂[Real.cos f, Real.sin f] := by
      ext i; fin_cases i <;> simp <;> ring
    rw [hsub, norm_neg, ConfocalPlanarConic.norm_unit_dir, one_pow]
  refine infinite_diag_addCircle_Ico.mono ?_
  rintro _ ⟨f, _, rfl⟩
  rw [ConfocalPlanarConic.mem_torusCriticalPoints_coe_iff,
    ConfocalPlanarConic.isCriticalPoint_iff]
  have hmin₁ : IsLocalMin (fun x ↦ ConfocalPlanarConic.distSq c₁ c₂ x f) f :=
    Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hdist_diag f]; exact hdist_ge x f
  have hmin₂ : IsLocalMin (fun y ↦ ConfocalPlanarConic.distSq c₁ c₂ f y) f :=
    Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hdist_diag f]; exact hdist_ge f y
  exact ⟨hmin₁.deriv_eq_zero, hmin₂.deriv_eq_zero⟩

/-- Bundled concentric-circle sharpness witness: there exist two geometrically distinct circular
conics (`c₁.IsCircular`, `c₂.IsCircular`, `c₁.param ≠ c₂.param`) with infinitely many critical
points of the squared Euclidean distance on `(ℝ / 2πℤ)²`. -/
theorem exists_isCircular_infinite_torusCriticalPoints :
    ∃ c₁ c₂ : ConfocalPlanarConic,
      c₁.IsCircular ∧ c₂.IsCircular ∧ c₁.param ≠ c₂.param ∧
        (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).Infinite := by
  refine ⟨⟨1, 0, 0⟩, ⟨2, 0, 0⟩, by simp, by simp, ?_,
    infinite_torusCriticalPoints_concentric_circles⟩
  simp [ConfocalPlanarConic.param_def]

end EuclideanGeometry
