module

public import PaperLib.Geometry.Sphere.CapVolume
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Incomplete Beta Functions, Hyperspherical Caps, and Two-Ball Intersection Volumes

Exact integral and closed-form formulas for the unregularized incomplete beta function, open
hyperspherical caps in Euclidean spaces, and the Lebesgue volume of the intersection of two balls
in $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), including elementary $n = 2$ and $n = 3$
specializations and concrete non-vacuity witnesses:

1. **Unregularized incomplete beta function (`Real.incompleteBeta`)**:
   $\mathrm{B}(a, b; z) = \mathrm{B}(a, b)\, I_z(a, b)$, agreeing with
   $\int_0^z t^{a - 1}(1 - t)^{b - 1}\,dt$ for $a, b > 0$ and $z \in [0, 1]$, together with boundary
   values at $0$ and $1$, reflection symmetry, the midpoint evaluation $\mathrm{B}(a, a; 1/2) =
   \mathrm{B}(a, a)/2$, global nonnegativity, and the exact polynomials $\mathrm{B}(1, 1; z) = z$
   and $\mathrm{B}(2, 2; z) = z^2 / 2 - z^3 / 3$.
2. **Hyperspherical cap geometry and volume**: open half-spaces `EuclideanGeometry.openHalfSpace`,
   signed center-to-hyperplane distance `EuclideanGeometry.signedHyperplaneDist`, coordinate
   spherical caps `EuclideanGeometry.coordSphericalCap`, exact incomplete-beta cap volume formulas
   via `Metric.volume_real_openUnitBallCap_eq` (reusing the Fubini slice infrastructure without
   duplication), boundary evaluations at $h \in \{r, -r, 0\}$, and closed-form $n = 2$
   ($\arccos$) and $n = 3$ (cubic polynomial) formulas.
3. **Volume of the intersection of two balls**: complete containment ($d \le |r_1 - r_2|$) and
   disjointness ($r_1 + r_2 \le d$) cases, the radical-hyperplane signed distances
   `EuclideanGeometry.ballOverlapSignedDist₁` and `EuclideanGeometry.ballOverlapSignedDist₂` with
   strict bounds $-r_j < h_j < r_j$ and $h_1 + h_2 = d$ in the partial-overlap regime
   $|r_1 - r_2| < d < r_1 + r_2$, the general $n$-dimensional two-cap incomplete-beta formula, the
   planar Heron/$\arccos$ lens formula ($n = 2$), the three-dimensional cubic lens formula
   ($n = 3$), and explicit unit-ball overlap witnesses in $\mathbb{R}^2$ and $\mathbb{R}^3$.

## Main declarations

* `Real.incompleteBeta`, `Real.incompleteBeta_def`, `Real.incompleteBeta_eq_intervalIntegral`,
  `Real.incompleteBeta_zero`, `Real.incompleteBeta_eq_zero_of_nonpos`, `Real.incompleteBeta_one`,
  `Real.incompleteBeta_symm`, `Real.incompleteBeta_half_self`, `Real.incompleteBeta_nonneg`,
  `Real.incompleteBeta_pos`, `Real.incompleteBeta_le_beta`, `Real.incompleteBeta_one_one`,
  `Real.incompleteBeta_two_two`.
* `EuclideanGeometry.openHalfSpace`, `EuclideanGeometry.openHalfSpace_def`,
  `EuclideanGeometry.mem_openHalfSpace_iff`, `EuclideanGeometry.signedHyperplaneDist`,
  `EuclideanGeometry.signedHyperplaneDist_def`, `EuclideanGeometry.coordSphericalCap`,
  `EuclideanGeometry.coordSphericalCap_def`, `EuclideanGeometry.mem_coordSphericalCap_iff`.
* `EuclideanGeometry.volume_real_ball_inter_openHalfSpace_eq_incompleteBeta`,
  `EuclideanGeometry.volume_real_coordSphericalCap_eq_incompleteBeta`,
  `EuclideanGeometry.volume_real_coordSphericalCap_self`,
  `EuclideanGeometry.volume_real_coordSphericalCap_neg`,
  `EuclideanGeometry.volume_real_coordSphericalCap_zero`,
  `EuclideanGeometry.volume_real_ball_inter_openHalfSpace_fin_two`,
  `EuclideanGeometry.volume_real_coordSphericalCap_fin_two`,
  `EuclideanGeometry.volume_real_ball_inter_openHalfSpace_fin_three`,
  `EuclideanGeometry.volume_real_coordSphericalCap_fin_three`.
* `EuclideanGeometry.volume_real_ball_inter_ball_of_le_abs_sub`,
  `EuclideanGeometry.volume_real_ball_inter_ball_of_add_le`,
  `EuclideanGeometry.ballOverlapSignedDist₁`, `EuclideanGeometry.ballOverlapSignedDist₁_def`,
  `EuclideanGeometry.ballOverlapSignedDist₂`, `EuclideanGeometry.ballOverlapSignedDist₂_def`,
  `EuclideanGeometry.volume_real_ball_inter_ball_of_lt`,
  `EuclideanGeometry.volume_real_ball_inter_ball_fin_two`,
  `EuclideanGeometry.volume_real_ball_inter_ball_fin_three`.
* `EuclideanGeometry.exists_mem_and_notMem_coordSphericalCap_fin_two`,
  `EuclideanGeometry.volume_real_ball_inter_unitBalls_fin_two`,
  `EuclideanGeometry.volume_real_ball_inter_unitBalls_fin_three`,
  `EuclideanGeometry.exists_ballOverlap_witness_fin_two`,
  `EuclideanGeometry.exists_ballOverlap_witness_fin_three`.

## References

* Alexey Solyanik, *On the Central Maximal Function in $\mathbb{R}^n$*, arXiv:2609.27687 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Real

open MeasureTheory ProbabilityTheory Set

/-! ### Unregularized Incomplete Beta Function -/

/-- The unregularized incomplete beta function $\mathrm{B}(a, b; z) = \mathrm{B}(a, b) I_z(a, b)$,
agreeing with $\int_0^z t^{a - 1} (1 - t)^{b - 1}\,dt$ for $a, b > 0$ and $z \in [0, 1]$, and
clamped outside $[0, 1]$ via `TauCeti.regularizedIncompleteBeta`. -/
def incompleteBeta (a b z : ℝ) : ℝ :=
  ProbabilityTheory.beta a b * TauCeti.regularizedIncompleteBeta a b z

/-- Definitional unfolding of `Real.incompleteBeta`. -/
theorem incompleteBeta_def (a b z : ℝ) :
    incompleteBeta a b z =
      ProbabilityTheory.beta a b * TauCeti.regularizedIncompleteBeta a b z := by rfl

/-- Integral representation of `Real.incompleteBeta`: for $a > 0$, $b > 0$, and $z \in [0, 1]$,
$\mathrm{B}(a, b; z) = \int_0^z t^{a - 1} (1 - t)^{b - 1}\,dt$. -/
theorem incompleteBeta_eq_intervalIntegral {a b z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    incompleteBeta a b z = ∫ t in (0 : ℝ)..z, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rw [incompleteBeta_def, TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb hz,
    mul_div_cancel₀ _ (ProbabilityTheory.beta_pos ha hb).ne']

/-- For any real $a, b$ and $z \le 0$, `Real.incompleteBeta a b z = 0`. -/
theorem incompleteBeta_eq_zero_of_nonpos (a b : ℝ) {z : ℝ} (hz : z ≤ 0) :
    incompleteBeta a b z = 0 := by
  rw [incompleteBeta_def]
  by_cases ha : a = 0
  · subst ha
    simp [ProbabilityTheory.beta, Real.Gamma_zero]
  · rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha b hz, mul_zero]

/-- At $z = 0$, `Real.incompleteBeta a b 0 = 0` for all $a, b \in \mathbb{R}$. -/
@[simp]
theorem incompleteBeta_zero (a b : ℝ) : incompleteBeta a b 0 = 0 :=
  incompleteBeta_eq_zero_of_nonpos a b le_rfl

/-- At $z = 1$, for $a \ge 0$ and $b > 0$,
`Real.incompleteBeta a b 1 = ProbabilityTheory.beta a b`. -/
@[simp]
theorem incompleteBeta_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    incompleteBeta a b 1 = ProbabilityTheory.beta a b := by
  rw [incompleteBeta_def, TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha hb le_rfl, mul_one]

/-- Reflection symmetry of `Real.incompleteBeta`: for $a > 0$, $b > 0$, and $z \in \mathbb{R}$,
$\mathrm{B}(a, b; z) = \mathrm{B}(a, b) - \mathrm{B}(b, a; 1 - z)$. -/
theorem incompleteBeta_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    incompleteBeta a b z = ProbabilityTheory.beta a b - incompleteBeta b a (1 - z) := by
  rw [incompleteBeta_def, incompleteBeta_def, TauCeti.regularizedIncompleteBeta_symm ha hb z,
    ProbabilityTheory.beta_comm b a]
  ring

/-- Symmetric midpoint evaluation: for $a > 0$,
$\mathrm{B}(a, a; 1/2) = \mathrm{B}(a, a) / 2$. -/
theorem incompleteBeta_half_self {a : ℝ} (ha : 0 < a) :
    incompleteBeta a a (1 / 2) = ProbabilityTheory.beta a a / 2 := by
  have h := incompleteBeta_symm ha ha (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

/-- Global nonnegativity of `Real.incompleteBeta` for all real parameters and arguments. -/
theorem incompleteBeta_nonneg (a b z : ℝ) : 0 ≤ incompleteBeta a b z := by
  rw [incompleteBeta_def]
  rcases le_or_gt b 0 with hb | hb
  · rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right hb a z, mul_zero]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_neg_left ha b z, mul_zero]
  · simp [ProbabilityTheory.beta, Real.Gamma_zero]
  · exact mul_nonneg (ProbabilityTheory.beta_pos ha hb).le
      (TauCeti.regularizedIncompleteBeta_nonneg a b z)

/-- Strict positivity of `Real.incompleteBeta a b z` when $a > 0$, $b > 0$, and $z > 0$. -/
theorem incompleteBeta_pos {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    0 < incompleteBeta a b z :=
  mul_pos (ProbabilityTheory.beta_pos ha hb)
    ((TauCeti.regularizedIncompleteBeta_pos_iff ha hb).mpr hz)

/-- Upper bound `Real.incompleteBeta a b z ≤ ProbabilityTheory.beta a b` for $a \ge 0$ and
$b > 0$. -/
theorem incompleteBeta_le_beta {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (z : ℝ) :
    incompleteBeta a b z ≤ ProbabilityTheory.beta a b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [incompleteBeta_def, ProbabilityTheory.beta, Real.Gamma_zero]
  · rw [incompleteBeta_def]
    exact mul_le_of_le_one_right (ProbabilityTheory.beta_pos ha_pos hb).le
      (TauCeti.regularizedIncompleteBeta_le_one a b z)

/-- Exact evaluation at $(1, 1)$: for $z \in [0, 1]$, $\mathrm{B}(1, 1; z) = z$. -/
theorem incompleteBeta_one_one {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    incompleteBeta 1 1 z = z := by
  rw [incompleteBeta_def, ProbabilityTheory.beta_one_right zero_le_one, div_one, one_mul,
    TauCeti.regularizedIncompleteBeta_one_right one_pos hz.1 hz.2, Real.rpow_one]

/-- Exact polynomial evaluation at $(2, 2)$: for $z \in [0, 1]$,
$\mathrm{B}(2, 2; z) = z^2 / 2 - z^3 / 3$. -/
theorem incompleteBeta_two_two {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    incompleteBeta 2 2 z = z ^ 2 / 2 - z ^ 3 / 3 := by
  rw [incompleteBeta_eq_intervalIntegral (by norm_num) (by norm_num) hz]
  have hcongr :
      ∫ t in (0 : ℝ)..z, t ^ ((2 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1) =
        ∫ t in (0 : ℝ)..z, (t - t ^ 2) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    norm_num
    ring
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s ^ 3 / 3) (t - t ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ((2 * t ^ 1) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) ((3 * t ^ 2) / 3) t :=
      (hasDerivAt_pow 3 t).div_const 3
    convert h1.sub h2 using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t - t ^ 2) volume 0 z :=
    (continuous_id.sub (continuous_pow 2)).intervalIntegrable 0 z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

end Real

namespace EuclideanGeometry

open MeasureTheory Real Set
open scoped Pointwise RealInnerProductSpace

/-! ### Open Half-Spaces, Signed Hyperplane Distance, and Hyperspherical Caps -/

section HalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open affine half-space $H(z, e) = \{x \in E \mid 0 < \langle x - z, e \rangle\}$
anchored at $z \in E$ with inward unit-normal direction $e \in E$. -/
def openHalfSpace (z e : E) : Set E :=
  {x | 0 < ⟪x - z, e⟫}

/-- Definitional set-builder unfolding of `EuclideanGeometry.openHalfSpace`. -/
theorem openHalfSpace_def (z e : E) :
    openHalfSpace z e = {x | 0 < ⟪x - z, e⟫} := by rfl

/-- Membership characterization of `EuclideanGeometry.openHalfSpace`. -/
@[simp, grind =]
theorem mem_openHalfSpace_iff {z e x : E} :
    x ∈ openHalfSpace z e ↔ 0 < ⟪x - z, e⟫ := by rfl

/-- Every open half-space `EuclideanGeometry.openHalfSpace z e` is topologically open. -/
theorem isOpen_openHalfSpace (z e : E) : IsOpen (openHalfSpace z e) := by
  have hcont : Continuous fun x : E ↦ ⟪x - z, e⟫ :=
    (continuous_id.sub continuous_const).inner continuous_const
  exact isOpen_lt continuous_const hcont

/-- Every open half-space `EuclideanGeometry.openHalfSpace z e` is Borel measurable. -/
theorem measurableSet_openHalfSpace [MeasurableSpace E] [OpensMeasurableSpace E] (z e : E) :
    MeasurableSet (openHalfSpace z e) :=
  (isOpen_openHalfSpace z e).measurableSet

/-- Every open half-space `EuclideanGeometry.openHalfSpace z e` is convex. -/
theorem convex_openHalfSpace (z e : E) : Convex ℝ (openHalfSpace z e) := by
  intro x hx y hy a b ha hb hab
  rw [mem_openHalfSpace_iff] at hx hy ⊢
  have hlin : (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
    rw [smul_sub, smul_sub]
    calc a • x + b • y - z = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
      _ = (a • x - a • z) + (b • y - b • z) := by rw [add_smul]; abel
  rw [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy
  · have h1 : 0 < a * ⟪x - z, e⟫ := mul_pos ha_pos hx
    have h2 : 0 ≤ b * ⟪y - z, e⟫ := mul_nonneg hb hy.le
    linarith

/-- Signed distance $h = \langle z - x, e \rangle$ from a center $x \in E$ to the bounding
hyperplane $\{y \in E \mid \langle y - z, e \rangle = 0\}$ of `openHalfSpace z e`. It is
nonnegative when $x \notin \mathrm{openHalfSpace}\, z\, e$ and strictly negative when
$x \in \mathrm{openHalfSpace}\, z\, e$. -/
def signedHyperplaneDist (x z e : E) : ℝ :=
  ⟪z - x, e⟫

/-- Definitional unfolding of `EuclideanGeometry.signedHyperplaneDist`. -/
theorem signedHyperplaneDist_def (x z e : E) :
    signedHyperplaneDist x z e = ⟪z - x, e⟫ := by rfl

/-- When $x \notin \mathrm{openHalfSpace}\, z\, e$, the signed hyperplane distance
`signedHyperplaneDist x z e` is nonnegative. -/
theorem signedHyperplaneDist_nonneg_of_notMem {x z e : E} (hx : x ∉ openHalfSpace z e) :
    0 ≤ signedHyperplaneDist x z e := by
  rw [mem_openHalfSpace_iff, not_lt] at hx
  rw [signedHyperplaneDist_def, ← neg_sub x z, inner_neg_left]
  linarith

/-- When $x \in \mathrm{openHalfSpace}\, z\, e$, the signed hyperplane distance
`signedHyperplaneDist x z e` is strictly negative. -/
theorem signedHyperplaneDist_neg_of_mem {x z e : E} (hx : x ∈ openHalfSpace z e) :
    signedHyperplaneDist x z e < 0 := by
  rw [mem_openHalfSpace_iff] at hx
  rw [signedHyperplaneDist_def, ← neg_sub x z, inner_neg_left]
  linarith

/-- Nonnegativity of `signedHyperplaneDist x z e` is equivalent to
$x \notin \mathrm{openHalfSpace}\, z\, e$. -/
theorem signedHyperplaneDist_nonneg_iff {x z e : E} :
    0 ≤ signedHyperplaneDist x z e ↔ x ∉ openHalfSpace z e := by
  rw [signedHyperplaneDist_def, mem_openHalfSpace_iff, not_lt, ← neg_sub x z, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- Strict negativity of `signedHyperplaneDist x z e` is equivalent to
$x \in \mathrm{openHalfSpace}\, z\, e$. -/
theorem signedHyperplaneDist_lt_zero_iff {x z e : E} :
    signedHyperplaneDist x z e < 0 ↔ x ∈ openHalfSpace z e := by
  rw [← not_le, signedHyperplaneDist_nonneg_iff, not_not]

/-- Reversing the normal vector negates `signedHyperplaneDist`. -/
theorem signedHyperplaneDist_neg_dir (x z e : E) :
    signedHyperplaneDist x z (-e) = -signedHyperplaneDist x z e := by
  rw [signedHyperplaneDist_def, signedHyperplaneDist_def, inner_neg_right]

/-- Shifting the inner product origin from $z$ to $x$:
$y \in \mathrm{openHalfSpace}\, z\, e \iff
\mathrm{signedHyperplaneDist}\, x\, z\, e < \langle y - x, e \rangle$. -/
theorem mem_openHalfSpace_iff_signedHyperplaneDist_lt {x z e y : E} :
    y ∈ openHalfSpace z e ↔ signedHyperplaneDist x z e < ⟪y - x, e⟫ := by
  rw [mem_openHalfSpace_iff, signedHyperplaneDist_def,
    show y - z = (y - x) - (z - x) by abel, inner_sub_left, sub_pos]

/-- For a unit normal vector $\|e\| = 1$, $|\mathrm{signedHyperplaneDist}\, x\, z\, e|$ equals
the metric distance from $x$ to $\{y \in E \mid \langle y - z, e \rangle = 0\}$. -/
theorem abs_signedHyperplaneDist_eq_infDist {x z e : E} (he : ‖e‖ = 1) :
    |signedHyperplaneDist x z e| = Metric.infDist x {y : E | ⟪y - z, e⟫ = 0} := by
  let H₀ : Set E := {y : E | ⟪y - z, e⟫ = 0}
  have hH₀_ne : H₀.Nonempty := ⟨z, by simp [H₀]⟩
  apply le_antisymm
  · refine Metric.le_infDist hH₀_ne |>.mpr fun y hy ↦ ?_
    have hy0 : ⟪y - z, e⟫ = 0 := hy
    have hinner : ⟪z - x, e⟫ = ⟪y - x, e⟫ := by
      rw [show z - x = (y - x) - (y - z) by abel, inner_sub_left, hy0, sub_zero]
    rw [signedHyperplaneDist_def, hinner]
    calc |⟪y - x, e⟫| ≤ ‖y - x‖ * ‖e‖ := abs_real_inner_le_norm (y - x) e
      _ = dist x y := by rw [he, mul_one, dist_eq_norm_sub']
  · let y₀ : E := x + signedHyperplaneDist x z e • e
    have hy₀_mem : y₀ ∈ H₀ := by
      change ⟪y₀ - z, e⟫ = 0
      rw [show y₀ - z = signedHyperplaneDist x z e • e - (z - x) by simp only [y₀]; abel,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
        signedHyperplaneDist_def, sub_self]
    refine (Metric.infDist_le_dist_of_mem hy₀_mem).trans_eq ?_
    rw [dist_eq_norm_sub', show y₀ - x = signedHyperplaneDist x z e • e by simp only [y₀]; abel,
      norm_smul, Real.norm_eq_abs, he, mul_one]

/-- For $\|e\| = 1$ and $x \notin \mathrm{openHalfSpace}\, z\, e$, `signedHyperplaneDist x z e`
equals $+d(x, \partial H)$. -/
theorem signedHyperplaneDist_eq_infDist_of_notMem {x z e : E} (he : ‖e‖ = 1)
    (hx : x ∉ openHalfSpace z e) :
    signedHyperplaneDist x z e = Metric.infDist x {y : E | ⟪y - z, e⟫ = 0} := by
  rw [← abs_signedHyperplaneDist_eq_infDist he,
    abs_of_nonneg (signedHyperplaneDist_nonneg_of_notMem hx)]

/-- For $\|e\| = 1$ and $x \in \mathrm{openHalfSpace}\, z\, e$, `signedHyperplaneDist x z e`
equals $-d(x, \partial H)$. -/
theorem signedHyperplaneDist_eq_neg_infDist_of_mem {x z e : E} (he : ‖e‖ = 1)
    (hx : x ∈ openHalfSpace z e) :
    signedHyperplaneDist x z e = -Metric.infDist x {y : E | ⟪y - z, e⟫ = 0} := by
  rw [← abs_signedHyperplaneDist_eq_infDist he,
    abs_of_neg (signedHyperplaneDist_neg_of_mem hx), neg_neg]

end HalfSpace

/-! ### Coordinate Hyperspherical Caps and General Dimension Cap Volumes -/

/-- The coordinate hyperspherical cap
$C_r^h = \{x \in B(0, r) \subset \mathbb{R}^n \mid h < x_n\}$ in `EuclideanSpace ℝ (Fin n)`
for $n \ge 1$. -/
def coordSphericalCap (n : ℕ) (hn : 1 ≤ n) (r h : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r |
    h < x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}

/-- Definitional set-builder unfolding of `EuclideanGeometry.coordSphericalCap`. -/
theorem coordSphericalCap_def (n : ℕ) (hn : 1 ≤ n) (r h : ℝ) :
    coordSphericalCap n hn r h =
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r |
        h < x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩} := by rfl

/-- Membership characterization of `EuclideanGeometry.coordSphericalCap`. -/
@[simp, grind =]
theorem mem_coordSphericalCap_iff {n : ℕ} {hn : 1 ≤ n} {r h : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordSphericalCap n hn r h ↔
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∧
        h < x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by rfl

/-- Identification of `coordSphericalCap n hn r h` with a ball--half-space intersection
anchored along the last coordinate unit vector $e_n$. -/
theorem coordSphericalCap_eq_ball_inter_openHalfSpace (n : ℕ) (hn : 1 ≤ n) (r h : ℝ) :
    coordSphericalCap n hn r h =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
        openHalfSpace
          (h • EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (1 : ℝ))
          (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (1 : ℝ)) := by
  let e : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (1 : ℝ)
  ext x
  simp only [mem_coordSphericalCap_iff, Set.mem_inter_iff, mem_openHalfSpace_iff]
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hinner : ⟪x - h • e, e⟫ = x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ - h := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow,
      mul_one, EuclideanSpace.inner_single_right]
    simp
  rw [hinner, sub_pos]

/-- Every coordinate spherical cap `EuclideanGeometry.coordSphericalCap n hn r h` is Borel
measurable. -/
theorem measurableSet_coordSphericalCap (n : ℕ) (hn : 1 ≤ n) (r h : ℝ) :
    MeasurableSet (coordSphericalCap n hn r h) := by
  rw [coordSphericalCap_eq_ball_inter_openHalfSpace]
  exact measurableSet_ball.inter (measurableSet_openHalfSpace _ _)

/-- When $r \le h$, the coordinate spherical cap `coordSphericalCap n hn r h` is empty. -/
theorem coordSphericalCap_eq_empty_of_le {n : ℕ} (hn : 1 ≤ n) {r h : ℝ} (hrh : r ≤ h) :
    coordSphericalCap n hn r h = ∅ := by
  ext x
  simp only [mem_coordSphericalCap_iff, Metric.mem_ball, dist_zero_right, Set.mem_empty_iff_false,
    iff_false, not_and, not_lt]
  intro hx
  have hcoord : x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ ‖x‖ := by
    calc x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ |x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩| :=
          le_abs_self _
      _ ≤ ‖x‖ := PiLp.norm_apply_le x _
  linarith

/-- When $h \le -r$, the coordinate spherical cap `coordSphericalCap n hn r h` equals the full
open ball `Metric.ball 0 r`. -/
theorem coordSphericalCap_eq_ball_of_le_neg {n : ℕ} (hn : 1 ≤ n) {r h : ℝ} (hhr : h ≤ -r) :
    coordSphericalCap n hn r h = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
  ext x
  simp only [mem_coordSphericalCap_iff, Metric.mem_ball, dist_zero_right, and_iff_left_iff_imp]
  intro hx
  have hcoord : -‖x‖ ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    have hle : |x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩| ≤ ‖x‖ := PiLp.norm_apply_le x _
    linarith [(abs_le.mp hle).1]
  linarith

private lemma integral_one_sub_sq_rpow_eq_incompleteBeta {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∫ s in t..1, (1 - s ^ 2) ^ (((n : ℝ) - 1) / 2) =
      (2 : ℝ) ^ n *
        Real.incompleteBeta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2) ((1 - t) / 2) := by
  let z : ℝ := (1 - t) / 2
  have hz : z ∈ Icc (0 : ℝ) 1 := by
    dsimp only [z]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let g : ℝ → ℝ := fun s ↦ (1 - s ^ 2) ^ (((n : ℝ) - 1) / 2)
  have hsub1 : ∫ u in (0 : ℝ)..(1 - t), g (1 - u) = ∫ s in t..1, g s := by
    have h := intervalIntegral.integral_comp_sub_left g (a := (0 : ℝ)) (b := 1 - t) (1 : ℝ)
    simpa only [sub_sub_cancel, sub_zero] using h
  have hsub2 :
      ∫ v in (0 : ℝ)..z, g (1 - 2 * v) =
        (2 : ℝ)⁻¹ * ∫ u in (0 : ℝ)..(1 - t), g (1 - u) := by
    have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ g (1 - u))
      (a := (0 : ℝ)) (b := z) (c := (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 0)
    have h2z : 2 * z = 1 - t := by dsimp only [z]; ring
    simpa only [mul_zero, smul_eq_mul, h2z] using h
  have hsplit : ∫ s in t..1, g s = 2 * ∫ v in (0 : ℝ)..z, g (1 - 2 * v) := by
    rw [← hsub1, hsub2]
    ring
  have hcongr :
      ∫ v in (0 : ℝ)..z, g (1 - 2 * v) =
        ∫ v in (0 : ℝ)..z,
          (2 : ℝ) ^ (n - 1) *
            (v ^ ((((n : ℝ) + 1) / 2) - 1) * (1 - v) ^ ((((n : ℝ) + 1) / 2) - 1)) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le hz.1] at hv
    have hv0 : 0 ≤ v := hv.1
    have hv1 : 0 ≤ 1 - v := by linarith [hv.2, hz.2]
    have hsq : 1 - (1 - 2 * v) ^ 2 = 4 * (v * (1 - v)) := by ring
    have hexp : (((n : ℝ) + 1) / 2) - 1 = ((n : ℝ) - 1) / 2 := by ring
    have h4 : (4 : ℝ) ^ (((n : ℝ) - 1) / 2) = (2 : ℝ) ^ (n - 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
        show (2 : ℝ) * (((n : ℝ) - 1) / 2) = ((n - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hn, Nat.cast_one]; ring,
        Real.rpow_natCast]
    simp only [g]
    rw [hsq, Real.mul_rpow (by norm_num) (mul_nonneg hv0 hv1), Real.mul_rpow hv0 hv1, h4, hexp]
  have ha_pos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  rw [hsplit, hcongr, intervalIntegral.integral_const_mul,
    ← Real.incompleteBeta_eq_intervalIntegral ha_pos ha_pos hz, ← mul_assoc,
    ← pow_succ' (2 : ℝ) (n - 1), Nat.sub_add_cancel hn]

private lemma volume_real_ball_eq {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) : volume.real (Metric.ball x r) = Metric.unitBallVolume n * r ^ n := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Metric.ball_zero, zero_pow (by omega : n ≠ 0)]
  · rw [Measure.addHaar_real_ball_center volume x r,
      Metric.volume_real_ball_euclideanSpace_of_pos n hr_pos]

private lemma unitBallVolume_pred_mul_two_pow_mul_beta_self {n : ℕ} (hn : 1 ≤ n) :
    Metric.unitBallVolume (n - 1) * (2 : ℝ) ^ n *
        ProbabilityTheory.beta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2) =
      Metric.unitBallVolume n := by
  have hdup := ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self (((n : ℝ) + 1) / 2)
  rw [show 2 * (((n : ℝ) + 1) / 2) - 1 = (n : ℝ) by ring, Real.rpow_natCast] at hdup
  have hratio := Metric.unitBallVolume_pred_div_unitBallVolume hn
  have hbeta :
      ProbabilityTheory.beta (1 / 2) (((n : ℝ) + 1) / 2) =
        Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + ((n : ℝ) + 1) / 2 = (n : ℝ) / 2 + 1 by ring]
  have hG1 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hω : Metric.unitBallVolume n ≠ 0 := Metric.unitBallVolume_ne_zero n
  calc
    Metric.unitBallVolume (n - 1) * (2 : ℝ) ^ n *
        ProbabilityTheory.beta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2)
        = Metric.unitBallVolume (n - 1) *
            ((2 : ℝ) ^ n * ProbabilityTheory.beta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2)) := by
          ring
    _ = (Metric.unitBallVolume (n - 1) / Metric.unitBallVolume n) * Metric.unitBallVolume n *
          ProbabilityTheory.beta (1 / 2) (((n : ℝ) + 1) / 2) := by
          rw [← hdup, div_mul_cancel₀ _ hω]
    _ = Metric.unitBallVolume n := by
          rw [hratio, hbeta]
          field_simp [hG1, hG2, hpi]

/-- Exact incomplete-beta formula for the Lebesgue volume of the intersection of a ball and an
open half-space in `EuclideanSpace ℝ (Fin n)`: for $n \ge 1$, $\|e\| = 1$, $r > 0$, and signed
distance $h = \mathrm{signedHyperplaneDist}\, x\, z\, e \in [-r, r]$,
$$|B(x, r) \cap H(z, e)| = \omega_{n - 1} (2r)^n\,
\mathrm{B}\!\left(\frac{n + 1}{2}, \frac{n + 1}{2}; \frac{1 - h/r}{2}\right).$$ -/
theorem volume_real_ball_inter_openHalfSpace_eq_incompleteBeta {n : ℕ} (hn : 1 ≤ n)
    {x z e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r)
    (hh_lo : -r ≤ signedHyperplaneDist x z e) (hh_hi : signedHyperplaneDist x z e ≤ r) :
    volume.real (Metric.ball x r ∩ openHalfSpace z e) =
      Metric.unitBallVolume (n - 1) * (2 * r) ^ n *
        Real.incompleteBeta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2)
          ((1 - signedHyperplaneDist x z e / r) / 2) := by
  let h : ℝ := signedHyperplaneDist x z e
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | h / r < inner ℝ u e}
  have hS_eq : Metric.ball x r ∩ openHalfSpace z e = (fun y ↦ x + y) '' (r • U) := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨hy_ball, hy_half⟩
      refine ⟨r • (r⁻¹ • (y - x)), ⟨r⁻¹ • (y - x), ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm, ← div_eq_inv_mul,
          div_lt_one hr]
        exact hy_ball
      · rw [real_inner_smul_left, ← div_eq_inv_mul, div_lt_div_iff_of_pos_right hr]
        exact mem_openHalfSpace_iff_signedHyperplaneDist_lt.mp hy_half
      · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    · rintro ⟨w, ⟨u, ⟨hu_ball, hu_half⟩, rfl⟩, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hu_ball
      refine ⟨?_, (mem_openHalfSpace_iff_signedHyperplaneDist_lt (x := x)).mpr ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_lt_iff_lt_one_right hr).mpr hu_ball
      · rw [add_sub_cancel_left, real_inner_smul_left, mul_comm r]
        exact (div_lt_iff₀ hr).mp hu_half
  have hvol_S : volume.real (Metric.ball x r ∩ openHalfSpace z e) = r ^ n * volume.real U := by
    rw [hS_eq, Measure.real_def, Set.image_add_left, measure_preimage_add,
      Measure.addHaar_smul_of_nonneg volume hr.le U, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n), ← Measure.real_def]
  have ht : h / r ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hr).mpr (by linarith), (div_le_iff₀ hr).mpr (by linarith)⟩
  have hcap : volume.real U =
      Metric.unitBallVolume (n - 1) * ∫ s in (h / r)..1, (1 - s ^ 2) ^ (((n : ℝ) - 1) / 2) := by
    rw [Metric.volume_real_openUnitBallCap_eq hn he ht, Metric.volume_real_unitBallCap_eq hn he ht,
      Metric.capVolume_def]
    field_simp [Metric.unitBallVolume_ne_zero n]
  rw [hvol_S, hcap, integral_one_sub_sq_rpow_eq_incompleteBeta hn ht, mul_pow]
  ring

/-- Exact incomplete-beta formula for the Lebesgue volume of the coordinate spherical cap
`EuclideanGeometry.coordSphericalCap n hn r h`: for $n \ge 1$, $r > 0$, and $-r \le h \le r$,
$$|C_r^h| = \omega_{n - 1} (2r)^n\,
\mathrm{B}\!\left(\frac{n + 1}{2}, \frac{n + 1}{2}; \frac{1 - h/r}{2}\right).$$ -/
theorem volume_real_coordSphericalCap_eq_incompleteBeta {n : ℕ} (hn : 1 ≤ n) {r h : ℝ}
    (hr : 0 < r) (hh_lo : -r ≤ h) (hh_hi : h ≤ r) :
    volume.real (coordSphericalCap n hn r h) =
      Metric.unitBallVolume (n - 1) * (2 * r) ^ n *
        Real.incompleteBeta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2) ((1 - h / r) / 2) := by
  let e : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hdist : signedHyperplaneDist (0 : EuclideanSpace ℝ (Fin n)) (h • e) e = h := by
    rw [signedHyperplaneDist_def, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he, one_pow, mul_one]
  rw [coordSphericalCap_eq_ball_inter_openHalfSpace n hn r h]
  have hvol := volume_real_ball_inter_openHalfSpace_eq_incompleteBeta hn he hr
    (by rwa [hdist]) (by rwa [hdist])
  rwa [hdist] at hvol

/-- Boundary evaluation of `coordSphericalCap` at $h = r$: $|C_r^r| = 0$. -/
@[simp]
theorem volume_real_coordSphericalCap_self {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    volume.real (coordSphericalCap n hn r r) = 0 := by
  rw [coordSphericalCap_eq_empty_of_le hn le_rfl, measureReal_empty]

/-- Boundary evaluation of `coordSphericalCap` at $h = -r$ for $r \ge 0$:
$|C_r^{-r}| = \omega_n r^n$. -/
theorem volume_real_coordSphericalCap_neg {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (coordSphericalCap n hn r (-r)) = Metric.unitBallVolume n * r ^ n := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [coordSphericalCap_eq_empty_of_le hn le_rfl, zero_pow (by omega : n ≠ 0)]
  · rw [volume_real_coordSphericalCap_eq_incompleteBeta hn hr_pos (by linarith) (by linarith),
      show (1 - (-r) / r) / 2 = 1 by field_simp [hr_pos.ne']; ring,
      Real.incompleteBeta_one (by positivity) (by positivity), mul_pow]
    calc
      Metric.unitBallVolume (n - 1) * ((2 : ℝ) ^ n * r ^ n) *
          ProbabilityTheory.beta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2)
          = (Metric.unitBallVolume (n - 1) * (2 : ℝ) ^ n *
              ProbabilityTheory.beta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2)) * r ^ n := by ring
      _ = Metric.unitBallVolume n * r ^ n := by
            rw [unitBallVolume_pred_mul_two_pow_mul_beta_self hn]

/-- Hemisphere evaluation of `coordSphericalCap` at $h = 0$ for $r \ge 0$:
$|C_r^0| = \frac{1}{2}\omega_n r^n$. -/
theorem volume_real_coordSphericalCap_zero {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (coordSphericalCap n hn r 0) = Metric.unitBallVolume n * r ^ n / 2 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [coordSphericalCap_eq_empty_of_le hn le_rfl, zero_pow (by omega : n ≠ 0)]
  · rw [volume_real_coordSphericalCap_eq_incompleteBeta hn hr_pos (by linarith) hr, zero_div,
      sub_zero, Real.incompleteBeta_half_self (by positivity), mul_pow]
    calc
      Metric.unitBallVolume (n - 1) * ((2 : ℝ) ^ n * r ^ n) *
          (ProbabilityTheory.beta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2) / 2)
          = (Metric.unitBallVolume (n - 1) * (2 : ℝ) ^ n *
              ProbabilityTheory.beta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2)) * r ^ n / 2 := by
            ring
      _ = Metric.unitBallVolume n * r ^ n / 2 := by
            rw [unitBallVolume_pred_mul_two_pow_mul_beta_self hn]

/-! ### Low-Dimensional Cap Formulas ($n = 2$ and $n = 3$) -/

private lemma integral_sqrt_one_sub_sq {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∫ s in t..1, Real.sqrt (1 - s ^ 2) =
      (Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2 := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simp
  let F : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * (Real.arccos s - s * Real.sqrt (1 - s ^ 2))
  have hcont : ContinuousOn F (Icc t 1) := by
    refine Continuous.continuousOn ?_
    refine continuous_const.mul (Real.continuous_arccos.sub ?_)
    exact continuous_id.mul (continuous_const.sub (continuous_pow 2)).sqrt
  have hderiv : ∀ s ∈ Ioo t 1, HasDerivAt F (Real.sqrt (1 - s ^ 2)) s := by
    intro s hs
    have hs_gt : -1 < s := lt_of_le_of_lt ht.1 hs.1
    have hs_lt : s < 1 := hs.2
    have hsub_pos : 0 < 1 - s ^ 2 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hsub_pos
    have h1 : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - s ^ 2))) s :=
      Real.hasDerivAt_arccos hs_gt.ne' hs_lt.ne
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
        ((-2 * s) / (2 * Real.sqrt (1 - s ^ 2))) s := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - (2 : ℕ) * s ^ (2 - 1)) s :=
        (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
      convert HasDerivAt.sqrt hsub hsub_pos.ne' using 1
      norm_num
    have h3 : HasDerivAt (fun x : ℝ ↦ x * Real.sqrt (1 - x ^ 2))
        (1 * Real.sqrt (1 - s ^ 2) + s * ((-2 * s) / (2 * Real.sqrt (1 - s ^ 2)))) s :=
      (hasDerivAt_id s).mul h2
    refine ((h1.sub h3).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    have hsq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hsub_pos.le
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq]
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) volume t 1 :=
    (continuous_const.sub (continuous_pow 2)).sqrt.intervalIntegrable t 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_lt.le hcont hderiv hint]
  have hF1 : F 1 = 0 := by simp [F]
  rw [hF1]
  simp only [F]
  ring

private lemma volume_real_openUnitBallCap_fin_two {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    volume.real {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 | t < inner ℝ y e} =
      Real.arccos t - t * Real.sqrt (1 - t ^ 2) := by
  rw [Metric.volume_real_openUnitBallCap_eq (by norm_num) he ht,
    Metric.volume_real_unitBallCap_eq (by norm_num) he ht, Metric.capVolume_def]
  have hω :
      Metric.unitBallVolume (2 - 1) / Metric.unitBallVolume 2 * Metric.unitBallVolume 2 = 2 := by
    simp only [Nat.reduceSub, Metric.unitBallVolume_one, Metric.unitBallVolume_two]
    field_simp [Real.pi_ne_zero]
  rw [show Metric.unitBallVolume 2 * (Metric.unitBallVolume (2 - 1) / Metric.unitBallVolume 2 *
      ∫ s in t..1, (1 - s ^ 2) ^ ((((2 : ℕ) : ℝ) - 1) / 2)) =
      (Metric.unitBallVolume (2 - 1) / Metric.unitBallVolume 2 * Metric.unitBallVolume 2) *
        ∫ s in t..1, (1 - s ^ 2) ^ ((((2 : ℕ) : ℝ) - 1) / 2) by ring,
    hω]
  have hint :
      ∫ s in t..1, (1 - s ^ 2) ^ ((((2 : ℕ) : ℝ) - 1) / 2) =
        ∫ s in t..1, Real.sqrt (1 - s ^ 2) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [hint, integral_sqrt_one_sub_sq ht]
  ring

/-- Planar ($n = 2$) area of the intersection of a disk $B(x, r)$ and an open half-plane
$H(z, e)$ (`‖e‖ = 1`, $r > 0$, $-r \le h \le r$ with
$h = \mathrm{signedHyperplaneDist}\, x\, z\, e$):
$$|B(x, r) \cap H(z, e)| = r^2 \arccos(h / r) - h \sqrt{r^2 - h^2}.$$ -/
theorem volume_real_ball_inter_openHalfSpace_fin_two
    {x z e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r)
    (hh_lo : -r ≤ signedHyperplaneDist x z e) (hh_hi : signedHyperplaneDist x z e ≤ r) :
    volume.real (Metric.ball x r ∩ openHalfSpace z e) =
      r ^ 2 * Real.arccos (signedHyperplaneDist x z e / r) -
        signedHyperplaneDist x z e * Real.sqrt (r ^ 2 - signedHyperplaneDist x z e ^ 2) := by
  let h : ℝ := signedHyperplaneDist x z e
  let t : ℝ := h / r
  have ht : t ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hr).mpr (by linarith), (div_le_iff₀ hr).mpr (by linarith)⟩
  have h1 :
      volume.real (Metric.ball x r ∩ openHalfSpace z e) =
        Metric.unitBallVolume 1 * (2 * r) ^ 2 *
          Real.incompleteBeta (((2 : ℝ) + 1) / 2) (((2 : ℝ) + 1) / 2) ((1 - t) / 2) :=
    volume_real_ball_inter_openHalfSpace_eq_incompleteBeta (by norm_num) he hr hh_lo hh_hi
  have h2 := volume_real_openUnitBallCap_fin_two he ht
  rw [Metric.volume_real_openUnitBallCap_eq (by norm_num) he ht,
    Metric.volume_real_unitBallCap_eq (by norm_num) he ht, Metric.capVolume_def] at h2
  have hω : Metric.unitBallVolume 2 * (Metric.unitBallVolume (2 - 1) / Metric.unitBallVolume 2) =
      Metric.unitBallVolume 1 := by
    field_simp [Metric.unitBallVolume_ne_zero 2]
  have h3 :
      Metric.unitBallVolume 1 * ∫ s in t..1, (1 - s ^ 2) ^ ((((2 : ℕ) : ℝ) - 1) / 2) =
        Real.arccos t - t * Real.sqrt (1 - t ^ 2) := by
    calc
      Metric.unitBallVolume 1 * ∫ s in t..1, (1 - s ^ 2) ^ ((((2 : ℕ) : ℝ) - 1) / 2)
          = Metric.unitBallVolume 2 * (Metric.unitBallVolume (2 - 1) / Metric.unitBallVolume 2 *
              ∫ s in t..1, (1 - s ^ 2) ^ ((((2 : ℕ) : ℝ) - 1) / 2)) := by
            rw [← mul_assoc, hω]
      _ = Real.arccos t - t * Real.sqrt (1 - t ^ 2) := h2
  rw [integral_one_sub_sq_rpow_eq_incompleteBeta (by norm_num) ht] at h3
  rw [Nat.cast_ofNat] at h3
  have hscale :
      Metric.unitBallVolume 1 * (2 * r) ^ 2 *
          Real.incompleteBeta (((2 : ℝ) + 1) / 2) (((2 : ℝ) + 1) / 2) ((1 - t) / 2) =
        r ^ 2 * (Real.arccos t - t * Real.sqrt (1 - t ^ 2)) := by
    rw [← h3]
    ring
  rw [h1, hscale, mul_sub]
  have hsqrt : r ^ 2 * (t * Real.sqrt (1 - t ^ 2)) = h * Real.sqrt (r ^ 2 - h ^ 2) := by
    have hsq : r ^ 2 * (1 - t ^ 2) = r ^ 2 - h ^ 2 := by
      dsimp only [t]
      field_simp [hr.ne']
    calc
      r ^ 2 * (t * Real.sqrt (1 - t ^ 2))
          = (r * t) * (r * Real.sqrt (1 - t ^ 2)) := by ring
      _ = h * (Real.sqrt (r ^ 2) * Real.sqrt (1 - t ^ 2)) := by
            rw [show r * t = h by dsimp only [t]; field_simp [hr.ne'],
              Real.sqrt_sq hr.le]
      _ = h * Real.sqrt (r ^ 2 * (1 - t ^ 2)) := by
            rw [← Real.sqrt_mul (sq_nonneg r)]
      _ = h * Real.sqrt (r ^ 2 - h ^ 2) := by rw [hsq]
  rw [hsqrt]

/-- Planar ($n = 2$) area of the coordinate disk cap `coordSphericalCap 2 hn r h` for $r > 0$
and $-r \le h \le r$:
$|C_r^h| = r^2 \arccos(h / r) - h \sqrt{r^2 - h^2}$. -/
theorem volume_real_coordSphericalCap_fin_two {hn : 1 ≤ 2} {r h : ℝ} (hr : 0 < r)
    (hh_lo : -r ≤ h) (hh_hi : h ≤ r) :
    volume.real (coordSphericalCap 2 hn r h) =
      r ^ 2 * Real.arccos (h / r) - h * Real.sqrt (r ^ 2 - h ^ 2) := by
  let e : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single ⟨2 - 1, Nat.sub_lt hn zero_lt_one⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hdist : signedHyperplaneDist (0 : EuclideanSpace ℝ (Fin 2)) (h • e) e = h := by
    rw [signedHyperplaneDist_def, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he, one_pow, mul_one]
  rw [coordSphericalCap_eq_ball_inter_openHalfSpace 2 hn r h]
  have hvol := volume_real_ball_inter_openHalfSpace_fin_two he hr
    (by rwa [hdist]) (by rwa [hdist])
  rwa [hdist] at hvol

/-- Three-dimensional ($n = 3$) volume of the intersection of a ball $B(x, r)$ and an open
half-space $H(z, e)$ (`‖e‖ = 1`, $r > 0$, $-r \le h \le r$ with
$h = \mathrm{signedHyperplaneDist}\, x\, z\, e$):
$$|B(x, r) \cap H(z, e)| = \frac{\pi}{3} (r - h)^2 (2r + h).$$ -/
theorem volume_real_ball_inter_openHalfSpace_fin_three
    {x z e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r)
    (hh_lo : -r ≤ signedHyperplaneDist x z e) (hh_hi : signedHyperplaneDist x z e ≤ r) :
    volume.real (Metric.ball x r ∩ openHalfSpace z e) =
      Real.pi / 3 * (r - signedHyperplaneDist x z e) ^ 2 *
        (2 * r + signedHyperplaneDist x z e) := by
  let h : ℝ := signedHyperplaneDist x z e
  let z0 : ℝ := (1 - h / r) / 2
  have hdiv : -1 ≤ h / r := (le_div_iff₀ hr).mpr (by linarith)
  have hz0 : z0 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ((div_le_one hr).mpr hh_hi)) (by norm_num),
     (div_le_one (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)⟩
  have hvol :=
    volume_real_ball_inter_openHalfSpace_eq_incompleteBeta (by norm_num) he hr hh_lo hh_hi
  rw [show ((((3 : ℕ) : ℝ) + 1) / 2) = (2 : ℝ) by norm_num, Real.incompleteBeta_two_two hz0,
    show (3 - 1 : ℕ) = 2 by norm_num, Metric.unitBallVolume_two] at hvol
  rw [hvol]
  dsimp only [z0, h]
  field_simp [hr.ne']
  ring

/-- Three-dimensional ($n = 3$) volume of the coordinate spherical cap
`coordSphericalCap 3 hn r h` for $r > 0$ and $-r \le h \le r$:
$|C_r^h| = \frac{\pi}{3} (r - h)^2 (2r + h)$. -/
theorem volume_real_coordSphericalCap_fin_three {hn : 1 ≤ 3} {r h : ℝ} (hr : 0 < r)
    (hh_lo : -r ≤ h) (hh_hi : h ≤ r) :
    volume.real (coordSphericalCap 3 hn r h) = Real.pi / 3 * (r - h) ^ 2 * (2 * r + h) := by
  let e : EuclideanSpace ℝ (Fin 3) :=
    EuclideanSpace.single ⟨3 - 1, Nat.sub_lt hn zero_lt_one⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hdist : signedHyperplaneDist (0 : EuclideanSpace ℝ (Fin 3)) (h • e) e = h := by
    rw [signedHyperplaneDist_def, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he, one_pow, mul_one]
  rw [coordSphericalCap_eq_ball_inter_openHalfSpace 3 hn r h]
  have hvol := volume_real_ball_inter_openHalfSpace_fin_three he hr
    (by rwa [hdist]) (by rwa [hdist])
  rwa [hdist] at hvol

/-! ### Signed Distances and Volume of the Intersection of Two Balls -/

/-- When one ball is contained in the other ($\mathrm{dist}(x_1, x_2) \le |r_1 - r_2|$ with
$n \ge 1$ and $r_1, r_2 \ge 0$), the intersection volume equals $\omega_n \min(r_1, r_2)^n$. -/
theorem volume_real_ball_inter_ball_of_le_abs_sub {n : ℕ} (hn : 1 ≤ n)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hdist : dist x₁ x₂ ≤ |r₁ - r₂|) :
    volume.real (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) =
      Metric.unitBallVolume n * min r₁ r₂ ^ n := by
  rcases le_total r₁ r₂ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hdist
    have hsub : Metric.ball x₁ r₁ ⊆ Metric.ball x₂ r₂ := fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢
      linarith [dist_triangle y x₁ x₂, dist_comm x₁ x₂]
    rw [Set.inter_eq_left.mpr hsub, min_eq_left hle, volume_real_ball_eq hn x₁ hr₁]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    have hsub : Metric.ball x₂ r₂ ⊆ Metric.ball x₁ r₁ := fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢
      linarith [dist_triangle y x₂ x₁, dist_comm x₁ x₂]
    rw [Set.inter_eq_right.mpr hsub, min_eq_right hle, volume_real_ball_eq hn x₂ hr₂]

/-- When two open balls are separated or externally tangent ($r_1 + r_2 \le \mathrm{dist}(x_1, x_2)$
with $r_1, r_2 \ge 0$), their intersection has volume zero. -/
theorem volume_real_ball_inter_ball_of_add_le {n : ℕ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hdist : r₁ + r₂ ≤ dist x₁ x₂) :
    volume.real (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) = 0 := by
  rcases hr₁.eq_or_lt with rfl | _
  · simp
  rcases hr₂.eq_or_lt with rfl | _
  · simp
  have hinter : Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂ = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy₁ hy₂
    linarith [dist_triangle x₁ y x₂, dist_comm y x₁]
  rw [hinter, measureReal_empty]

/-- Signed distance $h_1 = (r_1^2 - r_2^2 + d^2) / (2d)$ from the center of the first ball
(radius $r_1$) to the radical hyperplane of two overlapping balls of radii $r_1, r_2$ with center
separation $d$. -/
def ballOverlapSignedDist₁ (r₁ r₂ d : ℝ) : ℝ :=
  (r₁ ^ 2 - r₂ ^ 2 + d ^ 2) / (2 * d)

/-- Definitional unfolding of `EuclideanGeometry.ballOverlapSignedDist₁`. -/
theorem ballOverlapSignedDist₁_def (r₁ r₂ d : ℝ) :
    ballOverlapSignedDist₁ r₁ r₂ d = (r₁ ^ 2 - r₂ ^ 2 + d ^ 2) / (2 * d) := by rfl

/-- Signed distance $h_2 = (r_2^2 - r_1^2 + d^2) / (2d)$ from the center of the second ball
(radius $r_2$) to the radical hyperplane of two overlapping balls of radii $r_1, r_2$ with center
separation $d$. -/
def ballOverlapSignedDist₂ (r₁ r₂ d : ℝ) : ℝ :=
  (r₂ ^ 2 - r₁ ^ 2 + d ^ 2) / (2 * d)

/-- Definitional unfolding of `EuclideanGeometry.ballOverlapSignedDist₂`. -/
theorem ballOverlapSignedDist₂_def (r₁ r₂ d : ℝ) :
    ballOverlapSignedDist₂ r₁ r₂ d = (r₂ ^ 2 - r₁ ^ 2 + d ^ 2) / (2 * d) := by rfl

/-- Swapping the two radii exchanges `ballOverlapSignedDist₂` and `ballOverlapSignedDist₁`. -/
theorem ballOverlapSignedDist₂_eq_swap (r₁ r₂ d : ℝ) :
    ballOverlapSignedDist₂ r₁ r₂ d = ballOverlapSignedDist₁ r₂ r₁ d := by rfl

/-- For nonzero separation $d \ne 0$, the two radical signed distances sum to $d$:
$h_1 + h_2 = d$. -/
theorem ballOverlapSignedDist₁_add_ballOverlapSignedDist₂ {r₁ r₂ d : ℝ} (hd : d ≠ 0) :
    ballOverlapSignedDist₁ r₁ r₂ d + ballOverlapSignedDist₂ r₁ r₂ d = d := by
  rw [ballOverlapSignedDist₁_def, ballOverlapSignedDist₂_def]
  field_simp [hd]
  ring

/-- Lower strict bound $-r_1 < h_1$ in the partial-overlap regime $|r_1 - r_2| < d < r_1 + r_2$. -/
theorem neg_lt_ballOverlapSignedDist₁ {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hd₁ : |r₁ - r₂| < d) : -r₁ < ballOverlapSignedDist₁ r₁ r₂ d := by
  have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hd₁
  have hr₂_sub : r₂ - r₁ ≤ |r₁ - r₂| := by
    rw [abs_sub_comm]
    exact le_abs_self (r₂ - r₁)
  have hfac₁ : 0 < r₁ + d - r₂ := by linarith
  have hfac₂ : 0 < r₁ + d + r₂ := by linarith
  rw [ballOverlapSignedDist₁_def, lt_div_iff₀ (by positivity)]
  nlinarith

/-- Upper strict bound $h_1 < r_1$ in the partial-overlap regime $|r_1 - r_2| < d < r_1 + r_2$. -/
theorem ballOverlapSignedDist₁_lt {r₁ r₂ d : ℝ} (hd₁ : |r₁ - r₂| < d) (hd₂ : d < r₁ + r₂) :
    ballOverlapSignedDist₁ r₁ r₂ d < r₁ := by
  have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hd₁
  have hfac₁ : 0 < d - (r₁ - r₂) := by linarith [le_abs_self (r₁ - r₂)]
  have hfac₂ : 0 < r₁ + r₂ - d := by linarith
  rw [ballOverlapSignedDist₁_def, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Lower strict bound $-r_2 < h_2$ in the partial-overlap regime $|r_1 - r_2| < d < r_1 + r_2$. -/
theorem neg_lt_ballOverlapSignedDist₂ {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hd₁ : |r₁ - r₂| < d) : -r₂ < ballOverlapSignedDist₂ r₁ r₂ d := by
  rw [ballOverlapSignedDist₂_eq_swap]
  exact neg_lt_ballOverlapSignedDist₁ hr₂ hr₁ (by rwa [abs_sub_comm])

/-- Upper strict bound $h_2 < r_2$ in the partial-overlap regime $|r_1 - r_2| < d < r_1 + r_2$. -/
theorem ballOverlapSignedDist₂_lt {r₁ r₂ d : ℝ} (hd₁ : |r₁ - r₂| < d) (hd₂ : d < r₁ + r₂) :
    ballOverlapSignedDist₂ r₁ r₂ d < r₂ := by
  rw [ballOverlapSignedDist₂_eq_swap]
  exact ballOverlapSignedDist₁_lt (by rwa [abs_sub_comm]) (by linarith)

/-- In the partial-overlap regime, $(1 - h_1 / r_1) / 2 \in (0, 1)$. -/
theorem half_one_sub_ballOverlapSignedDist₁_div_mem_Ioo {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hd₁ : |r₁ - r₂| < d) (hd₂ : d < r₁ + r₂) :
    (1 - ballOverlapSignedDist₁ r₁ r₂ d / r₁) / 2 ∈ Ioo (0 : ℝ) 1 := by
  have hlo := neg_lt_ballOverlapSignedDist₁ hr₁ hr₂ hd₁
  have hhi := ballOverlapSignedDist₁_lt hd₁ hd₂
  have hdiv : -1 < ballOverlapSignedDist₁ r₁ r₂ d / r₁ := (lt_div_iff₀ hr₁).mpr (by linarith)
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul, sub_pos, div_lt_one hr₁]
    exact hhi
  · rw [div_lt_one (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- In the partial-overlap regime, $(1 - h_2 / r_2) / 2 \in (0, 1)$. -/
theorem half_one_sub_ballOverlapSignedDist₂_div_mem_Ioo {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hd₁ : |r₁ - r₂| < d) (hd₂ : d < r₁ + r₂) :
    (1 - ballOverlapSignedDist₂ r₁ r₂ d / r₂) / 2 ∈ Ioo (0 : ℝ) 1 := by
  rw [ballOverlapSignedDist₂_eq_swap]
  exact half_one_sub_ballOverlapSignedDist₁_div_mem_Ioo hr₂ hr₁ (by rwa [abs_sub_comm])
    (by linarith)

/-- Pythagorean identity for the radical hyperplane intersection sphere:
$r_1^2 - h_1^2 = r_2^2 - h_2^2$ whenever $d \ne 0$. -/
theorem sq_sub_ballOverlapSignedDist₁_sq_eq {r₁ r₂ d : ℝ} (hd : d ≠ 0) :
    r₁ ^ 2 - ballOverlapSignedDist₁ r₁ r₂ d ^ 2 =
      r₂ ^ 2 - ballOverlapSignedDist₂ r₁ r₂ d ^ 2 := by
  rw [ballOverlapSignedDist₁_def, ballOverlapSignedDist₂_def]
  field_simp [hd]
  ring

/-- Heron factorization of $4 d^2 (r_1^2 - h_1^2)$:
$4 d^2 (r_1^2 - h_1^2) = (r_1 + r_2 - d)(r_1 - r_2 + d)(r_2 - r_1 + d)(r_1 + r_2 + d)$. -/
theorem four_mul_sq_mul_sq_sub_ballOverlapSignedDist₁_sq {r₁ r₂ d : ℝ} (hd : d ≠ 0) :
    4 * d ^ 2 * (r₁ ^ 2 - ballOverlapSignedDist₁ r₁ r₂ d ^ 2) =
      (r₁ + r₂ - d) * (r₁ - r₂ + d) * (r₂ - r₁ + d) * (r₁ + r₂ + d) := by
  rw [ballOverlapSignedDist₁_def]
  field_simp [hd]
  ring

private lemma ballOverlap_cap_setup {n : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hd₁ : |r₁ - r₂| < dist x₁ x₂) (hd₂ : dist x₁ x₂ < r₁ + r₂) :
    let d := dist x₁ x₂
    let e := d⁻¹ • (x₂ - x₁)
    let h₁ := ballOverlapSignedDist₁ r₁ r₂ d
    let h₂ := ballOverlapSignedDist₂ r₁ r₂ d
    let z := x₁ + h₁ • e
    0 < d ∧ ‖e‖ = 1 ∧ ‖-e‖ = 1 ∧ x₂ - x₁ = d • e ∧
      signedHyperplaneDist x₁ z e = h₁ ∧ signedHyperplaneDist x₂ z (-e) = h₂ ∧
      -r₁ ≤ signedHyperplaneDist x₁ z e ∧ signedHyperplaneDist x₁ z e ≤ r₁ ∧
      -r₂ ≤ signedHyperplaneDist x₂ z (-e) ∧ signedHyperplaneDist x₂ z (-e) ≤ r₂ := by
  intro d e h₁ h₂ z
  have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hd₁
  have hnorm_x : ‖x₂ - x₁‖ = d := by rw [← dist_eq_norm, dist_comm]
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), hnorm_x,
      inv_mul_cancel₀ hd_pos.ne']
  have he_neg_norm : ‖-e‖ = 1 := by rw [norm_neg, he_norm]
  have hdiff_x : x₂ - x₁ = d • e := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
  have hz1 : signedHyperplaneDist x₁ z e = h₁ := by
    rw [signedHyperplaneDist_def, show z - x₁ = h₁ • e by simp only [z]; abel,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
  have hz2 : signedHyperplaneDist x₂ z (-e) = h₂ := by
    have hsum :=
      ballOverlapSignedDist₁_add_ballOverlapSignedDist₂ (r₁ := r₁) (r₂ := r₂) hd_pos.ne'
    have hzx : z - x₂ = -(d - h₁) • e := by
      calc z - x₂ = (x₁ - x₂) + h₁ • e := by simp only [z]; abel
        _ = -(x₂ - x₁) + h₁ • e := by abel
        _ = -(d • e) + h₁ • e := by rw [hdiff_x]
        _ = -(d - h₁) • e := by rw [← neg_smul, ← add_smul]; congr 1; ring
    rw [signedHyperplaneDist_def, hzx, inner_neg_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
    dsimp only [h₁, h₂] at hsum ⊢
    linarith
  refine ⟨hd_pos, he_norm, he_neg_norm, hdiff_x, hz1, hz2, ?_, ?_, ?_, ?_⟩
  · rw [hz1]; exact (neg_lt_ballOverlapSignedDist₁ hr₁ hr₂ hd₁).le
  · rw [hz1]; exact (ballOverlapSignedDist₁_lt hd₁ hd₂).le
  · rw [hz2]; exact (neg_lt_ballOverlapSignedDist₂ hr₁ hr₂ hd₁).le
  · rw [hz2]; exact (ballOverlapSignedDist₂_lt hd₁ hd₂).le

/-- Two-cap decomposition of the volume of the intersection of two overlapping balls in
`EuclideanSpace ℝ (Fin n)`: for $r_1, r_2 > 0$ and
$|r_1 - r_2| < d := \mathrm{dist}(x_1, x_2) < r_1 + r_2$, setting $e = d^{-1}(x_2 - x_1)$ and
$z = x_1 + h_1 e$,
$$|B(x_1, r_1) \cap B(x_2, r_2)| = |B(x_1, r_1) \cap H(z, e)| + |B(x_2, r_2) \cap H(z, -e)|.$$ -/
theorem volume_real_ball_inter_ball_eq_cap_add_cap {n : ℕ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hd₁ : |r₁ - r₂| < dist x₁ x₂) (hd₂ : dist x₁ x₂ < r₁ + r₂) :
    let d := dist x₁ x₂
    let e := d⁻¹ • (x₂ - x₁)
    let z := x₁ + ballOverlapSignedDist₁ r₁ r₂ d • e
    volume.real (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) =
      volume.real (Metric.ball x₁ r₁ ∩ openHalfSpace z e) +
        volume.real (Metric.ball x₂ r₂ ∩ openHalfSpace z (-e)) := by
  intro d e z
  obtain ⟨hd_pos, he_norm, _, hdiff_x, _, _, _, _, _, _⟩ :=
    ballOverlap_cap_setup hr₁ hr₂ hd₁ hd₂
  have hrad : ∀ y : EuclideanSpace ℝ (Fin n),
      (‖y - x₂‖ ^ 2 - r₂ ^ 2) - (‖y - x₁‖ ^ 2 - r₁ ^ 2) = -2 * d * ⟪y - z, e⟫ := by
    intro y
    have hy2 : y - x₂ = (y - x₁) - d • e := by rw [← hdiff_x]; abel
    have hyz : y - z = (y - x₁) - ballOverlapSignedDist₁ r₁ r₂ d • e := by
      simp only [z]; abel
    have hlhs : ⟪y - x₁, d • e⟫ = d * ⟪y - x₁, e⟫ := real_inner_smul_right _ _ _
    have hrhs : ⟪y - z, e⟫ = ⟪y - x₁, e⟫ - ballOverlapSignedDist₁ r₁ r₂ d := by
      rw [hyz, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm,
        one_pow, mul_one]
    rw [hy2, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hd_pos.le, he_norm, mul_one,
      hlhs, hrhs]
    have h2dh1 : 2 * d * ballOverlapSignedDist₁ r₁ r₂ d = r₁ ^ 2 - r₂ ^ 2 + d ^ 2 := by
      rw [ballOverlapSignedDist₁_def]
      have hd_ne : d ≠ 0 := hd_pos.ne'
      field_simp [hd_ne]
    linarith
  have hcap1_eq :
      Metric.ball x₁ r₁ ∩ openHalfSpace z e =
        (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) ∩ openHalfSpace z e := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, mem_openHalfSpace_iff]
    refine ⟨fun ⟨hy1, hyH⟩ ↦ ⟨⟨hy1, ?_⟩, hyH⟩, fun ⟨⟨hy1, _⟩, hyH⟩ ↦ ⟨hy1, hyH⟩⟩
    have hdiff_neg : (‖y - x₂‖ ^ 2 - r₂ ^ 2) - (‖y - x₁‖ ^ 2 - r₁ ^ 2) < 0 := by
      rw [hrad y]
      nlinarith
    have h1_neg : ‖y - x₁‖ ^ 2 - r₁ ^ 2 < 0 := by nlinarith [norm_nonneg (y - x₁)]
    have h2_sq : ‖y - x₂‖ ^ 2 < r₂ ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hr₂.le h2_sq
  have hcap2_eq :
      Metric.ball x₂ r₂ ∩ openHalfSpace z (-e) =
        (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) ∩ openHalfSpace z (-e) := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, mem_openHalfSpace_iff,
      inner_neg_right, neg_pos]
    refine ⟨fun ⟨hy2, hyH⟩ ↦ ⟨⟨?_, hy2⟩, hyH⟩, fun ⟨⟨_, hy2⟩, hyH⟩ ↦ ⟨hy2, hyH⟩⟩
    have hdiff_pos : 0 < (‖y - x₂‖ ^ 2 - r₂ ^ 2) - (‖y - x₁‖ ^ 2 - r₁ ^ 2) := by
      rw [hrad y]
      nlinarith
    have h2_neg : ‖y - x₂‖ ^ 2 - r₂ ^ 2 < 0 := by nlinarith [norm_nonneg (y - x₂)]
    have h1_sq : ‖y - x₁‖ ^ 2 < r₁ ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hr₁.le h1_sq
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂
  let H₁ : Set (EuclideanSpace ℝ (Fin n)) := openHalfSpace z e
  let H₂ : Set (EuclideanSpace ℝ (Fin n)) := openHalfSpace z (-e)
  let L : Set (EuclideanSpace ℝ (Fin n)) := {y : EuclideanSpace ℝ (Fin n) | ⟪y - z, e⟫ = 0}
  have hL_null : volume L = 0 := by
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ ({e} : Set _))ᗮ
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      have he_mem : e ∈ S := htop ▸ Submodule.mem_top
      have h0 : ⟪e, e⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp he_mem
      rw [real_inner_self_eq_norm_sq, he_norm] at h0
      norm_num at h0
    have hL_eq : L = (fun y ↦ z + y) '' (S : Set (EuclideanSpace ℝ (Fin n))) := by
      ext y
      simp only [L, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, S,
        Submodule.mem_orthogonal_singleton_iff_inner_right]
      constructor
      · intro hy
        exact ⟨y - z, by rw [real_inner_comm]; exact hy, add_sub_cancel z y⟩
      · rintro ⟨u, hu, rfl⟩
        rw [add_sub_cancel_left, real_inner_comm]
        exact hu
    rw [hL_eq, Set.image_add_left, measure_preimage_add]
    exact Measure.addHaar_submodule volume S hS_ne_top
  have hB_meas : MeasurableSet B := measurableSet_ball.inter measurableSet_ball
  have hH₁_meas : MeasurableSet H₁ := measurableSet_openHalfSpace z e
  have hH₂_meas : MeasurableSet H₂ := measurableSet_openHalfSpace z (-e)
  have hdisj : Disjoint (B ∩ H₁) (B ∩ H₂) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have ha : 0 < ⟪y - z, e⟫ := hy1.2
    have hb : ⟪y - z, e⟫ < 0 := by
      have := mem_openHalfSpace_iff.mp hy2.2
      rwa [inner_neg_right, neg_pos] at this
    linarith
  have hunion_sub : (B ∩ H₁) ∪ (B ∩ H₂) ⊆ B :=
    Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have hsdiff_sub : B \ ((B ∩ H₁) ∪ (B ∩ H₂)) ⊆ L := by
    intro y ⟨hyB, hy_not⟩
    change ⟪y - z, e⟫ = 0
    have hn1 : ¬ (0 < ⟪y - z, e⟫) := fun hgt ↦ hy_not (Or.inl ⟨hyB, hgt⟩)
    have hn2 : ¬ (⟪y - z, e⟫ < 0) := fun hlt ↦
      hy_not (Or.inr ⟨hyB, by rw [mem_openHalfSpace_iff, inner_neg_right, neg_pos]; exact hlt⟩)
    linarith
  have hsdiff_null : volume (B \ ((B ∩ H₁) ∪ (B ∩ H₂))) = 0 :=
    measure_mono_null hsdiff_sub hL_null
  have hB_eq : volume B = volume (B ∩ H₁) + volume (B ∩ H₂) := by
    have hBH_meas : MeasurableSet ((B ∩ H₁) ∪ (B ∩ H₂)) :=
      (hB_meas.inter hH₁_meas).union (hB_meas.inter hH₂_meas)
    have hsplit := measure_inter_add_sdiff (μ := volume) B hBH_meas
    rw [Set.inter_eq_right.mpr hunion_sub, hsdiff_null, add_zero] at hsplit
    rw [← hsplit, measure_union hdisj (hB_meas.inter hH₂_meas)]
  have hB1_fin : volume (B ∩ H₁) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono (Set.inter_subset_left.trans Set.inter_subset_left))
  have hB2_fin : volume (B ∩ H₂) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono (Set.inter_subset_left.trans Set.inter_subset_right))
  rw [hcap1_eq, hcap2_eq, Measure.real_def, Measure.real_def, Measure.real_def, hB_eq,
    ENNReal.toReal_add hB1_fin hB2_fin]

/-- Exact incomplete-beta formula for the volume of the intersection of two overlapping balls in
`EuclideanSpace ℝ (Fin n)` ($n \ge 1$): when $r_1, r_2 > 0$ and
$|r_1 - r_2| < d := \mathrm{dist}(x_1, x_2) < r_1 + r_2$,
$$|B(x_1, r_1) \cap B(x_2, r_2)| = \frac{2^n \pi^{(n - 1) / 2}}{\Gamma((n + 1) / 2)} \left[
r_1^n\,\mathrm{B}\!\left(\frac{n + 1}{2}, \frac{n + 1}{2}; \frac{1 - h_1/r_1}{2}\right) +
r_2^n\,\mathrm{B}\!\left(\frac{n + 1}{2}, \frac{n + 1}{2}; \frac{1 - h_2/r_2}{2}\right)
\right],$$
where $h_j = \mathrm{ballOverlapSignedDist}_j(r_1, r_2, d)$. -/
theorem volume_real_ball_inter_ball_of_lt {n : ℕ} (hn : 1 ≤ n)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hd₁ : |r₁ - r₂| < dist x₁ x₂) (hd₂ : dist x₁ x₂ < r₁ + r₂) :
    volume.real (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) =
      (2 ^ n * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) *
        (r₁ ^ n * Real.incompleteBeta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2)
            ((1 - ballOverlapSignedDist₁ r₁ r₂ (dist x₁ x₂) / r₁) / 2) +
          r₂ ^ n * Real.incompleteBeta (((n : ℝ) + 1) / 2) (((n : ℝ) + 1) / 2)
            ((1 - ballOverlapSignedDist₂ r₁ r₂ (dist x₁ x₂) / r₂) / 2)) := by
  obtain ⟨_, he_norm, he_neg_norm, _, hz1, hz2, h1_lo, h1_hi, h2_lo, h2_hi⟩ :=
    ballOverlap_cap_setup hr₁ hr₂ hd₁ hd₂
  have hdecomp := volume_real_ball_inter_ball_eq_cap_add_cap hr₁ hr₂ hd₁ hd₂
  have hc1 := volume_real_ball_inter_openHalfSpace_eq_incompleteBeta hn he_norm hr₁ h1_lo h1_hi
  have hc2 :=
    volume_real_ball_inter_openHalfSpace_eq_incompleteBeta hn he_neg_norm hr₂ h2_lo h2_hi
  rw [hz1] at hc1
  rw [hz2] at hc2
  have hω : Metric.unitBallVolume (n - 1) =
      Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) := by
    rw [Metric.unitBallVolume_def, Nat.cast_sub hn, Nat.cast_one,
      show ((n : ℝ) - 1) / 2 + 1 = ((n : ℝ) + 1) / 2 by ring]
  rw [hdecomp, hc1, hc2, hω, mul_pow, mul_pow]
  ring

/-- Planar ($n = 2$) area of the intersection of two overlapping disks $B(x_1, r_1)$ and
$B(x_2, r_2)$ with $r_1, r_2 > 0$ and $|r_1 - r_2| < d := \mathrm{dist}(x_1, x_2) < r_1 + r_2$:
$$|B(x_1, r_1) \cap B(x_2, r_2)| = r_1^2 \arccos\!\left(\frac{d^2 + r_1^2 - r_2^2}{2 d r_1}\right)
+ r_2^2 \arccos\!\left(\frac{d^2 + r_2^2 - r_1^2}{2 d r_2}\right)
- \frac{1}{2}\sqrt{(r_1 + r_2 - d)(r_1 - r_2 + d)(r_2 - r_1 + d)(r_1 + r_2 + d)}.$$ -/
theorem volume_real_ball_inter_ball_fin_two
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hd₁ : |r₁ - r₂| < dist x₁ x₂) (hd₂ : dist x₁ x₂ < r₁ + r₂) :
    volume.real (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) =
      r₁ ^ 2 * Real.arccos ((dist x₁ x₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * dist x₁ x₂ * r₁)) +
        r₂ ^ 2 * Real.arccos ((dist x₁ x₂ ^ 2 + r₂ ^ 2 - r₁ ^ 2) / (2 * dist x₁ x₂ * r₂)) -
          (1 / 2) * Real.sqrt ((r₁ + r₂ - dist x₁ x₂) * (r₁ - r₂ + dist x₁ x₂) *
            (r₂ - r₁ + dist x₁ x₂) * (r₁ + r₂ + dist x₁ x₂)) := by
  let d : ℝ := dist x₁ x₂
  let h₁ : ℝ := ballOverlapSignedDist₁ r₁ r₂ d
  let h₂ : ℝ := ballOverlapSignedDist₂ r₁ r₂ d
  obtain ⟨hd_pos, he_norm, he_neg_norm, _, hz1, hz2, h1_lo, h1_hi, h2_lo, h2_hi⟩ :=
    ballOverlap_cap_setup hr₁ hr₂ hd₁ hd₂
  have hdecomp := volume_real_ball_inter_ball_eq_cap_add_cap hr₁ hr₂ hd₁ hd₂
  have hc1 := volume_real_ball_inter_openHalfSpace_fin_two he_norm hr₁ h1_lo h1_hi
  have hc2 := volume_real_ball_inter_openHalfSpace_fin_two he_neg_norm hr₂ h2_lo h2_hi
  rw [hz1] at hc1
  rw [hz2] at hc2
  have hsq : r₁ ^ 2 - h₁ ^ 2 = r₂ ^ 2 - h₂ ^ 2 :=
    sq_sub_ballOverlapSignedDist₁_sq_eq hd_pos.ne'
  have hsum : h₁ + h₂ = d :=
    ballOverlapSignedDist₁_add_ballOverlapSignedDist₂ hd_pos.ne'
  have hheron :=
    four_mul_sq_mul_sq_sub_ballOverlapSignedDist₁_sq (r₁ := r₁) (r₂ := r₂) hd_pos.ne'
  have hsq_nonneg : 0 ≤ r₁ ^ 2 - h₁ ^ 2 := by
    nlinarith [(neg_lt_ballOverlapSignedDist₁ hr₁ hr₂ hd₁),
      (ballOverlapSignedDist₁_lt hd₁ hd₂)]
  have hsqrt_id :
      h₁ * Real.sqrt (r₁ ^ 2 - h₁ ^ 2) + h₂ * Real.sqrt (r₂ ^ 2 - h₂ ^ 2) =
        (1 / 2) * Real.sqrt ((r₁ + r₂ - d) * (r₁ - r₂ + d) * (r₂ - r₁ + d) * (r₁ + r₂ + d)) := by
    rw [← hsq, ← add_mul, hsum, ← hheron,
      show 4 * d ^ 2 * (r₁ ^ 2 - h₁ ^ 2) = (2 * d) ^ 2 * (r₁ ^ 2 - h₁ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg (2 * d)), Real.sqrt_sq (by linarith)]
    ring
  have harg1 : h₁ / r₁ = (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d * r₁) := by
    dsimp only [h₁]
    rw [ballOverlapSignedDist₁_def]
    field_simp [hd_pos.ne', hr₁.ne']
    ring
  have harg2 : h₂ / r₂ = (d ^ 2 + r₂ ^ 2 - r₁ ^ 2) / (2 * d * r₂) := by
    dsimp only [h₂]
    rw [ballOverlapSignedDist₂_def]
    field_simp [hd_pos.ne', hr₂.ne']
    ring
  rw [hdecomp, hc1, hc2, harg1, harg2]
  linarith [hsqrt_id]

/-- Three-dimensional ($n = 3$) volume of the intersection of two overlapping balls $B(x_1, r_1)$
and $B(x_2, r_2)$ with $r_1, r_2 > 0$ and $|r_1 - r_2| < d := \mathrm{dist}(x_1, x_2) < r_1 + r_2$:
$$|B(x_1, r_1) \cap B(x_2, r_2)| = \frac{\pi}{12 d}(r_1 + r_2 - d)^2
\bigl(d^2 + 2d(r_1 + r_2) - 3(r_1 - r_2)^2\bigr).$$ -/
theorem volume_real_ball_inter_ball_fin_three
    {x₁ x₂ : EuclideanSpace ℝ (Fin 3)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hd₁ : |r₁ - r₂| < dist x₁ x₂) (hd₂ : dist x₁ x₂ < r₁ + r₂) :
    volume.real (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) =
      Real.pi / (12 * dist x₁ x₂) * (r₁ + r₂ - dist x₁ x₂) ^ 2 *
        (dist x₁ x₂ ^ 2 + 2 * dist x₁ x₂ * (r₁ + r₂) - 3 * (r₁ - r₂) ^ 2) := by
  obtain ⟨hd_pos, he_norm, he_neg_norm, _, hz1, hz2, h1_lo, h1_hi, h2_lo, h2_hi⟩ :=
    ballOverlap_cap_setup hr₁ hr₂ hd₁ hd₂
  have hdecomp := volume_real_ball_inter_ball_eq_cap_add_cap hr₁ hr₂ hd₁ hd₂
  have hc1 := volume_real_ball_inter_openHalfSpace_fin_three he_norm hr₁ h1_lo h1_hi
  have hc2 := volume_real_ball_inter_openHalfSpace_fin_three he_neg_norm hr₂ h2_lo h2_hi
  rw [hz1] at hc1
  rw [hz2] at hc2
  rw [hdecomp, hc1, hc2, ballOverlapSignedDist₁_def, ballOverlapSignedDist₂_def]
  have hd_ne : dist x₁ x₂ ≠ 0 := hd_pos.ne'
  field_simp [hd_ne]
  ring

/-! ### Concrete Non-Vacuity Witnesses in $\mathbb{R}^2$ and $\mathbb{R}^3$ -/

/-- Non-vacuity and non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: the coordinate spherical
cap of radius $1$ at height $1/2$ contains $(0, 3/4)$ and omits $(0, 0)$. -/
theorem exists_mem_and_notMem_coordSphericalCap_fin_two :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ∈ coordSphericalCap 2 (by norm_num) 1 (1 / 2) ∧
        y ∉ coordSphericalCap 2 (by norm_num) 1 (1 / 2) := by
  refine ⟨EuclideanSpace.single 1 (3 / 4 : ℝ), 0, ?_, ?_⟩
  · simp only [mem_coordSphericalCap_iff, Metric.mem_ball, dist_zero_right]
    refine ⟨?_, ?_⟩
    · rw [PiLp.norm_single]
      norm_num
    · have hval :
          (EuclideanSpace.single (1 : Fin 2) (3 / 4 : ℝ))
            ⟨2 - 1, Nat.sub_lt (by norm_num) zero_lt_one⟩ = 3 / 4 := by
        simp
      rw [hval]
      norm_num
  · simp [mem_coordSphericalCap_iff]

/-- Exact overlap area of two unit disks in $\mathbb{R}^2$ with centers at distance $1$:
$|B(0, 1) \cap B(e_0, 1)| = \frac{2\pi}{3} - \frac{\sqrt{3}}{2} > 0$. -/
theorem volume_real_ball_inter_unitBalls_fin_two :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
        Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) 1) =
      2 * Real.pi / 3 - Real.sqrt 3 / 2 := by
  have hdist : dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
    rw [dist_zero_left, PiLp.norm_single]
    norm_num
  have hvol := volume_real_ball_inter_ball_fin_two
    (x₁ := (0 : EuclideanSpace ℝ (Fin 2))) (x₂ := EuclideanSpace.single 0 (1 : ℝ))
    one_pos one_pos (by rw [hdist]; norm_num) (by rw [hdist]; norm_num)
  have harccos : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) by simp [Real.cos_pi_div_three],
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [hdist] at hvol
  norm_num at hvol
  rw [hvol, harccos]
  ring

/-- Exact overlap volume of two unit balls in $\mathbb{R}^3$ with centers at distance $1$:
$|B(0, 1) \cap B(e_0, 1)| = \frac{5\pi}{12}$. -/
theorem volume_real_ball_inter_unitBalls_fin_three :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
        Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) 1) =
      5 * Real.pi / 12 := by
  have hdist : dist (0 : EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
    rw [dist_zero_left, PiLp.norm_single]
    norm_num
  have hvol := volume_real_ball_inter_ball_fin_three
    (x₁ := (0 : EuclideanSpace ℝ (Fin 3))) (x₂ := EuclideanSpace.single 0 (1 : ℝ))
    one_pos one_pos (by rw [hdist]; norm_num) (by rw [hdist]; norm_num)
  rw [hdist] at hvol
  rw [hvol]
  ring

/-- Non-vacuity witness for partial two-ball overlap in `EuclideanSpace ℝ (Fin 2)`: two unit disks
at separation $1$ satisfy $|r_1 - r_2| < d < r_1 + r_2$ and have strictly positive overlap area
strictly smaller than the full disk area $\pi$. -/
theorem exists_ballOverlap_witness_fin_two :
    ∃ (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ),
      0 < r₁ ∧ 0 < r₂ ∧ |r₁ - r₂| < dist x₁ x₂ ∧ dist x₁ x₂ < r₁ + r₂ ∧
        0 < volume.real (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) ∧
        volume.real (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) < Real.pi := by
  refine ⟨0, EuclideanSpace.single 0 1, 1, 1, one_pos, one_pos, ?_, ?_, ?_, ?_⟩
  · rw [dist_zero_left, PiLp.norm_single]; norm_num
  · rw [dist_zero_left, PiLp.norm_single]; norm_num
  · rw [volume_real_ball_inter_unitBalls_fin_two]
    have hsqrt : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq two_pos.le]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [Real.pi_gt_three]
  · rw [volume_real_ball_inter_unitBalls_fin_two]
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith [Real.pi_pos]

/-- Non-vacuity witness for partial two-ball overlap in `EuclideanSpace ℝ (Fin 3)`: two unit balls
at separation $1$ satisfy $|r_1 - r_2| < d < r_1 + r_2$ and have strictly positive overlap volume
strictly smaller than the full unit-ball volume $\frac{4\pi}{3}$. -/
theorem exists_ballOverlap_witness_fin_three :
    ∃ (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ),
      0 < r₁ ∧ 0 < r₂ ∧ |r₁ - r₂| < dist x₁ x₂ ∧ dist x₁ x₂ < r₁ + r₂ ∧
        0 < volume.real (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) ∧
        volume.real (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂) < 4 * Real.pi / 3 := by
  refine ⟨0, EuclideanSpace.single 0 1, 1, 1, one_pos, one_pos, ?_, ?_, ?_, ?_⟩
  · rw [dist_zero_left, PiLp.norm_single]; norm_num
  · rw [dist_zero_left, PiLp.norm_single]; norm_num
  · rw [volume_real_ball_inter_unitBalls_fin_three]
    linarith [Real.pi_pos]
  · rw [volume_real_ball_inter_unitBalls_fin_three]
    linarith [Real.pi_pos]

end EuclideanGeometry

end
