module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Antipodal Metric Spaces and the Unit Antipodal Circle

This module develops the theory of abstract antipodal metric spaces, their canonical isometric
antipode involutions and diameter properties, and the concrete unit antipodal phase metric space
`Metric.AntipodalCircle` on $[0, 2)$ under standard Lean axioms.

## Main declarations

- `Metric.IsAntipodalPair`, `Metric.IsAntipodePoint`, `Metric.IsAntipodalSpace`: antipodal pairs
  satisfying $d(x, y)^2 = d(x, z)^2 + d(y, z)^2$ for every point $z$, antipode points, and
  antipodal spaces in which every point admits an antipodal partner.
- `Metric.IsAntipodalPair.dist_eq_of_isAntipodalPair`, `Metric.IsAntipodalPair.unique`,
  `Metric.IsAntipodalSpace.antipode`, `Metric.IsAntipodalSpace.isometry_antipode`: constancy of
  antipodal distances, uniqueness of antipodes in metric spaces, and the canonical isometric
  antipode involution.
- `Metric.IsAntipodalSpace.isBounded_univ`, `Metric.IsAntipodalPair.ediam_univ_eq`,
  `Metric.IsAntipodalPair.diam_univ_eq`: boundedness of antipodal pseudo-metric spaces and
  realization of the extended and real metric diameters by every antipodal pair.
- `Metric.antipodalPhaseDist`, `Metric.phaseAntipode`, `Metric.AntipodalCircle`,
  `Metric.isAntipodalSpace_antipodalCircle`, `Metric.ediam_antipodalCircle`,
  `Metric.diam_antipodalCircle`: the chordal unit phase pseudo-metric
  $d(\theta_1, \theta_2) = |\sin(\pi(\theta_1 - \theta_2) / 2)|$, the antipode involution on
  $[0, 2)$, and the unit-diameter antipodal metric space `Metric.AntipodalCircle`.
- `Metric.exists_isAntipodalSpace`, `Metric.not_isAntipodalSpace_real`,
  `Metric.exists_not_isAntipodalSpace`: positive and negative witnesses for
  `Metric.IsAntipodalSpace`.

## References

* Liam P. McGuinness, *Genuine certifiable randomness from a black-box*, arXiv:2603.00401 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Metric

/-! ### 1. Abstract Antipodal Metric Spaces and Diameter Properties -/

/-- Two points `x` and `y` in a space equipped with a distance function form an antipodal pair if
$d(x, y)^2 = d(x, z)^2 + d(y, z)^2$ for every point $z$ in the space. -/
def IsAntipodalPair {M : Type*} [Dist M] (x y : M) : Prop :=
  ∀ z : M, dist x y ^ 2 = dist x z ^ 2 + dist y z ^ 2

/-- Definitional equality characterizing `IsAntipodalPair`. -/
theorem isAntipodalPair_def {M : Type*} [Dist M] (x y : M) :
    IsAntipodalPair x y = ∀ z : M, dist x y ^ 2 = dist x z ^ 2 + dist y z ^ 2 := by
  rfl

/-- Logical characterization of `IsAntipodalPair`. -/
@[simp, grind =]
theorem isAntipodalPair_iff {M : Type*} [Dist M] {x y : M} :
    IsAntipodalPair x y ↔ ∀ z : M, dist x y ^ 2 = dist x z ^ 2 + dist y z ^ 2 := by
  rfl

/-- A point `x` is an antipode point if there exists a point `y` such that `{x, y}` is an
antipodal pair. -/
def IsAntipodePoint {M : Type*} [Dist M] (x : M) : Prop :=
  ∃ y : M, IsAntipodalPair x y

/-- Definitional equality characterizing `IsAntipodePoint`. -/
theorem isAntipodePoint_def {M : Type*} [Dist M] (x : M) :
    IsAntipodePoint x = ∃ y : M, IsAntipodalPair x y := by
  rfl

/-- Logical characterization of `IsAntipodePoint`. -/
@[simp, grind =]
theorem isAntipodePoint_iff {M : Type*} [Dist M] {x : M} :
    IsAntipodePoint x ↔ ∃ y : M, IsAntipodalPair x y := by
  rfl

/-- A space with a distance function is an antipodal space if every point is an antipode point. -/
def IsAntipodalSpace (M : Type*) [Dist M] : Prop :=
  ∀ x : M, IsAntipodePoint x

/-- Definitional equality characterizing `IsAntipodalSpace`. -/
theorem isAntipodalSpace_def (M : Type*) [Dist M] :
    IsAntipodalSpace M = ∀ x : M, IsAntipodePoint x := by
  rfl

/-- Logical characterization of `IsAntipodalSpace`. -/
@[simp, grind =]
theorem isAntipodalSpace_iff {M : Type*} [Dist M] :
    IsAntipodalSpace M ↔ ∀ x : M, IsAntipodePoint x := by
  rfl

/-- In a pseudo-metric space, the antipodal pair relation is symmetric. -/
theorem IsAntipodalPair.symm {M : Type*} [PseudoMetricSpace M] {x y : M}
    (h : IsAntipodalPair x y) : IsAntipodalPair y x := by
  intro z
  have hz := h z
  rw [dist_comm y x, add_comm]
  exact hz

/-- Symmetry equivalence for antipodal pairs in a pseudo-metric space. -/
theorem isAntipodalPair_comm {M : Type*} [PseudoMetricSpace M] {x y : M} :
    IsAntipodalPair x y ↔ IsAntipodalPair y x :=
  ⟨IsAntipodalPair.symm, IsAntipodalPair.symm⟩

/-- The first member of an antipodal pair is an antipode point. -/
theorem IsAntipodalPair.isAntipodePoint_left {M : Type*} [Dist M] {x y : M}
    (h : IsAntipodalPair x y) : IsAntipodePoint x :=
  ⟨y, h⟩

/-- The second member of an antipodal pair in a pseudo-metric space is an antipode point. -/
theorem IsAntipodalPair.isAntipodePoint_right {M : Type*} [PseudoMetricSpace M] {x y : M}
    (h : IsAntipodalPair x y) : IsAntipodePoint y :=
  ⟨x, h.symm⟩

/-- For any antipodal pair `{x, y}` and any point `z`, the distance `dist x z` is bounded above by
`dist x y`. -/
theorem IsAntipodalPair.dist_le {M : Type*} [PseudoMetricSpace M] {x y : M}
    (h : IsAntipodalPair x y) (z : M) : dist x z ≤ dist x y := by
  have hz := h z
  have h_sq : dist x z ^ 2 ≤ dist x y ^ 2 := by
    rw [hz]
    linarith [sq_nonneg (dist y z)]
  have h_abs : |dist x z| ≤ |dist x y| := sq_le_sq.mp h_sq
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h_abs

/-- Any two antipodal pairs `{x, y}` and `{u, v}` in a pseudo-metric space have equal distances
`dist x y = dist u v`. -/
theorem IsAntipodalPair.dist_eq_of_isAntipodalPair {M : Type*} [PseudoMetricSpace M]
    {x y u v : M} (hxy : IsAntipodalPair x y) (huv : IsAntipodalPair u v) :
    dist x y = dist u v := by
  have h1 := hxy u
  have h2 := hxy v
  have h3 := huv x
  have h4 := huv y
  rw [dist_comm u x, dist_comm v x] at h3
  rw [dist_comm u y, dist_comm v y] at h4
  have h_le1 : dist x y ≤ dist u v := by
    have h_sq : dist x y ^ 2 ≤ dist u v ^ 2 := by linarith
    have h_abs : |dist x y| ≤ |dist u v| := sq_le_sq.mp h_sq
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h_abs
  have h_le2 : dist u v ≤ dist x y := by
    have h_sq : dist u v ^ 2 ≤ dist x y ^ 2 := by linarith
    have h_abs : |dist u v| ≤ |dist x y| := sq_le_sq.mp h_sq
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h_abs
  exact le_antisymm h_le1 h_le2

/-- For any two antipodal pairs `{x, x'}` and `{y, y'}` in a pseudo-metric space,
`dist x' y' = dist x y`. -/
theorem IsAntipodalPair.dist_antipode_eq {M : Type*} [PseudoMetricSpace M]
    {x x' y y' : M} (hx : IsAntipodalPair x x') (hy : IsAntipodalPair y y') :
    dist x' y' = dist x y := by
  have hd : dist x x' = dist y y' := hx.dist_eq_of_isAntipodalPair hy
  have h1 := hx y
  have h2 := hy x'
  rw [dist_comm y x', dist_comm y' x', ← hd] at h2
  have hsq : dist x' y' ^ 2 = dist x y ^ 2 := by linarith
  have hle1 : |dist x' y'| ≤ |dist x y| := sq_le_sq.mp hsq.le
  have hle2 : |dist x y| ≤ |dist x' y'| := sq_le_sq.mp hsq.ge
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at hle1 hle2
  exact le_antisymm hle1 hle2

/-- In a metric space, the antipode of any point is unique. -/
theorem IsAntipodalPair.unique {M : Type*} [MetricSpace M] {x y y' : M}
    (hy : IsAntipodalPair x y) (hy' : IsAntipodalPair x y') : y = y' := by
  have hd : dist x y = dist x y' := hy.dist_eq_of_isAntipodalPair hy'
  have hyy' := hy y'
  rw [hd] at hyy'
  have h_sq : dist y y' ^ 2 = 0 := by linarith
  have h_zero : dist y y' = 0 := sq_eq_zero_iff.mp h_sq
  exact dist_eq_zero.mp h_zero

/-- The canonical antipode map on an antipodal metric space, sending each `x` to its unique
antipode partner. -/
noncomputable def IsAntipodalSpace.antipode {M : Type*} [MetricSpace M]
    (hM : IsAntipodalSpace M) (x : M) : M :=
  (hM x).choose

/-- Every point and its canonical antipode form an antipodal pair. -/
theorem IsAntipodalSpace.isAntipodalPair_antipode {M : Type*} [MetricSpace M]
    (hM : IsAntipodalSpace M) (x : M) :
    IsAntipodalPair x (hM.antipode x) :=
  (hM x).choose_spec

/-- Characterization of the canonical antipode map via the antipodal pair relation. -/
theorem IsAntipodalSpace.antipode_eq_iff {M : Type*} [MetricSpace M]
    (hM : IsAntipodalSpace M) {x y : M} :
    hM.antipode x = y ↔ IsAntipodalPair x y :=
  ⟨fun h ↦ h ▸ hM.isAntipodalPair_antipode x,
    fun h ↦ (hM.isAntipodalPair_antipode x).unique h⟩

/-- The canonical antipode map on an antipodal metric space is an involution. -/
@[simp, grind =]
theorem IsAntipodalSpace.antipode_antipode {M : Type*} [MetricSpace M]
    (hM : IsAntipodalSpace M) (x : M) :
    hM.antipode (hM.antipode x) = x :=
  (hM.antipode_eq_iff).mpr (hM.isAntipodalPair_antipode x).symm

/-- The canonical antipode map on an antipodal metric space is an isometry. -/
theorem IsAntipodalSpace.isometry_antipode {M : Type*} [MetricSpace M]
    (hM : IsAntipodalSpace M) : Isometry hM.antipode :=
  Isometry.of_dist_eq fun x y ↦
    (hM.isAntipodalPair_antipode x).dist_antipode_eq (hM.isAntipodalPair_antipode y)

/-- In an antipodal pseudo-metric space, the distance between any two points `u` and `v` is bounded
above by the distance between any antipodal pair `{x, y}`. -/
theorem IsAntipodalPair.dist_le_of_isAntipodalSpace {M : Type*} [PseudoMetricSpace M]
    (hM : IsAntipodalSpace M) {x y : M} (hxy : IsAntipodalPair x y) (u v : M) :
    dist u v ≤ dist x y := by
  rcases hM u with ⟨u', hu⟩
  calc
    dist u v ≤ dist u u' := hu.dist_le v
    _ = dist x y := hu.dist_eq_of_isAntipodalPair hxy

/-- Every antipodal pseudo-metric space is bounded. -/
theorem IsAntipodalSpace.isBounded_univ {M : Type*} [PseudoMetricSpace M]
    (hM : IsAntipodalSpace M) : Bornology.IsBounded (Set.univ : Set M) := by
  by_cases hne : Nonempty M
  · rcases hne with ⟨x⟩
    rcases hM x with ⟨y, hxy⟩
    rw [Metric.isBounded_iff]
    exact ⟨dist x y, fun u _ v _ ↦ hxy.dist_le_of_isAntipodalSpace hM u v⟩
  · rw [not_nonempty_iff] at hne
    rw [Set.univ_eq_empty_iff.mpr hne]
    exact Bornology.isBounded_empty

/-- Every antipodal pair in an antipodal pseudo-metric space realizes the extended metric diameter
`Metric.ediam (Set.univ : Set M)`. -/
theorem IsAntipodalPair.ediam_univ_eq {M : Type*} [PseudoMetricSpace M]
    (hM : IsAntipodalSpace M) {x y : M} (hxy : IsAntipodalPair x y) :
    Metric.ediam (Set.univ : Set M) = edist x y := by
  apply le_antisymm
  · refine Metric.ediam_le fun u _ v _ ↦ ?_
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hxy.dist_le_of_isAntipodalSpace hM u v)
  · exact Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)

/-- Every antipodal pair in an antipodal pseudo-metric space realizes the real metric diameter of
the space. -/
theorem IsAntipodalPair.diam_univ_eq {M : Type*} [PseudoMetricSpace M]
    (hM : IsAntipodalSpace M) {x y : M} (hxy : IsAntipodalPair x y) :
    Metric.diam (Set.univ : Set M) = dist x y := by
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le dist_nonneg
      (fun u _ v _ ↦ hxy.dist_le_of_isAntipodalSpace hM u v)
  · exact Metric.dist_le_diam_of_mem hM.isBounded_univ (Set.mem_univ x) (Set.mem_univ y)

/-! ### 2. Unit Antipodal Phase Pseudo-Metric and Antipodal Circle -/

/-- The unit antipodal phase pseudo-metric on $\mathbb{R}$,
$(\theta_1, \theta_2) \mapsto |\sin(\pi(\theta_1 - \theta_2) / 2)|$. -/
noncomputable def antipodalPhaseDist (θ₁ θ₂ : ℝ) : ℝ :=
  |Real.sin (Real.pi * (θ₁ - θ₂) / 2)|

/-- Definitional equality for `antipodalPhaseDist`. -/
theorem antipodalPhaseDist_def (θ₁ θ₂ : ℝ) :
    antipodalPhaseDist θ₁ θ₂ = |Real.sin (Real.pi * (θ₁ - θ₂) / 2)| := by
  rfl

/-- The antipodal phase distance from any phase to itself is zero. -/
@[simp, grind =]
theorem antipodalPhaseDist_self (θ : ℝ) : antipodalPhaseDist θ θ = 0 := by
  simp [antipodalPhaseDist]

/-- The antipodal phase distance is symmetric. -/
theorem antipodalPhaseDist_comm (θ₁ θ₂ : ℝ) :
    antipodalPhaseDist θ₁ θ₂ = antipodalPhaseDist θ₂ θ₁ := by
  rw [antipodalPhaseDist_def, antipodalPhaseDist_def]
  have h : Real.pi * (θ₁ - θ₂) / 2 = -(Real.pi * (θ₂ - θ₁) / 2) := by ring
  rw [h, Real.sin_neg, abs_neg]

/-- The antipodal phase distance is non-negative. -/
theorem antipodalPhaseDist_nonneg (θ₁ θ₂ : ℝ) : 0 ≤ antipodalPhaseDist θ₁ θ₂ :=
  abs_nonneg _

/-- The antipodal phase distance is bounded above by $1$. -/
theorem antipodalPhaseDist_le_one (θ₁ θ₂ : ℝ) : antipodalPhaseDist θ₁ θ₂ ≤ 1 :=
  Real.abs_sin_le_one _

/-- The antipodal phase distance is continuous on `ℝ × ℝ`. -/
theorem continuous_antipodalPhaseDist :
    Continuous (fun p : ℝ × ℝ ↦ antipodalPhaseDist p.1 p.2) := by
  unfold antipodalPhaseDist
  fun_prop

/-- The antipodal phase distance satisfies the triangle inequality on $\mathbb{R}$. -/
theorem antipodalPhaseDist_triangle (θ₁ θ₂ θ₃ : ℝ) :
    antipodalPhaseDist θ₁ θ₃ ≤ antipodalPhaseDist θ₁ θ₂ + antipodalPhaseDist θ₂ θ₃ := by
  rw [antipodalPhaseDist_def, antipodalPhaseDist_def, antipodalPhaseDist_def]
  let u := Real.pi * (θ₁ - θ₂) / 2
  let v := Real.pi * (θ₂ - θ₃) / 2
  have huv : Real.pi * (θ₁ - θ₃) / 2 = u + v := by
    dsimp [u, v]
    ring
  rw [huv, Real.sin_add]
  have h1 : |Real.sin u * Real.cos v + Real.cos u * Real.sin v| ≤
      |Real.sin u * Real.cos v| + |Real.cos u * Real.sin v| :=
    abs_add_le _ _
  rw [abs_mul, abs_mul] at h1
  have h2 : |Real.sin u| * |Real.cos v| ≤ |Real.sin u| :=
    mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one v)
  have h3 : |Real.cos u| * |Real.sin v| ≤ |Real.sin v| :=
    mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one u)
  linarith

/-- The square of the antipodal phase distance equals $\sin^2(\pi(\theta_1 - \theta_2) / 2)$. -/
theorem antipodalPhaseDist_sq (θ₁ θ₂ : ℝ) :
    antipodalPhaseDist θ₁ θ₂ ^ 2 = Real.sin (Real.pi * (θ₁ - θ₂) / 2) ^ 2 :=
  sq_abs _

/-- The antipodal phase distance is periodic of period $2$ in its second argument. -/
@[simp, grind =]
theorem antipodalPhaseDist_add_two_right (θ₁ θ₂ : ℝ) :
    antipodalPhaseDist θ₁ (θ₂ + 2) = antipodalPhaseDist θ₁ θ₂ := by
  rw [antipodalPhaseDist_def, antipodalPhaseDist_def]
  have h : Real.pi * (θ₁ - (θ₂ + 2)) / 2 = Real.pi * (θ₁ - θ₂) / 2 - Real.pi := by ring
  rw [h, Real.sin_sub_pi, abs_neg]

/-- The antipodal phase distance is invariant under subtracting $2$ from its second argument. -/
@[simp, grind =]
theorem antipodalPhaseDist_sub_two_right (θ₁ θ₂ : ℝ) :
    antipodalPhaseDist θ₁ (θ₂ - 2) = antipodalPhaseDist θ₁ θ₂ := by
  rw [antipodalPhaseDist_def, antipodalPhaseDist_def]
  have h : Real.pi * (θ₁ - (θ₂ - 2)) / 2 = Real.pi * (θ₁ - θ₂) / 2 + Real.pi := by ring
  rw [h, Real.sin_add_pi, abs_neg]

/-- The antipodal phase distance is periodic of period $2$ in its first argument. -/
@[simp, grind =]
theorem antipodalPhaseDist_add_two_left (θ₁ θ₂ : ℝ) :
    antipodalPhaseDist (θ₁ + 2) θ₂ = antipodalPhaseDist θ₁ θ₂ := by
  rw [antipodalPhaseDist_comm, antipodalPhaseDist_add_two_right, antipodalPhaseDist_comm]

/-- The antipodal phase distance is invariant under subtracting $2$ from its first argument. -/
@[simp, grind =]
theorem antipodalPhaseDist_sub_two_left (θ₁ θ₂ : ℝ) :
    antipodalPhaseDist (θ₁ - 2) θ₂ = antipodalPhaseDist θ₁ θ₂ := by
  rw [antipodalPhaseDist_comm, antipodalPhaseDist_sub_two_right, antipodalPhaseDist_comm]

/-- On the half-open interval $[0, 2)$, the antipodal phase distance vanishes if and only if the
two phases are equal. -/
theorem antipodalPhaseDist_eq_zero_iff_of_mem_Ico {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ico (0 : ℝ) 2) (h₂ : θ₂ ∈ Set.Ico (0 : ℝ) 2) :
    antipodalPhaseDist θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by
  constructor
  · intro h
    rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
    · have hcomm : antipodalPhaseDist θ₂ θ₁ = 0 := by rw [antipodalPhaseDist_comm, h]
      rw [antipodalPhaseDist_def] at hcomm
      have hpos : 0 < Real.pi * (θ₂ - θ₁) / 2 := by nlinarith [Real.pi_pos, h₁.1, h₂.2]
      have hlt_pi : Real.pi * (θ₂ - θ₁) / 2 < Real.pi := by
        nlinarith [Real.pi_pos, h₁.1, h₂.2]
      have hsin : 0 < Real.sin (Real.pi * (θ₂ - θ₁) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
      have habs : Real.sin (Real.pi * (θ₂ - θ₁) / 2) = 0 := abs_eq_zero.mp hcomm
      linarith
    · rfl
    · rw [antipodalPhaseDist_def] at h
      have hpos : 0 < Real.pi * (θ₁ - θ₂) / 2 := by nlinarith [Real.pi_pos, h₂.1, h₁.2]
      have hlt_pi : Real.pi * (θ₁ - θ₂) / 2 < Real.pi := by
        nlinarith [Real.pi_pos, h₂.1, h₁.2]
      have hsin : 0 < Real.sin (Real.pi * (θ₁ - θ₂) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
      have habs : Real.sin (Real.pi * (θ₁ - θ₂) / 2) = 0 := abs_eq_zero.mp h
      linarith
  · rintro rfl
    exact antipodalPhaseDist_self θ₁

/-- The antipodal partner map $\theta \mapsto (\theta + 1) \bmod 2$ on $[0, 2)$, defined as
$\theta + 1$ for $\theta < 1$ and $\theta - 1$ for $\theta \geq 1$. -/
noncomputable def phaseAntipode (θ : ℝ) : ℝ :=
  if θ < 1 then θ + 1 else θ - 1

/-- Definitional equality for `phaseAntipode`. -/
theorem phaseAntipode_def (θ : ℝ) :
    phaseAntipode θ = if θ < 1 then θ + 1 else θ - 1 := by
  rfl

/-- For $\theta < 1$, `phaseAntipode θ = θ + 1`. -/
theorem phaseAntipode_of_lt_one {θ : ℝ} (h : θ < 1) : phaseAntipode θ = θ + 1 := by
  rw [phaseAntipode_def]
  split_ifs
  rfl

/-- For $\theta \geq 1$, `phaseAntipode θ = θ - 1`. -/
theorem phaseAntipode_of_one_le {θ : ℝ} (h : 1 ≤ θ) : phaseAntipode θ = θ - 1 := by
  rw [phaseAntipode_def]
  split_ifs with hlt
  · linarith
  · rfl

/-- `phaseAntipode` has no fixed points on `ℝ`. -/
theorem phaseAntipode_ne_self (θ : ℝ) : phaseAntipode θ ≠ θ := by
  rw [phaseAntipode_def]
  split_ifs <;> linarith

/-- The antipode map `phaseAntipode` preserves the phase interval $[0, 2)$. -/
theorem phaseAntipode_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 2) :
    phaseAntipode θ ∈ Set.Ico (0 : ℝ) 2 := by
  rcases hθ with ⟨h0, h2⟩
  rw [phaseAntipode_def]
  split_ifs with h1 <;> constructor <;> linarith

/-- The antipode map `phaseAntipode` is an involution on $[0, 2)$. -/
theorem phaseAntipode_involutive {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 2) :
    phaseAntipode (phaseAntipode θ) = θ := by
  rcases hθ with ⟨h0, h2⟩
  rw [phaseAntipode_def, phaseAntipode_def]
  split_ifs <;> linarith

/-- On $[0, 2)$, `phaseAntipode θ < 1` holds if and only if `1 ≤ θ`. -/
theorem phaseAntipode_lt_one_iff {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 2) :
    phaseAntipode θ < 1 ↔ 1 ≤ θ := by
  rcases hθ with ⟨h0, h2⟩
  rw [phaseAntipode_def]
  split_ifs with h1 <;> constructor <;> intro h <;> linarith

/-- The antipodal phase distance between any phase $\theta$ and `phaseAntipode θ` is $1$. -/
@[simp, grind =]
theorem antipodalPhaseDist_phaseAntipode (θ : ℝ) :
    antipodalPhaseDist θ (phaseAntipode θ) = 1 := by
  rw [phaseAntipode_def, antipodalPhaseDist_def]
  split_ifs with h1
  · have h : Real.pi * (θ - (θ + 1)) / 2 = -(Real.pi / 2) := by ring
    rw [h, Real.sin_neg, Real.sin_pi_div_two, abs_neg, abs_one]
  · have h : Real.pi * (θ - (θ - 1)) / 2 = Real.pi / 2 := by ring
    rw [h, Real.sin_pi_div_two, abs_one]

/-- Shifting the first argument of `antipodalPhaseDist` by $+1$ replaces $|\sin|$ by $|\cos|$. -/
theorem antipodalPhaseDist_add_one_left (θ z : ℝ) :
    antipodalPhaseDist (θ + 1) z = |Real.cos (Real.pi * (θ - z) / 2)| := by
  rw [antipodalPhaseDist_def]
  have h : Real.pi * (θ + 1 - z) / 2 = Real.pi * (θ - z) / 2 + Real.pi / 2 := by ring
  rw [h, Real.sin_add_pi_div_two]

/-- Shifting the first argument of `antipodalPhaseDist` by $-1$ replaces $|\sin|$ by $|\cos|$. -/
theorem antipodalPhaseDist_sub_one_left (θ z : ℝ) :
    antipodalPhaseDist (θ - 1) z = |Real.cos (Real.pi * (θ - z) / 2)| := by
  calc
    antipodalPhaseDist (θ - 1) z = antipodalPhaseDist (θ - 1 + 2) z :=
      (antipodalPhaseDist_add_two_left (θ - 1) z).symm
    _ = antipodalPhaseDist (θ + 1) z := by ring_nf
    _ = |Real.cos (Real.pi * (θ - z) / 2)| := antipodalPhaseDist_add_one_left θ z

/-- Applying `phaseAntipode` to the first argument of `antipodalPhaseDist` replaces $|\sin|$ by
$|\cos|$. -/
theorem antipodalPhaseDist_phaseAntipode_left (θ z : ℝ) :
    antipodalPhaseDist (phaseAntipode θ) z = |Real.cos (Real.pi * (θ - z) / 2)| := by
  rw [phaseAntipode_def]
  split_ifs
  · exact antipodalPhaseDist_add_one_left θ z
  · exact antipodalPhaseDist_sub_one_left θ z

/-- Pythagorean antipodal identity for $\theta$ and $\theta + 1$. -/
@[simp, grind =]
theorem antipodalPhaseDist_sq_add_add_one_sq (θ z : ℝ) :
    antipodalPhaseDist θ z ^ 2 + antipodalPhaseDist (θ + 1) z ^ 2 = 1 := by
  rw [antipodalPhaseDist_sq, antipodalPhaseDist_add_one_left, sq_abs, Real.sin_sq_add_cos_sq]

/-- Pythagorean antipodal identity for $\theta$ and `phaseAntipode θ`. -/
@[simp, grind =]
theorem antipodalPhaseDist_sq_add_phaseAntipode_sq (θ z : ℝ) :
    antipodalPhaseDist θ z ^ 2 + antipodalPhaseDist (phaseAntipode θ) z ^ 2 = 1 := by
  rw [antipodalPhaseDist_sq, antipodalPhaseDist_phaseAntipode_left, sq_abs,
    Real.sin_sq_add_cos_sq]

/-- Pythagorean antipodal identity in the second argument. -/
@[simp, grind =]
theorem antipodalPhaseDist_sq_add_phaseAntipode_right_sq (θ r : ℝ) :
    antipodalPhaseDist θ r ^ 2 + antipodalPhaseDist θ (phaseAntipode r) ^ 2 = 1 := by
  rw [antipodalPhaseDist_comm θ r, antipodalPhaseDist_comm θ (phaseAntipode r),
    antipodalPhaseDist_sq_add_phaseAntipode_sq]

/-- The phase circle $[0, 2)$ equipped with the unit antipodal phase metric
`antipodalPhaseDist`. -/
@[ext]
structure AntipodalCircle where
  /-- Underlying real coordinate in $[0, 2)$. -/
  val : ℝ
  /-- Proof that the coordinate lies in $[0, 2)$. -/
  val_mem_Ico : val ∈ Set.Ico (0 : ℝ) 2

/-- Extracting the coordinate of `AntipodalCircle.mk`. -/
theorem AntipodalCircle.val_mk (θ : ℝ) (hθ : θ ∈ Set.Ico (0 : ℝ) 2) :
    (AntipodalCircle.mk θ hθ).val = θ := by
  rfl

/-- Distance instance on `AntipodalCircle` given by `antipodalPhaseDist`. -/
noncomputable instance instDistAntipodalCircle : Dist AntipodalCircle where
  dist x y := antipodalPhaseDist x.val y.val

/-- Distance formula on `AntipodalCircle`. -/
@[simp, grind =]
theorem AntipodalCircle.dist_eq (x y : AntipodalCircle) :
    dist x y = antipodalPhaseDist x.val y.val := by
  rfl

/-- Pseudo-metric space structure on `AntipodalCircle`. -/
noncomputable instance instPseudoMetricSpaceAntipodalCircle :
    PseudoMetricSpace AntipodalCircle where
  dist_self x := antipodalPhaseDist_self x.val
  dist_comm x y := antipodalPhaseDist_comm x.val y.val
  dist_triangle x y z := antipodalPhaseDist_triangle x.val y.val z.val

/-- Metric space structure on `AntipodalCircle`. -/
noncomputable instance instMetricSpaceAntipodalCircle : MetricSpace AntipodalCircle where
  eq_of_dist_eq_zero {x y} h := AntipodalCircle.ext <|
    (antipodalPhaseDist_eq_zero_iff_of_mem_Ico x.val_mem_Ico y.val_mem_Ico).mp h

/-- The antipode involution on `AntipodalCircle`. -/
noncomputable def AntipodalCircle.antipode (x : AntipodalCircle) : AntipodalCircle :=
  AntipodalCircle.mk (phaseAntipode x.val) (phaseAntipode_mem_Ico x.val_mem_Ico)

/-- Coordinate formula for `AntipodalCircle.antipode`. -/
@[simp, grind =]
theorem AntipodalCircle.antipode_val (x : AntipodalCircle) :
    (AntipodalCircle.antipode x).val = phaseAntipode x.val := by
  rfl

/-- `AntipodalCircle.antipode` is an involution. -/
@[simp, grind =]
theorem AntipodalCircle.antipode_antipode (x : AntipodalCircle) :
    x.antipode.antipode = x :=
  AntipodalCircle.ext (phaseAntipode_involutive x.val_mem_Ico)

/-- Every point `x : AntipodalCircle` and its antipode `x.antipode` form an antipodal pair at
distance $1$. -/
theorem isAntipodalPair_antipodalCircle_antipode (x : AntipodalCircle) :
    IsAntipodalPair x x.antipode := by
  intro z
  simp only [AntipodalCircle.dist_eq, AntipodalCircle.antipode_val,
    antipodalPhaseDist_phaseAntipode, one_pow, antipodalPhaseDist_sq_add_phaseAntipode_sq]

/-- `AntipodalCircle` equipped with `antipodalPhaseDist` is an antipodal metric space. -/
theorem isAntipodalSpace_antipodalCircle : IsAntipodalSpace AntipodalCircle :=
  fun x ↦ ⟨x.antipode, isAntipodalPair_antipodalCircle_antipode x⟩

/-- The canonical antipode map `isAntipodalSpace_antipodalCircle.antipode` coincides with
`AntipodalCircle.antipode`. -/
@[simp, grind =]
theorem isAntipodalSpace_antipodalCircle_antipode_eq (x : AntipodalCircle) :
    isAntipodalSpace_antipodalCircle.antipode x = x.antipode :=
  (isAntipodalSpace_antipodalCircle.antipode_eq_iff).mpr
    (isAntipodalPair_antipodalCircle_antipode x)

/-- The extended metric diameter of `AntipodalCircle` is $1$. -/
theorem ediam_antipodalCircle : Metric.ediam (Set.univ : Set AntipodalCircle) = 1 := by
  let x₀ : AntipodalCircle := AntipodalCircle.mk 0 ⟨le_rfl, by norm_num⟩
  rw [(isAntipodalPair_antipodalCircle_antipode x₀).ediam_univ_eq
    isAntipodalSpace_antipodalCircle, edist_dist, AntipodalCircle.dist_eq,
    AntipodalCircle.antipode_val, antipodalPhaseDist_phaseAntipode, ENNReal.ofReal_one]

/-- The real metric diameter of `AntipodalCircle` is $1$. -/
theorem diam_antipodalCircle : Metric.diam (Set.univ : Set AntipodalCircle) = 1 := by
  let x₀ : AntipodalCircle := AntipodalCircle.mk 0 ⟨le_rfl, by norm_num⟩
  rw [(isAntipodalPair_antipodalCircle_antipode x₀).diam_univ_eq
    isAntipodalSpace_antipodalCircle, AntipodalCircle.dist_eq, AntipodalCircle.antipode_val]
  exact antipodalPhaseDist_phaseAntipode 0

/-! ### 3. Positive and Negative Witnesses -/

/-- There exists a metric space that is an antipodal metric space, witnessed by
`AntipodalCircle`. -/
theorem exists_isAntipodalSpace :
    ∃ (M : Type) (_ : MetricSpace M), IsAntipodalSpace M :=
  ⟨AntipodalCircle, inferInstance, isAntipodalSpace_antipodalCircle⟩

/-- The real line `ℝ` with its standard metric is not an antipodal metric space. -/
theorem not_isAntipodalSpace_real : ¬ IsAntipodalSpace ℝ := by
  intro hR
  rcases hR 0 with ⟨y, hy⟩
  have hmid := hy (y / 2)
  have hsq : y ^ 2 = (y / 2) ^ 2 + (y / 2) ^ 2 := by
    simp only [Real.dist_eq, zero_sub, sq_abs, neg_sq] at hmid
    have hsub : y - y / 2 = y / 2 := by ring
    rwa [hsub] at hmid
  have hy0 : y = 0 := by nlinarith
  have h1 := hy 1
  simp only [hy0, Real.dist_eq, sub_self, abs_zero, zero_sub, abs_neg, abs_one] at h1
  norm_num at h1

/-- There exists a metric space that is not an antipodal metric space, witnessed by `ℝ`. -/
theorem exists_not_isAntipodalSpace :
    ∃ (M : Type) (_ : MetricSpace M), ¬ IsAntipodalSpace M :=
  ⟨ℝ, inferInstance, not_isAntipodalSpace_real⟩

end Metric
