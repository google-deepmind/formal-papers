module

public import PaperLib.Geometry.Hyperbolic.HyperplanePolarity
public import PaperLib.Geometry.HyperbolicPolyhedra.Horosphere
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# De Sitter Space, Spherical Model, Lorentzian Polar Duality, and Closed-Cell Pasting

Coordinate-free de Sitter geometry over any real inner product space `E`, Euclidean spherical
projection and Lorentzian polar duality on `ℝ × E`, general $C^1$ closed-cell pasting on real
normed spaces, and explicit positive/negative witnesses in `ℝ × EuclideanSpace ℝ (Fin 3)`.

## References

* Roman Prosanov, *Dual metrics on the boundary of strictly polyhedral hyperbolic 3-manifolds*,
  arXiv:2203.16971 (2022) (source licensed under CC BY 4.0).
-/

public section
open PaperLib.Geometry.Hyperbolic PaperLib.Geometry.Hyperbolic.Hyperboloid

open TauCeti TauCeti.Hyperboloid

namespace PaperLib.Geometry.Hyperboloid

open Set
open scoped InnerProductSpace Topology


section LorentzBilinearHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lorentzForm_add_left (u v w : ℝ × E) :
    lorentzForm (u + v) w = lorentzForm u w + lorentzForm v w := by simp [lorentzForm_apply]

private lemma lorentzForm_sub_left (u v w : ℝ × E) :
    lorentzForm (u - v) w = lorentzForm u w - lorentzForm v w := by simp [lorentzForm_apply]

private lemma lorentzForm_smul_left (c : ℝ) (u v : ℝ × E) :
    lorentzForm (c • u) v = c * lorentzForm u v := by simp [lorentzForm_apply]

private lemma lorentzForm_add_right (u v w : ℝ × E) :
    lorentzForm u (v + w) = lorentzForm u v + lorentzForm u w := map_add (lorentzForm u) v w

private lemma lorentzForm_sub_right (u v w : ℝ × E) :
    lorentzForm u (v - w) = lorentzForm u v - lorentzForm u w := map_sub (lorentzForm u) v w

private lemma lorentzForm_smul_right (c : ℝ) (u v : ℝ × E) :
    lorentzForm u (c • v) = c * lorentzForm u v := by simp [lorentzForm_apply]

end LorentzBilinearHelpers

/-! ### 1. De Sitter space, causal classification, and intrinsic separations -/

section DeSitterSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **De Sitter space** `{x ∈ ℝ × E | lorentzForm x x = 1}` of unit spacelike vectors in `ℝ × E`. -/
@[expose]
def deSitterSpace : Set (ℝ × E) := {x | lorentzForm x x = 1}

lemma deSitterSpace_def : deSitterSpace E = {x : ℝ × E | lorentzForm x x = 1} := rfl

variable {E}

@[simp, grind =]
theorem mem_deSitterSpace_iff {x : ℝ × E} : x ∈ deSitterSpace E ↔ lorentzForm x x = 1 := Iff.rfl

/-- Membership in `deSitterSpace E` is equivalent to `IsSpacelikeUnit`. -/
theorem mem_deSitterSpace_iff_isSpacelikeUnit {x : ℝ × E} :
    x ∈ deSitterSpace E ↔ IsSpacelikeUnit x := Iff.rfl

/-- De Sitter space is closed under antipodal negation `x ↦ -x`. -/
theorem neg_mem_deSitterSpace {x : ℝ × E} (hx : x ∈ deSitterSpace E) : -x ∈ deSitterSpace E := by
  rw [mem_deSitterSpace_iff, lorentzForm_apply]; simpa [lorentzForm_apply] using hx

/-- On `deSitterSpace E`, the spatial square norm satisfies `‖x.2‖ ^ 2 = 1 + x.1 ^ 2`. -/
theorem norm_snd_sq_eq_one_add_fst_sq {x : ℝ × E} (hx : x ∈ deSitterSpace E) :
    ‖x.2‖ ^ 2 = 1 + x.1 ^ 2 := by
  rw [mem_deSitterSpace_iff, lorentzForm_apply, real_inner_self_eq_norm_sq] at hx; linarith

/-- Every point of `deSitterSpace E` has spatial norm at least `1`. -/
theorem one_le_norm_snd_of_mem_deSitterSpace {x : ℝ × E} (hx : x ∈ deSitterSpace E) : 1 ≤ ‖x.2‖ :=
  (sq_le_sq₀ zero_le_one (norm_nonneg x.2)).mp <| by
    rw [norm_snd_sq_eq_one_add_fst_sq hx]; linarith [sq_nonneg x.1]

/-- Every point of `deSitterSpace E` satisfies `|x.1| < ‖x.2‖`. -/
theorem norm_snd_gt_abs_fst {x : ℝ × E} (hx : x ∈ deSitterSpace E) : |x.1| < ‖x.2‖ :=
  (sq_lt_sq₀ (abs_nonneg x.1) (norm_nonneg x.2)).mp <| by
    rw [sq_abs, norm_snd_sq_eq_one_add_fst_sq hx]; linarith

/-- Every point of `deSitterSpace E` is nonzero. -/
theorem ne_zero_of_mem_deSitterSpace {x : ℝ × E} (hx : x ∈ deSitterSpace E) : x ≠ 0 := by
  intro h0; have h := one_le_norm_snd_of_mem_deSitterSpace hx
  rw [h0, Prod.snd_zero, norm_zero] at h; linarith

/-- Ambient Lorentz square norm of the chord `x - y` between points of `deSitterSpace E`. -/
theorem lorentzForm_sub_self_eq_of_mem_deSitterSpace {x y : ℝ × E}
    (hx : x ∈ deSitterSpace E) (hy : y ∈ deSitterSpace E) :
    lorentzForm (x - y) (x - y) = 2 * (1 - lorentzForm x y) := by
  rw [lorentzForm_sub_left, lorentzForm_sub_right, lorentzForm_sub_right,
    mem_deSitterSpace_iff.mp hx, mem_deSitterSpace_iff.mp hy, lorentzForm_comm y x]; ring

/-- Polarization identity expressing `lorentzForm` in terms of `minkowskiNormSq`. -/
theorem lorentzForm_eq_polarization (x y : ℝ × E) :
    lorentzForm x y =
      (minkowskiNormSq x + minkowskiNormSq y - minkowskiNormSq (x + y)) / 2 := by
  have h : lorentzForm (x + y) (x + y) =
      lorentzForm x x + 2 * lorentzForm x y + lorentzForm y y := by
    rw [lorentzForm_add_left, lorentzForm_add_right, lorentzForm_add_right,
      lorentzForm_comm y x]
    ring
  rw [lorentzForm_self, lorentzForm_self, lorentzForm_self] at h
  linarith

/-- Any continuous linear map `L : (ℝ × E) →L[ℝ] ℝ × E` preserving `minkowskiNormSq`
preserves `lorentzForm`. -/
theorem lorentzForm_map_of_minkowskiNormSq_eq {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hL : ∀ x, minkowskiNormSq (L x) = minkowskiNormSq x) (x y : ℝ × E) :
    lorentzForm (L x) (L y) = lorentzForm x y := by
  rw [lorentzForm_eq_polarization, ← map_add, hL, hL, hL, ← lorentzForm_eq_polarization]

/-- Every continuous linear map `L : (ℝ × E) →L[ℝ] ℝ × E` preserving `minkowskiNormSq`
preserves `deSitterSpace E`. -/
theorem map_mem_deSitterSpace {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hL : ∀ x, minkowskiNormSq (L x) = minkowskiNormSq x) {x : ℝ × E}
    (hx : x ∈ deSitterSpace E) : L x ∈ deSitterSpace E := by
  rw [mem_deSitterSpace_iff, lorentzForm_map_of_minkowskiNormSq_eq hL x x]
  exact mem_deSitterSpace_iff.mp hx

end DeSitterSpace

section CausalityAndDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two vectors `x, y : ℝ × E` are **de Sitter spacelike separated** if `|lorentzForm x y| < 1`. -/
@[expose]
def AreDeSitterSpacelike (x y : ℝ × E) : Prop := |lorentzForm x y| < 1

lemma areDeSitterSpacelike_def (x y : ℝ × E) :
    AreDeSitterSpacelike x y = (|lorentzForm x y| < 1) := rfl

@[grind =] theorem areDeSitterSpacelike_iff {x y : ℝ × E} :
    AreDeSitterSpacelike x y ↔ |lorentzForm x y| < 1 := Iff.rfl

/-- Two vectors `x, y : ℝ × E` are **de Sitter lightlike separated** if `lorentzForm x y = 1`. -/
@[expose]
def AreDeSitterLightlike (x y : ℝ × E) : Prop := lorentzForm x y = 1

lemma areDeSitterLightlike_def (x y : ℝ × E) :
    AreDeSitterLightlike x y = (lorentzForm x y = 1) := rfl

@[grind =] theorem areDeSitterLightlike_iff {x y : ℝ × E} :
    AreDeSitterLightlike x y ↔ lorentzForm x y = 1 := Iff.rfl

/-- Two vectors `x, y : ℝ × E` are **de Sitter timelike separated** if `1 < |lorentzForm x y|`. -/
@[expose]
def AreDeSitterTimelike (x y : ℝ × E) : Prop := 1 < |lorentzForm x y|

lemma areDeSitterTimelike_def (x y : ℝ × E) :
    AreDeSitterTimelike x y = (1 < |lorentzForm x y|) := rfl

@[grind =] theorem areDeSitterTimelike_iff {x y : ℝ × E} :
    AreDeSitterTimelike x y ↔ 1 < |lorentzForm x y| := Iff.rfl

/-- Symmetry of `AreDeSitterSpacelike`. -/
theorem AreDeSitterSpacelike.symm {x y : ℝ × E} (h : AreDeSitterSpacelike x y) :
    AreDeSitterSpacelike y x := by rw [areDeSitterSpacelike_iff, lorentzForm_comm]; exact h

/-- Symmetry of `AreDeSitterLightlike`. -/
theorem AreDeSitterLightlike.symm {x y : ℝ × E} (h : AreDeSitterLightlike x y) :
    AreDeSitterLightlike y x := by rw [areDeSitterLightlike_iff, lorentzForm_comm]; exact h

/-- Symmetry of `AreDeSitterTimelike`. -/
theorem AreDeSitterTimelike.symm {x y : ℝ × E} (h : AreDeSitterTimelike x y) :
    AreDeSitterTimelike y x := by rw [areDeSitterTimelike_iff, lorentzForm_comm]; exact h

/-- On `deSitterSpace E`, `AreDeSitterLightlike x y` holds iff the chord `x - y` is null. -/
theorem areDeSitterLightlike_iff_lorentzForm_sub_eq_zero {x y : ℝ × E}
    (hx : x ∈ deSitterSpace E) (hy : y ∈ deSitterSpace E) :
    AreDeSitterLightlike x y ↔ lorentzForm (x - y) (x - y) = 0 := by
  rw [areDeSitterLightlike_iff, lorentzForm_sub_self_eq_of_mem_deSitterSpace hx hy]
  constructor <;> intro h <;> linarith

/-- Spacelike separation excludes lightlike separation. -/
theorem AreDeSitterSpacelike.not_lightlike {x y : ℝ × E} (h : AreDeSitterSpacelike x y) :
    ¬ AreDeSitterLightlike x y := fun hl ↦ by
  rw [areDeSitterSpacelike_iff, areDeSitterLightlike_iff.mp hl, abs_one] at h; exact lt_irrefl 1 h

/-- Spacelike separation excludes timelike separation. -/
theorem AreDeSitterSpacelike.not_timelike {x y : ℝ × E} (h : AreDeSitterSpacelike x y) :
    ¬ AreDeSitterTimelike x y := fun ht ↦ lt_asymm h ht

/-- Lightlike separation excludes timelike separation. -/
theorem AreDeSitterLightlike.not_timelike {x y : ℝ × E} (h : AreDeSitterLightlike x y) :
    ¬ AreDeSitterTimelike x y := fun ht ↦ by
  rw [areDeSitterTimelike_iff, areDeSitterLightlike_iff.mp h, abs_one] at ht; exact lt_irrefl 1 ht

/-- **Complete de Sitter causal partition**: every pair `x, y : ℝ × E` is spacelike, lightlike,
antipodal-lightlike (`AreDeSitterLightlike x (-y)`), or timelike separated. -/
theorem deSitter_causal_classification (x y : ℝ × E) :
    AreDeSitterSpacelike x y ∨ AreDeSitterLightlike x y ∨
      AreDeSitterLightlike x (-y) ∨ AreDeSitterTimelike x y := by
  rcases lt_trichotomy |lorentzForm x y| 1 with hlt | heq | hgt
  · exact Or.inl hlt
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp heq with hc1 | hcm1
    · exact Or.inr (Or.inl hc1)
    · exact Or.inr (Or.inr (Or.inl (by rw [areDeSitterLightlike_iff, map_neg, hcm1, neg_neg])))
  · exact Or.inr (Or.inr (Or.inr hgt))

/-- **De Sitter causal trichotomy** away from the antipodal lightcone `lorentzForm x y = -1`. -/
theorem deSitter_causal_trichotomy {x y : ℝ × E} (h : lorentzForm x y ≠ -1) :
    AreDeSitterSpacelike x y ∨ AreDeSitterLightlike x y ∨ AreDeSitterTimelike x y := by
  rcases deSitter_causal_classification x y with hs | hl | hal | ht
  · exact Or.inl hs
  · exact Or.inr (Or.inl hl)
  · rw [areDeSitterLightlike_iff, map_neg] at hal; exact absurd (by linarith) h
  · exact Or.inr (Or.inr ht)

/-- Intrinsic **de Sitter spacelike distance** `arccos (lorentzForm x y)`. -/
@[expose]
noncomputable def deSitterSpacelikeDist (x y : ℝ × E) : ℝ := Real.arccos (lorentzForm x y)

lemma deSitterSpacelikeDist_def (x y : ℝ × E) :
    deSitterSpacelikeDist x y = Real.arccos (lorentzForm x y) := rfl

/-- Symmetry of `deSitterSpacelikeDist`. -/
theorem deSitterSpacelikeDist_comm (x y : ℝ × E) :
    deSitterSpacelikeDist x y = deSitterSpacelikeDist y x := by
  rw [deSitterSpacelikeDist_def, deSitterSpacelikeDist_def, lorentzForm_comm]

/-- Self-distance vanishes on `deSitterSpace E`. -/
@[simp] theorem deSitterSpacelikeDist_self {x : ℝ × E} (hx : x ∈ deSitterSpace E) :
    deSitterSpacelikeDist x x = 0 := by
  rw [deSitterSpacelikeDist_def, mem_deSitterSpace_iff.mp hx, Real.arccos_one]

/-- Spacelike-separated points have strictly positive `deSitterSpacelikeDist`. -/
theorem deSitterSpacelikeDist_pos {x y : ℝ × E} (h : AreDeSitterSpacelike x y) :
    0 < deSitterSpacelikeDist x y := Real.arccos_pos.mpr (abs_lt.mp h).2

/-- Spacelike-separated points have `deSitterSpacelikeDist` strictly less than `π`. -/
theorem deSitterSpacelikeDist_lt_pi {x y : ℝ × E} (h : AreDeSitterSpacelike x y) :
    deSitterSpacelikeDist x y < Real.pi := Real.arccos_lt_pi.mpr (abs_lt.mp h).1

/-- Cosine of `deSitterSpacelikeDist x y` recovers `lorentzForm x y` for `|lorentzForm x y| ≤ 1`. -/
theorem cos_deSitterSpacelikeDist {x y : ℝ × E} (h : |lorentzForm x y| ≤ 1) :
    Real.cos (deSitterSpacelikeDist x y) = lorentzForm x y :=
  Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2

/-- Intrinsic **de Sitter timelike separation** `arcosh |lorentzForm x y|`. -/
@[expose]
noncomputable def deSitterTimelikeDist (x y : ℝ × E) : ℝ := Real.arcosh |lorentzForm x y|

lemma deSitterTimelikeDist_def (x y : ℝ × E) :
    deSitterTimelikeDist x y = Real.arcosh |lorentzForm x y| := rfl

/-- Symmetry of `deSitterTimelikeDist`. -/
theorem deSitterTimelikeDist_comm (x y : ℝ × E) :
    deSitterTimelikeDist x y = deSitterTimelikeDist y x := by
  rw [deSitterTimelikeDist_def, deSitterTimelikeDist_def, lorentzForm_comm]

/-- Hyperbolic cosine of `deSitterTimelikeDist x y` recovers `|lorentzForm x y|` for
`1 ≤ |lorentzForm x y|`. -/
theorem cosh_deSitterTimelikeDist {x y : ℝ × E} (h : 1 ≤ |lorentzForm x y|) :
    Real.cosh (deSitterTimelikeDist x y) = |lorentzForm x y| := Real.cosh_arcosh h

/-- Timelike-separated points have strictly positive `deSitterTimelikeDist`. -/
theorem deSitterTimelikeDist_pos {x y : ℝ × E} (h : AreDeSitterTimelike x y) :
    0 < deSitterTimelikeDist x y := by
  have h1 : (1 : ℝ) < |lorentzForm x y| := h
  have hcosh : Real.cosh 0 < Real.cosh (Real.arcosh |lorentzForm x y|) := by
    rw [Real.cosh_zero, Real.cosh_arcosh h1.le]; exact h1
  have hlt := Real.cosh_lt_cosh.mp hcosh
  rw [abs_zero, abs_of_nonneg (Real.arcosh_nonneg h1.le)] at hlt
  exact hlt

end CausalityAndDist

/-! ### 2. De Sitter right-triangle trigonometry and vertical derivative vanishing -/

section RightTriangle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hypotenuse length `arccos (cos c * cosh a)` of a de Sitter right triangle with spacelike leg
`c` and orthogonal timelike leg `a`. -/
@[expose]
noncomputable def deSitterRightHypotenuse (c a : ℝ) : ℝ :=
  Real.arccos (Real.cos c * Real.cosh a)

lemma deSitterRightHypotenuse_def (c a : ℝ) :
    deSitterRightHypotenuse c a = Real.arccos (Real.cos c * Real.cosh a) := rfl

@[simp] theorem deSitterRightHypotenuse_zero_right {c : ℝ} (hc0 : 0 ≤ c) (hcpi : c ≤ Real.pi) :
    deSitterRightHypotenuse c 0 = c := by
  rw [deSitterRightHypotenuse_def, Real.cosh_zero, mul_one, Real.arccos_cos hc0 hcpi]

/-- Given orthogonal spacelike unit vectors `u, v`, `cos c • u + sin c • v ∈ deSitterSpace E`. -/
theorem deSitterRightLeg_mem_deSitterSpace {u v : ℝ × E}
    (hu : lorentzForm u u = 1) (hv : lorentzForm v v = 1) (huv : lorentzForm u v = 0) (c : ℝ) :
    Real.cos c • u + Real.sin c • v ∈ deSitterSpace E := by
  have hvu : lorentzForm v u = 0 := by rw [lorentzForm_comm, huv]
  rw [mem_deSitterSpace_iff]
  simp only [lorentzForm_add_left, lorentzForm_add_right, lorentzForm_smul_left,
    lorentzForm_smul_right, hu, hv, huv, hvu]
  nlinarith [Real.sin_sq_add_cos_sq c]

/-- Given pairwise Lorentz-orthogonal unit vectors `u, v` (spacelike) and `w` (timelike),
`cosh a • (cos c • u + sin c • v) + sinh a • w ∈ deSitterSpace E`. -/
theorem deSitterRightHypotenusePt_mem_deSitterSpace {u v w : ℝ × E}
    (hu : lorentzForm u u = 1) (hv : lorentzForm v v = 1) (hw : lorentzForm w w = -1)
    (huv : lorentzForm u v = 0) (huw : lorentzForm u w = 0) (hvw : lorentzForm v w = 0)
    (c a : ℝ) :
    Real.cosh a • (Real.cos c • u + Real.sin c • v) + Real.sinh a • w ∈ deSitterSpace E := by
  let B : ℝ × E := Real.cos c • u + Real.sin c • v
  have hBB : lorentzForm B B = 1 :=
    mem_deSitterSpace_iff.mp (deSitterRightLeg_mem_deSitterSpace hu hv huv c)
  have hBw : lorentzForm B w = 0 := by
    simp only [B, lorentzForm_add_left, lorentzForm_smul_left, huw, hvw, mul_zero, add_zero]
  have hwB : lorentzForm w B = 0 := by rw [lorentzForm_comm, hBw]
  rw [mem_deSitterSpace_iff]
  change lorentzForm (Real.cosh a • B + Real.sinh a • w) (Real.cosh a • B + Real.sinh a • w) = 1
  simp only [lorentzForm_add_left, lorentzForm_add_right, lorentzForm_smul_left,
    lorentzForm_smul_right, hBB, hw, hBw, hwB]
  nlinarith [Real.cosh_sq_sub_sinh_sq a]

/-- Lorentz pairing along the spacelike base leg `AB` equals `cos c`. -/
theorem lorentzForm_deSitterRightTriangle_base {u v : ℝ × E}
    (hu : lorentzForm u u = 1) (huv : lorentzForm u v = 0) (c : ℝ) :
    lorentzForm u (Real.cos c • u + Real.sin c • v) = Real.cos c := by
  simp only [lorentzForm_add_right, lorentzForm_smul_right, hu, huv, mul_one, mul_zero, add_zero]

/-- Lorentz pairing along the timelike leg `BC` equals `cosh a`. -/
theorem lorentzForm_deSitterRightTriangle_timelikeLeg {u v w : ℝ × E}
    (hu : lorentzForm u u = 1) (hv : lorentzForm v v = 1)
    (huv : lorentzForm u v = 0) (huw : lorentzForm u w = 0) (hvw : lorentzForm v w = 0)
    (c a : ℝ) :
    lorentzForm (Real.cos c • u + Real.sin c • v)
      (Real.cosh a • (Real.cos c • u + Real.sin c • v) + Real.sinh a • w) = Real.cosh a := by
  let B : ℝ × E := Real.cos c • u + Real.sin c • v
  have hBB : lorentzForm B B = 1 :=
    mem_deSitterSpace_iff.mp (deSitterRightLeg_mem_deSitterSpace hu hv huv c)
  have hBw : lorentzForm B w = 0 := by
    simp only [B, lorentzForm_add_left, lorentzForm_smul_left, huw, hvw, mul_zero, add_zero]
  change lorentzForm B (Real.cosh a • B + Real.sinh a • w) = Real.cosh a
  simp only [lorentzForm_add_right, lorentzForm_smul_right, hBB, hBw, mul_one, mul_zero, add_zero]

/-- **Exact de Sitter right-triangle Lorentzian law**: `lorentzForm A C = cos c * cosh a`. -/
theorem lorentzForm_deSitterRightTriangle_hypotenuse {u v w : ℝ × E}
    (hu : lorentzForm u u = 1) (huv : lorentzForm u v = 0) (huw : lorentzForm u w = 0)
    (c a : ℝ) :
    lorentzForm u (Real.cosh a • (Real.cos c • u + Real.sin c • v) + Real.sinh a • w) =
      Real.cos c * Real.cosh a := by
  simp only [lorentzForm_add_right, lorentzForm_smul_right, hu, huv, huw]; ring

/-- **De Sitter right-triangle law of cosines** (`cos b = cos c * cosh a`) for
`|cos c * cosh a| < 1`. -/
theorem cos_deSitterSpacelikeDist_rightTriangle {u v w : ℝ × E}
    (hu : lorentzForm u u = 1) (huv : lorentzForm u v = 0) (huw : lorentzForm u w = 0)
    {c a : ℝ} (h : |Real.cos c * Real.cosh a| < 1) :
    Real.cos (deSitterSpacelikeDist u
      (Real.cosh a • (Real.cos c • u + Real.sin c • v) + Real.sinh a • w)) =
      Real.cos c * Real.cosh a := by
  rw [cos_deSitterSpacelikeDist, lorentzForm_deSitterRightTriangle_hypotenuse hu huv huw c a]
  rw [lorentzForm_deSitterRightTriangle_hypotenuse hu huv huw c a]; exact h.le

/-- Comprehensive de Sitter right-triangle law bundling membership, leg pairings, right-angle
orthogonality at `B`, and `cos b = cos c * cosh a`. -/
theorem deSitter_right_triangle_law {u v w : ℝ × E}
    (hu : lorentzForm u u = 1) (hv : lorentzForm v v = 1) (hw : lorentzForm w w = -1)
    (huv : lorentzForm u v = 0) (huw : lorentzForm u w = 0) (hvw : lorentzForm v w = 0)
    {c a : ℝ} (hc : c ∈ Set.Ioo 0 Real.pi) :
    let A : ℝ × E := u
    let B : ℝ × E := Real.cos c • u + Real.sin c • v
    let C : ℝ × E := Real.cosh a • B + Real.sinh a • w
    A ∈ deSitterSpace E ∧ B ∈ deSitterSpace E ∧ C ∈ deSitterSpace E ∧
      lorentzForm A B = Real.cos c ∧ deSitterSpacelikeDist A B = c ∧
      lorentzForm B C = Real.cosh a ∧ deSitterTimelikeDist B C = |a| ∧
      lorentzForm (A - lorentzForm A B • B) (C - lorentzForm B C • B) = 0 ∧
      lorentzForm A C = Real.cos c * Real.cosh a ∧
      (|Real.cos c * Real.cosh a| < 1 →
        Real.cos (deSitterSpacelikeDist A C) = Real.cos c * Real.cosh a) := by
  dsimp only
  refine ⟨hu, deSitterRightLeg_mem_deSitterSpace hu hv huv c,
    deSitterRightHypotenusePt_mem_deSitterSpace hu hv hw huv huw hvw c a,
    lorentzForm_deSitterRightTriangle_base hu huv c, ?_,
    lorentzForm_deSitterRightTriangle_timelikeLeg hu hv huv huw hvw c a, ?_, ?_,
    lorentzForm_deSitterRightTriangle_hypotenuse hu huv huw c a,
    fun h ↦ cos_deSitterSpacelikeDist_rightTriangle hu huv huw h⟩
  · rw [deSitterSpacelikeDist_def, lorentzForm_deSitterRightTriangle_base hu huv c,
      Real.arccos_cos hc.1.le hc.2.le]
  · rw [deSitterTimelikeDist_def,
      lorentzForm_deSitterRightTriangle_timelikeLeg hu hv huv huw hvw c a,
      abs_of_pos (Real.cosh_pos a), ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg a)]
  · rw [lorentzForm_deSitterRightTriangle_base hu huv c,
      lorentzForm_deSitterRightTriangle_timelikeLeg hu hv huv huw hvw c a]
    have hvu : lorentzForm v u = 0 := by rw [lorentzForm_comm, huv]
    simp only [lorentzForm_sub_left, lorentzForm_sub_right, lorentzForm_add_left,
      lorentzForm_add_right, lorentzForm_smul_left, lorentzForm_smul_right,
      hu, hv, huv, hvu, huw, hvw]; ring

/-- Exact derivative of `deSitterRightHypotenuse c` wrt `a` whenever `|cos c * cosh a| < 1`. -/
theorem hasDerivAt_deSitterRightHypotenuse {c a : ℝ} (h : |Real.cos c * Real.cosh a| < 1) :
    HasDerivAt (deSitterRightHypotenuse c)
      (-(Real.cos c * Real.sinh a) / Real.sqrt (1 - (Real.cos c * Real.cosh a) ^ 2)) a := by
  have habs := abs_lt.mp h
  have harccos := Real.hasDerivAt_arccos habs.1.ne' habs.2.ne
  have hinner : HasDerivAt (fun t ↦ Real.cos c * Real.cosh t) (Real.cos c * Real.sinh a) a :=
    (Real.hasDerivAt_cosh a).const_mul (Real.cos c)
  refine (harccos.comp a hinner).congr_deriv ?_; ring

/-- **Vertical first-variation vanishing**: for `c ∈ (0, π)`,
`deriv (deSitterRightHypotenuse c) 0 = 0`. -/
@[simp] theorem deriv_deSitterRightHypotenuse_zero {c : ℝ} (hc : c ∈ Set.Ioo 0 Real.pi) :
    deriv (deSitterRightHypotenuse c) 0 = 0 := by
  have hcos : |Real.cos c * Real.cosh 0| < 1 := by
    rw [Real.cosh_zero, mul_one, abs_lt]
    exact ⟨by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hc.1.le le_rfl hc.2,
      by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hc.2.le hc.1⟩
  simpa [Real.sinh_zero] using (hasDerivAt_deSitterRightHypotenuse hcos).deriv

/-- **Unit horizontal derivative**: at `a = 0`, `c ↦ deSitterRightHypotenuse c 0` has derivative
`1` for every `c ∈ (0, π)`. -/
theorem hasDerivAt_deSitterRightHypotenuse_horizontal {c : ℝ} (hc : c ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (fun x ↦ deSitterRightHypotenuse x 0) 1 c := by
  refine (hasDerivAt_id c).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
  exact deSitterRightHypotenuse_zero_right hx.1.le hx.2.le

end RightTriangle

/-! ### 3. Spherical model and Lorentzian polar duality -/

section SphericalAndPolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time-reversal linear involution `(t, v) ↦ (-t, v)` on `ℝ × E`, intertwining the Euclidean
inner product with `lorentzForm`. -/
@[expose]
def minkowskiReflect : (ℝ × E) ≃ₗ[ℝ] (ℝ × E) where
  toFun x := (-x.1, x.2)
  invFun x := (-x.1, x.2)
  left_inv x := Prod.ext (neg_neg x.1) rfl
  right_inv x := Prod.ext (neg_neg x.1) rfl
  map_add' x y := Prod.ext (neg_add x.1 y.1) rfl
  map_smul' c x := Prod.ext (mul_neg c x.1).symm rfl

lemma minkowskiReflect_def (x : ℝ × E) : minkowskiReflect x = (-x.1, x.2) := rfl

@[simp, grind =] theorem minkowskiReflect_apply (x : ℝ × E) :
    minkowskiReflect x = (-x.1, x.2) := rfl

/-- `minkowskiReflect` is an involution. -/
theorem minkowskiReflect_involutive (x : ℝ × E) :
    minkowskiReflect (minkowskiReflect x) = x := minkowskiReflect.left_inv x

/-- `minkowskiReflect` fixes `0`. -/
theorem minkowskiReflect_zero :
    minkowskiReflect (0 : ℝ × E) = 0 := minkowskiReflect.map_zero

/-- `minkowskiReflect` distributes over addition. -/
theorem minkowskiReflect_add (x y : ℝ × E) :
    minkowskiReflect (x + y) = minkowskiReflect x + minkowskiReflect y :=
  minkowskiReflect.map_add x y

/-- `minkowskiReflect` commutes with scalar multiplication. -/
theorem minkowskiReflect_smul (c : ℝ) (x : ℝ × E) :
    minkowskiReflect (c • x) = c • minkowskiReflect x := minkowskiReflect.map_smul c x

/-- `minkowskiReflect` commutes with negation. -/
theorem minkowskiReflect_neg (x : ℝ × E) :
    minkowskiReflect (-x) = -minkowskiReflect x := minkowskiReflect.map_neg x

/-- Pairing `minkowskiReflect x` with `y` yields the Euclidean inner product
`x.1 * y.1 + ⟪x.2, y.2⟫_ℝ`. -/
theorem lorentzForm_minkowskiReflect_left (x y : ℝ × E) :
    lorentzForm (minkowskiReflect x) y = x.1 * y.1 + ⟪x.2, y.2⟫_ℝ := by
  rw [lorentzForm_apply, minkowskiReflect_apply]; ring

/-- On the diagonal, `lorentzForm (minkowskiReflect x) x = x.1 ^ 2 + ‖x.2‖ ^ 2`. -/
theorem lorentzForm_minkowskiReflect_self (x : ℝ × E) :
    lorentzForm (minkowskiReflect x) x = x.1 ^ 2 + ‖x.2‖ ^ 2 := by
  rw [lorentzForm_minkowskiReflect_left, real_inner_self_eq_norm_sq]; ring

/-- Central Euclidean radial projection `(t, v) ↦ (√(t² + ‖v‖²))⁻¹ • (t, v)` onto the unit
sphere in `ℝ × E`. -/
@[expose]
noncomputable def minkowskiToSphere (x : ℝ × E) : ℝ × E :=
  (Real.sqrt (x.1 ^ 2 + ‖x.2‖ ^ 2))⁻¹ • x

lemma minkowskiToSphere_def (x : ℝ × E) :
    minkowskiToSphere x = (Real.sqrt (x.1 ^ 2 + ‖x.2‖ ^ 2))⁻¹ • x := rfl

omit [InnerProductSpace ℝ E] in
private lemma euclideanNormSq_pos_of_ne_zero {x : ℝ × E} (hx : x ≠ 0) :
    0 < x.1 ^ 2 + ‖x.2‖ ^ 2 := by
  by_contra hle
  have h0 : x.1 ^ 2 + ‖x.2‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
  have h1 : x.1 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg ‖x.2‖]) (sq_nonneg _))
  have h2 : x.2 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg x.1]) (sq_nonneg _)))
  exact hx (Prod.ext h1 h2)

/-- `minkowskiToSphere` is invariant under positive scalar multiplication (preserves open rays). -/
theorem minkowskiToSphere_smul_of_pos {c : ℝ} (hc : 0 < c) (x : ℝ × E) :
    minkowskiToSphere (c • x) = minkowskiToSphere x := by
  rw [minkowskiToSphere_def, minkowskiToSphere_def]
  have hsq : (c • x).1 ^ 2 + ‖(c • x).2‖ ^ 2 = c ^ 2 * (x.1 ^ 2 + ‖x.2‖ ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv, smul_smul]
  congr 1; field_simp [hc.ne']

/-- Every nonzero vector maps under `minkowskiToSphere` into the unit sphere
`{u | u.1 ^ 2 + ‖u.2‖ ^ 2 = 1}`. -/
theorem minkowskiToSphere_mem_sphere {x : ℝ × E} (hx : x ≠ 0) :
    (minkowskiToSphere x).1 ^ 2 + ‖(minkowskiToSphere x).2‖ ^ 2 = 1 := by
  have hpos : 0 < x.1 ^ 2 + ‖x.2‖ ^ 2 := euclideanNormSq_pos_of_ne_zero hx
  rw [minkowskiToSphere_def]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  rw [← mul_add, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- `minkowskiToSphere` fixes every point on the Euclidean unit sphere. -/
theorem minkowskiToSphere_of_mem_sphere {u : ℝ × E} (hu : u.1 ^ 2 + ‖u.2‖ ^ 2 = 1) :
    minkowskiToSphere u = u := by
  rw [minkowskiToSphere_def, hu, Real.sqrt_one, inv_one, one_smul]

/-- `minkowskiToSphere` maps `hyperboloid E` into the upper spherical cap
`u.1 ^ 2 + ‖u.2‖ ^ 2 = 1`, `‖u.2‖ < u.1`, `1 / Real.sqrt 2 < u.1`. -/
theorem minkowskiToSphere_mem_hyperboloid_sphere {x : ℝ × E} (hx : x ∈ hyperboloid E) :
    (minkowskiToSphere x).1 ^ 2 + ‖(minkowskiToSphere x).2‖ ^ 2 = 1 ∧
      ‖(minkowskiToSphere x).2‖ < (minkowskiToSphere x).1 ∧
      1 / Real.sqrt 2 < (minkowskiToSphere x).1 := by
  have hx1 : 0 < x.1 := (mem_hyperboloid.mp hx).1
  have hfc : ‖x.2‖ < x.1 := mem_futureCone.mp (hyperboloid_subset_futureCone hx)
  have hne : x ≠ 0 := fun h0 ↦ by rw [h0, Prod.fst_zero] at hx1; exact lt_irrefl 0 hx1
  have hsph := minkowskiToSphere_mem_sphere hne
  have hr_pos : 0 < Real.sqrt (x.1 ^ 2 + ‖x.2‖ ^ 2) :=
    Real.sqrt_pos.mpr (euclideanNormSq_pos_of_ne_zero hne)
  have hlt_norm : ‖(minkowskiToSphere x).2‖ < (minkowskiToSphere x).1 := by
    simp only [minkowskiToSphere_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    exact mul_lt_mul_of_pos_left hfc (inv_pos.mpr hr_pos)
  have h1_pos : 0 < (minkowskiToSphere x).1 := (norm_nonneg _).trans_lt hlt_norm
  have hsq_half : (1 / Real.sqrt 2) ^ 2 < (minkowskiToSphere x).1 ^ 2 := by
    have hnorm_sq := (sq_lt_sq₀ (norm_nonneg _) h1_pos.le).mpr hlt_norm
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]; linarith
  exact ⟨hsph, hlt_norm, (sq_lt_sq₀ (by positivity) h1_pos.le).mp hsq_half⟩

/-- Exact image of `hyperboloid E` under `minkowskiToSphere`: the open upper spherical cap. -/
theorem image_minkowskiToSphere_hyperboloid :
    minkowskiToSphere '' hyperboloid E =
      {u : ℝ × E | u.1 ^ 2 + ‖u.2‖ ^ 2 = 1 ∧ ‖u.2‖ < u.1} := by
  ext u
  refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ ⟨(minkowskiToSphere_mem_hyperboloid_sphere hx).1,
    (minkowskiToSphere_mem_hyperboloid_sphere hx).2.1⟩, ?_⟩
  rintro ⟨hsph, hfc⟩
  have hu_fc : u ∈ futureCone E := mem_futureCone.mpr hfc
  refine ⟨hyperboloidNormalize u, hyperboloidNormalize_mem hu_fc, ?_⟩
  rw [hyperboloidNormalize_def,
    minkowskiToSphere_smul_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (minkowskiNormSq_pos hu_fc))),
    minkowskiToSphere_of_mem_sphere hsph]

/-- `minkowskiToSphere` maps `deSitterSpace E` into the equatorial spherical band
`u.1 ^ 2 + ‖u.2‖ ^ 2 = 1`, `|u.1| < ‖u.2‖`. -/
theorem minkowskiToSphere_mem_deSitter_band {x : ℝ × E} (hx : x ∈ deSitterSpace E) :
    (minkowskiToSphere x).1 ^ 2 + ‖(minkowskiToSphere x).2‖ ^ 2 = 1 ∧
      |(minkowskiToSphere x).1| < ‖(minkowskiToSphere x).2‖ := by
  have hne : x ≠ 0 := ne_zero_of_mem_deSitterSpace hx
  have hr_pos : 0 < Real.sqrt (x.1 ^ 2 + ‖x.2‖ ^ 2) :=
    Real.sqrt_pos.mpr (euclideanNormSq_pos_of_ne_zero hne)
  refine ⟨minkowskiToSphere_mem_sphere hne, ?_⟩
  simp only [minkowskiToSphere_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    abs_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
  exact mul_lt_mul_of_pos_left (norm_snd_gt_abs_fst hx) (inv_pos.mpr hr_pos)

/-- Exact image of `deSitterSpace E` under `minkowskiToSphere`: the open equatorial band. -/
theorem image_minkowskiToSphere_deSitterSpace :
    minkowskiToSphere '' deSitterSpace E =
      {u : ℝ × E | u.1 ^ 2 + ‖u.2‖ ^ 2 = 1 ∧ |u.1| < ‖u.2‖} := by
  ext u
  refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ minkowskiToSphere_mem_deSitter_band hx, ?_⟩
  rintro ⟨hsph, hband⟩
  have hpos : 0 < ‖u.2‖ ^ 2 - u.1 ^ 2 := by
    have hsq := (sq_lt_sq₀ (abs_nonneg u.1) (norm_nonneg u.2)).mpr hband
    rw [sq_abs] at hsq; linarith
  have hs : 0 < Real.sqrt (‖u.2‖ ^ 2 - u.1 ^ 2) := Real.sqrt_pos.mpr hpos
  refine ⟨(Real.sqrt (‖u.2‖ ^ 2 - u.1 ^ 2))⁻¹ • u, ?_, ?_⟩
  · rw [mem_deSitterSpace_iff, lorentzForm_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hs.ne']
    exact (Real.sq_sqrt hpos.le).symm
  · rw [minkowskiToSphere_smul_of_pos (inv_pos.mpr hs), minkowskiToSphere_of_mem_sphere hsph]

/-- `minkowskiToSphere` maps `positiveLightCone E` into the upper spherical horizon
`u.1 = ‖u.2‖ = 1 / Real.sqrt 2`. -/
theorem minkowskiToSphere_mem_upperHorizon {l : ℝ × E} (hl : l ∈ positiveLightCone E) :
    (minkowskiToSphere l).1 = ‖(minkowskiToSphere l).2‖ ∧
      ‖(minkowskiToSphere l).2‖ = 1 / Real.sqrt 2 := by
  have hl1 : 0 < l.1 := time_pos_of_mem_positiveLightCone hl
  have hnorm : ‖l.2‖ = l.1 := norm_snd_eq_fst_of_mem_positiveLightCone hl
  have hrt : Real.sqrt (l.1 ^ 2 + ‖l.2‖ ^ 2) = Real.sqrt 2 * l.1 := by
    rw [show l.1 ^ 2 + ‖l.2‖ ^ 2 = 2 * l.1 ^ 2 by rw [hnorm]; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hl1.le]
  have hr_pos : 0 < Real.sqrt (l.1 ^ 2 + ‖l.2‖ ^ 2) := by
    rw [hrt]; exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hl1
  rw [minkowskiToSphere_def]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs]
  rw [abs_of_pos (inv_pos.mpr hr_pos), hrt, hnorm]
  refine ⟨rfl, ?_⟩
  field_simp [hl1.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

/-- Exact image of `positiveLightCone E` under `minkowskiToSphere`: the upper horizon sphere. -/
theorem image_minkowskiToSphere_positiveLightCone :
    minkowskiToSphere '' positiveLightCone E =
      {u : ℝ × E | u.1 = ‖u.2‖ ∧ ‖u.2‖ = 1 / Real.sqrt 2} := by
  ext u
  refine ⟨fun ⟨_, hl, h⟩ ↦ h ▸ minkowskiToSphere_mem_upperHorizon hl, ?_⟩
  rintro ⟨h1, h2⟩
  have hu1 : 0 < u.1 := by rw [h1, h2]; positivity
  have hmink : minkowskiNormSq u = 0 := by rw [minkowskiNormSq_def, h1, sub_self]
  have hsph : u.1 ^ 2 + ‖u.2‖ ^ 2 = 1 := by
    rw [h1, h2, one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨u, mem_positiveLightCone.mpr ⟨hu1, hmink⟩, minkowskiToSphere_of_mem_sphere hsph⟩

/-- The **Lorentzian polar dual** `{y ∈ ℝ × E | ∀ x ∈ S, lorentzForm x y ≤ 0}` of `S ⊆ ℝ × E`. -/
@[expose]
def lorentzPolar (S : Set (ℝ × E)) : Set (ℝ × E) := {y | ∀ x ∈ S, lorentzForm x y ≤ 0}

lemma lorentzPolar_def (S : Set (ℝ × E)) :
    lorentzPolar S = {y : ℝ × E | ∀ x ∈ S, lorentzForm x y ≤ 0} := rfl

@[grind =] theorem mem_lorentzPolar_iff {S : Set (ℝ × E)} {y : ℝ × E} :
    y ∈ lorentzPolar S ↔ ∀ x ∈ S, lorentzForm x y ≤ 0 := Iff.rfl

/-- Antitonicity of `lorentzPolar` under set inclusion. -/
theorem lorentzPolar_antitone {S T : Set (ℝ × E)} (hST : S ⊆ T) :
    lorentzPolar T ⊆ lorentzPolar S := fun _ hy x hx ↦ hy x (hST hx)

/-- Zero belongs to `lorentzPolar S` for every `S : Set (ℝ × E)`. -/
theorem zero_mem_lorentzPolar (S : Set (ℝ × E)) : (0 : ℝ × E) ∈ lorentzPolar S :=
  fun _ _ ↦ by simp

/-- `lorentzPolar S` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_lorentzPolar {S : Set (ℝ × E)} {y : ℝ × E} {t : ℝ}
    (ht : 0 ≤ t) (hy : y ∈ lorentzPolar S) : t • y ∈ lorentzPolar S := fun x hx ↦ by
  rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos ht (hy x hx)

/-- `lorentzPolar S` is closed under vector addition. -/
theorem add_mem_lorentzPolar {S : Set (ℝ × E)} {y₁ y₂ : ℝ × E}
    (h₁ : y₁ ∈ lorentzPolar S) (h₂ : y₂ ∈ lorentzPolar S) :
    y₁ + y₂ ∈ lorentzPolar S := fun x hx ↦ by
  rw [map_add]; exact add_nonpos (h₁ x hx) (h₂ x hx)

/-- `lorentzPolar S` is closed in `ℝ × E` for every `S`. -/
theorem isClosed_lorentzPolar (S : Set (ℝ × E)) : IsClosed (lorentzPolar S) := by
  rw [show lorentzPolar S = ⋂ x ∈ S, {y : ℝ × E | lorentzForm x y ≤ 0} by ext y; simp
    [mem_lorentzPolar_iff]]
  exact isClosed_biInter fun x _ ↦ isClosed_le (lorentzForm x).continuous continuous_const

/-- `lorentzPolar S` is convex for every `S`. -/
theorem convex_lorentzPolar (S : Set (ℝ × E)) : Convex ℝ (lorentzPolar S) :=
  fun _ hy₁ _ hy₂ _ _ ha hb _ x hx ↦ by
    rw [map_add]
    exact add_nonpos (smul_mem_lorentzPolar ha hy₁ x hx) (smul_mem_lorentzPolar hb hy₂ x hx)

/-- Every set `S ⊆ ℝ × E` is contained in its Lorentzian bipolar `lorentzPolar (lorentzPolar S)`. -/
theorem subset_lorentzPolar_lorentzPolar (S : Set (ℝ × E)) :
    S ⊆ lorentzPolar (lorentzPolar S) :=
  fun x hx y hy ↦ by rw [lorentzForm_comm]; exact hy x hx

/-- Taking the closure of `S` does not change `lorentzPolar S`. -/
@[simp] theorem lorentzPolar_closure (S : Set (ℝ × E)) :
    lorentzPolar (closure S) = lorentzPolar S := by
  refine Set.Subset.antisymm (lorentzPolar_antitone subset_closure) ?_
  intro y hy x hx
  have hsub : S ⊆ {z : ℝ × E | lorentzForm y z ≤ 0} := fun z hz ↦ by
    rw [mem_ofPred_eq, lorentzForm_comm]; exact hy z hz
  have hcl : IsClosed {z : ℝ × E | lorentzForm y z ≤ 0} :=
    isClosed_le (lorentzForm y).continuous continuous_const
  rw [lorentzForm_comm]
  exact closure_minimal hsub hcl hx

/-- Triple Lorentzian polar dual collapses to the single polar dual. -/
@[simp] theorem lorentzPolar_lorentzPolar_lorentzPolar (S : Set (ℝ × E)) :
    lorentzPolar (lorentzPolar (lorentzPolar S)) = lorentzPolar S :=
  Set.Subset.antisymm (lorentzPolar_antitone (subset_lorentzPolar_lorentzPolar S))
    (subset_lorentzPolar_lorentzPolar (lorentzPolar S))

/-- Polar dual correspondence on `hyperboloid E`: `(p : ℝ × E) ∈ lorentzPolar {u}` iff
`p ∈ hyperboloidHalfSpace u`. -/
theorem coe_mem_lorentzPolar_singleton_iff {u : ℝ × E} {p : hyperboloid E} :
    (p : ℝ × E) ∈ lorentzPolar {u} ↔ p ∈ hyperboloidHalfSpace u := by
  rw [mem_lorentzPolar_iff, mem_hyperboloidHalfSpace, lorentzForm_comm]; simp

/-- **Injectivity of oriented half-space polarity on `deSitterSpace E`**: two points
`u, v ∈ deSitterSpace E` define the same `hyperboloidHalfSpace` iff `u = v`. -/
theorem hyperboloidHalfSpace_eq_iff_eq {u v : ℝ × E}
    (hu : u ∈ deSitterSpace E) (hv : v ∈ deSitterSpace E) :
    hyperboloidHalfSpace u = hyperboloidHalfSpace v ↔ u = v := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hfc_iff : ∀ x ∈ futureCone E, lorentzForm x u ≤ 0 ↔ lorentzForm x v ≤ 0 := fun x hx ↦ by
    have hs : 0 < (Real.sqrt (minkowskiNormSq x))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (minkowskiNormSq_pos hx))
    have hnorm := Set.ext_iff.mp heq ⟨hyperboloidNormalize x, hyperboloidNormalize_mem hx⟩
    simp only [mem_hyperboloidHalfSpace, hyperboloidNormalize_def, lorentzForm_smul_left] at hnorm
    exact ⟨fun h ↦ nonpos_of_mul_nonpos_right (hnorm.mp (mul_nonpos_of_nonneg_of_nonpos hs.le h))
        hs,
      fun h ↦ nonpos_of_mul_nonpos_right (hnorm.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le h)) hs⟩
  have hfc_open : IsOpen (futureCone E) := by
    rw [show futureCone E = {x : ℝ × E | ‖x.2‖ < x.1} by ext x; exact mem_futureCone]
    exact isOpen_lt (continuous_norm.comp continuous_snd) continuous_fst
  have h0 : ((1 : ℝ), (0 : E)) ∈ hyperboloid E := by
    rw [mem_hyperboloid, minkowskiNormSq_def]; simp
  let q : hyperboloid E := geodesicProj hu ⟨(1, 0), h0⟩
  have hq_fc : (q : ℝ × E) ∈ futureCone E := hyperboloid_subset_futureCone q.property
  have hqu : lorentzForm (q : ℝ × E) u = 0 :=
    mem_hyperboloidGeodesic.mp (geodesicProj_mem_hyperboloidGeodesic hu _)
  have hsmall : ∀ z : ℝ × E, ∃ ε : ℝ, 0 < ε ∧ (q : ℝ × E) + ε • z ∈ futureCone E := fun z ↦ by
    have hcont : Continuous (fun t : ℝ ↦ (q : ℝ × E) + t • z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hfc_open.preimage hcont) 0 (by simpa using hq_fc)
    refine ⟨δ / 2, half_pos hδ, hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ).le]; linarith
  have hqv : lorentzForm (q : ℝ × E) v = 0 := by
    have hqv_le : lorentzForm (q : ℝ × E) v ≤ 0 := (hfc_iff q hq_fc).mp hqu.le
    by_contra hne
    have hqv_neg : lorentzForm (q : ℝ × E) v < 0 := lt_of_le_of_ne hqv_le hne
    have hcont : Continuous (fun t : ℝ ↦ (q : ℝ × E) + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hopen : IsOpen ({t : ℝ | (q : ℝ × E) + t • u ∈ futureCone E} ∩
        {t : ℝ | lorentzForm ((q : ℝ × E) + t • u) v < 0}) :=
      (hfc_open.preimage hcont).inter (isOpen_lt ((lorentzForm v).continuous.comp hcont |>.congr
        fun t ↦ lorentzForm_comm v _) continuous_const)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp hopen 0 ⟨by simpa using hq_fc, by simpa using hqv_neg⟩
    have ⟨hx_fc, hx_v⟩ := hball (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ).le]; linarith)
    have hx_u := (hfc_iff _ hx_fc).mpr hx_v.le
    rw [lorentzForm_add_left, lorentzForm_smul_left, hqu, mem_deSitterSpace_iff.mp hu] at hx_u
    linarith [half_pos hδ]
  have hker : ∀ z : ℝ × E, lorentzForm z u = 0 → lorentzForm z v = 0 := fun z hzu ↦ by
    have hle : ∀ w : ℝ × E, lorentzForm w u = 0 → lorentzForm w v ≤ 0 := fun w hwu ↦ by
      obtain ⟨ε, hε, hmem⟩ := hsmall w
      have h1 := (hfc_iff _ hmem).mp (by
        rw [lorentzForm_add_left, lorentzForm_smul_left, hqu, hwu]; linarith)
      rw [lorentzForm_add_left, lorentzForm_smul_left, hqv, zero_add] at h1
      exact nonpos_of_mul_nonpos_right h1 hε
    have h1 := hle z hzu
    have h2 := hle (-z) (by rw [lorentzForm_comm, map_neg, lorentzForm_comm, hzu, neg_zero])
    rw [lorentzForm_comm, map_neg, lorentzForm_comm] at h2; linarith
  let c : ℝ := lorentzForm u v
  have hpair : ∀ x : ℝ × E, lorentzForm x (v - c • u) = 0 := fun x ↦ by
    have h0 := hker (x - lorentzForm x u • u) (by
      rw [lorentzForm_sub_left, lorentzForm_smul_left, mem_deSitterSpace_iff.mp hu]; ring)
    rw [lorentzForm_sub_left, lorentzForm_smul_left] at h0
    rw [lorentzForm_sub_right, lorentzForm_smul_right]; dsimp only [c]; linarith
  have hv_col : v = c • u := sub_eq_zero.mp <| by
    have h0 := hpair (minkowskiReflect (v - c • u))
    rw [lorentzForm_minkowskiReflect_self] at h0
    by_contra hne; linarith [euclideanNormSq_pos_of_ne_zero hne]
  have hc_sq : c ^ 2 = 1 := by
    have h1 := mem_deSitterSpace_iff.mp hv
    rw [hv_col, lorentzForm_smul_left, lorentzForm_smul_right, mem_deSitterSpace_iff.mp hu] at h1
    linarith
  rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
  · rw [hv_col, hc1, one_smul]
  · exfalso
    obtain ⟨ε, hε, hmem⟩ := hsmall (-u)
    have h1 : lorentzForm ((q : ℝ × E) + ε • (-u)) u ≤ 0 := by
      rw [lorentzForm_add_left, lorentzForm_smul_left, hqu, lorentzForm_comm (-u) u, map_neg,
        mem_deSitterSpace_iff.mp hu]; linarith
    have h2 := (hfc_iff _ hmem).mp h1
    rw [hv_col, hcm1, neg_one_smul, map_neg, lorentzForm_add_left, lorentzForm_smul_left, hqu,
      lorentzForm_comm (-u) u, map_neg, mem_deSitterSpace_iff.mp hu] at h2; linarith

/-- Self-polarity of `{x : ℝ × E | ‖x.2‖ ≤ x.1}` under `lorentzPolar`. -/
theorem lorentzPolar_closedFutureCone :
    lorentzPolar {x : ℝ × E | ‖x.2‖ ≤ x.1} = {x : ℝ × E | ‖x.2‖ ≤ x.1} := by
  ext y; rw [mem_lorentzPolar_iff]
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
  · have hy1 : 0 ≤ y.1 := by
      have h0 := hy ((1 : ℝ), (0 : E)) (by simp)
      rw [lorentzForm_apply, inner_zero_left, one_mul, zero_sub] at h0; linarith
    by_cases hy2 : y.2 = 0
    · simpa [hy2] using hy1
    · have hnorm_pos : 0 < ‖y.2‖ := norm_pos_iff.mpr hy2
      have hunit := hy ((1 : ℝ), ‖y.2‖⁻¹ • y.2) (by
        simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne'])
      rw [lorentzForm_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, one_mul,
        show ‖y.2‖⁻¹ * ‖y.2‖ ^ 2 = ‖y.2‖ by field_simp [hnorm_pos.ne']] at hunit
      exact le_of_sub_nonpos hunit
  · have hcs := real_inner_le_norm x.2 y.2
    have hmul := mul_le_mul hx hy (norm_nonneg y.2) ((norm_nonneg x.2).trans hx)
    rw [lorentzForm_apply]; linarith

/-- **Lorentzian Bipolar Theorem**: for any closed convex cone `C ⊆ ℝ × E`,
`lorentzPolar (lorentzPolar C) = C`. -/
theorem lorentzPolar_lorentzPolar_eq [CompleteSpace E] {C : Set (ℝ × E)}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (hzero : (0 : ℝ × E) ∈ C)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C) : lorentzPolar (lorentzPolar C) = C := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (subset_lorentzPolar_lorentzPolar C)
  by_contra hzC
  obtain ⟨f, u, hfC, hfz⟩ := geometric_hahn_banach_closed_point hconv hclosed hzC
  have hu_pos : 0 < u := by simpa using hfC 0 hzero
  have hf_nonpos : ∀ x ∈ C, f x ≤ 0 := fun x hx ↦ by
    by_contra hx_pos; push Not at hx_pos
    have hlt := hfC ((u / f x) • x) (hcone (u / f x) (div_nonneg hu_pos.le hx_pos.le) x hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx_pos.ne'] at hlt; exact lt_irrefl u hlt
  let fSpace : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let w₂ : E := (InnerProductSpace.toDual ℝ E).symm fSpace
  let y : ℝ × E := (-f (1, 0), w₂)
  have hy_pair : ∀ x : ℝ × E, lorentzForm x y = f x := fun x ↦ by
    have hf_decomp : f x = x.1 * f (1, 0) + fSpace x.2 := by
      conv_lhs => rw [show x = x.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), x.2) by ext <;> simp]
      rw [map_add, map_smul, smul_eq_mul]; rfl
    have hw₂ : ⟪w₂, x.2⟫_ℝ = fSpace x.2 :=
      InnerProductSpace.toDual_symm_apply (y := fSpace) (x := x.2)
    rw [lorentzForm_apply, real_inner_comm, hw₂, hf_decomp]; ring
  have hzy_le : lorentzForm y z ≤ 0 := hz y fun x hx ↦ by rw [hy_pair x]; exact hf_nonpos x hx
  rw [lorentzForm_comm, hy_pair z] at hzy_le; linarith

end SphericalAndPolar


/-! ### 4. General $C^1$ closed-cell pasting lemma -/

section ClosedCoverCalculus

variable {ι F G : Type*} [Finite ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **First-order closed-cell pasting lemma**: if `U` is open in a real normed space `F`,
`E : ι → Set F` is a finite family of closed sets covering `U`, `f` agrees with `g i` on
`E i ∩ U`, and every active branch `g i` (`x ∈ E i`) has Fréchet derivative `L` at `x ∈ U`, then
`f` has Fréchet derivative `L` at `x`. -/
theorem hasFDerivAt_of_finite_closed_cover
    {U : Set F} (hU : IsOpen U) {E : ι → Set F} (hE : ∀ i, IsClosed (E i))
    (hcover : U ⊆ ⋃ i, E i) {f : F → G} {g : ι → F → G}
    (hfg : ∀ i, Set.EqOn f (g i) (E i ∩ U))
    {L : F →L[ℝ] G} {x : F} (hx : x ∈ U)
    (hg : ∀ i, x ∈ E i → HasFDerivAt (g i) L x) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let S₁ : Set ι := {i | x ∈ E i}
  let S₂ : Set ι := {i | x ∉ E i}
  have hV : (U ∩ ⋂ j ∈ S₂, (E j)ᶜ) ∈ 𝓝 x :=
    Filter.inter_mem (hU.mem_nhds hx)
      ((Filter.biInter_mem (Set.toFinite S₂)).mpr fun j hj ↦ (hE j).isOpen_compl.mem_nhds hj)
  have hW : (⋂ i ∈ S₁, {y : F | ‖g i y - g i x - L (y - x)‖ ≤ c * ‖y - x‖}) ∈ 𝓝 x :=
    (Filter.biInter_mem (Set.toFinite S₁)).mpr fun i hi ↦
      Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (hg i hi)) hc
  filter_upwards [Filter.inter_mem hV hW] with y ⟨⟨hyU, hyS₂⟩, hyS₁⟩
  obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp (hcover hyU)
  have hxi : x ∈ E i := by by_contra hni; exact (Set.mem_iInter₂.mp hyS₂ i hni) hyi
  rw [hfg i ⟨hyi, hyU⟩, hfg i ⟨hxi, hx⟩]
  exact Set.mem_iInter₂.mp hyS₁ i hxi

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
private lemma continuousOn_of_finite_closed_cover
    {U : Set F} (hU : IsOpen U) {E : ι → Set F} (hE : ∀ i, IsClosed (E i))
    (hcover : U ⊆ ⋃ i, E i) {L : F → G} (hL : ∀ i, ContinuousOn L (E i ∩ U)) :
    ContinuousOn L U := fun x hx ↦ ContinuousAt.continuousWithinAt <| by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let S₁ : Set ι := {i | x ∈ E i}
  let S₂ : Set ι := {i | x ∉ E i}
  have hV : (U ∩ ⋂ j ∈ S₂, (E j)ᶜ) ∈ 𝓝 x :=
    Filter.inter_mem (hU.mem_nhds hx)
      ((Filter.biInter_mem (Set.toFinite S₂)).mpr fun j hj ↦ (hE j).isOpen_compl.mem_nhds hj)
  have hW : (⋂ i ∈ S₁, {y : F | y ∈ E i ∩ U → dist (L y) (L x) < ε}) ∈ 𝓝 x :=
    (Filter.biInter_mem (Set.toFinite S₁)).mpr fun i hi ↦
      eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (hL i x ⟨hi, hx⟩) ε hε)
  filter_upwards [Filter.inter_mem hV hW] with y ⟨⟨hyU, hyS₂⟩, hyS₁⟩
  obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp (hcover hyU)
  have hxi : x ∈ E i := by by_contra hni; exact (Set.mem_iInter₂.mp hyS₂ i hni) hyi
  exact Set.mem_iInter₂.mp hyS₁ i hxi ⟨hyi, hyU⟩

/-- **$C^1$ closed-cell pasting with a prescribed continuous derivative field**. -/
theorem contDiffOn_one_of_finite_closed_cover_of_hasFDerivAt
    {U : Set F} (hU : IsOpen U) {E : ι → Set F} (hE : ∀ i, IsClosed (E i))
    (hcover : U ⊆ ⋃ i, E i) {f : F → G} {g : ι → F → G}
    (hfg : ∀ i, Set.EqOn f (g i) (E i ∩ U))
    {L : F → F →L[ℝ] G} (hL : ContinuousOn L U)
    (hg : ∀ i, ∀ x ∈ E i ∩ U, HasFDerivAt (g i) (L x) x) :
    ContDiffOn ℝ 1 f U := by
  have hf_has : ∀ x ∈ U, HasFDerivAt f (L x) x := fun x hx ↦
    hasFDerivAt_of_finite_closed_cover hU hE hcover hfg hx fun i hi ↦ hg i x ⟨hi, hx⟩
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (hf_has x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact (contDiffOn_zero (𝕜 := ℝ)).mpr (hL.congr fun x hx ↦ (hf_has x hx).fderiv)

/-- **$C^1$ closed-cell pasting lemma**: if `U` is open and covered by finitely many closed sets
`E i`, each `g i` is `C^1` on `U`, `f` agrees with `g i` on `E i ∩ U`, and adjacent branches have
matching Fréchet derivatives on every overlap `E i ∩ E j ∩ U`, then `f` is `C^1` on `U`. -/
theorem contDiffOn_one_of_finite_closed_cover
    {U : Set F} (hU : IsOpen U) {E : ι → Set F} (hE : ∀ i, IsClosed (E i))
    (hcover : U ⊆ ⋃ i, E i) {f : F → G} {g : ι → F → G}
    (hfg : ∀ i, Set.EqOn f (g i) (E i ∩ U))
    (hg : ∀ i, ContDiffOn ℝ 1 (g i) U)
    (hcompat : ∀ i j, ∀ x ∈ E i ∩ E j ∩ U, fderiv ℝ (g i) x = fderiv ℝ (g j) x) :
    ContDiffOn ℝ 1 f U := by
  have hg_has : ∀ i, ∀ x ∈ U, HasFDerivAt (g i) (fderiv ℝ (g i) x) x := fun i x hx ↦
    ((hg i).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hf_eq : ∀ i, ∀ x ∈ E i ∩ U, HasFDerivAt f (fderiv ℝ (g i) x) x := fun i x hx ↦
    hasFDerivAt_of_finite_closed_cover hU hE hcover hfg hx.2 fun j hj ↦ by
      have h1 := hg_has j x hx.2
      rwa [hcompat j i x ⟨⟨hj, hx.1⟩, hx.2⟩] at h1
  have hf_has : ∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x := fun x hx ↦ by
    obtain ⟨i₀, hxi₀⟩ := Set.mem_iUnion.mp (hcover hx)
    have hfx := hf_eq i₀ x ⟨hxi₀, hx⟩
    rwa [hfx.fderiv]
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (hf_has x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine (contDiffOn_zero (𝕜 := ℝ)).mpr
    (continuousOn_of_finite_closed_cover hU hE hcover fun i ↦ ?_)
  have hgi : ContDiffOn ℝ ((0 : ℕ) + 1) (g i) U := hg i
  have hcont_g : ContinuousOn (fderiv ℝ (g i)) U :=
    (contDiffOn_zero (𝕜 := ℝ)).mp ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp hgi).2.2
  exact (hcont_g.mono Set.inter_subset_right).congr fun x hx ↦ (hf_eq i x hx).fderiv

end ClosedCoverCalculus

/-! ### 5. Concrete positive and negative witnesses on `EuclideanSpace ℝ (Fin 3)` -/


section WitnessesFin3

private lemma lorentzForm_fin3 (x y : ℝ × EuclideanSpace ℝ (Fin 3)) :
    lorentzForm x y = x.2 0 * y.2 0 + x.2 1 * y.2 1 + x.2 2 * y.2 2 - x.1 * y.1 := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm, add_assoc]

/-- Positive non-vacuity witness for `deSitterSpace (EuclideanSpace ℝ (Fin 3))`. -/
theorem exists_mem_deSitterSpace_fin3 :
    ∃ x : ℝ × EuclideanSpace ℝ (Fin 3), x ∈ deSitterSpace (EuclideanSpace ℝ (Fin 3)) :=
  ⟨(0, WithLp.toLp 2 ![1, 0, 0]), by rw [mem_deSitterSpace_iff, lorentzForm_fin3]; norm_num⟩

/-- Negative non-tautology witness for `deSitterSpace (EuclideanSpace ℝ (Fin 3))`. -/
theorem exists_notMem_deSitterSpace_fin3 :
    ∃ x : ℝ × EuclideanSpace ℝ (Fin 3), x ∉ deSitterSpace (EuclideanSpace ℝ (Fin 3)) :=
  ⟨(1, WithLp.toLp 2 ![0, 0, 0]), by rw [mem_deSitterSpace_iff, lorentzForm_fin3]; norm_num⟩

/-- Explicit witness of a spacelike-separated pair in `deSitterSpace (EuclideanSpace ℝ (Fin 3))`. -/
theorem exists_areDeSitterSpacelike_fin3 :
    ∃ x y : ℝ × EuclideanSpace ℝ (Fin 3), x ∈ deSitterSpace (EuclideanSpace ℝ (Fin 3)) ∧
      y ∈ deSitterSpace (EuclideanSpace ℝ (Fin 3)) ∧
      AreDeSitterSpacelike x y ∧ deSitterSpacelikeDist x y = Real.pi / 2 :=
  ⟨(0, WithLp.toLp 2 ![1, 0, 0]), (0, WithLp.toLp 2 ![0, 1, 0]),
    by rw [mem_deSitterSpace_iff, lorentzForm_fin3]; norm_num,
    by rw [mem_deSitterSpace_iff, lorentzForm_fin3]; norm_num,
    by rw [areDeSitterSpacelike_iff, lorentzForm_fin3]; norm_num,
    by rw [deSitterSpacelikeDist_def, lorentzForm_fin3]; simp⟩

/-- Explicit witness of a distinct lightlike-separated pair in `deSitterSpace`. -/
theorem exists_areDeSitterLightlike_fin3 :
    ∃ x y : ℝ × EuclideanSpace ℝ (Fin 3), x ∈ deSitterSpace (EuclideanSpace ℝ (Fin 3)) ∧
      y ∈ deSitterSpace (EuclideanSpace ℝ (Fin 3)) ∧ x ≠ y ∧ AreDeSitterLightlike x y :=
  ⟨(0, WithLp.toLp 2 ![1, 0, 0]), (1, WithLp.toLp 2 ![1, 1, 0]),
    by rw [mem_deSitterSpace_iff, lorentzForm_fin3]; norm_num,
    by rw [mem_deSitterSpace_iff, lorentzForm_fin3]; norm_num,
    fun h ↦ by have h1 := congrArg Prod.fst h; norm_num at h1,
    by rw [areDeSitterLightlike_iff, lorentzForm_fin3]; norm_num⟩

/-- Explicit witness of a timelike-separated pair in `deSitterSpace (EuclideanSpace ℝ (Fin 3))`. -/
theorem exists_areDeSitterTimelike_fin3 :
    ∃ x y : ℝ × EuclideanSpace ℝ (Fin 3), x ∈ deSitterSpace (EuclideanSpace ℝ (Fin 3)) ∧
      y ∈ deSitterSpace (EuclideanSpace ℝ (Fin 3)) ∧ AreDeSitterTimelike x y :=
  ⟨(0, WithLp.toLp 2 ![1, 0, 0]), (3 / 4, WithLp.toLp 2 ![5 / 4, 0, 0]),
    by rw [mem_deSitterSpace_iff, lorentzForm_fin3]; norm_num,
    by rw [mem_deSitterSpace_iff, lorentzForm_fin3]; norm_num,
    by rw [areDeSitterTimelike_iff, lorentzForm_fin3]; norm_num⟩

/-- Explicit 3D de Sitter right-triangle witness realizing `cos b = cos c * cosh a` with
`c = π / 3`, `a = log 2`, and `cos b = 5 / 8`. -/
theorem exists_deSitterRightTriangle_fin3 :
    ∃ A B C : ℝ × EuclideanSpace ℝ (Fin 3),
      A ∈ deSitterSpace (EuclideanSpace ℝ (Fin 3)) ∧
      B ∈ deSitterSpace (EuclideanSpace ℝ (Fin 3)) ∧
      C ∈ deSitterSpace (EuclideanSpace ℝ (Fin 3)) ∧
      AreDeSitterSpacelike A B ∧ deSitterSpacelikeDist A B = Real.pi / 3 ∧
      AreDeSitterTimelike B C ∧ deSitterTimelikeDist B C = Real.log 2 ∧
      AreDeSitterSpacelike A C ∧
      Real.cos (deSitterSpacelikeDist A C) =
        Real.cos (Real.pi / 3) * Real.cosh (Real.log 2) ∧
      Real.cos (deSitterSpacelikeDist A C) = 5 / 8 := by
  let u : ℝ × EuclideanSpace ℝ (Fin 3) := (0, WithLp.toLp 2 ![1, 0, 0])
  let v : ℝ × EuclideanSpace ℝ (Fin 3) := (0, WithLp.toLp 2 ![0, 1, 0])
  let w : ℝ × EuclideanSpace ℝ (Fin 3) := (1, WithLp.toLp 2 ![0, 0, 0])
  have hu : lorentzForm u u = 1 := by rw [lorentzForm_fin3]; dsimp only [u]; norm_num
  have hv : lorentzForm v v = 1 := by rw [lorentzForm_fin3]; dsimp only [v]; norm_num
  have hw : lorentzForm w w = -1 := by rw [lorentzForm_fin3]; dsimp only [w]; norm_num
  have huv : lorentzForm u v = 0 := by rw [lorentzForm_fin3]; dsimp only [u, v]; norm_num
  have huw : lorentzForm u w = 0 := by rw [lorentzForm_fin3]; dsimp only [u, w]; norm_num
  have hvw : lorentzForm v w = 0 := by rw [lorentzForm_fin3]; dsimp only [v, w]; norm_num
  let c : ℝ := Real.pi / 3; let a : ℝ := Real.log 2
  have hc : c ∈ Set.Ioo 0 Real.pi :=
    ⟨div_pos Real.pi_pos (by norm_num), div_lt_self Real.pi_pos (by norm_num)⟩
  have hlaw := deSitter_right_triangle_law hu hv hw huv huw hvw (a := a) hc
  have hcos_c : Real.cos c = 1 / 2 := Real.cos_pi_div_three
  have hcosh_a : Real.cosh a = 5 / 4 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hprod : Real.cos c * Real.cosh a = 5 / 8 := by rw [hcos_c, hcosh_a]; norm_num
  have habs_lt : |Real.cos c * Real.cosh a| < 1 := by rw [hprod]; norm_num
  refine ⟨u, Real.cos c • u + Real.sin c • v,
    Real.cosh a • (Real.cos c • u + Real.sin c • v) + Real.sinh a • w,
    hlaw.1, hlaw.2.1, hlaw.2.2.1, ?_, hlaw.2.2.2.2.1, ?_, ?_, ?_,
    hlaw.2.2.2.2.2.2.2.2.2 habs_lt, ?_⟩
  · rw [areDeSitterSpacelike_iff, hlaw.2.2.2.1, hcos_c]; norm_num
  · rw [areDeSitterTimelike_iff, hlaw.2.2.2.2.2.1, hcosh_a]; norm_num
  · rw [hlaw.2.2.2.2.2.2.1, abs_of_pos (Real.log_pos (by norm_num))]
  · rw [areDeSitterSpacelike_iff, hlaw.2.2.2.2.2.2.2.2.1]; exact habs_lt
  · rw [hlaw.2.2.2.2.2.2.2.2.2 habs_lt, hprod]

/-- Sharpness witness for closedness in the Lorentzian bipolar theorem on
`ℝ × EuclideanSpace ℝ (Fin 3)`: `C = {x | 0 < x.1} ∪ {0}` is a non-closed convex cone containing
`0` with `lorentzPolar (lorentzPolar C) ≠ C`. -/
theorem exists_nonClosedCone_lorentzPolar_bipolar_ne_fin3 :
    ∃ C : Set (ℝ × EuclideanSpace ℝ (Fin 3)), Convex ℝ C ∧ (0 : ℝ × EuclideanSpace ℝ (Fin 3)) ∈ C ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C) ∧ ¬ IsClosed C ∧
      lorentzPolar (lorentzPolar C) ≠ C := by
  let C : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := {x | 0 < x.1} ∪ {0}
  have hzero : (0 : ℝ × EuclideanSpace ℝ (Fin 3)) ∈ C := Or.inr rfl
  have hcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C := by
    rintro t ht x (hx | rfl)
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · exact Or.inr (zero_smul ℝ x)
      · exact Or.inl (mul_pos htpos hx)
    · exact Or.inr (smul_zero t)
  have hconv : Convex ℝ C := fun x hx y hy a b ha hb hab ↦ by
    rcases eq_or_lt_of_le ha with rfl | hapos
    · simpa [show b = 1 by linarith] using hy
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · simpa [show a = 1 by linarith] using hx
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact Or.inl (add_pos (mul_pos hapos hx) (mul_pos hbpos hy))
    · exact Or.inl (by change 0 < a * x.1 + b * 0; rw [mul_zero, add_zero]; exact mul_pos hapos hx)
    · exact Or.inl (by change 0 < a * 0 + b * y.1; rw [mul_zero, zero_add]; exact mul_pos hbpos hy)
    · exact Or.inr (by simp)
  let z : ℝ × EuclideanSpace ℝ (Fin 3) := (0, WithLp.toLp 2 ![1, 0, 0])
  have hz_notMem : z ∉ C := by
    rintro (hz1 | hz0)
    · exact lt_irrefl (0 : ℝ) hz1
    · have h0 := congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) ↦ w.2 0) hz0; simp [z] at h0
  have hz_bipolar : z ∈ lorentzPolar (lorentzPolar C) := fun y hy ↦ by
    have hy2 : y.2 = 0 := by
      by_contra hne2
      have hnorm : 0 < ‖y.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne2)
      let t : ℝ := (y.1 + 1) / ‖y.2‖ ^ 2
      have hle := hy ((1 : ℝ), t • y.2) (Or.inl (by change (0 : ℝ) < 1; norm_num))
      rw [lorentzForm_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, one_mul] at hle
      have hcalc : t * ‖y.2‖ ^ 2 = y.1 + 1 := div_mul_cancel₀ _ hnorm.ne'
      linarith
    rw [lorentzForm_apply, hy2, inner_zero_left, zero_sub]; simp [z]
  have hne : lorentzPolar (lorentzPolar C) ≠ C := fun heq ↦ hz_notMem (heq ▸ hz_bipolar)
  exact ⟨C, hconv, hzero, hcone,
    fun hcl ↦ hne (lorentzPolar_lorentzPolar_eq hcl hconv hzero hcone), hne⟩

end WitnessesFin3

end PaperLib.Geometry.Hyperboloid
