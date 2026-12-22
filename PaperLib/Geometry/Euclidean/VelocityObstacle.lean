module

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Velocity-Obstacle Separation and Disjunctive Linearization

Reusable Euclidean geometry infrastructure for planar uniform linear separation
`‖p₀ + t • v‖ ≥ d` on `EuclideanSpace ℝ (Fin 2)` building on `EuclideanGeometry.planarCross`
from `PaperLib.Geometry.Euclidean.AnnulusTrilateration`:
* closest-approach time `tMin`, squared-distance excess polynomial `sepExcessPoly` and its
  exact derivative characterization, and homogeneous quadratic separation form `sepQuadForm`;
* exact tangent-normal factorization, lower/upper tangent-line coefficients, bisecting line
  identity, and binary disjunctive half-plane linearization (`IsDisjunctivelySeparated`);
* non-vacuity and hypothesis-sharpness witnesses (`witnessLateralBypass`,
  `witnessDivergingSeparated`).

Coordinate-isolated root-line factorizations and finite-horizon separation up to the conflict
entry time are developed in `PaperLib.Geometry.Euclidean.ConflictEntryTime`.

## Main declarations

* `EuclideanGeometry.mkVec2`, `EuclideanGeometry.sepExcessPoly`, `EuclideanGeometry.tMin`,
  `EuclideanGeometry.sepQuadForm`, `EuclideanGeometry.IsSeparatedOn`,
  `EuclideanGeometry.IsUniformlySeparated`: Cartesian constructor, separation functionals, and
  separation predicates.
* `EuclideanGeometry.hasDerivAt_sepExcessPoly`, `EuclideanGeometry.deriv_sepExcessPoly`,
  `EuclideanGeometry.deriv_sepExcessPoly_eq_zero_iff`,
  `EuclideanGeometry.norm_sq_mul_sepExcessPoly_eq`,
  `EuclideanGeometry.norm_sq_mul_sepExcessPoly_tMin`,
  `EuclideanGeometry.sepQuadForm_discriminant_x`,
  `EuclideanGeometry.sepQuadForm_discriminant_y`,
  `EuclideanGeometry.isUniformlySeparated_iff_sepQuadForm_or_inner`,
  `EuclideanGeometry.isUniformlySeparated_iff_sepQuadForm_or_tMin`: differential, algebraic,
  and disjunctive separation criteria.
* `EuclideanGeometry.sepHalfWidth`, `EuclideanGeometry.tangentNormalPos`,
  `EuclideanGeometry.tangentNormalNeg`, `EuclideanGeometry.gammaLower`,
  `EuclideanGeometry.phiLower`, `EuclideanGeometry.gammaUpper`, `EuclideanGeometry.phiUpper`,
  `EuclideanGeometry.inner_tangentNormalNeg_sub_pos`,
  `EuclideanGeometry.openConflictCone`, `EuclideanGeometry.closedConflictCone`,
  `EuclideanGeometry.IsDisjunctivelySeparated`,
  `EuclideanGeometry.inner_tangentNormalPos_mul_neg`,
  `EuclideanGeometry.isUniformlySeparated_iff_not_mem_openConflictCone`,
  `EuclideanGeometry.isUniformlySeparated_iff_exists_disjunctive`: canonical tangent normals,
  line coefficients, conflict cones, and disjunctive half-plane equivalence.
* `EuclideanGeometry.witnessLateralBypass`,
  `EuclideanGeometry.witnessDivergingSeparated`: non-vacuity and hypothesis-sharpness witnesses.

## References

* Fernando H. C. Dias, David Rey, *Aircraft Conflict Resolution with Trajectory Recovery Using
  Mixed-Integer Programming*, arXiv:2203.11990 (2022) (source licensed under CC0 1.0).
-/

public section

open scoped InnerProductSpace

namespace EuclideanGeometry

/-! ### Cartesian planar constructor and coordinate helpers -/

private lemma fin2_inner (p v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p v = p 0 * v 0 + p 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner]
  ring

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from Cartesian coordinates `(x, y)`. -/
noncomputable def mkVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `EuclideanGeometry.mkVec2`. -/
theorem mkVec2_def (x y : ℝ) : mkVec2 x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp, grind =]
theorem mkVec2_apply_zero (x y : ℝ) : mkVec2 x y 0 = x := by
  simp [mkVec2_def]

@[simp, grind =]
theorem mkVec2_apply_one (x y : ℝ) : mkVec2 x y 1 = y := by
  simp [mkVec2_def]

/-- Squared Euclidean norm of `mkVec2 x y`. -/
theorem norm_sq_mkVec2 (x y : ℝ) : ‖mkVec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [fin2_norm_sq, mkVec2_apply_zero, mkVec2_apply_one]

@[simp, grind =]
theorem inner_mkVec2 (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (mkVec2 x₁ y₁) (mkVec2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [fin2_inner, mkVec2_apply_zero, mkVec2_apply_one, mkVec2_apply_zero, mkVec2_apply_one]

@[simp, grind =]
theorem planarCross_mkVec2 (x₁ y₁ x₂ y₂ : ℝ) :
    planarCross (mkVec2 x₁ y₁) (mkVec2 x₂ y₂) = x₁ * y₂ - y₁ * x₂ := by
  rw [planarCross_def, mkVec2_apply_zero, mkVec2_apply_one, mkVec2_apply_zero, mkVec2_apply_one]

/-! ### Uniform linear separation and quadratic functionals -/

/-- Squared-distance excess polynomial `f(t) = ‖p₀ + t • v‖² - d²` for uniform linear motion. -/
noncomputable def sepExcessPoly (p₀ v : EuclideanSpace ℝ (Fin 2)) (d t : ℝ) : ℝ :=
  ‖p₀ + t • v‖ ^ 2 - d ^ 2

/-- Definitional unfolding of `EuclideanGeometry.sepExcessPoly`. -/
theorem sepExcessPoly_def (p₀ v : EuclideanSpace ℝ (Fin 2)) (d t : ℝ) :
    sepExcessPoly p₀ v d t = ‖p₀ + t • v‖ ^ 2 - d ^ 2 := by rfl

@[simp, grind =]
theorem sepExcessPoly_zero (p₀ v : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    sepExcessPoly p₀ v d 0 = ‖p₀‖ ^ 2 - d ^ 2 := by
  simp [sepExcessPoly_def]

/-- Quadratic polynomial expansion of `sepExcessPoly` in `t`. -/
theorem sepExcessPoly_eq_quadratic (p₀ v : EuclideanSpace ℝ (Fin 2)) (d t : ℝ) :
    sepExcessPoly p₀ v d t = ‖v‖ ^ 2 * t ^ 2 + 2 * inner ℝ p₀ v * t + (‖p₀‖ ^ 2 - d ^ 2) := by
  simp only [sepExcessPoly_def, fin2_norm_sq, fin2_inner, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Time of closest approach `t_min(p₀, v) = -⟨p₀, v⟩ / ‖v‖²` (totalized to `0` at `v = 0`). -/
noncomputable def tMin (p₀ v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(inner ℝ p₀ v) / ‖v‖ ^ 2

/-- Definitional unfolding of `EuclideanGeometry.tMin`. -/
theorem tMin_def (p₀ v : EuclideanSpace ℝ (Fin 2)) :
    tMin p₀ v = -(inner ℝ p₀ v) / ‖v‖ ^ 2 := by rfl

@[simp, grind =]
theorem tMin_zero_right (p₀ : EuclideanSpace ℝ (Fin 2)) : tMin p₀ 0 = 0 := by
  simp [tMin_def]

/-- For nonzero relative velocity `v`, `tMin p₀ v ≤ 0` holds iff `0 ≤ ⟨p₀, v⟩`. -/
theorem tMin_le_zero_iff {p₀ v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    tMin p₀ v ≤ 0 ↔ 0 ≤ inner ℝ p₀ v := by
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  rw [tMin_def, div_le_iff₀ hv2, zero_mul, neg_nonpos]

/-- For nonzero relative velocity `v`, `0 < tMin p₀ v` holds iff `⟨p₀, v⟩ < 0`. -/
theorem tMin_pos_iff {p₀ v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < tMin p₀ v ↔ inner ℝ p₀ v < 0 := by
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  rw [tMin_def, lt_div_iff₀ hv2, zero_mul, neg_pos]

/-- Exact scalar derivative `2 ‖v‖² t + 2 ⟨p₀, v⟩` of `sepExcessPoly p₀ v d` at `t`. -/
theorem hasDerivAt_sepExcessPoly (p₀ v : EuclideanSpace ℝ (Fin 2)) (d t : ℝ) :
    HasDerivAt (sepExcessPoly p₀ v d) (2 * ‖v‖ ^ 2 * t + 2 * inner ℝ p₀ v) t := by
  have hfun : sepExcessPoly p₀ v d =
      fun s ↦ ‖v‖ ^ 2 * (s * s) + 2 * inner ℝ p₀ v * s + (‖p₀‖ ^ 2 - d ^ 2) := by
    ext s
    rw [sepExcessPoly_eq_quadratic]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ ‖v‖ ^ 2 * (s * s))
      (‖v‖ ^ 2 * (1 * t + t * 1)) t :=
    ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (‖v‖ ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * inner ℝ p₀ v * s) (2 * inner ℝ p₀ v * 1) t :=
    (hasDerivAt_id' t).const_mul (2 * inner ℝ p₀ v)
  have h3 : HasDerivAt (fun _ : ℝ ↦ ‖p₀‖ ^ 2 - d ^ 2) 0 t :=
    hasDerivAt_const t (‖p₀‖ ^ 2 - d ^ 2)
  exact ((h1.add h2).add h3).congr_deriv (by ring)

/-- Derivative formula `deriv (sepExcessPoly p₀ v d) t = 2 ‖v‖² t + 2 ⟨p₀, v⟩`. -/
theorem deriv_sepExcessPoly (p₀ v : EuclideanSpace ℝ (Fin 2)) (d t : ℝ) :
    deriv (sepExcessPoly p₀ v d) t = 2 * ‖v‖ ^ 2 * t + 2 * inner ℝ p₀ v :=
  (hasDerivAt_sepExcessPoly p₀ v d t).deriv

/-- For `v ≠ 0`, `tMin p₀ v` is the unique critical point of `sepExcessPoly p₀ v d`. -/
theorem deriv_sepExcessPoly_eq_zero_iff {p₀ v : EuclideanSpace ℝ (Fin 2)} (d t : ℝ)
    (hv : v ≠ 0) :
    deriv (sepExcessPoly p₀ v d) t = 0 ↔ t = tMin p₀ v := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hv))
  rw [deriv_sepExcessPoly, tMin_def]
  constructor
  · intro h
    apply eq_div_of_mul_eq hv2
    linarith
  · rintro rfl
    field_simp [hv2]
    ring

/-- Homogeneous quadratic separation functional `g_{p₀, d}(v) = (p₀ × v)² - d² ‖v‖²`. -/
noncomputable def sepQuadForm (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planarCross p₀ v ^ 2 - d ^ 2 * ‖v‖ ^ 2

/-- Definitional unfolding of `EuclideanGeometry.sepQuadForm`. -/
theorem sepQuadForm_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    sepQuadForm p₀ d v = planarCross p₀ v ^ 2 - d ^ 2 * ‖v‖ ^ 2 := by rfl

@[simp, grind =]
theorem sepQuadForm_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    sepQuadForm p₀ d 0 = 0 := by
  simp [sepQuadForm_def]

/-- Cartesian polynomial expansion of `sepQuadForm`. -/
theorem sepQuadForm_eq_coords (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    sepQuadForm p₀ d v =
      (p₀ 0 ^ 2 - d ^ 2) * v 1 ^ 2 + (p₀ 1 ^ 2 - d ^ 2) * v 0 ^ 2 -
        2 * p₀ 0 * p₀ 1 * v 0 * v 1 := by
  rw [sepQuadForm_def, planarCross_def, fin2_norm_sq]
  ring

/-- Uniform linear separation on a time set `S ⊆ ℝ`: `‖p₀ + t • v‖ ≥ d` for all `t ∈ S`. -/
def IsSeparatedOn (p₀ v : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, d ≤ ‖p₀ + t • v‖

/-- Definitional unfolding of `EuclideanGeometry.IsSeparatedOn`. -/
theorem isSeparatedOn_def (p₀ v : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (S : Set ℝ) :
    IsSeparatedOn p₀ v d S = ∀ t ∈ S, d ≤ ‖p₀ + t • v‖ := by rfl

@[simp, grind =]
theorem isSeparatedOn_iff (p₀ v : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (S : Set ℝ) :
    IsSeparatedOn p₀ v d S ↔ ∀ t ∈ S, d ≤ ‖p₀ + t • v‖ := by rfl

/-- All-time uniform linear separation `‖p₀ + t • v‖ ≥ d` for all `t ≥ 0`. -/
def IsUniformlySeparated (p₀ v : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : Prop :=
  IsSeparatedOn p₀ v d (Set.Ici 0)

/-- Definitional unfolding of `EuclideanGeometry.IsUniformlySeparated`. -/
theorem isUniformlySeparated_def (p₀ v : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    IsUniformlySeparated p₀ v d = IsSeparatedOn p₀ v d (Set.Ici 0) := by rfl

@[simp, grind =]
theorem isUniformlySeparated_iff (p₀ v : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    IsUniformlySeparated p₀ v d ↔ ∀ t : ℝ, 0 ≤ t → d ≤ ‖p₀ + t • v‖ := by rfl

/-- For `d ≥ 0`, nonnegativity of `sepExcessPoly` is equivalent to `d ≤ ‖p₀ + t • v‖`. -/
theorem sepExcessPoly_nonneg_iff {p₀ v : EuclideanSpace ℝ (Fin 2)} {d t : ℝ} (hd : 0 ≤ d) :
    0 ≤ sepExcessPoly p₀ v d t ↔ d ≤ ‖p₀ + t • v‖ := by
  rw [sepExcessPoly_def, sub_nonneg]
  constructor
  · intro h
    exact le_of_sq_le_sq h (norm_nonneg _)
  · intro h
    exact sq_le_sq' (by linarith [norm_nonneg (p₀ + t • v)]) h

/-! ### Square completion, discriminants, and disjunctive separation criterion -/

/-- Completing the square for `‖v‖² f(t)` around `tMin p₀ v`. -/
theorem norm_sq_mul_sepExcessPoly_eq (p₀ v : EuclideanSpace ℝ (Fin 2)) (d t : ℝ)
    (hv : v ≠ 0) :
    ‖v‖ ^ 2 * sepExcessPoly p₀ v d t =
      ‖v‖ ^ 4 * (t - tMin p₀ v) ^ 2 + sepQuadForm p₀ d v := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hlag := planarCross_sq_add_inner_sq p₀ v
  rw [sepExcessPoly_eq_quadratic, tMin_def, sepQuadForm_def]
  field_simp [hv2]
  nlinarith [hlag]

/-- Evaluating `‖v‖² f(tMin p₀ v)` yields the homogeneous quadratic form `sepQuadForm`. -/
theorem norm_sq_mul_sepExcessPoly_tMin (p₀ v : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (hv : v ≠ 0) :
    ‖v‖ ^ 2 * sepExcessPoly p₀ v d (tMin p₀ v) = sepQuadForm p₀ d v := by
  have h := norm_sq_mul_sepExcessPoly_eq p₀ v d (tMin p₀ v) hv
  simpa using h

/-- Coordinate discriminant of `sepQuadForm` viewed as a quadratic polynomial in `v 0`. -/
theorem sepQuadForm_discriminant_x (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (-2 * p₀ 0 * p₀ 1 * v 1) ^ 2 - 4 * (p₀ 1 ^ 2 - d ^ 2) * ((p₀ 0 ^ 2 - d ^ 2) * v 1 ^ 2) =
      4 * d ^ 2 * v 1 ^ 2 * (‖p₀‖ ^ 2 - d ^ 2) := by
  rw [fin2_norm_sq]
  ring

/-- Coordinate discriminant of `sepQuadForm` viewed as a quadratic polynomial in `v 1`. -/
theorem sepQuadForm_discriminant_y (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (-2 * p₀ 0 * p₀ 1 * v 0) ^ 2 - 4 * (p₀ 0 ^ 2 - d ^ 2) * ((p₀ 1 ^ 2 - d ^ 2) * v 0 ^ 2) =
      4 * d ^ 2 * v 0 ^ 2 * (‖p₀‖ ^ 2 - d ^ 2) := by
  rw [fin2_norm_sq]
  ring

/-- Disjunctive separation criterion in terms of `sepQuadForm` and the inner product `⟨p₀, v⟩`. -/
theorem isUniformlySeparated_iff_sepQuadForm_or_inner {p₀ v : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) :
    IsUniformlySeparated p₀ v d ↔ 0 ≤ sepQuadForm p₀ d v ∨ 0 ≤ inner ℝ p₀ v := by
  have hp0 : 0 ≤ ‖p₀‖ ^ 2 - d ^ 2 := by
    nlinarith [norm_nonneg p₀]
  by_cases hv : v = 0
  · subst hv
    simp [hinit]
  · have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    constructor
    · intro hsep
      by_cases hdot : 0 ≤ inner ℝ p₀ v
      · exact Or.inr hdot
      · left
        have hdot_lt : inner ℝ p₀ v < 0 := lt_of_not_ge hdot
        have ht_pos : 0 < tMin p₀ v := (tMin_pos_iff hv).mpr hdot_lt
        have hf_nonneg : 0 ≤ sepExcessPoly p₀ v d (tMin p₀ v) :=
          (sepExcessPoly_nonneg_iff hd).mpr (hsep (tMin p₀ v) (le_of_lt ht_pos))
        rw [← norm_sq_mul_sepExcessPoly_tMin p₀ v d hv]
        exact mul_nonneg (le_of_lt hv2) hf_nonneg
    · rintro (hg | hdot) t ht
      · rw [← sepExcessPoly_nonneg_iff hd]
        have hmul : 0 ≤ ‖v‖ ^ 2 * sepExcessPoly p₀ v d t := by
          rw [norm_sq_mul_sepExcessPoly_eq p₀ v d t hv]
          have h1 : 0 ≤ ‖v‖ ^ 4 * (t - tMin p₀ v) ^ 2 := by positivity
          linarith
        exact nonneg_of_mul_nonneg_right hmul hv2
      · rw [← sepExcessPoly_nonneg_iff hd, sepExcessPoly_eq_quadratic]
        have h1 : 0 ≤ ‖v‖ ^ 2 * t ^ 2 := by positivity
        have h2 : 0 ≤ 2 * inner ℝ p₀ v * t :=
          mul_nonneg (mul_nonneg (by norm_num) hdot) ht
        linarith

/-- Disjunctive separation criterion in terms of `sepQuadForm` and `tMin`. -/
theorem isUniformlySeparated_iff_sepQuadForm_or_tMin {p₀ v : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) :
    IsUniformlySeparated p₀ v d ↔ 0 ≤ sepQuadForm p₀ d v ∨ tMin p₀ v ≤ 0 := by
  rw [isUniformlySeparated_iff_sepQuadForm_or_inner hd hinit]
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [tMin_le_zero_iff hv]

/-! ### Canonical tangent normals, line coefficients, and disjunctive half-plane linearization -/

/-- Half-width factor `h(p₀, d) = √(‖p₀‖² - d²)` of the velocity-obstacle cone. -/
noncomputable def sepHalfWidth (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : ℝ :=
  Real.sqrt (‖p₀‖ ^ 2 - d ^ 2)

/-- Definitional unfolding of `EuclideanGeometry.sepHalfWidth`. -/
theorem sepHalfWidth_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    sepHalfWidth p₀ d = Real.sqrt (‖p₀‖ ^ 2 - d ^ 2) := by rfl

/-- Square identity `sepHalfWidth p₀ d ^ 2 = ‖p₀‖ ^ 2 - d ^ 2` when `0 ≤ d ≤ ‖p₀‖`. -/
theorem sepHalfWidth_sq {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) :
    sepHalfWidth p₀ d ^ 2 = ‖p₀‖ ^ 2 - d ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg p₀])

/-- Strict positivity `0 < sepHalfWidth p₀ d` when `0 ≤ d < ‖p₀‖`. -/
theorem sepHalfWidth_pos {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 ≤ d) (hinit : d < ‖p₀‖) :
    0 < sepHalfWidth p₀ d :=
  Real.sqrt_pos.mpr (by nlinarith [norm_nonneg p₀])

/-- Upper-branch canonical tangent normal `n⁺(p₀, d)` to the velocity-obstacle cone. -/
noncomputable def tangentNormalPos (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  mkVec2 (-d * p₀ 0 + sepHalfWidth p₀ d * p₀ 1) (-d * p₀ 1 - sepHalfWidth p₀ d * p₀ 0)

/-- Lower-branch canonical tangent normal `n⁻(p₀, d)` to the velocity-obstacle cone. -/
noncomputable def tangentNormalNeg (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  mkVec2 (-d * p₀ 0 - sepHalfWidth p₀ d * p₀ 1) (-d * p₀ 1 + sepHalfWidth p₀ d * p₀ 0)

/-- Definitional unfolding of `EuclideanGeometry.tangentNormalPos`. -/
theorem tangentNormalPos_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    tangentNormalPos p₀ d =
      mkVec2 (-d * p₀ 0 + sepHalfWidth p₀ d * p₀ 1) (-d * p₀ 1 - sepHalfWidth p₀ d * p₀ 0) := by
  rfl

/-- Definitional unfolding of `EuclideanGeometry.tangentNormalNeg`. -/
theorem tangentNormalNeg_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    tangentNormalNeg p₀ d =
      mkVec2 (-d * p₀ 0 - sepHalfWidth p₀ d * p₀ 1) (-d * p₀ 1 + sepHalfWidth p₀ d * p₀ 0) := by
  rfl

/-- Lower tangent-line `v 1`-coefficient `γ^l(p₀, d) = h(p₀, d) p_{0,x} - d p_{0,y}`. -/
noncomputable def gammaLower (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : ℝ :=
  sepHalfWidth p₀ d * p₀ 0 - d * p₀ 1

/-- Lower tangent-line `v 0`-coefficient `φ^l(p₀, d) = d p_{0,x} + h(p₀, d) p_{0,y}`. -/
noncomputable def phiLower (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : ℝ :=
  d * p₀ 0 + sepHalfWidth p₀ d * p₀ 1

/-- Upper tangent-line `v 1`-coefficient `γ^u(p₀, d) = h(p₀, d) p_{0,x} + d p_{0,y}`. -/
noncomputable def gammaUpper (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : ℝ :=
  sepHalfWidth p₀ d * p₀ 0 + d * p₀ 1

/-- Upper tangent-line `v 0`-coefficient `φ^u(p₀, d) = -d p_{0,x} + h(p₀, d) p_{0,y}`. -/
noncomputable def phiUpper (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : ℝ :=
  -d * p₀ 0 + sepHalfWidth p₀ d * p₀ 1

/-- Definitional unfolding of `EuclideanGeometry.gammaLower`. -/
theorem gammaLower_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    gammaLower p₀ d = sepHalfWidth p₀ d * p₀ 0 - d * p₀ 1 := by rfl

/-- Definitional unfolding of `EuclideanGeometry.phiLower`. -/
theorem phiLower_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    phiLower p₀ d = d * p₀ 0 + sepHalfWidth p₀ d * p₀ 1 := by rfl

/-- Definitional unfolding of `EuclideanGeometry.gammaUpper`. -/
theorem gammaUpper_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    gammaUpper p₀ d = sepHalfWidth p₀ d * p₀ 0 + d * p₀ 1 := by rfl

/-- Definitional unfolding of `EuclideanGeometry.phiUpper`. -/
theorem phiUpper_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    phiUpper p₀ d = -d * p₀ 0 + sepHalfWidth p₀ d * p₀ 1 := by rfl

/-- Coordinate-free expansion of `⟨n⁺(p₀, d), v⟩` via `inner` and `planarCross`. -/
theorem inner_tangentNormalPos (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (tangentNormalPos p₀ d) v =
      -d * inner ℝ p₀ v - sepHalfWidth p₀ d * planarCross p₀ v := by
  rw [fin2_inner, fin2_inner, tangentNormalPos_def, mkVec2_apply_zero, mkVec2_apply_one,
    planarCross_def]
  ring

/-- Coordinate-free expansion of `⟨n⁻(p₀, d), v⟩` via `inner` and `planarCross`. -/
theorem inner_tangentNormalNeg (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (tangentNormalNeg p₀ d) v =
      -d * inner ℝ p₀ v + sepHalfWidth p₀ d * planarCross p₀ v := by
  rw [fin2_inner, fin2_inner, tangentNormalNeg_def, mkVec2_apply_zero, mkVec2_apply_one,
    planarCross_def]
  ring

/-- Difference identity `⟨n⁻(p₀, d), v⟩ - ⟨n⁺(p₀, d), v⟩ = 2 h(p₀, d) (p₀ × v)` showing that the
normal line `p₀ × v = 0` bisects the two tangent normals. -/
theorem inner_tangentNormalNeg_sub_pos (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (tangentNormalNeg p₀ d) v - inner ℝ (tangentNormalPos p₀ d) v =
      2 * sepHalfWidth p₀ d * planarCross p₀ v := by
  rw [inner_tangentNormalPos, inner_tangentNormalNeg]
  ring

/-- Exact linear-form identity `v_y γ^l - v_x φ^l = ⟨n⁻(p₀, d), v⟩`. -/
theorem lineLower_eq_inner_tangentNormalNeg (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v 1 * gammaLower p₀ d - v 0 * phiLower p₀ d = inner ℝ (tangentNormalNeg p₀ d) v := by
  rw [gammaLower_def, phiLower_def, fin2_inner, tangentNormalNeg_def, mkVec2_apply_zero,
    mkVec2_apply_one]
  ring

/-- Exact linear-form identity `v_y γ^u - v_x φ^u = -⟨n⁺(p₀, d), v⟩`. -/
theorem lineUpper_eq_neg_inner_tangentNormalPos (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v 1 * gammaUpper p₀ d - v 0 * phiUpper p₀ d = -inner ℝ (tangentNormalPos p₀ d) v := by
  rw [gammaUpper_def, phiUpper_def, fin2_inner, tangentNormalPos_def, mkVec2_apply_zero,
    mkVec2_apply_one]
  ring

/-- Open velocity-obstacle conflict cone `{v | ⟨n⁺, v⟩ > 0 ∧ ⟨n⁻, v⟩ > 0}`. -/
def openConflictCone (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | 0 < inner ℝ (tangentNormalPos p₀ d) v ∧ 0 < inner ℝ (tangentNormalNeg p₀ d) v}

/-- Closed velocity-obstacle conflict cone `{v | ⟨n⁺, v⟩ ≥ 0 ∧ ⟨n⁻, v⟩ ≥ 0}`. -/
def closedConflictCone (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | 0 ≤ inner ℝ (tangentNormalPos p₀ d) v ∧ 0 ≤ inner ℝ (tangentNormalNeg p₀ d) v}

/-- Definitional unfolding of `EuclideanGeometry.openConflictCone`. -/
theorem openConflictCone_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    openConflictCone p₀ d =
      {v | 0 < inner ℝ (tangentNormalPos p₀ d) v ∧ 0 < inner ℝ (tangentNormalNeg p₀ d) v} := by
  rfl

/-- Definitional unfolding of `EuclideanGeometry.closedConflictCone`. -/
theorem closedConflictCone_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    closedConflictCone p₀ d =
      {v | 0 ≤ inner ℝ (tangentNormalPos p₀ d) v ∧ 0 ≤ inner ℝ (tangentNormalNeg p₀ d) v} := by
  rfl

@[simp, grind =]
theorem mem_openConflictCone_iff (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ openConflictCone p₀ d ↔
      0 < inner ℝ (tangentNormalPos p₀ d) v ∧ 0 < inner ℝ (tangentNormalNeg p₀ d) v := by rfl

@[simp, grind =]
theorem mem_closedConflictCone_iff (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ closedConflictCone p₀ d ↔
      0 ≤ inner ℝ (tangentNormalPos p₀ d) v ∧ 0 ≤ inner ℝ (tangentNormalNeg p₀ d) v := by rfl

/-- Exact algebraic factorization `⟨n⁺, v⟩ ⟨n⁻, v⟩ = -‖p₀‖² g_{p₀, d}(v)`. -/
theorem inner_tangentNormalPos_mul_neg {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (tangentNormalPos p₀ d) v * inner ℝ (tangentNormalNeg p₀ d) v =
      -(‖p₀‖ ^ 2 * sepQuadForm p₀ d v) := by
  rw [inner_tangentNormalPos, inner_tangentNormalNeg, sepQuadForm_def]
  have hh := sepHalfWidth_sq hd hinit
  have hlag := planarCross_sq_add_inner_sq p₀ v
  nlinarith [hh, hlag]

/-- When `p₀ ≠ 0` and `0 ≤ d ≤ ‖p₀‖`, `0 ≤ sepQuadForm p₀ d v` iff `⟨n⁺, v⟩ ⟨n⁻, v⟩ ≤ 0`. -/
theorem sepQuadForm_nonneg_iff_inner_tangentNormal_mul_nonpos
    {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hp₀ : p₀ ≠ 0) (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ sepQuadForm p₀ d v ↔
      inner ℝ (tangentNormalPos p₀ d) v * inner ℝ (tangentNormalNeg p₀ d) v ≤ 0 := by
  have hp2 : 0 < ‖p₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp₀)
  rw [inner_tangentNormalPos_mul_neg hd hinit v]
  constructor
  · intro hg
    nlinarith
  · intro hle
    nlinarith

/-- Binary disjunctive linear half-plane separation condition for branch selector `z : Bool`:
`z = true` selects the lower half-plane `p₀ × v ≤ 0 ∧ ⟨n⁻, v⟩ ≤ 0`, while `z = false` selects
the upper half-plane `0 ≤ p₀ × v ∧ ⟨n⁺, v⟩ ≤ 0`. -/
def IsDisjunctivelySeparated (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (z : Bool) : Prop :=
  if z then
    planarCross p₀ v ≤ 0 ∧ inner ℝ (tangentNormalNeg p₀ d) v ≤ 0
  else
    0 ≤ planarCross p₀ v ∧ inner ℝ (tangentNormalPos p₀ d) v ≤ 0

/-- Definitional unfolding of `EuclideanGeometry.IsDisjunctivelySeparated`. -/
theorem isDisjunctivelySeparated_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (z : Bool) :
    IsDisjunctivelySeparated p₀ d v z =
      if z then
        planarCross p₀ v ≤ 0 ∧ inner ℝ (tangentNormalNeg p₀ d) v ≤ 0
      else
        0 ≤ planarCross p₀ v ∧ inner ℝ (tangentNormalPos p₀ d) v ≤ 0 := by rfl

@[simp, grind =]
theorem isDisjunctivelySeparated_true_iff (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    IsDisjunctivelySeparated p₀ d v true ↔
      planarCross p₀ v ≤ 0 ∧ inner ℝ (tangentNormalNeg p₀ d) v ≤ 0 := by rfl

@[simp, grind =]
theorem isDisjunctivelySeparated_false_iff (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    IsDisjunctivelySeparated p₀ d v false ↔
      0 ≤ planarCross p₀ v ∧ inner ℝ (tangentNormalPos p₀ d) v ≤ 0 := by rfl

/-- Equivalence of `IsDisjunctivelySeparated` with the explicit `(γ^l, φ^l, γ^u, φ^u)` linear
inequalities. -/
theorem isDisjunctivelySeparated_iff_lineCoeffs (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (z : Bool) :
    IsDisjunctivelySeparated p₀ d v z ↔
      if z then
        v 1 * p₀ 0 - v 0 * p₀ 1 ≤ 0 ∧ v 1 * gammaLower p₀ d - v 0 * phiLower p₀ d ≤ 0
      else
        0 ≤ v 1 * p₀ 0 - v 0 * p₀ 1 ∧ 0 ≤ v 1 * gammaUpper p₀ d - v 0 * phiUpper p₀ d := by
  have hcross : v 1 * p₀ 0 - v 0 * p₀ 1 = planarCross p₀ v := by
    rw [planarCross_def]
    ring
  cases z
  · simp only [isDisjunctivelySeparated_false_iff, Bool.false_eq_true, ↓reduceIte, hcross,
      lineUpper_eq_neg_inner_tangentNormalPos, Left.nonneg_neg_iff]
  · simp only [isDisjunctivelySeparated_true_iff, ↓reduceIte, hcross,
      lineLower_eq_inner_tangentNormalNeg]

/-- Uniform linear separation is equivalent to lying outside the open conflict cone. -/
theorem isUniformlySeparated_iff_not_mem_openConflictCone {p₀ v : EuclideanSpace ℝ (Fin 2)}
    {d : ℝ} (hd : 0 < d) (hinit : d < ‖p₀‖) :
    IsUniformlySeparated p₀ v d ↔ v ∉ openConflictCone p₀ d := by
  have hd0 : 0 ≤ d := le_of_lt hd
  have hinit0 : d ≤ ‖p₀‖ := le_of_lt hinit
  have hp2 : 0 < ‖p₀‖ ^ 2 := by nlinarith
  have hfac := inner_tangentNormalPos_mul_neg hd0 hinit0 v
  have hsum :
      inner ℝ (tangentNormalPos p₀ d) v + inner ℝ (tangentNormalNeg p₀ d) v =
        -2 * d * inner ℝ p₀ v := by
    rw [inner_tangentNormalPos, inner_tangentNormalNeg]
    ring
  rw [isUniformlySeparated_iff_sepQuadForm_or_inner hd0 hinit0, mem_openConflictCone_iff]
  constructor
  · rintro (hg | hdot) ⟨hp, hn⟩
    · nlinarith [hfac, hp2]
    · nlinarith [hsum, hd]
  · intro hnot
    by_contra hcon
    push Not at hcon
    rcases hcon with ⟨hg_lt, hdot_lt⟩
    have hprod_pos :
        0 < inner ℝ (tangentNormalPos p₀ d) v * inner ℝ (tangentNormalNeg p₀ d) v := by
      nlinarith [hfac, hp2]
    have hsum_pos :
        0 < inner ℝ (tangentNormalPos p₀ d) v + inner ℝ (tangentNormalNeg p₀ d) v := by
      nlinarith [hsum, hd]
    have hp_pos : 0 < inner ℝ (tangentNormalPos p₀ d) v := by
      by_contra hle
      push Not at hle
      have hn_pos : 0 < inner ℝ (tangentNormalNeg p₀ d) v := by linarith
      nlinarith
    have hn_pos : 0 < inner ℝ (tangentNormalNeg p₀ d) v := by
      nlinarith
    exact hnot ⟨hp_pos, hn_pos⟩

/-- Exact disjunctive half-plane linearization theorem: all-time separation holds if and only if
one of the two convex linear half-plane branches `z ∈ {true, false}` is satisfied. -/
theorem isUniformlySeparated_iff_exists_disjunctive {p₀ v : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 < d) (hinit : d < ‖p₀‖) :
    IsUniformlySeparated p₀ v d ↔ ∃ z : Bool, IsDisjunctivelySeparated p₀ d v z := by
  rw [isUniformlySeparated_iff_not_mem_openConflictCone hd hinit, mem_openConflictCone_iff]
  have hh : 0 < sepHalfWidth p₀ d := sepHalfWidth_pos (le_of_lt hd) hinit
  have hdiff := inner_tangentNormalNeg_sub_pos p₀ d v
  constructor
  · intro hnot
    by_cases hcross : planarCross p₀ v ≤ 0
    · refine ⟨true, hcross, ?_⟩
      by_contra hneg
      push Not at hneg
      have hp : 0 < inner ℝ (tangentNormalPos p₀ d) v := by nlinarith [hdiff, hh]
      exact hnot ⟨hp, hneg⟩
    · have hcross_ge : 0 ≤ planarCross p₀ v := le_of_lt (lt_of_not_ge hcross)
      refine ⟨false, hcross_ge, ?_⟩
      by_contra hpos
      push Not at hpos
      have hn : 0 < inner ℝ (tangentNormalNeg p₀ d) v := by nlinarith [hdiff, hh]
      exact hnot ⟨hpos, hn⟩
  · rintro ⟨z, hz⟩ ⟨hp, hn⟩
    cases z
    · simp only [isDisjunctivelySeparated_false_iff] at hz
      linarith
    · simp only [isDisjunctivelySeparated_true_iff] at hz
      linarith

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

/-- Lateral bypass witness: `p₀ = (10, 0)`, `v = (-1, 1)`, `d = 5` satisfies `sepQuadForm = 50 > 0`
and is certified conflict-free by upper branch `z = false`. -/
theorem witnessLateralBypass :
    let p₀ := mkVec2 10 0
    let v := mkVec2 (-1) 1
    sepQuadForm p₀ 5 v = 50 ∧
      IsDisjunctivelySeparated p₀ 5 v false ∧
      IsUniformlySeparated p₀ v 5 := by
  intro p₀ v
  have hp0 : ‖p₀‖ ^ 2 = 100 := by
    rw [norm_sq_mkVec2]
    norm_num
  have hp0_norm : ‖p₀‖ = 10 := by
    nlinarith [norm_nonneg p₀]
  have hv2 : ‖v‖ ^ 2 = 2 := by
    rw [norm_sq_mkVec2]
    norm_num
  have hinner : inner ℝ p₀ v = -10 := by
    rw [inner_mkVec2]
    norm_num
  have hcross : planarCross p₀ v = 10 := by
    rw [planarCross_mkVec2]
    norm_num
  have hquad : sepQuadForm p₀ 5 v = 50 := by
    rw [sepQuadForm_def, hcross, hv2]
    norm_num
  have hsep : IsUniformlySeparated p₀ v 5 :=
    (isUniformlySeparated_iff_sepQuadForm_or_inner (by norm_num) (by linarith)).mpr
      (Or.inl (by linarith))
  have hdisj : IsDisjunctivelySeparated p₀ 5 v false := by
    rw [isDisjunctivelySeparated_false_iff, inner_tangentNormalPos, hinner, hcross]
    refine ⟨by norm_num, ?_⟩
    have hh : 5 ≤ sepHalfWidth p₀ 5 := by
      rw [sepHalfWidth_def, hp0]
      have h25 : (25 : ℝ) ≤ 100 - 5 ^ 2 := by norm_num
      have h5 : Real.sqrt 25 = 5 := by
        rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
      calc
        (5 : ℝ) = Real.sqrt 25 := h5.symm
        _ ≤ Real.sqrt (100 - 5 ^ 2) := Real.sqrt_le_sqrt h25
    linarith
  exact ⟨hquad, hdisj, hsep⟩

/-- Diverging sharpness witness: `p₀ = (10, 0)`, `v = (1, 0)`, `d = 5` has `sepQuadForm = -25 < 0`
yet `tMin = -10 < 0` and all-time separation holds. -/
theorem witnessDivergingSeparated :
    let p₀ := mkVec2 10 0
    let v := mkVec2 1 0
    sepQuadForm p₀ 5 v = -25 ∧
      tMin p₀ v = -10 ∧
      IsUniformlySeparated p₀ v 5 := by
  intro p₀ v
  have hp0 : ‖p₀‖ ^ 2 = 100 := by
    rw [norm_sq_mkVec2]
    norm_num
  have hp0_norm : ‖p₀‖ = 10 := by
    nlinarith [norm_nonneg p₀]
  have hv2 : ‖v‖ ^ 2 = 1 := by
    rw [norm_sq_mkVec2]
    norm_num
  have hinner : inner ℝ p₀ v = 10 := by
    rw [inner_mkVec2]
    norm_num
  have hcross : planarCross p₀ v = 0 := by
    rw [planarCross_mkVec2]
    norm_num
  have hquad : sepQuadForm p₀ 5 v = -25 := by
    rw [sepQuadForm_def, hcross, hv2]
    norm_num
  have htmin : tMin p₀ v = -10 := by
    rw [tMin_def, hinner, hv2]
    norm_num
  have hsep : IsUniformlySeparated p₀ v 5 :=
    (isUniformlySeparated_iff_sepQuadForm_or_tMin (by norm_num) (by linarith)).mpr
      (Or.inr (by linarith))
  exact ⟨hquad, htmin, hsep⟩

end EuclideanGeometry
