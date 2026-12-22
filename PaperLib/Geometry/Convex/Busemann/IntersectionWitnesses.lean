module

public import PaperLib.Geometry.Convex.Busemann.IntersectionBody
public import PaperLib.Geometry.Convex.StarBody

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Concrete Evaluations and Non-Convex Sharpness for Busemann's Intersection Body

Concrete Euclidean unit-ball evaluations and a non-convex sharpness counterexample complementing
`PaperLib.Geometry.Convex.Busemann.IntersectionBody`:

- **Unit-ball evaluations**:
  - In $\mathbb{R}^2$, `centralSectionVolume (closedBall 0 1) x = 2` for `x ≠ 0`,
    `busemannSectionNorm (closedBall 0 1) x = (1 / 2) * ‖x‖`, and
    `intersectionBody (closedBall 0 1) = closedBall 0 2`.
  - In $\mathbb{R}^3$, `centralSectionVolume (closedBall 0 1) x = Real.pi` for `x ≠ 0`,
    `busemannSectionNorm (closedBall 0 1) x = ‖x‖ / Real.pi`, and
    `intersectionBody (closedBall 0 1) = closedBall 0 Real.pi`.
- **Non-convex sharpness (`Convex.crossStarTwo`)**:
  the centrally symmetric planar star body `[-2, 2] × [-1/2, 1/2] ∪ [-1/2, 1/2] × [-2, 2]`
  in `EuclideanSpace ℝ (Fin 2)` satisfies `IsStarBody` and central symmetry `-K = K`, fails
  convexity, and strictly violates the Busemann triangle inequality:
  `‖e₀‖_{I K} + ‖e₁‖_{I K} = 1 / 4 + 1 / 4 < 1 = ‖e₀ + e₁‖_{I K}`.

## Main declarations

- `Convex.centralSectionVolume_closedBall_fin_two`,
  `Convex.busemannSectionNorm_closedBall_fin_two`,
  `Convex.intersectionBody_closedBall_fin_two`.
- `Convex.centralSectionVolume_closedBall_fin_three`,
  `Convex.busemannSectionNorm_closedBall_fin_three`,
  `Convex.intersectionBody_closedBall_fin_three`.
- `Convex.crossStarTwo`, `Convex.crossStarTwo_def`, `Convex.mem_crossStarTwo_iff`,
  `Convex.neg_mem_crossStarTwo`, `Convex.not_convex_crossStarTwo`,
  `Convex.isStarBody_crossStarTwo`, `Convex.centralSectionVolume_crossStarTwo_e0`,
  `Convex.busemannSectionNorm_crossStarTwo_e0`, `Convex.centralSectionVolume_crossStarTwo_e1`,
  `Convex.busemannSectionNorm_crossStarTwo_e1`,
  `Convex.centralSectionVolume_crossStarTwo_e0_add_e1`,
  `Convex.busemannSectionNorm_crossStarTwo_e0_add_e1`,
  `Convex.busemannSectionNorm_crossStarTwo_triangle_violation`.

## References

* Joseph Kalarickal, David Rotunno, Salil Singh, Tomasz Tkocz, *Convexity properties of sections
  of 1-symmetric bodies and Rademacher sums*, arXiv:2312.13922 (2023) (source licensed under CC
  BY 4.0).
-/

open MeasureTheory Metric Module Set
open scoped InnerProductSpace

namespace Convex

section Examples

private noncomputable def rot90Fin2W :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0]
  invFun v := WithLp.toLp 2 ![v 1, -v 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_comm]

private lemma orthogonal_eq_smul_rot90Fin2W {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    b = ⟪rot90Fin2W a, b⟫_ℝ • rot90Fin2W a := by
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) ha
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hab' : a 0 * b 0 + a 1 * b 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      mul_comm] using hab
  have hinner : ⟪rot90Fin2W a, b⟫_ℝ = -a 1 * b 0 + a 0 * b 1 := by
    change ⟪WithLp.toLp 2 ![-a 1, a 0], b⟫_ℝ = -a 1 * b 0 + a 0 * b 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
  rw [hinner]; change b = (-a 1 * b 0 + a 0 * b 1) • WithLp.toLp 2 ![-a 1, a 0]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, PiLp.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination -b 0 * ha_sq + a 0 * hab'
  · linear_combination -b 1 * ha_sq + a 1 * hab'

private lemma fin2_inner (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma centralSectionVolume_closedBall_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) :
    centralSectionVolume (closedBall (0 : E) 1) x = volume.real (closedBall (0 : (ℝ ∙ x)ᗮ) 1) := by
  rw [centralSectionVolume_def, show {y : (ℝ ∙ x)ᗮ | (y : E) ∈ closedBall (0 : E) 1} =
    closedBall (0 : (ℝ ∙ x)ᗮ) 1 by ext y; simp]

/-- Every central hyperplane section of the unit disk $\overline{B}(0, 1) \subset \mathbb{R}^2$
has length `2`. -/
public theorem centralSectionVolume_closedBall_fin_two
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    centralSectionVolume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) x = 2 := by
  have hdim : Module.finrank ℝ (ℝ ∙ x)ᗮ = 2 * 0 + 1 := by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hx,
      finrank_euclideanSpace_fin]
  have hvol := InnerProductSpace.volume_closedBall_of_dim_odd (E := (ℝ ∙ x)ᗮ) hdim 0 1
  rw [centralSectionVolume_closedBall_aux, measureReal_def, hvol, hdim]
  norm_num [Nat.doubleFactorial]

/-- The Busemann section norm of the closed unit disk in $\mathbb{R}^2$ is `(1 / 2) * ‖x‖`. -/
public theorem busemannSectionNorm_closedBall_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    busemannSectionNorm (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) x = (1 / 2 : ℝ) * ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [busemannSectionNorm_def, centralSectionVolume_closedBall_fin_two hx, div_eq_inv_mul,
      one_div]

/-- The intersection body of the closed unit disk in $\mathbb{R}^2$ is `closedBall 0 2`. -/
public theorem intersectionBody_closedBall_fin_two :
    intersectionBody (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = closedBall 0 2 := by
  ext x
  rw [mem_intersectionBody_iff, busemannSectionNorm_closedBall_fin_two, mem_closedBall_zero_iff]
  constructor <;> intro h <;> linarith

/-- Every central hyperplane section of the unit ball $\overline{B}(0, 1) \subset \mathbb{R}^3$
has area `Real.pi`. -/
public theorem centralSectionVolume_closedBall_fin_three
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    centralSectionVolume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) x = Real.pi := by
  have hdim : Module.finrank ℝ (ℝ ∙ x)ᗮ = 2 * 1 := by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hx,
      finrank_euclideanSpace_fin]
  have : Nontrivial (ℝ ∙ x)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (hdim ▸ Nat.two_pos)
  rw [centralSectionVolume_closedBall_aux, measureReal_def,
    InnerProductSpace.volume_closedBall_of_dim_even (E := (ℝ ∙ x)ᗮ) hdim 0 1]
  simp [Real.pi_pos.le]

/-- The Busemann section norm of the closed unit ball in $\mathbb{R}^3$ is `‖x‖ / Real.pi`. -/
public theorem busemannSectionNorm_closedBall_fin_three (x : EuclideanSpace ℝ (Fin 3)) :
    busemannSectionNorm (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) x = ‖x‖ / Real.pi := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [busemannSectionNorm_def, centralSectionVolume_closedBall_fin_three hx]

/-- The intersection body of the closed unit ball in $\mathbb{R}^3$ is `closedBall 0 Real.pi`. -/
public theorem intersectionBody_closedBall_fin_three :
    intersectionBody (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) = closedBall 0 Real.pi := by
  ext x; rw [mem_intersectionBody_iff, busemannSectionNorm_closedBall_fin_three,
    mem_closedBall_zero_iff, div_le_one Real.pi_pos]

/-- Non-convex centrally symmetric planar star body `[-2, 2] × [-1/2, 1/2] ∪ [-1/2, 1/2] × [-2, 2]`
in `EuclideanSpace ℝ (Fin 2)`, showing that convexity of `K` cannot be dropped in Busemann's
Intersection Body Theorem. -/
@[expose] public def crossStarTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (|x 0| ≤ 2 ∧ |x 1| ≤ 1 / 2) ∨ (|x 0| ≤ 1 / 2 ∧ |x 1| ≤ 2)}

/-- Definitional unfolding of `Convex.crossStarTwo`. -/
public theorem crossStarTwo_def :
    crossStarTwo =
      {x : EuclideanSpace ℝ (Fin 2) |
        (|x 0| ≤ 2 ∧ |x 1| ≤ 1 / 2) ∨ (|x 0| ≤ 1 / 2 ∧ |x 1| ≤ 2)} := rfl

/-- Membership characterization for `Convex.crossStarTwo`. -/
@[simp, grind =]
public theorem mem_crossStarTwo_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ crossStarTwo ↔ (|x 0| ≤ 2 ∧ |x 1| ≤ 1 / 2) ∨ (|x 0| ≤ 1 / 2 ∧ |x 1| ≤ 2) := Iff.rfl

/-- `crossStarTwo` is centrally symmetric around `0`. -/
public theorem neg_mem_crossStarTwo {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ crossStarTwo) :
    -x ∈ crossStarTwo := by simpa [mem_crossStarTwo_iff] using hx

/-- `crossStarTwo` is not convex: `(2, 0)` and `(0, 2)` lie in `crossStarTwo` while their
midpoint `(1, 1)` does not. -/
public theorem not_convex_crossStarTwo : ¬ Convex ℝ crossStarTwo := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 1
  let q : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 1 1
  have hmid := hconv (Or.inl ⟨by simp [p], by simp [p]⟩ : p ∈ crossStarTwo)
    (Or.inr ⟨by simp [q], by simp [q]⟩ : q ∈ crossStarTwo)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_crossStarTwo_iff, show ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) 0 = 1 by simp [p, q],
    show ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) 1 = 1 by simp [p, q]] at hmid
  norm_num at hmid

/-- `crossStarTwo` is a star body (`Convex.IsStarBody`). -/
public theorem isStarBody_crossStarTwo : IsStarBody crossStarTwo := by
  let f1 : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun u ↦ (max (|u.val 0| / 2) (2 * |u.val 1|))⁻¹
  let f2 : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun u ↦ (max (2 * |u.val 0|) (|u.val 1| / 2))⁻¹
  have hf_denom_pos : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      0 < max (|u.val 0| / 2) (2 * |u.val 1|) ∧ 0 < max (2 * |u.val 0|) (|u.val 1| / 2) :=
          fun u ↦ by
    have hsq : u.val 0 ^ 2 + u.val 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.property)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hnz : u.val 0 ≠ 0 ∨ u.val 1 ≠ 0 := by
      by_contra h0; push Not at h0; rw [h0.1, h0.2] at hsq; norm_num at hsq
    rcases hnz with h0 | h1
    · exact ⟨lt_of_lt_of_le (div_pos (abs_pos.mpr h0) two_pos) (le_max_left _ _),
        lt_of_lt_of_le (mul_pos two_pos (abs_pos.mpr h0)) (le_max_left _ _)⟩
    · exact ⟨lt_of_lt_of_le (mul_pos two_pos (abs_pos.mpr h1)) (le_max_right _ _),
        lt_of_lt_of_le (div_pos (abs_pos.mpr h1) two_pos) (le_max_right _ _)⟩
  have hstar_eq : crossStarTwo = starSetOfSphereFun (fun u ↦ max (f1 u) (f2 u)) := by
    ext x; by_cases hx : x = 0
    · subst hx; exact ⟨fun _ ↦ zero_mem_starSetOfSphereFun fun u ↦
        le_max_of_le_left (inv_pos.mpr (hf_denom_pos u).1).le, fun _ ↦ Or.inl ⟨by simp, by simp⟩⟩
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let ux : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
          inv_mul_cancel₀ hxn.ne']⟩
      have hcoord : ∀ i : Fin 2, |x i| = ‖x‖ * |ux.val i| := fun i ↦ by
        dsimp [ux]; rw [abs_mul, abs_of_pos (inv_pos.mpr hxn), ← mul_assoc,
          mul_inv_cancel₀ hxn.ne', one_mul]
      have hx_iff1 : (|x 0| ≤ 2 ∧ |x 1| ≤ 1 / 2) ↔ ‖x‖ ≤ f1 ux := by
        rw [hcoord 0, hcoord 1, show f1 ux = (max (|ux.val 0| / 2) (2 * |ux.val 1|))⁻¹ from rfl,
          ← one_div, le_div_iff₀ (hf_denom_pos ux).1, mul_max_of_nonneg _ _ hxn.le, max_le_iff]
        constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
      have hx_iff2 : (|x 0| ≤ 1 / 2 ∧ |x 1| ≤ 2) ↔ ‖x‖ ≤ f2 ux := by
        rw [hcoord 0, hcoord 1, show f2 ux = (max (2 * |ux.val 0|) (|ux.val 1| / 2))⁻¹ from rfl,
          ← one_div, le_div_iff₀ (hf_denom_pos ux).2, mul_max_of_nonneg _ _ hxn.le, max_le_iff]
        constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [mem_crossStarTwo_iff, mem_starSetOfSphereFun, hx_iff1, hx_iff2, ← le_max_iff]
      refine ⟨fun h v hv ↦ ?_, fun h ↦ h ux (smul_inv_smul₀ hxn.ne' x).symm⟩
      rwa [show v = ux from Subtype.ext (by
        calc v.val = ‖x‖⁻¹ • (‖x‖ • v.val) := (inv_smul_smul₀ hxn.ne' v.val).symm
          _ = ‖x‖⁻¹ • x := by rw [← hv])]
  rw [hstar_eq]
  have hc0 : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ |u.val 0|) :=
    continuous_abs.comp ((EuclideanSpace.proj 0).continuous.comp continuous_subtypeVal)
  have hc1 : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ |u.val 1|) :=
    continuous_abs.comp ((EuclideanSpace.proj 1).continuous.comp continuous_subtypeVal)
  refine isStarBody_starSetOfSphereFun ?_ fun u ↦ lt_max_of_lt_left (inv_pos.mpr (hf_denom_pos u).1)
  exact (((hc0.div_const 2).max (continuous_const.mul hc1)).inv₀ fun u ↦
      (hf_denom_pos u).1.ne').max
    (((continuous_const.mul hc0).max (hc1.div_const 2)).inv₀ fun u ↦ (hf_denom_pos u).2.ne')

private lemma centralSectionVolume_planar_interval {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0)
    {L : ℝ} (hL : 0 ≤ L) (hiff : ∀ t : ℝ, t • w ∈ S ↔ t ∈ Icc (-L) L) :
    centralSectionVolume S v = 2 * L := by
  let Φ : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ :=
    { toLinearEquiv :=
        { toFun := fun t ↦ ⟨t • w, by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right, hvw,
              mul_zero]⟩
          invFun := fun y ↦ ⟪w, (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ
          left_inv := fun t ↦ by
            simp only [inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
          right_inv := fun y ↦ by
            apply Subtype.ext
            have hy_perp : ⟪‖v‖⁻¹ • v, (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
              rw [inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,
                mul_zero]
            have hvn : ‖‖v‖⁻¹ • v‖ = 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
            have hrot_w := orthogonal_eq_smul_rot90Fin2W hvn
              (by rw [inner_smul_left, hvw, mul_zero])
            have hrot_y := orthogonal_eq_smul_rot90Fin2W hvn hy_perp
            have hcoeff_sq : ⟪rot90Fin2W (‖v‖⁻¹ • v), w⟫_ℝ ^ 2 = 1 := by
              have hn := congrArg (· ^ 2) hw
              rwa [hrot_w, norm_smul, Real.norm_eq_abs, rot90Fin2W.norm_map, hvn, mul_one,
                sq_abs, one_pow] at hn
            change ⟪w, (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ • w = (y : EuclideanSpace ℝ (Fin 2))
            conv_lhs => rw [hrot_w, hrot_y]
            simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
              real_inner_self_eq_norm_sq, rot90Fin2W.norm_map, hvn, one_pow, mul_one, smul_smul]
            rw [mul_assoc, ← sq, hcoeff_sq, mul_one, ← hrot_y]
          map_add' := fun s t ↦ Subtype.ext (add_smul s t w)
          map_smul' := fun c t ↦ Subtype.ext (by simp [smul_smul]) }
      norm_map' := fun t ↦ by change ‖t • w‖ = ‖t‖; rw [norm_smul, hw, mul_one] }
  have hpre : Φ.toMeasurableEquiv ⁻¹' {y : (ℝ ∙ v)ᗮ | (y : EuclideanSpace ℝ (Fin 2)) ∈ S} =
      Icc (-L) L := by ext t; exact hiff t
  have hvol : volume (Φ.toMeasurableEquiv ⁻¹'
      {y : (ℝ ∙ v)ᗮ | (y : EuclideanSpace ℝ (Fin 2)) ∈ S}) =
      volume {y : (ℝ ∙ v)ᗮ | (y : EuclideanSpace ℝ (Fin 2)) ∈ S} :=
    Φ.measurePreserving.measure_preimage_equiv _
  rw [hpre] at hvol
  rw [centralSectionVolume_def, measureReal_def, ← hvol, ← measureReal_def,
    Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- Central section volume of `crossStarTwo` orthogonal to `e₀ = (1, 0)` equals `4`. -/
public theorem centralSectionVolume_crossStarTwo_e0 :
    centralSectionVolume crossStarTwo (EuclideanSpace.single 0 (1 : ℝ)) = 4 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he0 : e0 ≠ 0 := by intro h; simpa [e0] using congrFun (congrArg (⇑) h) 0
  rw [show centralSectionVolume crossStarTwo e0 = 2 * 2 from
    centralSectionVolume_planar_interval (w := e1) he0 (by simp [e1, PiLp.norm_single])
      (by simp [fin2_inner, e0, e1]) (by norm_num) fun t ↦ by
        simp only [mem_crossStarTwo_iff, PiLp.smul_apply, e1, PiLp.single_apply, smul_eq_mul]
        norm_num; rw [← abs_le]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) id, fun h ↦ Or.inr h⟩]
  norm_num

/-- Busemann section norm of `crossStarTwo` at `e₀ = (1, 0)` equals `1 / 4`. -/
public theorem busemannSectionNorm_crossStarTwo_e0 :
    busemannSectionNorm crossStarTwo (EuclideanSpace.single 0 (1 : ℝ)) = 1 / 4 := by
  rw [busemannSectionNorm_def, centralSectionVolume_crossStarTwo_e0]; simp [PiLp.norm_single]

/-- Central section volume of `crossStarTwo` orthogonal to `e₁ = (0, 1)` equals `4`. -/
public theorem centralSectionVolume_crossStarTwo_e1 :
    centralSectionVolume crossStarTwo (EuclideanSpace.single 1 (1 : ℝ)) = 4 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he1 : e1 ≠ 0 := by intro h; simpa [e1] using congrFun (congrArg (⇑) h) 1
  rw [show centralSectionVolume crossStarTwo e1 = 2 * 2 from
    centralSectionVolume_planar_interval (w := e0) he1 (by simp [e0, PiLp.norm_single])
      (by simp [fin2_inner, e0, e1]) (by norm_num) fun t ↦ by
        simp only [mem_crossStarTwo_iff, PiLp.smul_apply, e0, PiLp.single_apply, smul_eq_mul]
        norm_num; rw [← abs_le]
        exact ⟨fun h ↦ h.elim id (fun h2 ↦ by linarith), fun h ↦ Or.inl h⟩]
  norm_num

/-- Busemann section norm of `crossStarTwo` at `e₁ = (0, 1)` equals `1 / 4`. -/
public theorem busemannSectionNorm_crossStarTwo_e1 :
    busemannSectionNorm crossStarTwo (EuclideanSpace.single 1 (1 : ℝ)) = 1 / 4 := by
  rw [busemannSectionNorm_def, centralSectionVolume_crossStarTwo_e1]; simp [PiLp.norm_single]

/-- Central section volume of `crossStarTwo` orthogonal to `e₀ + e₁` equals `√2`. -/
public theorem centralSectionVolume_crossStarTwo_e0_add_e1 :
    centralSectionVolume crossStarTwo
      (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) = Real.sqrt 2 := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let w : EuclideanSpace ℝ (Fin 2) :=
    (Real.sqrt 2)⁻¹ • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hv_ne : v ≠ 0 := by intro h; simpa [v] using congrFun (congrArg (⇑) h) 0
  have hw_norm : ‖w‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp only [w, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    field_simp [hs2_pos.ne']; norm_num [hsq]
  rw [show centralSectionVolume crossStarTwo v = 2 * (Real.sqrt 2 / 2) from
    centralSectionVolume_planar_interval hv_ne hw_norm (by simp [fin2_inner, v, w])
      (by positivity) fun t ↦ by
        simp only [mem_crossStarTwo_iff, PiLp.smul_apply, w, PiLp.sub_apply,
          PiLp.single_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, mul_one,
          mul_neg_one, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hs2_pos)]
        rw [Set.mem_Icc, ← div_eq_mul_inv, ← abs_le]
        have hiff : |t| / Real.sqrt 2 ≤ 1 / 2 ↔ |t| ≤ Real.sqrt 2 / 2 := by
          rw [div_le_iff₀ hs2_pos]; ring_nf
        exact ⟨fun h ↦ hiff.mp (h.elim And.right And.left),
          fun h ↦ Or.inl ⟨(hiff.mpr h).trans (by norm_num), hiff.mpr h⟩⟩]
  ring

/-- Busemann section norm of `crossStarTwo` at `e₀ + e₁` equals `1`. -/
public theorem busemannSectionNorm_crossStarTwo_e0_add_e1 :
    busemannSectionNorm crossStarTwo
      (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) = 1 := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hnorm : ‖v‖ = Real.sqrt 2 := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq two_pos.le (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [v]; norm_num
  change busemannSectionNorm crossStarTwo v = 1
  rw [busemannSectionNorm_def, hnorm, centralSectionVolume_crossStarTwo_e0_add_e1,
    div_self (Real.sqrt_pos.mpr two_pos).ne']

/-- Convexity of `K` cannot be omitted in Busemann's theorem: the non-convex centrally symmetric
star body `crossStarTwo` strictly violates the triangle inequality
(`1 > 1 / 4 + 1 / 4 = 1 / 2`). -/
public theorem busemannSectionNorm_crossStarTwo_triangle_violation :
    busemannSectionNorm crossStarTwo (EuclideanSpace.single 0 (1 : ℝ)) +
        busemannSectionNorm crossStarTwo (EuclideanSpace.single 1 (1 : ℝ)) <
      busemannSectionNorm crossStarTwo
        (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) := by
  rw [busemannSectionNorm_crossStarTwo_e0, busemannSectionNorm_crossStarTwo_e1,
    busemannSectionNorm_crossStarTwo_e0_add_e1]
  norm_num

end Examples

end Convex
