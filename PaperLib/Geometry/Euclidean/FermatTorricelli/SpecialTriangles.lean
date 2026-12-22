module

public import PaperLib.Geometry.Euclidean.FermatTorricelli.Complex

/-!
# Special Planar Fermat--Torricelli Triangles and Boundary Sharpness

Concrete planar triangles in `ℂ` illustrating the strict Fermat--Torricelli theorem and the exact
boundary sharpness of the `< 2π / 3` angle condition:

1. **Interior Fermat point on `Δ(0, 1, i)`**: closed-form Fermat point
   `((3 - √3) / 6) * (1 + i)`, verification of `IsStrictFermatPoint`, and minimal total length
   `(√2 + √6) / 2`.
2. **Boundary `2π / 3` counterexample on `Δ(0, 1, exp (2πi / 3))`**: all angles are at most
   `2π / 3`, yet the Torricelli Fermat point collapses to the vertex `0`, no strict Fermat point
   exists, and `arg p = 0 ≠ π / 3 = arg (torricelliPoint 1 (exp (2πi / 3)))`.

## Main declarations

- `EuclideanGeometry.torricelliFermatPoint_unitI`, `EuclideanGeometry.isStrictFermatPoint_unitI`,
  `EuclideanGeometry.fermatObj_unitI_eq`.
- `EuclideanGeometry.not_isStrictFermatPoint_boundaryHex`,
  `EuclideanGeometry.arg_boundaryHex_ne_arg_torricelliPoint`.

## References

* Jayadev S. Athreya, David Aulicino, Harry Richman, *Counting Tripods on the Torus*,
  arXiv:2111.01891 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate

namespace EuclideanGeometry

section SpecialTriangles

private theorem allAnglesLtTwoPiDivThree_unitI :
    AllAnglesLtTwoPiDivThree 0 1 Complex.I := by
  have him : 0 < (starRingEnd ℂ 1 * Complex.I).im := by simp
  rw [allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords him]
  have hsq : ‖torricelliPoint 1 Complex.I‖ ^ 2 = 2 + √3 := by
    rw [normSq_torricelliPoint]
    have hre : ⟪(1 : ℂ), Complex.I⟫ = 0 := by simp [Complex.inner]
    have him' : (starRingEnd ℂ (1 : ℂ) * Complex.I).im = 1 := by simp
    rw [hre, him', norm_one, Complex.norm_I]
    ring
  refine ⟨div_pos ?_ (by rw [hsq]; positivity), div_pos ?_ (by rw [hsq]; positivity),
    div_pos ?_ (by rw [hsq]; positivity)⟩
  · have hre : ⟪(1 : ℂ), Complex.I⟫ = 0 := by simp [Complex.inner]
    rw [hre, zero_add]
    exact div_pos (by simp) (by positivity)
  · have hre : ⟪(-1 : ℂ), Complex.I - 1⟫ = 1 := by simp [Complex.inner]
    rw [hre]
    positivity
  · have hre : ⟪-Complex.I, 1 - Complex.I⟫ = 1 := by simp [Complex.inner]
    rw [hre]
    positivity

private theorem torricelliPoint_one_I :
    torricelliPoint 1 Complex.I = (((1 + √3) / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  apply Complex.ext
  · simp [torricelliPoint_def]
    ring
  · simp [torricelliPoint_def]
    ring

/-- Closed-form Fermat point of `Δ(0, 1, i)`: `p = ((3 - √3) / 6) * (1 + i)`. -/
theorem torricelliFermatPoint_unitI :
    torricelliFermatPoint 0 1 Complex.I = (((3 - √3) / 6 : ℝ) : ℂ) * (1 + Complex.I) := by
  have hu2 : ‖torricelliPoint 1 Complex.I‖ ^ 2 = 2 + √3 := by
    rw [normSq_torricelliPoint]
    have hre : ⟪(1 : ℂ), Complex.I⟫ = 0 := by simp [Complex.inner]
    have him' : (starRingEnd ℂ (1 : ℂ) * Complex.I).im = 1 := by simp
    rw [hre, him', norm_one, Complex.norm_I]
    ring
  have hs : torricelliCoordS 1 Complex.I = 1 / (√3 * (2 + √3)) := by
    have hin : ⟪(1 : ℂ), Complex.I⟫ = 0 := by simp [Complex.inner]
    have him' : (starRingEnd ℂ (1 : ℂ) * Complex.I).im = 1 := by simp
    rw [torricelliCoordS_def, hin, zero_add, him', hu2, div_div]
  rw [torricelliFermatPoint_def, sub_zero, zero_add, sub_zero, hs, torricelliPoint_one_I]
  have h1 : (1 : ℝ) / (√3 * (2 + √3)) * ((1 + √3) / 2) = (3 - √3) / 6 := by
    have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    field_simp [(by positivity : √3 ≠ 0), (by positivity : (2 + √3) ≠ 0)]
    nlinarith [hsq3]
  calc (((1 / (√3 * (2 + √3)) : ℝ) : ℂ) * ((((1 + √3) / 2 : ℝ) : ℂ) * (1 + Complex.I)))
      = (((1 / (√3 * (2 + √3)) * ((1 + √3) / 2) : ℝ) : ℂ) * (1 + Complex.I)) := by
        push_cast; ring
    _ = (((3 - √3) / 6 : ℝ) : ℂ) * (1 + Complex.I) := by rw [h1]

/-- **Positive planar witness**: `((3 - √3) / 6) * (1 + i)` is the strict Fermat point of
`Δ(0, 1, i)` and satisfies `∠ A P₀ B = ∠ B P₀ C = ∠ C P₀ A = 2π / 3`. -/
theorem isStrictFermatPoint_unitI :
    IsStrictFermatPoint 0 1 Complex.I ((((3 - √3) / 6 : ℝ) : ℂ) * (1 + Complex.I)) := by
  rw [← torricelliFermatPoint_unitI]
  exact isStrictFermatPoint_torricelliFermatPoint (by simp) allAnglesLtTwoPiDivThree_unitI

/-- **Positive minimal-length witness**: the minimal Fermat objective on `Δ(0, 1, i)` is
`(√2 + √6) / 2`. -/
theorem fermatObj_unitI_eq :
    fermatObj 0 1 Complex.I ((((3 - √3) / 6 : ℝ) : ℂ) * (1 + Complex.I)) = (√2 + √6) / 2 := by
  rw [← torricelliFermatPoint_unitI,
    fermatObj_torricelliFermatPoint_eq_norm (by simp) allAnglesLtTwoPiDivThree_unitI.le,
    sub_zero, sub_zero]
  have hsq : ‖torricelliPoint 1 Complex.I‖ ^ 2 = ((√2 + √6) / 2) ^ 2 := by
    rw [normSq_torricelliPoint]
    have hre : ⟪(1 : ℂ), Complex.I⟫ = 0 := by simp [Complex.inner]
    have him' : (starRingEnd ℂ (1 : ℂ) * Complex.I).im = 1 := by simp
    rw [hre, him', norm_one, Complex.norm_I]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by positivity)
    have h26 : √2 * √6 = 2 * √3 := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
        show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Boundary sharpness witness (`∠ B A C = 2π / 3`)**: for `Δ(0, 1, e^{2πi/3})`, the angle at
`0` is `2π / 3`, so all angles are at most `2π / 3`, yet no strict Fermat point exists, the
Torricelli Fermat point collapses to `0`, and `arg 0 = 0 ≠ π / 3 = arg (torricelliPoint 1 ζ₆²)`. -/
theorem not_isStrictFermatPoint_boundaryHex :
    0 < (starRingEnd ℂ 1 * (torricelliRoot ^ 2)).im ∧
      AllAnglesLeTwoPiDivThree 0 1 (torricelliRoot ^ 2) ∧
      torricelliFermatPoint 0 1 (torricelliRoot ^ 2) = 0 ∧
      ¬ ∃ P₀ : ℂ, IsStrictFermatPoint 0 1 (torricelliRoot ^ 2) P₀ := by
  have him : 0 < (starRingEnd ℂ 1 * (torricelliRoot ^ 2)).im := by
    rw [torricelliRoot_sq]
    simp
  have hre_hex : ⟪(1 : ℂ), torricelliRoot ^ 2⟫ = -(1 / 2) := by
    rw [torricelliRoot_sq, Complex.inner]
    simp
  have him_hex : (starRingEnd ℂ (1 : ℂ) * torricelliRoot ^ 2).im = √3 / 2 := by
    rw [torricelliRoot_sq]
    simp
  have h_s0 : torricelliCoordS 1 (torricelliRoot ^ 2) = 0 := by
    rw [torricelliCoordS_def, hre_hex, him_hex]
    have h0 : -(1 / 2 : ℝ) + (√3 / 2) / √3 = 0 := by
      field_simp [(by positivity : √3 ≠ 0)]; ring
    rw [h0, zero_div]
  have hu2pos : 0 < ‖torricelliPoint 1 (torricelliRoot ^ 2)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (torricelliPoint_ne_zero_of_im_pos him))
  have h_t1 : 0 ≤ torricelliCoordT1 1 (torricelliRoot ^ 2) := by
    refine div_nonneg ?_ hu2pos.le
    have hre1 : ⟪(-1 : ℂ), torricelliRoot ^ 2 - 1⟫ = 3 / 2 := by
      rw [torricelliRoot_sq, Complex.inner]
      simp; ring
    rw [hre1, him_hex]
    positivity
  have h_t2 : 0 ≤ torricelliCoordT2 1 (torricelliRoot ^ 2) := by
    refine div_nonneg ?_ hu2pos.le
    have hre2 : ⟪-(torricelliRoot ^ 2), 1 - torricelliRoot ^ 2⟫ = 3 / 2 := by
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
      rw [torricelliRoot_sq, Complex.inner]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, torricelliRoot_re,
        torricelliRoot_im]
      apply sub_eq_zero.mp; ring_nf; rw [h3]; ring
    rw [hre2, him_hex]
    positivity
  have hLe : AllAnglesLeTwoPiDivThree 0 1 (torricelliRoot ^ 2) :=
    (allAnglesLeTwoPiDivThree_zero_iff_torricelliCoords him).mpr ⟨h_s0.ge, h_t1, h_t2⟩
  have hP0 : torricelliFermatPoint 0 1 (torricelliRoot ^ 2) = 0 := by
    rw [torricelliFermatPoint_def, sub_zero, sub_zero, h_s0]
    simp
  have hnotLt : ¬ AllAnglesLtTwoPiDivThree 0 1 (torricelliRoot ^ 2) := fun hLt ↦ by
    have hpos := ((allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords him).mp hLt).1
    linarith [h_s0]
  have hno : ¬ ∃ P₀ : ℂ, IsStrictFermatPoint 0 1 (torricelliRoot ^ 2) P₀ :=
    not_isStrictFermatPoint_of_not_allAnglesLt hnotLt
  exact ⟨him, hLe, hP0, hno⟩

/-- Explicit failure of `arg p = arg (e^{iπ/3} z + e^{-iπ/3} w)` when the angle at `0` equals
`2π / 3`: on `Δ(0, 1, e^{2πi/3})`, `arg p = arg 0 = 0`, whereas `arg (torricelliPoint 1 ζ₆²)
= π / 3 ≠ 0`. -/
theorem arg_boundaryHex_ne_arg_torricelliPoint :
    Complex.arg (torricelliFermatPoint 0 1 (torricelliRoot ^ 2)) = 0 ∧
      Complex.arg (torricelliPoint 1 (torricelliRoot ^ 2)) = π / 3 ∧
      Complex.arg (torricelliFermatPoint 0 1 (torricelliRoot ^ 2)) ≠
        Complex.arg (torricelliPoint 1 (torricelliRoot ^ 2)) := by
  have hP0 := not_isStrictFermatPoint_boundaryHex.2.2.1
  have hu : torricelliPoint 1 (torricelliRoot ^ 2) = ((2 : ℝ) : ℂ) * torricelliRoot := by
    rw [torricelliPoint_def, mul_one, torricelliRoot_sq, mul_neg, ← pow_two,
      conj_torricelliRoot_sq, neg_neg, ← two_mul]
    norm_num
  have harg_u : Complex.arg (torricelliPoint 1 (torricelliRoot ^ 2)) = π / 3 := by
    rw [hu, Complex.arg_ofReal_mul (by positivity), torricelliRoot_def, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg0 : Complex.arg (torricelliFermatPoint 0 1 (torricelliRoot ^ 2)) = 0 := by
    rw [hP0, Complex.arg_zero]
  exact ⟨harg0, harg_u, by rw [harg0, harg_u]; positivity⟩

end SpecialTriangles

end EuclideanGeometry
