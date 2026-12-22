module

public import PaperLib.Algebra.Quaternion.HuangSoSystem

/-!
# Complete Classification of Quadratic Equations in Real Division Quaternions

This module develops the closed-form four-case classification of monic quadratic equations
`x ^ 2 + b * x + c = 0` in negative-parameter real division quaternion algebras
`ℍ[ℝ,α,β] = QuaternionAlgebra ℝ α 0 β` (`α < 0`, `β < 0`) and Hamilton's real quaternions
`ℍ[ℝ]`, building on `PaperLib.Algebra.Quaternion.HuangSoSystem`:

1. **Shift reduction and Huang–So invariants**: depressed-quadratic shifts
   `QuaternionAlgebra.quadShiftB` and `QuaternionAlgebra.quadShiftC`, invariants
   `QuaternionAlgebra.quadParamA`, `QuaternionAlgebra.quadParamB`, and
   `QuaternionAlgebra.quadParamC`, and ordered-field sign bounds (`quadParamB_nonneg`,
   `quadParamA_neg_imp_sq_lt`).
2. **Complete four-case classification in `ℍ[ℝ,α,β]`**: exact `↔` characterizations for
   Case 1 (infinite pure sphere, `sq_add_mul_add_eq_zero_iff_case1`, `infinite_sols_of_case1`),
   Case 2 (real scalar roots, `sq_add_mul_add_eq_zero_iff_case2`), Case 3 (conjugate-axis pair via
   `quadCase3Modulus`, `sq_add_mul_add_eq_zero_iff_case3`), and Case 4 (non-scalar Huang–So
   algebraic and coordinate formulas `sq_add_mul_add_eq_zero_iff_case4`,
   `sq_add_mul_add_eq_zero_iff_case4_coords` with positive denominator `case4_denom_pos`), together
   with universal existence (`exists_sq_add_mul_add_eq_zero`), infinitude
   (`infinite_sq_add_mul_add_eq_zero_iff`), and uniqueness
   (`existsUnique_sq_add_mul_add_eq_zero_iff`).
3. **Specializations to `ℍ[ℝ]` and concrete witnesses**: `Quaternion.*` counterparts replacing
   `normForm (-1) 0 (-1)` with `Quaternion.normSq` and `normInv` with `(·)⁻¹`, plus concrete
   non-vacuity witnesses at `(α, β) = (-2, -3)` and split failure at `(α, β) = (1, 1)`.

## Main declarations

* `QuaternionAlgebra.quadShiftB`, `QuaternionAlgebra.quadShiftC`, `QuaternionAlgebra.quadParamA`,
  `QuaternionAlgebra.quadParamB`, `QuaternionAlgebra.quadParamC`,
  `QuaternionAlgebra.sq_add_mul_add_eq_shift`, `QuaternionAlgebra.quadParamB_nonneg`,
  `QuaternionAlgebra.quadParamA_neg_imp_sq_lt`
* `QuaternionAlgebra.quadCase3Modulus`, `QuaternionAlgebra.sq_add_mul_add_eq_zero_iff_case1`,
  `QuaternionAlgebra.infinite_sols_of_case1`,
  `QuaternionAlgebra.sq_add_mul_add_eq_zero_iff_case2`,
  `QuaternionAlgebra.sq_add_mul_add_eq_zero_iff_case3`, `QuaternionAlgebra.case4_denom_pos`,
  `QuaternionAlgebra.sq_add_mul_add_eq_zero_iff_case4`,
  `QuaternionAlgebra.sq_add_mul_add_eq_zero_iff_case4_coords`,
  `QuaternionAlgebra.exists_sq_add_mul_add_eq_zero`,
  `QuaternionAlgebra.infinite_sq_add_mul_add_eq_zero_iff`,
  `QuaternionAlgebra.existsUnique_sq_add_mul_add_eq_zero_iff`
* `Quaternion.normInv_neg_one_eq_inv`, `Quaternion.quadParamA_eq_normSq`,
  `Quaternion.quadParamB_eq_normSq`, `Quaternion.sq_add_mul_add_eq_zero_iff_case1`,
  `Quaternion.infinite_sols_of_case1`, `Quaternion.sq_add_mul_add_eq_zero_iff_case2`,
  `Quaternion.sq_add_mul_add_eq_zero_iff_case3`, `Quaternion.sq_add_mul_add_eq_zero_iff_case4`,
  `Quaternion.sq_add_mul_add_eq_zero_iff_case4_coords`,
  `Quaternion.exists_sq_add_mul_add_eq_zero`,
  `Quaternion.infinite_sq_add_mul_add_eq_zero_iff`,
  `Quaternion.existsUnique_sq_add_mul_add_eq_zero_iff`
* `QuaternionAlgebra.witness_neg2_neg3_case1_infinite`,
  `QuaternionAlgebra.witness_neg2_neg3_case4_cubic_root_four`,
  `QuaternionAlgebra.witness_neg2_neg3_case4_unique`,
  `QuaternionAlgebra.witness_split_one_one_failure`

## References

* Geanina Zaharia, Diana-Rodica Munteanu, *A Method for Solving quadratic Equations in Real
  Quaternion Algebra by using Scilab software*, arXiv:2304.08930 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Quaternion

namespace QuaternionAlgebra

/-! ### 1. Shift reduction, invariants, and ordered-field bounds -/

section QuadShiftsAndParams

section AnyField

variable {K : Type*} [Field K] {α β : K}

/-- Imaginary part shift `quadShiftB b := b.im` for monic quadratic reduction. -/
def quadShiftB (b : ℍ[K,α,β]) : ℍ[K,α,β] := b.im

/-- Definitional expansion of `QuaternionAlgebra.quadShiftB`. -/
theorem quadShiftB_def (b : ℍ[K,α,β]) : quadShiftB b = b.im := by rfl

/-- Real coordinate of `quadShiftB b` vanishes identically. -/
@[simp, grind =] theorem re_quadShiftB (b : ℍ[K,α,β]) : (quadShiftB b).re = 0 := by rfl

/-- First imaginary coordinate of `quadShiftB b`. -/
@[simp, grind =] theorem imI_quadShiftB (b : ℍ[K,α,β]) : (quadShiftB b).imI = b.imI := by rfl

/-- Second imaginary coordinate of `quadShiftB b`. -/
@[simp, grind =] theorem imJ_quadShiftB (b : ℍ[K,α,β]) : (quadShiftB b).imJ = b.imJ := by rfl

/-- Third imaginary coordinate of `quadShiftB b`. -/
@[simp, grind =] theorem imK_quadShiftB (b : ℍ[K,α,β]) : (quadShiftB b).imK = b.imK := by rfl

/-- Constant-term shift `quadShiftC b c := c - (b.re / 2) • (b - (b.re / 2 : ℍ[K,α,β]))`. -/
def quadShiftC (b c : ℍ[K,α,β]) : ℍ[K,α,β] :=
  c - (b.re / 2 : K) • (b - ((b.re / 2 : K) : ℍ[K,α,β]))

/-- Definitional expansion of `QuaternionAlgebra.quadShiftC`. -/
theorem quadShiftC_def (b c : ℍ[K,α,β]) :
    quadShiftC b c = c - (b.re / 2 : K) • (b - ((b.re / 2 : K) : ℍ[K,α,β])) := by rfl

/-- First imaginary coordinate of `quadShiftC b c`. -/
@[simp, grind =] theorem imI_quadShiftC (b c : ℍ[K,α,β]) :
    (quadShiftC b c).imI = c.imI - b.re / 2 * b.imI := by rw [quadShiftC_def]; simp

/-- Second imaginary coordinate of `quadShiftC b c`. -/
@[simp, grind =] theorem imJ_quadShiftC (b c : ℍ[K,α,β]) :
    (quadShiftC b c).imJ = c.imJ - b.re / 2 * b.imJ := by rw [quadShiftC_def]; simp

/-- Third imaginary coordinate of `quadShiftC b c`. -/
@[simp, grind =] theorem imK_quadShiftC (b c : ℍ[K,α,β]) :
    (quadShiftC b c).imK = c.imK - b.re / 2 * b.imK := by rw [quadShiftC_def]; simp

/-- First Huang–So invariant `2 * (quadShiftC b c).re + normForm α 0 β b.im`. -/
def quadParamA (b c : ℍ[K,α,β]) : K :=
  2 * (quadShiftC b c).re + normForm α 0 β (quadShiftB b)

/-- Second Huang–So invariant `normForm α 0 β (quadShiftC b c)`. -/
def quadParamB (b c : ℍ[K,α,β]) : K := normForm α 0 β (quadShiftC b c)

/-- Third Huang–So invariant `-2 * (quadShiftB b * quadShiftC b c).re`. -/
def quadParamC (b c : ℍ[K,α,β]) : K := -2 * (quadShiftB b * quadShiftC b c).re

/-- Definitional expansion of `QuaternionAlgebra.quadParamA`. -/
theorem quadParamA_def (b c : ℍ[K,α,β]) :
    quadParamA b c = 2 * (quadShiftC b c).re + normForm α 0 β (quadShiftB b) := by rfl

/-- Definitional expansion of `QuaternionAlgebra.quadParamB`. -/
theorem quadParamB_def (b c : ℍ[K,α,β]) :
    quadParamB b c = normForm α 0 β (quadShiftC b c) := by rfl

/-- Definitional expansion of `QuaternionAlgebra.quadParamC`. -/
theorem quadParamC_def (b c : ℍ[K,α,β]) :
    quadParamC b c = -2 * (quadShiftB b * quadShiftC b c).re := by rfl

/-- Explicit coordinate formula for `QuaternionAlgebra.quadParamC`. -/
@[simp, grind =] theorem quadParamC_eq (b c : ℍ[K,α,β]) :
    quadParamC b c = -2 * (α * b.imI * (c.imI - b.re / 2 * b.imI) +
      β * b.imJ * (c.imJ - b.re / 2 * b.imJ) - α * β * b.imK * (c.imK - b.re / 2 * b.imK)) := by
  rw [quadParamC_def, re_mul]
  simp only [re_quadShiftB, imI_quadShiftB, imJ_quadShiftB, imK_quadShiftB,
    imI_quadShiftC, imJ_quadShiftC, imK_quadShiftC]; ring

section NeZeroTwo

variable [NeZero (2 : K)]

/-- Real coordinate of `quadShiftC b c` when `(2 : K) ≠ 0`. -/
@[simp, grind =] theorem re_quadShiftC (b c : ℍ[K,α,β]) :
    (quadShiftC b c).re = c.re - b.re ^ 2 / 4 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  rw [quadShiftC_def]; simp only [re_sub, re_smul, re_coe, smul_eq_mul]; field_simp [h2, h4]; ring

/-- Explicit coordinate formula for `QuaternionAlgebra.quadParamA` when `(2 : K) ≠ 0`. -/
@[simp, grind =] theorem quadParamA_eq (b c : ℍ[K,α,β]) :
    quadParamA b c =
      2 * c.re - b.re ^ 2 / 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  rw [quadParamA_def, re_quadShiftC, normForm_apply_coordinates]
  simp only [re_quadShiftB, imI_quadShiftB, imJ_quadShiftB, imK_quadShiftB]
  field_simp [h2, h4]; ring

/-- Explicit coordinate formula for `QuaternionAlgebra.quadParamB` when `(2 : K) ≠ 0`. -/
@[simp, grind =] theorem quadParamB_eq (b c : ℍ[K,α,β]) :
    quadParamB b c =
      (c.re - b.re ^ 2 / 4) ^ 2 - α * (c.imI - b.re / 2 * b.imI) ^ 2 -
        β * (c.imJ - b.re / 2 * b.imJ) ^ 2 + α * β * (c.imK - b.re / 2 * b.imK) ^ 2 := by
  rw [quadParamB_def, normForm_apply_coordinates, re_quadShiftC, imI_quadShiftC,
    imJ_quadShiftC, imK_quadShiftC]; ring

/-- Depressed-quadratic shift identity in `ℍ[K,α,β]` when `(2 : K) ≠ 0`. -/
theorem sq_add_mul_add_eq_shift (x b c : ℍ[K,α,β]) :
    (x + ((b.re / 2 : K) : ℍ[K,α,β])) ^ 2 +
        quadShiftB b * (x + ((b.re / 2 : K) : ℍ[K,α,β])) + quadShiftC b c =
      x ^ 2 + b * x + c := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  ext <;> simp only [sq, re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul, imK_mul,
    re_coe, imI_coe, imJ_coe, imK_coe, re_quadShiftB, imI_quadShiftB, imJ_quadShiftB,
    imK_quadShiftB, re_quadShiftC, imI_quadShiftC, imJ_quadShiftC, imK_quadShiftC] <;>
    field_simp [h2, h4] <;> ring

/-- Equivalence between `x ^ 2 + b * x + c = 0` and its depressed shift when `(2 : K) ≠ 0`. -/
theorem sq_add_mul_add_eq_zero_iff_shift (x b c : ℍ[K,α,β]) :
    x ^ 2 + b * x + c = 0 ↔
      (x + ((b.re / 2 : K) : ℍ[K,α,β])) ^ 2 +
        quadShiftB b * (x + ((b.re / 2 : K) : ℍ[K,α,β])) + quadShiftC b c = 0 := by
  rw [sq_add_mul_add_eq_shift]

end NeZeroTwo
end AnyField
end QuadShiftsAndParams

section OrderedFieldParams

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {α β : K}

/-- When `α < 0` and `β < 0`, `quadParamB b c ≥ 0`. -/
theorem quadParamB_nonneg (hα : α < 0) (hβ : β < 0) (b c : ℍ[K,α,β]) :
    0 ≤ quadParamB b c := by
  rw [quadParamB_def]; exact (posDef_normForm_of_neg hα hβ).nonneg (quadShiftC b c)

/-- When `α < 0`, `β < 0`, and `b.im ≠ 0`, `quadParamA < 0 → quadParamA ^ 2 < 4 * quadParamB`. -/
theorem quadParamA_neg_imp_sq_lt (hα : α < 0) (hβ : β < 0) {b : ℍ[K,α,β]}
    (hb : b.im ≠ 0) (c : ℍ[K,α,β]) (hA : quadParamA b c < 0) :
    quadParamA b c ^ 2 < 4 * quadParamB b c := by
  set c' := quadShiftC b c; set N := normForm α 0 β b.im
  have hN : 0 < N := posDef_normForm_of_neg hα hβ _ hb
  have hc'im : 0 ≤ normForm α 0 β c'.im := (posDef_normForm_of_neg hα hβ).nonneg c'.im
  have hAeq : quadParamA b c = 2 * c'.re + N := by rw [quadParamA_def, quadShiftB_def]
  have hBeq : quadParamB b c = c'.re ^ 2 + normForm α 0 β c'.im := by
    rw [quadParamB_def, normForm_apply_coordinates, normForm_apply_coordinates]
    simp only [re_im, imI_im, imJ_im, imK_im]; ring
  rw [hAeq] at hA
  have hdiff : 4 * quadParamB b c - quadParamA b c ^ 2 =
      4 * normForm α 0 β c'.im - N * (4 * c'.re + N) := by rw [hAeq, hBeq]; ring
  have h4cN : 4 * c'.re + N < -N := by linarith
  have hprod : N ^ 2 < -(N * (4 * c'.re + N)) := by nlinarith
  linarith [sq_pos_of_ne_zero hN.ne']

end OrderedFieldParams

/-! ### 2. Complete four-case classification in `ℍ[ℝ,α,β]` -/

section RealClassification

private lemma normForm_eq_re_sq_add_normForm_im {R : Type*} [CommRing R] (α β : R)
    (q : ℍ[R,α,β]) : normForm α 0 β q = q.re ^ 2 + normForm α 0 β q.im := by
  rw [normForm_apply_coordinates, normForm_apply_coordinates]
  simp only [re_im, imI_im, imJ_im, imK_im]; ring

private lemma sq_eq_re_sq_sub_normForm_im_add {R : Type*} [CommRing R] (α β : R)
    (u : ℍ[R,α,β]) :
    u ^ 2 = ((u.re ^ 2 - normForm α 0 β u.im : R) : ℍ[R,α,β]) + (2 * u.re) • u.im := by
  ext <;> simp [sq, normForm_apply_coordinates] <;> ring

private lemma case123_eq_zero_iff {α β : ℝ} (b c x : ℍ[ℝ,α,β]) (hb : b.im = 0) :
    x ^ 2 + b * x + c = 0 ↔
      (x.re + b.re / 2) ^ 2 - normForm α 0 β x.im = b.re ^ 2 / 4 - c.re ∧
        (2 * (x.re + b.re / 2)) • x.im = -c.im := by
  rw [sq_add_mul_add_eq_zero_iff_shift, quadShiftB_def, hb, zero_mul, add_zero]
  set u := x + ((b.re / 2 : ℝ) : ℍ[ℝ,α,β])
  have huim : u.im = x.im := by simp [u]
  have hure : u.re = x.re + b.re / 2 := by simp [u]
  have hsplit : u ^ 2 + quadShiftC b c = 0 ↔
      (u ^ 2 + quadShiftC b c).re = 0 ∧ (u ^ 2 + quadShiftC b c).im = 0 :=
    ⟨fun h ↦ by simp [h], fun ⟨hre, him⟩ ↦ by
      rw [← re_add_im (u ^ 2 + quadShiftC b c), hre, him, coe_zero, add_zero]⟩
  rw [hsplit, re_add, im_add, sq_eq_re_sq_sub_normForm_im_add α β u]
  simp only [re_add, re_coe, re_smul, re_im, smul_eq_mul, mul_zero, add_zero,
    re_quadShiftC, im_add, im_coe, zero_add, im_smul, im_idem, huim, hure]
  have hbI : b.imI = 0 := congrArg imI hb
  have hbJ : b.imJ = 0 := congrArg imJ hb
  have hbK : b.imK = 0 := congrArg imK hb
  have himC : (quadShiftC b c).im = c.im := by ext <;> simp [hbI, hbJ, hbK]
  rw [himC]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, eq_neg_of_add_eq_zero_left h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by rw [h2, neg_add_cancel]⟩⟩

/-- Case 1 (`b.im = 0`, `c.im = 0`, `b.re ^ 2 < 4 * c.re`) characterization in `ℍ[ℝ,α,β]`. -/
theorem sq_add_mul_add_eq_zero_iff_case1 {α β : ℝ}
    {b c : ℍ[ℝ,α,β]} (hb : b.im = 0) (hc : c.im = 0) (hdisc : b.re ^ 2 < 4 * c.re)
    (x : ℍ[ℝ,α,β]) :
    x ^ 2 + b * x + c = 0 ↔
      x.re = -(b.re / 2) ∧ normForm α 0 β x.im = c.re - b.re ^ 2 / 4 := by
  rw [case123_eq_zero_iff b c x hb, hc, neg_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x.im ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, sub_zero] at h1; nlinarith [sq_nonneg (x.re + b.re / 2)]
    have hre : x.re = -(b.re / 2) := by linarith [(smul_eq_zero.mp h2).resolve_right hx]
    refine ⟨hre, ?_⟩
    rw [hre, neg_add_cancel, zero_pow two_ne_zero, zero_sub] at h1; linarith
  · rintro ⟨hre, hnorm⟩
    have hsum : x.re + b.re / 2 = 0 := by linarith
    rw [hsum, zero_pow two_ne_zero, zero_sub, hnorm, mul_zero, zero_smul]; exact ⟨by ring, rfl⟩

/-- Case 1 infinitude in `ℍ[ℝ,α,β]`: when `b.im = 0`, `c.im = 0`, and `b.re ^ 2 < 4 * c.re`,
`x ^ 2 + b * x + c = 0` has infinitely many solutions. -/
theorem infinite_sols_of_case1 {α β : ℝ} (hα : α < 0) (hβ : β < 0) {b c : ℍ[ℝ,α,β]}
    (hb : b.im = 0) (hc : c.im = 0) (hdisc : b.re ^ 2 < 4 * c.re) :
    Set.Infinite {x : ℍ[ℝ,α,β] | x ^ 2 + b * x + c = 0} := by
  let d : ℝ := c.re - b.re ^ 2 / 4
  have hd : 0 < d := by dsimp only [d]; linarith
  let r₁ : ℝ := Real.sqrt (d / (-α)); let r₂ : ℝ := Real.sqrt (d / (-β))
  let γ : ℝ → ℍ[ℝ,α,β] := fun t ↦ ⟨-(b.re / 2), r₁ * t, r₂ * Real.sqrt (1 - t ^ 2), 0⟩
  have himg : γ '' Set.Ioo 0 1 ⊆ {x : ℍ[ℝ,α,β] | x ^ 2 + b * x + c = 0} := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_ofPred_eq, sq_add_mul_add_eq_zero_iff_case1 hb hc hdisc]
    refine ⟨rfl, ?_⟩
    have hsq1 : r₁ ^ 2 = d / (-α) := Real.sq_sqrt (div_pos hd (neg_pos.mpr hα)).le
    have hsq2 : r₂ ^ 2 = d / (-β) := Real.sq_sqrt (div_pos hd (neg_pos.mpr hβ)).le
    have hsq3 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
    rw [normForm_apply_coordinates]; simp only [re_im, imI_im, imJ_im, imK_im, γ]
    have ha : α ≠ 0 := hα.ne; have hbne : β ≠ 0 := hβ.ne
    calc
      0 ^ 2 + 0 * 0 * (r₁ * t) - α * (r₁ * t) ^ 2 -
          β * (r₂ * Real.sqrt (1 - t ^ 2)) ^ 2 - 0 * β * (r₂ * Real.sqrt (1 - t ^ 2)) * 0 +
          α * β * 0 ^ 2
        = (-α) * r₁ ^ 2 * t ^ 2 + (-β) * r₂ ^ 2 * Real.sqrt (1 - t ^ 2) ^ 2 := by ring
      _ = d := by rw [hsq1, hsq2, hsq3]; field_simp [ha, hbne]; ring
  have hinj : Set.InjOn γ (Set.Ioo 0 1) := fun t₁ _ t₂ _ heq ↦
    mul_left_cancel₀ (Real.sqrt_pos.mpr (div_pos hd (neg_pos.mpr hα))).ne' (congrArg imI heq)
  exact ((Set.Ioo_infinite zero_lt_one).image hinj).mono himg

/-- Case 2 (`b.im = 0`, `c.im = 0`, `4 * c.re ≤ b.re ^ 2`) characterization in `ℍ[ℝ,α,β]`. -/
theorem sq_add_mul_add_eq_zero_iff_case2 {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b c : ℍ[ℝ,α,β]} (hb : b.im = 0) (hc : c.im = 0) (hdisc : 4 * c.re ≤ b.re ^ 2)
    (x : ℍ[ℝ,α,β]) :
    x ^ 2 + b * x + c = 0 ↔
      x = (((-b.re + Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ,α,β]) ∨
      x = (((-b.re - Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ,α,β]) := by
  have hdsq : Real.sqrt (b.re ^ 2 - 4 * c.re) ^ 2 = b.re ^ 2 - 4 * c.re :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc)
  rw [case123_eq_zero_iff b c x hb, hc, neg_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have him0 : x.im = 0 := by
      by_contra himne
      have hre : x.re + b.re / 2 = 0 := by linarith [(smul_eq_zero.mp h2).resolve_right himne]
      rw [hre, zero_pow two_ne_zero, zero_sub] at h1
      linarith [posDef_normForm_of_neg hα hβ _ himne]
    rw [him0, map_zero, sub_zero] at h1
    have hsq : (2 * x.re + b.re) ^ 2 = Real.sqrt (b.re ^ 2 - 4 * c.re) ^ 2 := by
      rw [hdsq]; linarith
    have hxI : x.imI = 0 := congrArg imI him0
    have hxJ : x.imJ = 0 := congrArg imJ him0
    have hxK : x.imK = 0 := congrArg imK him0
    have hxcoe : x = (x.re : ℍ[ℝ,α,β]) := by ext <;> simp [hxI, hxJ, hxK]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left; rw [hxcoe]; congr 1; linarith
    · right; rw [hxcoe]; congr 1; linarith
  · rintro (rfl | rfl) <;>
      · simp only [re_coe, im_coe, map_zero, sub_zero, smul_zero, and_true]; nlinarith [hdsq]

/-- Positive scalar modulus `ρ` for Case 3 (`b.im = 0`, `c.im ≠ 0`). -/
noncomputable def quadCase3Modulus (α β : ℝ) (b c : ℍ[ℝ,α,β]) : ℝ :=
  Real.sqrt (((b.re ^ 2 / 4 - c.re) +
    Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im)) / 2)

/-- Definitional expansion of `QuaternionAlgebra.quadCase3Modulus`. -/
theorem quadCase3Modulus_def (α β : ℝ) (b c : ℍ[ℝ,α,β]) :
    quadCase3Modulus α β b c = Real.sqrt (((b.re ^ 2 / 4 - c.re) +
      Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im)) / 2) := by rfl

private lemma quadCase3Modulus_rad_nonneg {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    (b c : ℍ[ℝ,α,β]) :
    0 ≤ ((b.re ^ 2 / 4 - c.re) +
      Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im)) / 2 := by
  have hle : |b.re ^ 2 / 4 - c.re| ≤
      Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right ((posDef_normForm_of_neg hα hβ).nonneg c.im))
  linarith [neg_abs_le (b.re ^ 2 / 4 - c.re)]

/-- Strict positivity `0 < quadCase3Modulus α β b c` when `α < 0`, `β < 0`, and `c.im ≠ 0`. -/
theorem quadCase3Modulus_pos {α β : ℝ} (hα : α < 0) (hβ : β < 0) (b : ℍ[ℝ,α,β])
    {c : ℍ[ℝ,α,β]} (hc : c.im ≠ 0) : 0 < quadCase3Modulus α β b c := by
  rw [quadCase3Modulus_def, Real.sqrt_pos]
  have hlt : |b.re ^ 2 / 4 - c.re| <
      Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (lt_add_of_pos_right _ (posDef_normForm_of_neg hα hβ _ hc))
  linarith [neg_abs_le (b.re ^ 2 / 4 - c.re)]

/-- Square formula for `QuaternionAlgebra.quadCase3Modulus` when `α < 0` and `β < 0`. -/
theorem quadCase3Modulus_sq {α β : ℝ} (hα : α < 0) (hβ : β < 0) (b c : ℍ[ℝ,α,β]) :
    quadCase3Modulus α β b c ^ 2 = ((b.re ^ 2 / 4 - c.re) +
      Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im)) / 2 := by
  rw [quadCase3Modulus_def, Real.sq_sqrt (quadCase3Modulus_rad_nonneg hα hβ b c)]

/-- Quartic equation satisfied by `QuaternionAlgebra.quadCase3Modulus` when `α < 0` and `β < 0`. -/
theorem quadCase3Modulus_quartic {α β : ℝ} (hα : α < 0) (hβ : β < 0) (b c : ℍ[ℝ,α,β]) :
    4 * quadCase3Modulus α β b c ^ 4 +
        (4 * c.re - b.re ^ 2) * quadCase3Modulus α β b c ^ 2 - normForm α 0 β c.im = 0 := by
  have hsq := quadCase3Modulus_sq hα hβ b c
  have hRsq : Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im) ^ 2 =
      (b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) ((posDef_normForm_of_neg hα hβ).nonneg c.im))
  have hsq2 : (2 * quadCase3Modulus α β b c ^ 2 - (b.re ^ 2 / 4 - c.re)) ^ 2 =
      (b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im := by
    rw [show 2 * quadCase3Modulus α β b c ^ 2 - (b.re ^ 2 / 4 - c.re) =
      Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im) by linarith, hRsq]
  linarith

private lemma case3_check {α β : ℝ} {b c : ℍ[ℝ,α,β]} (s : ℝ) (hs : s ≠ 0)
    (hquart : 4 * s ^ 4 + (4 * c.re - b.re ^ 2) * s ^ 2 - normForm α 0 β c.im = 0) :
    (((-b.re / 2 + s : ℝ) : ℍ[ℝ,α,β]) - (2 * s)⁻¹ • c.im).re + b.re / 2 = s ∧
      (s ^ 2 - normForm α 0 β
        (((((-b.re / 2 + s : ℝ) : ℍ[ℝ,α,β]) - (2 * s)⁻¹ • c.im)).im) = b.re ^ 2 / 4 - c.re) ∧
      (2 * s) • (((((-b.re / 2 + s : ℝ) : ℍ[ℝ,α,β]) - (2 * s)⁻¹ • c.im)).im) = -c.im := by
  have hnorm_im : normForm α 0 β (-((2 * s)⁻¹ • c.im)) = normForm α 0 β c.im / (4 * s ^ 2) := by
    rw [(normForm α 0 β).map_neg, QuadraticMap.map_smul, smul_eq_mul]; field_simp [hs]; ring
  have h1 : ((((-b.re / 2 + s : ℝ) : ℍ[ℝ,α,β]) - (2 * s)⁻¹ • c.im)).im =
      -((2 * s)⁻¹ • c.im) := by simp
  refine ⟨by simp; ring, ?_, ?_⟩
  · rw [h1, hnorm_im]; field_simp [hs]; linarith [hquart]
  · rw [h1, smul_neg, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hs), one_smul]

/-- Case 3 (`b.im = 0`, `c.im ≠ 0`) characterization in `ℍ[ℝ,α,β]`. -/
theorem sq_add_mul_add_eq_zero_iff_case3 {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b c : ℍ[ℝ,α,β]} (hb : b.im = 0) (hc : c.im ≠ 0) (x : ℍ[ℝ,α,β]) :
    x ^ 2 + b * x + c = 0 ↔
      x = (((-b.re / 2 + quadCase3Modulus α β b c : ℝ) : ℍ[ℝ,α,β]) -
        (2 * quadCase3Modulus α β b c)⁻¹ • c.im) ∨
      x = (((-b.re / 2 - quadCase3Modulus α β b c : ℝ) : ℍ[ℝ,α,β]) +
        (2 * quadCase3Modulus α β b c)⁻¹ • c.im) := by
  set ρ := quadCase3Modulus α β b c
  have hρpos := quadCase3Modulus_pos hα hβ b hc
  have hquart := quadCase3Modulus_quartic hα hβ b c
  have hNpos := posDef_normForm_of_neg hα hβ _ hc
  rw [case123_eq_zero_iff b c x hb]
  constructor
  · rintro ⟨h1, h2⟩
    have hre_ne : x.re + b.re / 2 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_smul] at h2; exact hc (by simpa using congrArg Neg.neg h2.symm)
    have him : x.im = (-(2 * (x.re + b.re / 2))⁻¹) • c.im := by
      have hs := congrArg ((2 * (x.re + b.re / 2))⁻¹ • ·) h2
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hre_ne), one_smul, smul_neg] at hs
      rw [hs, neg_smul]
    have hnorm_im : normForm α 0 β x.im = normForm α 0 β c.im / (4 * (x.re + b.re / 2) ^ 2) := by
      rw [him, QuadraticMap.map_smul, smul_eq_mul]; field_simp [hre_ne]; norm_num
    set t := (x.re + b.re / 2) ^ 2
    have ht_eq : 4 * t ^ 2 + (4 * c.re - b.re ^ 2) * t - normForm α 0 β c.im = 0 := by
      rw [hnorm_im] at h1
      have h2ne : x.re * 2 + b.re ≠ 0 := fun h ↦ hre_ne (by linarith)
      have h1' := congrArg (4 * t * ·) h1
      dsimp only [t] at h1' ⊢; field_simp [h2ne] at h1'; ring_nf at h1' ⊢; linarith
    have hdiff : (t - ρ ^ 2) * (4 * (t + ρ ^ 2) + (4 * c.re - b.re ^ 2)) = 0 := by
      dsimp only [t] at ht_eq ⊢; linarith [ht_eq, hquart]
    have hsqρ : ρ ^ 2 = ((b.re ^ 2 / 4 - c.re) +
        Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im)) / 2 :=
      quadCase3Modulus_sq hα hβ b c
    have h4ρ : 4 * ρ ^ 2 + (4 * c.re - b.re ^ 2) =
        2 * (Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im) -
          (b.re ^ 2 / 4 - c.re)) := by rw [hsqρ]; ring
    have hlt_abs : |b.re ^ 2 / 4 - c.re| <
        Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ hNpos)
    have hdiff_pos : 0 < Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm α 0 β c.im) -
        (b.re ^ 2 / 4 - c.re) := by linarith [le_abs_self (b.re ^ 2 / 4 - c.re)]
    have ht0 : 0 ≤ t := sq_nonneg _
    have hfac_pos : 0 < 4 * (t + ρ ^ 2) + (4 * c.re - b.re ^ 2) := by
      rw [show 4 * (t + ρ ^ 2) + (4 * c.re - b.re ^ 2) =
        4 * t + (4 * ρ ^ 2 + (4 * c.re - b.re ^ 2)) by ring, h4ρ]
      linarith
    have htsq : (x.re + b.re / 2) ^ 2 = ρ ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hfac_pos.ne')
    have hx_eq : x = (x.re : ℍ[ℝ,α,β]) + x.im := (re_add_im x).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp htsq with hp | hm
    · left; rw [hx_eq, him, hp, show x.re = -b.re / 2 + ρ by linarith, neg_smul, sub_eq_add_neg]
    · right; rw [hx_eq, him, hm, show x.re = -b.re / 2 - ρ by linarith,
        show -(2 * -ρ)⁻¹ = (2 * ρ)⁻¹ by ring]
  · rintro (rfl | rfl)
    · have hc1 := case3_check ρ hρpos.ne' hquart; rw [hc1.1]; exact ⟨hc1.2.1, hc1.2.2⟩
    · have hq' : 4 * (-ρ) ^ 4 + (4 * c.re - b.re ^ 2) * (-ρ) ^ 2 - normForm α 0 β c.im = 0 := by
        linear_combination hquart
      have hc2 := case3_check (-ρ) (neg_ne_zero.mpr hρpos.ne') hq'
      have hims : (2 * ρ)⁻¹ • c.im = -((2 * -ρ)⁻¹ • c.im) := by
        rw [← neg_smul]; congr 1; ring
      have hrew : ((-b.re / 2 - ρ : ℝ) : ℍ[ℝ,α,β]) + (2 * ρ)⁻¹ • c.im =
          ((-b.re / 2 + -ρ : ℝ) : ℍ[ℝ,α,β]) - (2 * -ρ)⁻¹ • c.im := by
        rw [hims, ← sub_eq_add_neg]; ring_nf
      rw [hrew, hc2.1]; exact ⟨hc2.2.1, hc2.2.2⟩

/-- Positivity of `W ^ 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2` when `α < 0`,
`β < 0`, and `b.im ≠ 0`. -/
theorem case4_denom_pos {α β : ℝ} (hα : α < 0) (hβ : β < 0) {b : ℍ[ℝ,α,β]}
    (hb : b.im ≠ 0) (W : ℝ) :
    0 < W ^ 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2 := by
  have hnb := posDef_normForm_of_neg hα hβ _ hb
  rw [normForm_apply_coordinates] at hnb; simp only [re_im, imI_im, imJ_im, imK_im] at hnb
  linarith [sq_nonneg W]

private lemma normForm_im_add_coe {R : Type*} [CommRing R] (α β : R) (b : ℍ[R,α,β]) (W : R) :
    normForm α 0 β (b.im + (W : ℍ[R,α,β])) =
      W ^ 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2 := by
  rw [normForm_apply_coordinates]
  simp only [re_add, re_im, re_coe, zero_add, imI_add, imI_im, imI_coe, add_zero,
    imJ_add, imJ_im, imJ_coe, imK_add, imK_im, imK_coe]; ring

private lemma im_add_coe_ne_zero {R : Type*} [CommRing R] {α β : R} {b : ℍ[R,α,β]}
    (hb : b.im ≠ 0) (W : R) : b.im + (W : ℍ[R,α,β]) ≠ 0 := fun h0 ↦
  hb (by simpa using congrArg im h0)

private lemma re_star_im_add_coe_mul_sub {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) :
    (star (b.im + (W : ℍ[ℝ,α,β])) * (quadShiftC b c - (Y : ℍ[ℝ,α,β]))).re =
      W * ((quadShiftC b c).re - Y) + quadParamC b c / 2 := by
  rw [quadParamC_def, quadShiftB_def]
  simp only [re_mul, re_star, zero_mul, add_zero, re_add, re_im, re_coe, zero_add,
    imI_star, imI_add, imI_im, imI_coe, imJ_star, imJ_add, imJ_im, imJ_coe,
    imK_star, imK_add, imK_im, imK_coe, re_sub, imI_sub, imJ_sub, imK_sub, sub_zero]; ring

private lemma case4_backward_aux {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b c : ℍ[ℝ,α,β]} (hb : b.im ≠ 0) {W Y : ℝ}
    (hsol : IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) W Y) :
    let u := -normInv α β (b.im + (W : ℍ[ℝ,α,β])) * (quadShiftC b c - (Y : ℍ[ℝ,α,β]))
    2 * u.re = W ∧ normForm α 0 β u = Y ∧ u ^ 2 + quadShiftB b * u + quadShiftC b c = 0 := by
  intro u
  set bw := b.im + (W : ℍ[ℝ,α,β])
  have hnbw_eq : normForm α 0 β bw = W ^ 2 + normForm α 0 β b.im := by
    rw [normForm_eq_re_sq_add_normForm_im]; simp [bw]
  have hnbw_ne : normForm α 0 β bw ≠ 0 :=
    (posDef_normForm_of_neg hα hβ _ (im_add_coe_ne_zero hb W)).ne'
  have hnbw_ne' : W ^ 2 + normForm α 0 β b.im ≠ 0 := hnbw_eq ▸ hnbw_ne
  rw [isHuangSoSystemSol_iff, quadParamA_def, quadParamB_def, quadShiftB_def] at hsol
  have hu_re : 2 * u.re = W := by
    have hre : u.re = -(normForm α 0 β bw)⁻¹ *
        (star bw * (quadShiftC b c - (Y : ℍ[ℝ,α,β]))).re := by
      dsimp only [u]
      rw [neg_mul, re_neg, normInv_def, Algebra.smul_mul_assoc, re_smul, smul_eq_mul]; ring
    rw [hre, re_star_im_add_coe_mul_sub, hnbw_eq]; field_simp [hnbw_ne']; linarith [hsol.2]
  have hu_norm : normForm α 0 β u = Y := by
    dsimp only [u]
    rw [neg_mul, (normForm α 0 β).map_neg, normForm_mul, normForm_normInv_of_ne_zero hnbw_ne]
    have hnc : normForm α 0 β (quadShiftC b c - (Y : ℍ[ℝ,α,β])) =
        Y ^ 2 - 2 * (quadShiftC b c).re * Y + normForm α 0 β (quadShiftC b c) := by
      rw [normForm_eq_re_sq_add_normForm_im,
        normForm_eq_re_sq_add_normForm_im α β (quadShiftC b c)]
      simp only [re_sub, re_coe, im_sub, im_coe, sub_zero]; ring
    rw [hnc, hnbw_eq]; field_simp [hnbw_ne']; linarith [hsol.1]
  have hbw_u : (b.im + (W : ℍ[ℝ,α,β])) * u = -(quadShiftC b c - (Y : ℍ[ℝ,α,β])) := by
    dsimp only [u]; rw [neg_mul, mul_neg, ← mul_assoc, mul_normInv_of_ne_zero hnbw_ne, one_mul]
  have hch := sq_sub_reducedTrace_smul_add_normForm (c₁ := α) (c₂ := 0) (c₃ := β) u
  rw [reducedTrace_zero_middle, hu_re, hu_norm] at hch
  rw [add_mul, coe_mul_eq_smul] at hbw_u
  have hshift : u ^ 2 + quadShiftB b * u + quadShiftC b c = 0 := by
    rw [quadShiftB_def]
    calc u ^ 2 + b.im * u + quadShiftC b c
        = (u ^ 2 - W • u + (Y : ℍ[ℝ,α,β])) +
            ((b.im * u + W • u) + (quadShiftC b c - (Y : ℍ[ℝ,α,β]))) := by abel
      _ = 0 := by rw [hch, hbw_u]; abel
  exact ⟨hu_re, hu_norm, hshift⟩

/-- Case 4 (`b.im ≠ 0`) algebraic classification in `ℍ[ℝ,α,β]`. -/
theorem sq_add_mul_add_eq_zero_iff_case4 {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b : ℍ[ℝ,α,β]} (hb : b.im ≠ 0) (c x : ℍ[ℝ,α,β]) :
    x ^ 2 + b * x + c = 0 ↔
      ∃ W Y : ℝ, 0 ≤ Y ∧
        IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) W Y ∧
        x = -(b.re / 2 : ℝ) -
          normInv α β (b.im + (W : ℍ[ℝ,α,β])) * (quadShiftC b c - (Y : ℍ[ℝ,α,β])) := by
  constructor
  · intro hx
    rw [sq_add_mul_add_eq_zero_iff_shift] at hx
    set u := x + ((b.re / 2 : ℝ) : ℍ[ℝ,α,β]); set W := 2 * u.re; set Y := normForm α 0 β u
    have hch := sq_sub_reducedTrace_smul_add_normForm (c₁ := α) (c₂ := 0) (c₃ := β) u
    rw [reducedTrace_zero_middle] at hch
    have hbw_u : (b.im + (W : ℍ[ℝ,α,β])) * u = -(quadShiftC b c - (Y : ℍ[ℝ,α,β])) := by
      rw [add_mul, coe_mul_eq_smul, ← quadShiftB_def]
      calc quadShiftB b * u + W • u
          = (u ^ 2 + quadShiftB b * u + quadShiftC b c) - (u ^ 2 - W • u + (Y : ℍ[ℝ,α,β])) -
              (quadShiftC b c - (Y : ℍ[ℝ,α,β])) := by abel
        _ = -(quadShiftC b c - (Y : ℍ[ℝ,α,β])) := by rw [hx, hch, sub_zero, zero_sub]
    set bw := b.im + (W : ℍ[ℝ,α,β])
    have hnbw_eq : normForm α 0 β bw = W ^ 2 + normForm α 0 β b.im := by
      rw [normForm_eq_re_sq_add_normForm_im]; simp [bw]
    have hnbw_ne : normForm α 0 β bw ≠ 0 :=
      (posDef_normForm_of_neg hα hβ _ (im_add_coe_ne_zero hb W)).ne'
    have hnbw_ne' : W ^ 2 + normForm α 0 β b.im ≠ 0 := hnbw_eq ▸ hnbw_ne
    have hu_eq : u = -normInv α β bw * (quadShiftC b c - (Y : ℍ[ℝ,α,β])) := by
      calc u = (normInv α β bw * bw) * u := by rw [normInv_mul_of_ne_zero hnbw_ne, one_mul]
        _ = normInv α β bw * (bw * u) := mul_assoc _ _ _
        _ = -normInv α β bw * (quadShiftC b c - (Y : ℍ[ℝ,α,β])) := by
            rw [hbw_u, mul_neg, neg_mul]
    have hx_eq : x = -(b.re / 2 : ℝ) - normInv α β bw * (quadShiftC b c - (Y : ℍ[ℝ,α,β])) := by
      calc x = u - ((b.re / 2 : ℝ) : ℍ[ℝ,α,β]) := by dsimp only [u]; abel
        _ = -(b.re / 2 : ℝ) - normInv α β bw * (quadShiftC b c - (Y : ℍ[ℝ,α,β])) := by
            rw [hu_eq, neg_mul]; abel
    have hEq1 : Y ^ 2 - (quadParamA b c + W ^ 2) * Y + quadParamB b c = 0 := by
      have hnm := congrArg (normForm α 0 β) hbw_u
      rw [normForm_mul, (normForm α 0 β).map_neg] at hnm
      have hnc : normForm α 0 β (quadShiftC b c - (Y : ℍ[ℝ,α,β])) =
          Y ^ 2 - 2 * (quadShiftC b c).re * Y + normForm α 0 β (quadShiftC b c) := by
        rw [normForm_eq_re_sq_add_normForm_im,
          normForm_eq_re_sq_add_normForm_im α β (quadShiftC b c)]
        simp only [re_sub, re_coe, im_sub, im_coe, sub_zero]; ring
      rw [hnbw_eq, hnc] at hnm; rw [quadParamA_def, quadParamB_def, quadShiftB_def]; linarith
    have hEq2 : W ^ 3 + (quadParamA b c - 2 * Y) * W + quadParamC b c = 0 := by
      have hre : u.re = -(normForm α 0 β bw)⁻¹ *
          (star bw * (quadShiftC b c - (Y : ℍ[ℝ,α,β]))).re := by
        conv_lhs => rw [hu_eq]
        rw [neg_mul, re_neg, normInv_def, Algebra.smul_mul_assoc, re_smul, smul_eq_mul]; ring
      rw [re_star_im_add_coe_mul_sub, hnbw_eq] at hre
      have hmul := congrArg ((W ^ 2 + normForm α 0 β b.im) * ·) hre
      field_simp [hnbw_ne'] at hmul; rw [quadParamA_def, quadShiftB_def]
      dsimp only [W] at hmul ⊢; linarith
    exact ⟨W, Y, (posDef_normForm_of_neg hα hβ).nonneg u,
      (isHuangSoSystemSol_iff _ _ _ _ _).mpr ⟨hEq1, hEq2⟩, hx_eq⟩
  · rintro ⟨W, Y, _, hsol, rfl⟩; rw [sq_add_mul_add_eq_zero_iff_shift]
    have hsum : (-(b.re / 2 : ℝ) -
        normInv α β (b.im + (W : ℍ[ℝ,α,β])) * (quadShiftC b c - (Y : ℍ[ℝ,α,β]))) +
        ((b.re / 2 : ℝ) : ℍ[ℝ,α,β]) =
        -normInv α β (b.im + (W : ℍ[ℝ,α,β])) * (quadShiftC b c - (Y : ℍ[ℝ,α,β])) := by
      rw [neg_mul]; abel
    rw [hsum]; exact (case4_backward_aux hα hβ hb hsol).2.2

private lemma case4_coords_aux {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b : ℍ[ℝ,α,β]} (hb : b.im ≠ 0) (c : ℍ[ℝ,α,β]) {W Y : ℝ}
    (hsol : IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) W Y) :
    let m := W ^ 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2
    let rhs := -(b.re / 2 : ℝ) -
      normInv α β (b.im + (W : ℍ[ℝ,α,β])) * (quadShiftC b c - (Y : ℍ[ℝ,α,β]))
    0 < m ∧ rhs.re = (W - b.re) / 2 ∧
      rhs.imI = ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imI - W * c.imI +
        β * (b.imK * c.imJ - b.imJ * c.imK)) / m ∧
      rhs.imJ = ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imJ - W * c.imJ +
        α * (b.imI * c.imK - b.imK * c.imI)) / m ∧
      rhs.imK = ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imK - W * c.imK +
        b.imI * c.imJ - b.imJ * c.imI) / m := by
  have hm_pos := case4_denom_pos hα hβ hb W; have hm_eq := normForm_im_add_coe α β b W
  have haux := case4_backward_aux hα hβ hb hsol
  refine ⟨hm_pos, ?_, ?_, ?_, ?_⟩
  · have hre : (-normInv α β (b.im + (W : ℍ[ℝ,α,β])) *
        (quadShiftC b c - (Y : ℍ[ℝ,α,β]))).re = W / 2 := by linarith [haux.1]
    rw [re_sub, re_neg, re_coe]; rw [neg_mul, re_neg] at hre; linarith
  all_goals
    simp only [imI_sub, imJ_sub, imK_sub, imI_neg, imJ_neg, imK_neg, imI_coe, imJ_coe, imK_coe,
      neg_zero, zero_sub, sub_zero, imI_mul, imJ_mul, imK_mul, re_normInv, imI_normInv,
      imJ_normInv, imK_normInv, re_sub, re_quadShiftC, re_coe, imI_quadShiftC, imJ_quadShiftC,
      imK_quadShiftC, re_add, re_im, zero_add, imI_add, imI_im, add_zero, imJ_add, imJ_im,
      imK_add, imK_im, hm_eq]
    field_simp [hm_pos.ne']; ring

/-- Case 4 (`b.im ≠ 0`) explicit coordinate classification in `ℍ[ℝ,α,β]`. -/
theorem sq_add_mul_add_eq_zero_iff_case4_coords {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b : ℍ[ℝ,α,β]} (hb : b.im ≠ 0) (c x : ℍ[ℝ,α,β]) :
    x ^ 2 + b * x + c = 0 ↔
      ∃ W Y : ℝ, 0 ≤ Y ∧
        IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) W Y ∧
        let m := W ^ 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2
        0 < m ∧ x.re = (W - b.re) / 2 ∧
        x.imI = ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imI - W * c.imI +
          β * (b.imK * c.imJ - b.imJ * c.imK)) / m ∧
        x.imJ = ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imJ - W * c.imJ +
          α * (b.imI * c.imK - b.imK * c.imI)) / m ∧
        x.imK = ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imK - W * c.imK +
          b.imI * c.imJ - b.imJ * c.imI) / m := by
  rw [sq_add_mul_add_eq_zero_iff_case4 hα hβ hb]
  constructor
  · rintro ⟨W, Y, hY0, hsol, rfl⟩
    obtain ⟨hm, hre, hi, hj, hk⟩ := case4_coords_aux hα hβ hb c hsol
    exact ⟨W, Y, hY0, hsol, hm, hre, hi, hj, hk⟩
  · rintro ⟨W, Y, hY0, hsol, _, hxre, hxi, hxj, hxk⟩
    obtain ⟨_, hre, hi, hj, hk⟩ := case4_coords_aux hα hβ hb c hsol
    refine ⟨W, Y, hY0, hsol, ?_⟩
    ext
    · exact hxre.trans hre.symm
    · exact hxi.trans hi.symm
    · exact hxj.trans hj.symm
    · exact hxk.trans hk.symm

/-- Every monic quadratic equation `x ^ 2 + b * x + c = 0` in `ℍ[ℝ,α,β]` has a solution. -/
theorem exists_sq_add_mul_add_eq_zero {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    (b c : ℍ[ℝ,α,β]) : ∃ x : ℍ[ℝ,α,β], x ^ 2 + b * x + c = 0 := by
  by_cases hb : b.im = 0
  · by_cases hc : c.im = 0
    · by_cases hdisc : b.re ^ 2 < 4 * c.re
      · exact (infinite_sols_of_case1 hα hβ hb hc hdisc).nonempty
      · exact ⟨_, (sq_add_mul_add_eq_zero_iff_case2 hα hβ hb hc (le_of_not_gt hdisc) _).mpr
          (Or.inl rfl)⟩
    · exact ⟨_, (sq_add_mul_add_eq_zero_iff_case3 hα hβ hb hc _).mpr (Or.inl rfl)⟩
  · have hB := quadParamB_nonneg hα hβ b c
    have hAB := fun hA ↦ quadParamA_neg_imp_sq_lt hα hβ hb c hA
    set A := quadParamA b c; set B := quadParamB b c; set C := quadParamC b c
    have hex : ∃ W Y : ℝ, 0 ≤ Y ∧ IsHuangSoSystemSol A B C W Y := by
      by_cases hC : C = 0
      · by_cases hdisc : 4 * B ≤ A ^ 2
        · exact ⟨0, (A + Real.sqrt (A ^ 2 - 4 * B)) / 2,
            (isHuangSoSystemSol_and_nonneg_iff hB hAB _ _).mpr
              (Or.inl ⟨hC, hdisc, rfl, Or.inl rfl⟩)⟩
        · exact ⟨Real.sqrt (2 * Real.sqrt B - A), Real.sqrt B,
            (isHuangSoSystemSol_and_nonneg_iff hB hAB _ _).mpr
              (Or.inr (Or.inl ⟨hC, lt_of_not_ge hdisc, Or.inl rfl, rfl⟩))⟩
      · exact ⟨Real.sqrt (huangSoCubicPosRoot A B C),
          (huangSoCubicPosRoot A B C + A + C / Real.sqrt (huangSoCubicPosRoot A B C)) / 2,
          (isHuangSoSystemSol_and_nonneg_iff hB hAB _ _).mpr
            (Or.inr (Or.inr ⟨hC, Or.inl ⟨rfl, rfl⟩⟩))⟩
    obtain ⟨W, Y, hY0, hsol⟩ := hex
    exact ⟨_, (sq_add_mul_add_eq_zero_iff_case4 hα hβ hb c _).mpr ⟨W, Y, hY0, hsol, rfl⟩⟩

/-- Complete characterization of when `x ^ 2 + b * x + c = 0` in `ℍ[ℝ,α,β]` has infinitely
many solutions. -/
theorem infinite_sq_add_mul_add_eq_zero_iff {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    (b c : ℍ[ℝ,α,β]) :
    Set.Infinite {x : ℍ[ℝ,α,β] | x ^ 2 + b * x + c = 0} ↔
      b.im = 0 ∧ c.im = 0 ∧ b.re ^ 2 < 4 * c.re := by
  refine ⟨fun hinf ↦ ?_, fun ⟨hb, hc, hdisc⟩ ↦ infinite_sols_of_case1 hα hβ hb hc hdisc⟩
  by_contra hneg; apply hinf
  by_cases hb : b.im = 0
  · by_cases hc : c.im = 0
    · have hdisc : 4 * c.re ≤ b.re ^ 2 := by by_contra hlt; exact hneg ⟨hb, hc, lt_of_not_ge hlt⟩
      refine (Set.Finite.insert (((-b.re + Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ,α,β])
        (Set.finite_singleton
          (((-b.re - Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ,α,β]))).subset
        fun x hx ↦ ?_
      rw [Set.mem_ofPred_eq, sq_add_mul_add_eq_zero_iff_case2 hα hβ hb hc hdisc] at hx
      simpa using hx
    · refine (Set.Finite.insert (((-b.re / 2 + quadCase3Modulus α β b c : ℝ) : ℍ[ℝ,α,β]) -
        (2 * quadCase3Modulus α β b c)⁻¹ • c.im) (Set.finite_singleton
          (((-b.re / 2 - quadCase3Modulus α β b c : ℝ) : ℍ[ℝ,α,β]) +
            (2 * quadCase3Modulus α β b c)⁻¹ • c.im))).subset fun x hx ↦ ?_
      rw [Set.mem_ofPred_eq, sq_add_mul_add_eq_zero_iff_case3 hα hβ hb hc] at hx
      simpa using hx
  · have hSfin := finite_isHuangSoSystemSol (C := quadParamC b c)
      (quadParamB_nonneg hα hβ b c) (fun hA ↦ quadParamA_neg_imp_sq_lt hα hβ hb c hA)
    let f : ℝ × ℝ → ℍ[ℝ,α,β] := fun p ↦ -(b.re / 2 : ℝ) -
      normInv α β (b.im + (p.1 : ℍ[ℝ,α,β])) * (quadShiftC b c - (p.2 : ℍ[ℝ,α,β]))
    refine (hSfin.image f).subset fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq, sq_add_mul_add_eq_zero_iff_case4 hα hβ hb] at hx
    obtain ⟨W, Y, hY0, hsol, rfl⟩ := hx; exact ⟨(W, Y), ⟨hY0, hsol⟩, rfl⟩

/-- Complete characterization of when `x ^ 2 + b * x + c = 0` in `ℍ[ℝ,α,β]` has a unique
solution. -/
theorem existsUnique_sq_add_mul_add_eq_zero_iff {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    (b c : ℍ[ℝ,α,β]) :
    (∃! x : ℍ[ℝ,α,β], x ^ 2 + b * x + c = 0) ↔
      (b.im = 0 ∧ c.im = 0 ∧ b.re ^ 2 = 4 * c.re) ∨
        (b.im ≠ 0 ∧ quadParamC b c = 0 ∧ quadParamA b c ^ 2 = 4 * quadParamB b c) := by
  by_cases hb : b.im = 0
  · simp only [hb, ne_eq, not_true_eq_false, false_and, or_false]
    by_cases hc : c.im = 0
    · by_cases hdisc : b.re ^ 2 < 4 * c.re
      · refine iff_of_false ?_ (fun h ↦ hdisc.ne h.2.2)
        rintro ⟨x, _, hxuniq⟩
        exact (infinite_sols_of_case1 hα hβ hb hc hdisc)
          ((Set.finite_singleton x).subset fun y hy ↦ by
            rw [Set.mem_singleton_iff]; exact hxuniq y hy)
      · have hle : 4 * c.re ≤ b.re ^ 2 := le_of_not_gt hdisc
        simp_rw [sq_add_mul_add_eq_zero_iff_case2 hα hβ hb hc hle]
        constructor
        · rintro ⟨_, _, huniq⟩
          have heq := congrArg re ((huniq _ (Or.inl rfl)).trans (huniq _ (Or.inr rfl)).symm)
          simp only [re_coe] at heq
          have hsq0 : Real.sqrt (b.re ^ 2 - 4 * c.re) = 0 := by linarith
          rw [Real.sqrt_eq_zero (sub_nonneg.mpr hle)] at hsq0
          exact ⟨trivial, hc, by linarith⟩
        · rintro ⟨_, _, heq⟩
          refine ⟨((-b.re / 2 : ℝ) : ℍ[ℝ,α,β]), Or.inl (by congr 1; simp [heq]), fun y hy ↦ ?_⟩
          have h0 : b.re ^ 2 - 4 * c.re = 0 := by linarith
          simp only [h0, Real.sqrt_zero, add_zero, sub_zero, or_self] at hy; rw [hy]
    · refine iff_of_false ?_ (fun h ↦ hc h.2.1)
      rintro ⟨_, _, hxuniq⟩
      set r := quadCase3Modulus α β b c
      have hrpos := quadCase3Modulus_pos hα hβ b hc
      have h1 := (sq_add_mul_add_eq_zero_iff_case3 hα hβ hb hc
        ((((-b.re / 2 + r : ℝ) : ℍ[ℝ,α,β]) - (2 * r)⁻¹ • c.im))).mpr (Or.inl rfl)
      have h2 := (sq_add_mul_add_eq_zero_iff_case3 hα hβ hb hc
        ((((-b.re / 2 - r : ℝ) : ℍ[ℝ,α,β]) + (2 * r)⁻¹ • c.im))).mpr (Or.inr rfl)
      have heq := congrArg re ((hxuniq _ h1).trans (hxuniq _ h2).symm)
      simp only [re_sub, re_add, re_coe, re_smul, re_im, smul_eq_mul, mul_zero, sub_zero,
        add_zero] at heq
      linarith
  · simp only [hb, false_and, false_or]
    set A := quadParamA b c; set B := quadParamB b c; set C := quadParamC b c
    have hB := quadParamB_nonneg hα hβ b c
    have hAB := fun hA ↦ quadParamA_neg_imp_sq_lt hα hβ hb c hA
    let f : ℝ → ℝ → ℍ[ℝ,α,β] := fun W Y ↦
      -(b.re / 2 : ℝ) - normInv α β (b.im + (W : ℍ[ℝ,α,β])) * (quadShiftC b c - (Y : ℍ[ℝ,α,β]))
    have hf_inj : ∀ W₁ Y₁ W₂ Y₂ : ℝ, IsHuangSoSystemSol A B C W₁ Y₁ →
        IsHuangSoSystemSol A B C W₂ Y₂ → f W₁ Y₁ = f W₂ Y₂ → W₁ = W₂ ∧ Y₁ = Y₂ := by
      intro W₁ Y₁ W₂ Y₂ hs₁ hs₂ heq
      have ha1 := case4_backward_aux hα hβ hb hs₁; have ha2 := case4_backward_aux hα hβ hb hs₂
      have hsum : ∀ W Y : ℝ, f W Y + ((b.re / 2 : ℝ) : ℍ[ℝ,α,β]) =
          -normInv α β (b.im + (W : ℍ[ℝ,α,β])) * (quadShiftC b c - (Y : ℍ[ℝ,α,β])) := fun W Y ↦ by
        dsimp only [f]; rw [neg_mul]; abel
      have hre := congrArg (fun q ↦ 2 * (q + ((b.re / 2 : ℝ) : ℍ[ℝ,α,β])).re) heq
      have hnm := congrArg (fun q ↦ normForm α 0 β (q + ((b.re / 2 : ℝ) : ℍ[ℝ,α,β]))) heq
      rw [hsum, hsum, ha1.1, ha2.1] at hre; rw [hsum, hsum, ha1.2.1, ha2.2.1] at hnm
      exact ⟨hre, hnm⟩
    have hf_sol : ∀ W Y : ℝ, 0 ≤ Y → IsHuangSoSystemSol A B C W Y →
        (f W Y) ^ 2 + b * (f W Y) + c = 0 := fun W Y hY0 hs ↦
      (sq_add_mul_add_eq_zero_iff_case4 hα hβ hb c _).mpr ⟨W, Y, hY0, hs, rfl⟩
    have hf_pair : (∃! x : ℍ[ℝ,α,β], x ^ 2 + b * x + c = 0) →
        ∀ W₁ Y₁ W₂ Y₂ : ℝ, (0 ≤ Y₁ ∧ IsHuangSoSystemSol A B C W₁ Y₁) →
          (0 ≤ Y₂ ∧ IsHuangSoSystemSol A B C W₂ Y₂) → W₁ = W₂ ∧ Y₁ = Y₂ := by
      rintro ⟨x, _, huniq⟩ W₁ Y₁ W₂ Y₂ h₁ h₂
      exact hf_inj _ _ _ _ h₁.2 h₂.2
        ((huniq _ (hf_sol _ _ h₁.1 h₁.2)).trans (huniq _ (hf_sol _ _ h₂.1 h₂.2)).symm)
    constructor
    · intro huniq
      have ⟨x, hx, _⟩ := huniq
      obtain ⟨W, Y, hY0, hsol, _⟩ := (sq_add_mul_add_eq_zero_iff_case4 hα hβ hb c x).mp hx
      rcases (isHuangSoSystemSol_and_nonneg_iff hB hAB W Y).mp ⟨hY0, hsol⟩ with
        ⟨hC0, hle, _, _⟩ | ⟨hC0, hlt, _, _⟩ | ⟨hCne, _⟩
      · refine ⟨hb, hC0, le_antisymm (by_contra fun hlt4 ↦ ?_) hle⟩
        have hlt : 4 * B < A ^ 2 := lt_of_not_ge hlt4
        have hYeq := (hf_pair huniq 0 ((A + Real.sqrt (A ^ 2 - 4 * B)) / 2)
          0 ((A - Real.sqrt (A ^ 2 - 4 * B)) / 2)
          ((isHuangSoSystemSol_and_nonneg_iff hB hAB _ _).mpr (Or.inl ⟨hC0, hle, rfl, Or.inl rfl⟩))
          ((isHuangSoSystemSol_and_nonneg_iff hB hAB _ _).mpr
            (Or.inl ⟨hC0, hle, rfl, Or.inr rfl⟩))).2
        have hsq0 : Real.sqrt (A ^ 2 - 4 * B) = 0 := by linarith
        rw [Real.sqrt_eq_zero (sub_nonneg.mpr hle)] at hsq0; linarith
      · have hWeq := (hf_pair huniq (Real.sqrt (2 * Real.sqrt B - A)) (Real.sqrt B)
          (-Real.sqrt (2 * Real.sqrt B - A)) (Real.sqrt B)
          ((isHuangSoSystemSol_and_nonneg_iff hB hAB _ _).mpr
            (Or.inr (Or.inl ⟨hC0, hlt, Or.inl rfl, rfl⟩)))
          ((isHuangSoSystemSol_and_nonneg_iff hB hAB _ _).mpr
            (Or.inr (Or.inl ⟨hC0, hlt, Or.inr rfl, rfl⟩)))).1
        have hpos : 0 < 2 * Real.sqrt B - A := by
          by_cases hA : A < 0
          · linarith [Real.sqrt_nonneg B]
          · have hA0 : 0 ≤ A := le_of_not_gt hA
            have hsq : A ^ 2 < (2 * Real.sqrt B) ^ 2 := by nlinarith [Real.sq_sqrt hB]
            nlinarith [Real.sqrt_nonneg B]
        linarith [Real.sqrt_pos.mpr hpos]
      · set r := huangSoCubicPosRoot A B C
        have hWeq := (hf_pair huniq (Real.sqrt r) ((r + A + C / Real.sqrt r) / 2)
          (-Real.sqrt r) ((r + A - C / Real.sqrt r) / 2)
          ((isHuangSoSystemSol_and_nonneg_iff hB hAB _ _).mpr
            (Or.inr (Or.inr ⟨hCne, Or.inl ⟨rfl, rfl⟩⟩)))
          ((isHuangSoSystemSol_and_nonneg_iff hB hAB _ _).mpr
            (Or.inr (Or.inr ⟨hCne, Or.inr ⟨rfl, rfl⟩⟩)))).1
        linarith [Real.sqrt_pos.mpr (huangSoCubicPosRoot_pos hCne hAB)]
    · rintro ⟨_, hC0, heq⟩
      have hle : 4 * B ≤ A ^ 2 := heq.symm.le
      have hsqrt0 : Real.sqrt (A ^ 2 - 4 * B) = 0 := by simp [heq]
      have hs0 := (isHuangSoSystemSol_and_nonneg_iff hB hAB 0 (A / 2)).mpr
        (Or.inl ⟨hC0, hle, rfl, Or.inl (by rw [hsqrt0, add_zero])⟩)
      refine ⟨f 0 (A / 2), hf_sol 0 (A / 2) hs0.1 hs0.2, fun y hy ↦ ?_⟩
      obtain ⟨W, Y, hY0, hsol, rfl⟩ := (sq_add_mul_add_eq_zero_iff_case4 hα hβ hb c y).mp hy
      rcases (isHuangSoSystemSol_and_nonneg_iff hB hAB W Y).mp ⟨hY0, hsol⟩ with
        ⟨_, _, rfl, hY | hY⟩ | ⟨_, hlt, _⟩ | ⟨hCne, _⟩
      · have h0 : A ^ 2 - 4 * B = 0 := by linarith
        rw [h0, Real.sqrt_zero, add_zero] at hY; exact congrArg (f 0) hY
      · have h0 : A ^ 2 - 4 * B = 0 := by linarith
        rw [h0, Real.sqrt_zero, sub_zero] at hY; exact congrArg (f 0) hY
      · exact absurd heq hlt.ne
      · exact absurd hC0 hCne

end RealClassification

end QuaternionAlgebra

/-! ### 3. Specializations to Hamilton's real quaternions `ℍ[ℝ]` -/

namespace Quaternion

/-- On `ℍ[ℝ]`, `QuaternionAlgebra.normInv (-1) (-1) q` coincides with `q⁻¹`. -/
@[simp] theorem normInv_neg_one_eq_inv (q : ℍ[ℝ]) :
    QuaternionAlgebra.normInv (-1) (-1) q = q⁻¹ := by
  rw [QuaternionAlgebra.normInv_def, Quaternion.inv_def, normSq_eq_normForm]

/-- Characterization of `QuaternionAlgebra.quadParamA` on `ℍ[ℝ]` via `Quaternion.normSq`. -/
theorem quadParamA_eq_normSq (b c : ℍ[ℝ]) :
    QuaternionAlgebra.quadParamA b c = 2 * (QuaternionAlgebra.quadShiftC b c).re + normSq b.im := by
  rw [QuaternionAlgebra.quadParamA_def, QuaternionAlgebra.quadShiftB_def, normSq_eq_normForm]

/-- Characterization of `QuaternionAlgebra.quadParamB` on `ℍ[ℝ]` via `Quaternion.normSq`. -/
theorem quadParamB_eq_normSq (b c : ℍ[ℝ]) :
    QuaternionAlgebra.quadParamB b c = normSq (QuaternionAlgebra.quadShiftC b c) := by
  rw [QuaternionAlgebra.quadParamB_def, normSq_eq_normForm]

/-- Case 1 (`b.im = 0`, `c.im = 0`, `b.re ^ 2 < 4 * c.re`) characterization in `ℍ[ℝ]`. -/
theorem sq_add_mul_add_eq_zero_iff_case1 {b c : ℍ[ℝ]} (hb : b.im = 0) (hc : c.im = 0)
    (hdisc : b.re ^ 2 < 4 * c.re) (x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔ x.re = -(b.re / 2) ∧ normSq x.im = c.re - b.re ^ 2 / 4 := by
  rw [normSq_eq_normForm]
  exact QuaternionAlgebra.sq_add_mul_add_eq_zero_iff_case1 (α := -1) (β := -1) hb hc hdisc x

/-- Case 1 infinitude in `ℍ[ℝ]`. -/
theorem infinite_sols_of_case1 {b c : ℍ[ℝ]} (hb : b.im = 0) (hc : c.im = 0)
    (hdisc : b.re ^ 2 < 4 * c.re) : Set.Infinite {x : ℍ[ℝ] | x ^ 2 + b * x + c = 0} :=
  QuaternionAlgebra.infinite_sols_of_case1 (α := -1) (β := -1)
    neg_one_lt_zero neg_one_lt_zero hb hc hdisc

/-- Case 2 (`b.im = 0`, `c.im = 0`, `4 * c.re ≤ b.re ^ 2`) characterization in `ℍ[ℝ]`. -/
theorem sq_add_mul_add_eq_zero_iff_case2 {b c : ℍ[ℝ]} (hb : b.im = 0) (hc : c.im = 0)
    (hdisc : 4 * c.re ≤ b.re ^ 2) (x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔
      x = (((-b.re + Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ]) ∨
      x = (((-b.re - Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ]) :=
  QuaternionAlgebra.sq_add_mul_add_eq_zero_iff_case2 (α := -1) (β := -1)
    neg_one_lt_zero neg_one_lt_zero hb hc hdisc x

/-- Case 3 (`b.im = 0`, `c.im ≠ 0`) characterization in `ℍ[ℝ]`. -/
theorem sq_add_mul_add_eq_zero_iff_case3 {b c : ℍ[ℝ]} (hb : b.im = 0) (hc : c.im ≠ 0)
    (x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔
      let r := QuaternionAlgebra.quadCase3Modulus (-1) (-1) b c
      x = (((-b.re / 2 + r : ℝ) : ℍ[ℝ]) - (2 * r)⁻¹ • c.im) ∨
      x = (((-b.re / 2 - r : ℝ) : ℍ[ℝ]) + (2 * r)⁻¹ • c.im) :=
  QuaternionAlgebra.sq_add_mul_add_eq_zero_iff_case3 (α := -1) (β := -1)
    neg_one_lt_zero neg_one_lt_zero hb hc x

/-- Case 4 (`b.im ≠ 0`) algebraic characterization in `ℍ[ℝ]` using `(·)⁻¹`. -/
theorem sq_add_mul_add_eq_zero_iff_case4 {b : ℍ[ℝ]} (hb : b.im ≠ 0) (c x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔
      ∃ W Y : ℝ, 0 ≤ Y ∧
        QuaternionAlgebra.IsHuangSoSystemSol (QuaternionAlgebra.quadParamA b c)
          (QuaternionAlgebra.quadParamB b c) (QuaternionAlgebra.quadParamC b c) W Y ∧
        x = -(b.re / 2 : ℝ) -
          (b.im + (W : ℍ[ℝ]))⁻¹ * (QuaternionAlgebra.quadShiftC b c - (Y : ℍ[ℝ])) := by
  have h := QuaternionAlgebra.sq_add_mul_add_eq_zero_iff_case4 (α := -1) (β := -1)
    neg_one_lt_zero neg_one_lt_zero hb c x
  exact h.trans (exists_congr fun W ↦ exists_congr fun Y ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [normInv_neg_one_eq_inv])

/-- Case 4 (`b.im ≠ 0`) explicit coordinate classification in `ℍ[ℝ]` with positive denominator
`W ^ 2 + normSq b.im > 0`. -/
theorem sq_add_mul_add_eq_zero_iff_case4_coords {b : ℍ[ℝ]} (hb : b.im ≠ 0) (c x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔
      ∃ W Y : ℝ, 0 ≤ Y ∧
        QuaternionAlgebra.IsHuangSoSystemSol (QuaternionAlgebra.quadParamA b c)
          (QuaternionAlgebra.quadParamB b c) (QuaternionAlgebra.quadParamC b c) W Y ∧
        let m := W ^ 2 + normSq b.im
        0 < m ∧ x.re = (W - b.re) / 2 ∧
        x.imI = ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imI - W * c.imI -
          (b.imK * c.imJ - b.imJ * c.imK)) / m ∧
        x.imJ = ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imJ - W * c.imJ -
          (b.imI * c.imK - b.imK * c.imI)) / m ∧
        x.imK = ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imK - W * c.imK +
          b.imI * c.imJ - b.imJ * c.imI) / m := by
  have h := QuaternionAlgebra.sq_add_mul_add_eq_zero_iff_case4_coords (α := -1) (β := -1)
    neg_one_lt_zero neg_one_lt_zero hb c x
  have hm : ∀ W : ℝ,
      W ^ 2 - (-1 : ℝ) * b.imI ^ 2 - (-1 : ℝ) * b.imJ ^ 2 + (-1 : ℝ) * (-1 : ℝ) * b.imK ^ 2 =
        W ^ 2 + normSq b.im := fun W ↦ by
    rw [normSq_def']; simp only [re_im, imI_im, imJ_im, imK_im]; ring
  refine h.trans (exists_congr fun W ↦ exists_congr fun Y ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  dsimp only; rw [hm W]; simp only [neg_mul, one_mul, ← sub_eq_add_neg]

/-- Every monic quadratic equation `x ^ 2 + b * x + c = 0` in `ℍ[ℝ]` has a solution. -/
theorem exists_sq_add_mul_add_eq_zero (b c : ℍ[ℝ]) : ∃ x : ℍ[ℝ], x ^ 2 + b * x + c = 0 :=
  QuaternionAlgebra.exists_sq_add_mul_add_eq_zero (α := -1) (β := -1)
    neg_one_lt_zero neg_one_lt_zero b c

/-- Characterization of when `x ^ 2 + b * x + c = 0` in `ℍ[ℝ]` has infinitely many solutions. -/
theorem infinite_sq_add_mul_add_eq_zero_iff (b c : ℍ[ℝ]) :
    Set.Infinite {x : ℍ[ℝ] | x ^ 2 + b * x + c = 0} ↔
      b.im = 0 ∧ c.im = 0 ∧ b.re ^ 2 < 4 * c.re :=
  QuaternionAlgebra.infinite_sq_add_mul_add_eq_zero_iff (α := -1) (β := -1)
    neg_one_lt_zero neg_one_lt_zero b c

/-- Characterization of when `x ^ 2 + b * x + c = 0` in `ℍ[ℝ]` has a unique solution. -/
theorem existsUnique_sq_add_mul_add_eq_zero_iff (b c : ℍ[ℝ]) :
    (∃! x : ℍ[ℝ], x ^ 2 + b * x + c = 0) ↔
      (b.im = 0 ∧ c.im = 0 ∧ b.re ^ 2 = 4 * c.re) ∨
        (b.im ≠ 0 ∧ QuaternionAlgebra.quadParamC b c = 0 ∧
          QuaternionAlgebra.quadParamA b c ^ 2 = 4 * QuaternionAlgebra.quadParamB b c) :=
  QuaternionAlgebra.existsUnique_sq_add_mul_add_eq_zero_iff (α := -1) (β := -1)
    neg_one_lt_zero neg_one_lt_zero b c

end Quaternion

/-! ### 4. Concrete non-vacuity and split-failure witnesses -/

namespace QuaternionAlgebra

section Witnesses

/-- Concrete Case 1 witness in `ℍ[ℝ,-2,-3]`. -/
theorem witness_neg2_neg3_case1_infinite :
    Set.Infinite {x : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] | x ^ 2 + 0 * x + 1 = 0} ∧
      (⟨0, (Real.sqrt 2)⁻¹, 0, 0⟩ : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)]) ^ 2 +
        0 * ⟨0, (Real.sqrt 2)⁻¹, 0, 0⟩ + 1 = 0 := by
  refine ⟨infinite_sols_of_case1 (by norm_num) (by norm_num) (by simp) (by simp) (by norm_num), ?_⟩
  ext <;> simp [sq]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; linarith

/-- Concrete Case 4 witness in `ℍ[ℝ,-2,-3]` with `C ≠ 0` and exact cubic root `4`. -/
theorem witness_neg2_neg3_case4_cubic_root_four :
    let b : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] := ⟨0, 1, 0, 0⟩
    let c : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] := ⟨2, -1, -2, -1⟩
    huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c) = 4 ∧
      (⟨1, 0, 1, 0⟩ : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)]) ^ 2 + b * ⟨1, 0, 1, 0⟩ + c = 0 ∧
      (⟨-1, -1, -1 / 3, -2 / 3⟩ : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)]) ^ 2 +
        b * ⟨-1, -1, -1 / 3, -2 / 3⟩ + c = 0 := by
  intro b c
  have hA : quadParamA b c = 6 := by simp [b, c]; norm_num
  have hB : quadParamB b c = 24 := by simp [b, c]; norm_num
  have hC : quadParamC b c = -4 := by simp [b, c]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hA, hB, hC]
    apply huangSoCubicPosRoot_eq_of_pos_root (by norm_num) (fun h ↦ by linarith) (by norm_num)
    rw [eval_huangSoCubic]; norm_num
  · ext <;> simp [b, c, sq] <;> norm_num
  · ext <;> simp [b, c, sq] <;> norm_num

/-- Concrete Case 4 uniqueness witness in `ℍ[ℝ,-2,-3]`. -/
theorem witness_neg2_neg3_case4_unique :
    ∃! x : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)],
      x ^ 2 + (⟨0, 1, 0, 0⟩ : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)]) * x + (-1 / 2 : ℝ) = 0 := by
  rw [existsUnique_sq_add_mul_add_eq_zero_iff (by norm_num) (by norm_num)]
  right; refine ⟨fun h ↦ by simpa using congrArg imI h, by simp, ?_⟩
  simp only [quadParamA_eq, quadParamB_eq, re_coe, imI_coe, imJ_coe, imK_coe]; norm_num

/-- Split failure witness at `α = 1`, `β = 1` (`ℍ[ℝ,1,1]`). -/
theorem witness_split_one_one_failure :
    (∃ q : ℍ[ℝ,(1 : ℝ),(1 : ℝ)], q ≠ 0 ∧ normForm 1 0 1 q = 0 ∧ ¬IsUnit q) ∧
      Set.Infinite {x : ℍ[ℝ,(1 : ℝ),(1 : ℝ)] | x ^ 2 + 0 * x + 0 = 0} := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq, hnorm⟩ := exists_ne_zero_normForm_eq_zero_of_pos_left (zero_lt_one' ℝ) 1
    exact ⟨q, hq, hnorm, by rw [isUnit_iff_normForm_isUnit, hnorm]; exact not_isUnit_zero⟩
  · let γ : ℝ → ℍ[ℝ,(1 : ℝ),(1 : ℝ)] := fun r ↦ ⟨0, r, 0, r⟩
    have himg : Set.range γ ⊆ {x : ℍ[ℝ,(1 : ℝ),(1 : ℝ)] | x ^ 2 + 0 * x + 0 = 0} := by
      rintro _ ⟨r, rfl⟩; rw [Set.mem_ofPred_eq]; ext <;> simp [γ, sq]
    exact (Set.infinite_range_of_injective fun _ _ h ↦ congrArg imI h).mono himg

end Witnesses

end QuaternionAlgebra
