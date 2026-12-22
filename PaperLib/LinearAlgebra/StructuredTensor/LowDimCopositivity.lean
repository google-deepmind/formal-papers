module

public import PaperLib.LinearAlgebra.Matrix.CopositiveThree
public import PaperLib.LinearAlgebra.StructuredTensor.Positivity

/-!
# Low-Dimensional Copositivity for $S_{3,2}$ and $S_{3,3}$ Cubic Tensors

Reusable characterizations of copositivity and strict copositivity for low-dimensional symmetric
cubic tensors, plus order-2 matrix bridges:

* `CubicTensor.isCopositive_ofMatrix_iff` and `CubicTensor.isStrictlyCopositive_ofMatrix_iff`:
  equivalence between matrix (strict) copositivity and order-2 cubic tensor (strict) copositivity.
* `CubicTensor.homogForm_three_two_eq` and `CubicTensor.homogForm_three_three_eq`: explicit
  polynomial expansions for symmetric tensors in $S_{3,2}$ and $S_{3,3}$.
* `CubicTensor.binaryCubicDisc`, `CubicTensor.isStrictlyCopositive_three_two_iff`,
  `CubicTensor.isCopositive_three_two_iff`, and
  `CubicTensor.isCopositive_three_two_iff_of_diag_pos`: the Schmidt–Heß and Qi–Song–Zhang analytic
  necessary and sufficient criteria for $S_{3,2}$, including exact diagonal-zero boundary branches
  in the non-strict case.
* `CubicTensor.s32BoundaryNonCoposWitness`: concrete $S_{3,2}$ boundary counterexample showing why
  the naive `a ≥ 0 ∧ d ≥ 0 ∧ ((b ≥ 0 ∧ c ≥ 0) ∨ Δ ≥ 0)` condition fails at diagonal zeros.

## Main declarations

* `CubicTensor.isCopositive_ofMatrix_iff`, `CubicTensor.isStrictlyCopositive_ofMatrix_iff`.
* `CubicTensor.homogForm_three_two_eq`, `CubicTensor.homogForm_three_three_eq`,
  `CubicTensor.binaryCubicDisc`, `CubicTensor.binaryCubicDisc_def`,
  `CubicTensor.isStrictlyCopositive_three_two_iff`, `CubicTensor.isCopositive_three_two_iff`,
  `CubicTensor.isCopositive_three_two_iff_of_diag_pos`.
* `CubicTensor.s32BoundaryNonCoposWitness`, `CubicTensor.s32BoundaryNonCoposWitness_def`,
  `CubicTensor.isSymmetric_s32BoundaryNonCoposWitness`,
  `CubicTensor.s32BoundaryNonCoposWitness_properties`.

## References

* Min Li, Yisheng Song, *Strict Copositivity for a Class of 3rd Order Symmetric Tensors*,
  arXiv:2410.08750 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace CubicTensor

section MatrixBridge

variable {n : ℕ}

/-- An `n × n` real matrix is copositive if and only if its order-2 cubic tensor is copositive. -/
theorem isCopositive_ofMatrix_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    (ofMatrix M).IsCopositive ↔ M.IsCopositive := by
  simp_rw [isCopositive_iff, PaperLib.Matrix.isCopositive_iff, homogForm_two_eq_dotProduct_mulVec,
    toMatrix_ofMatrix]

/-- An `n × n` real matrix is strictly copositive if and only if its order-2 cubic tensor is
strictly copositive. -/
theorem isStrictlyCopositive_ofMatrix_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    (ofMatrix M).IsStrictlyCopositive ↔ PaperLib.Matrix.IsStrictlyCopositive M := by
  simp_rw [isStrictlyCopositive_iff, PaperLib.Matrix.isStrictlyCopositive_iff,
    homogForm_two_eq_dotProduct_mulVec, toMatrix_ofMatrix]

end MatrixBridge

section LowDimExpansions

private def finThreeArrowEquiv (n : ℕ) : (Fin 3 → Fin n) ≃ Fin n × Fin n × Fin n where
  toFun idx := (idx 0, idx 1, idx 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv idx := funext fun k ↦ by fin_cases k <;> rfl
  right_inv t := by ext <;> rfl

/-- Explicit binary cubic polynomial expansion of `A.homogForm x` for a symmetric tensor
`A : CubicTensor 3 2 ℝ`. -/
theorem homogForm_three_two_eq {A : CubicTensor 3 2 ℝ} (hA : A.IsSymmetric) (x : Fin 2 → ℝ) :
    A.homogForm x =
      A ![0, 0, 0] * x 0 ^ 3 + 3 * A ![0, 0, 1] * x 0 ^ 2 * x 1 +
        3 * A ![0, 1, 1] * x 0 * x 1 ^ 2 + A ![1, 1, 1] * x 1 ^ 3 := by
  have h010 : A ![0, 1, 0] = A ![0, 0, 1] := by
    have h := hA (Equiv.swap (1 : Fin 3) 2) ![0, 0, 1]
    rwa [show (![0, 0, 1] : Fin 3 → Fin 2) ∘ Equiv.swap 1 2 = ![0, 1, 0] by
      funext k; fin_cases k <;> rfl] at h
  have h100 : A ![1, 0, 0] = A ![0, 0, 1] := by
    have h := hA (Equiv.swap (0 : Fin 3) 2) ![0, 0, 1]
    rwa [show (![0, 0, 1] : Fin 3 → Fin 2) ∘ Equiv.swap 0 2 = ![1, 0, 0] by
      funext k; fin_cases k <;> rfl] at h
  have h101 : A ![1, 0, 1] = A ![0, 1, 1] := by
    have h := hA (Equiv.swap (0 : Fin 3) 1) ![0, 1, 1]
    rwa [show (![0, 1, 1] : Fin 3 → Fin 2) ∘ Equiv.swap 0 1 = ![1, 0, 1] by
      funext k; fin_cases k <;> rfl] at h
  have h110 : A ![1, 1, 0] = A ![0, 1, 1] := by
    have h := hA (Equiv.swap (0 : Fin 3) 2) ![0, 1, 1]
    rwa [show (![0, 1, 1] : Fin 3 → Fin 2) ∘ Equiv.swap 0 2 = ![1, 1, 0] by
      funext k; fin_cases k <;> rfl] at h
  rw [homogForm_def, Fintype.sum_equiv (finThreeArrowEquiv 2) _
    (fun t ↦ A ![t.1, t.2.1, t.2.2] * (x t.1 * x t.2.1 * x t.2.2)) (fun idx ↦ by
      have hid : idx = ![idx 0, idx 1, idx 2] := funext fun k ↦ by fin_cases k <;> rfl
      simp only [finThreeArrowEquiv, Equiv.coe_fn_mk, Fin.prod_univ_three]
      rw [← hid])]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, h010, h100, h101, h110]
  ring

/-- Explicit ternary cubic polynomial expansion of `A.homogForm x` for a symmetric tensor
`A : CubicTensor 3 3 ℝ`. -/
theorem homogForm_three_three_eq {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric) (x : Fin 3 → ℝ) :
    A.homogForm x =
      A ![0, 0, 0] * x 0 ^ 3 + A ![1, 1, 1] * x 1 ^ 3 + A ![2, 2, 2] * x 2 ^ 3 +
        3 * A ![0, 0, 1] * x 0 ^ 2 * x 1 + 3 * A ![0, 1, 1] * x 0 * x 1 ^ 2 +
        3 * A ![0, 0, 2] * x 0 ^ 2 * x 2 + 3 * A ![0, 2, 2] * x 0 * x 2 ^ 2 +
        3 * A ![1, 1, 2] * x 1 ^ 2 * x 2 + 3 * A ![1, 2, 2] * x 1 * x 2 ^ 2 +
        6 * A ![0, 1, 2] * x 0 * x 1 * x 2 := by
  have perm (i j k a b c : Fin 3) (π : Equiv.Perm (Fin 3))
      (he : (![a, b, c] : Fin 3 → Fin 3) ∘ π = ![i, j, k]) :
      A ![i, j, k] = A ![a, b, c] := by
    have h := hA π ![a, b, c]; rwa [he] at h
  have h010 : A ![0, 1, 0] = A ![0, 0, 1] := perm 0 1 0 0 0 1 (Equiv.swap 1 2) (by
    funext k; fin_cases k <;> rfl)
  have h100 : A ![1, 0, 0] = A ![0, 0, 1] := perm 1 0 0 0 0 1 (Equiv.swap 0 2) (by
    funext k; fin_cases k <;> rfl)
  have h101 : A ![1, 0, 1] = A ![0, 1, 1] := perm 1 0 1 0 1 1 (Equiv.swap 0 1) (by
    funext k; fin_cases k <;> rfl)
  have h110 : A ![1, 1, 0] = A ![0, 1, 1] := perm 1 1 0 0 1 1 (Equiv.swap 0 2) (by
    funext k; fin_cases k <;> rfl)
  have h020 : A ![0, 2, 0] = A ![0, 0, 2] := perm 0 2 0 0 0 2 (Equiv.swap 1 2) (by
    funext k; fin_cases k <;> rfl)
  have h200 : A ![2, 0, 0] = A ![0, 0, 2] := perm 2 0 0 0 0 2 (Equiv.swap 0 2) (by
    funext k; fin_cases k <;> rfl)
  have h202 : A ![2, 0, 2] = A ![0, 2, 2] := perm 2 0 2 0 2 2 (Equiv.swap 0 1) (by
    funext k; fin_cases k <;> rfl)
  have h220 : A ![2, 2, 0] = A ![0, 2, 2] := perm 2 2 0 0 2 2 (Equiv.swap 0 2) (by
    funext k; fin_cases k <;> rfl)
  have h121 : A ![1, 2, 1] = A ![1, 1, 2] := perm 1 2 1 1 1 2 (Equiv.swap 1 2) (by
    funext k; fin_cases k <;> rfl)
  have h211 : A ![2, 1, 1] = A ![1, 1, 2] := perm 2 1 1 1 1 2 (Equiv.swap 0 2) (by
    funext k; fin_cases k <;> rfl)
  have h212 : A ![2, 1, 2] = A ![1, 2, 2] := perm 2 1 2 1 2 2 (Equiv.swap 0 1) (by
    funext k; fin_cases k <;> rfl)
  have h221 : A ![2, 2, 1] = A ![1, 2, 2] := perm 2 2 1 1 2 2 (Equiv.swap 0 2) (by
    funext k; fin_cases k <;> rfl)
  have h021 : A ![0, 2, 1] = A ![0, 1, 2] := perm 0 2 1 0 1 2 (Equiv.swap 1 2) (by
    funext k; fin_cases k <;> rfl)
  have h102 : A ![1, 0, 2] = A ![0, 1, 2] := perm 1 0 2 0 1 2 (Equiv.swap 0 1) (by
    funext k; fin_cases k <;> rfl)
  have h120 : A ![1, 2, 0] = A ![0, 1, 2] := perm 1 2 0 0 1 2 (Equiv.swap 0 2 * Equiv.swap 0 1) (by
    funext k; fin_cases k <;> rfl)
  have h201 : A ![2, 0, 1] = A ![0, 1, 2] := perm 2 0 1 0 1 2 (Equiv.swap 0 1 * Equiv.swap 0 2) (by
    funext k; fin_cases k <;> rfl)
  have h210 : A ![2, 1, 0] = A ![0, 1, 2] := perm 2 1 0 0 1 2 (Equiv.swap 0 2) (by
    funext k; fin_cases k <;> rfl)
  rw [homogForm_def, Fintype.sum_equiv (finThreeArrowEquiv 3) _
    (fun t ↦ A ![t.1, t.2.1, t.2.2] * (x t.1 * x t.2.1 * x t.2.2)) (fun idx ↦ by
      have hid : idx = ![idx 0, idx 1, idx 2] := funext fun k ↦ by fin_cases k <;> rfl
      simp only [finThreeArrowEquiv, Equiv.coe_fn_mk, Fin.prod_univ_three]
      rw [← hid])]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, h010, h100, h101, h110, h020, h200,
    h202, h220, h121, h211, h212, h221, h021, h102, h120, h201, h210]
  ring

end LowDimExpansions

/-! ### Section 3: Schmidt–Heß and Qi–Song–Zhang criteria for $S_{3,2}$ -/

section BinaryCubic

/-- The normalized negated cubic discriminant
`4 * a * c^3 + 4 * b^3 * d + a^2 * d^2 - 6 * a * b * c * d - 3 * b^2 * c^2`
governing copositivity of the binary cubic form `a x₀^3 + 3 b x₀^2 x₁ + 3 c x₀ x₁^2 + d x₁^3`. -/
def binaryCubicDisc (a b c d : ℝ) : ℝ :=
  4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 - 6 * a * b * c * d - 3 * b ^ 2 * c ^ 2

/-- Definitional expansion of `CubicTensor.binaryCubicDisc`. -/
theorem binaryCubicDisc_def (a b c d : ℝ) :
    binaryCubicDisc a b c d =
      4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 - 6 * a * b * c * d - 3 * b ^ 2 * c ^ 2 := by
  rfl

private lemma binaryCubicDisc_mul_sq_eq {a b c d r : ℝ} (hr2 : r ^ 2 = b ^ 2 - a * c) :
    a ^ 2 * binaryCubicDisc a b c d =
      (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3 - 2 * r ^ 3) *
        (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3 + 2 * r ^ 3) := by
  have hr6 : r ^ 6 = (b ^ 2 - a * c) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
      _ = (b ^ 2 - a * c) ^ 3 := by rw [hr2]
  have hid : (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3 - 2 * r ^ 3) *
      (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3 + 2 * r ^ 3) =
      (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3) ^ 2 - 4 * r ^ 6 := by ring
  rw [hid, hr6, binaryCubicDisc_def]
  ring

private lemma binary_cubic_kplus_pos {a b c d r : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hr : 0 ≤ r) (hbr : b < r) (hr2 : r ^ 2 = b ^ 2 - a * c) :
    0 < a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3 + 2 * r ^ 3 := by
  have hid : a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3 + 2 * r ^ 3 =
      a ^ 2 * d + (2 * r - b) * (b + r) ^ 2 := by
    linear_combination (-3 * b) * hr2
  rw [hid]
  nlinarith [sq_pos_of_ne_zero ha.ne', sq_nonneg (b + r), show 0 < 2 * r - b by linarith]

private lemma lt_sqrt_sub_of_not_nonneg {a b c : ℝ} (ha : 0 < a) (hbc : ¬ (0 ≤ b ∧ 0 ≤ c))
    (hle : a * c ≤ b ^ 2) : b < Real.sqrt (b ^ 2 - a * c) := by
  by_cases hb0 : b < 0
  · linarith [Real.sqrt_nonneg (b ^ 2 - a * c)]
  · push Not at hb0
    have hc0 : c < 0 := by by_contra hc'; push Not at hc'; exact hbc ⟨hb0, hc'⟩
    have hlt_r : b ^ 2 < (Real.sqrt (b ^ 2 - a * c)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      nlinarith [mul_neg_of_pos_of_neg ha hc0]
    nlinarith [Real.sqrt_nonneg (b ^ 2 - a * c)]

private lemma binary_cubic_nonneg_of_pos {a b c d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hcond : (0 ≤ b ∧ 0 ≤ c) ∨ 0 ≤ binaryCubicDisc a b c d)
    {x0 x1 : ℝ} (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) :
    0 ≤ a * x0 ^ 3 + 3 * b * x0 ^ 2 * x1 + 3 * c * x0 * x1 ^ 2 + d * x1 ^ 3 := by
  rcases hcond with ⟨hb, hc⟩ | hΔ
  · nlinarith [pow_nonneg hx0 3, pow_nonneg hx1 3,
      mul_nonneg (sq_nonneg x0) hx1, mul_nonneg hx0 (sq_nonneg x1)]
  · by_cases hbc : 0 ≤ b ∧ 0 ≤ c
    · nlinarith [pow_nonneg hx0 3, pow_nonneg hx1 3,
        mul_nonneg (sq_nonneg x0) hx1, mul_nonneg hx0 (sq_nonneg x1), hbc.1, hbc.2]
    · by_cases hlt : b ^ 2 < a * c
      · have hid : a * (a * x0 ^ 3 + 3 * b * x0 ^ 2 * x1 + 3 * c * x0 * x1 ^ 2 + d * x1 ^ 3) =
            x0 * ((a * x0 + 3 / 2 * b * x1) ^ 2 + 3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2) +
              a * d * x1 ^ 3 := by ring
        have h4 : 0 < 4 * a * c - 3 * b ^ 2 := by nlinarith [sq_nonneg b]
        have hinner : 0 ≤ (a * x0 + 3 / 2 * b * x1) ^ 2 +
            3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) h4.le) (sq_nonneg _))
        have hrhs : 0 ≤ x0 * ((a * x0 + 3 / 2 * b * x1) ^ 2 +
            3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2) + a * d * x1 ^ 3 :=
          add_nonneg (mul_nonneg hx0 hinner) (mul_nonneg (mul_pos ha hd).le (pow_nonneg hx1 3))
        rw [← hid] at hrhs
        exact nonneg_of_mul_nonneg_right hrhs ha
      · push Not at hlt
        set r : ℝ := Real.sqrt (b ^ 2 - a * c)
        set K : ℝ := a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3
        have hr0 : 0 ≤ r := Real.sqrt_nonneg _
        have hr2 : r ^ 2 = b ^ 2 - a * c := Real.sq_sqrt (by linarith)
        have hbr : b < r := lt_sqrt_sub_of_not_nonneg ha hbc hlt
        have hKplus : 0 < K + 2 * r ^ 3 := binary_cubic_kplus_pos ha hd hr0 hbr hr2
        have hKminus : 0 ≤ K - 2 * r ^ 3 := by
          have hprod : 0 ≤ (K - 2 * r ^ 3) * (K + 2 * r ^ 3) := by
            rw [← binaryCubicDisc_mul_sq_eq hr2]; exact mul_nonneg (sq_nonneg a) hΔ
          exact nonneg_of_mul_nonneg_left hprod hKplus
        by_cases hbr2 : 0 ≤ b + 2 * r
        · have hid : a ^ 2 * (a * x0 ^ 3 + 3 * b * x0 ^ 2 * x1 + 3 * c * x0 * x1 ^ 2 +
              d * x1 ^ 3) =
              (a * x0 + (b - r) * x1) ^ 2 * (a * x0 + (b + 2 * r) * x1) +
                (K - 2 * r ^ 3) * x1 ^ 3 := by
            simp only [K]
            linear_combination (3 * b * x1 ^ 3 + 3 * a * x0 * x1 ^ 2) * hr2
          have hpos_lin : 0 ≤ a * x0 + (b + 2 * r) * x1 :=
            add_nonneg (mul_nonneg ha.le hx0) (mul_nonneg hbr2 hx1)
          have hrhs : 0 ≤ (a * x0 + (b - r) * x1) ^ 2 * (a * x0 + (b + 2 * r) * x1) +
              (K - 2 * r ^ 3) * x1 ^ 3 :=
            add_nonneg (mul_nonneg (sq_nonneg _) hpos_lin) (mul_nonneg hKminus (pow_nonneg hx1 3))
          rw [← hid] at hrhs
          exact nonneg_of_mul_nonneg_right hrhs (sq_pos_of_ne_zero ha.ne')
        · push Not at hbr2
          have h4 : 0 < 4 * a * c - 3 * b ^ 2 := by
            have hrb2 : 4 * r ^ 2 < b ^ 2 := by nlinarith [show 0 ≤ -b - 2 * r by linarith]
            nlinarith
          have hid : a * (a * x0 ^ 3 + 3 * b * x0 ^ 2 * x1 + 3 * c * x0 * x1 ^ 2 + d * x1 ^ 3) =
              x0 * ((a * x0 + 3 / 2 * b * x1) ^ 2 + 3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2) +
                a * d * x1 ^ 3 := by ring
          have hinner : 0 ≤ (a * x0 + 3 / 2 * b * x1) ^ 2 +
              3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2 :=
            add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) h4.le) (sq_nonneg _))
          have hrhs : 0 ≤ x0 * ((a * x0 + 3 / 2 * b * x1) ^ 2 +
              3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2) + a * d * x1 ^ 3 :=
            add_nonneg (mul_nonneg hx0 hinner) (mul_nonneg (mul_pos ha hd).le (pow_nonneg hx1 3))
          rw [← hid] at hrhs
          exact nonneg_of_mul_nonneg_right hrhs ha

private lemma binary_cubic_pos_of_pos {a b c d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hcond : (0 ≤ b ∧ 0 ≤ c) ∨ 0 < binaryCubicDisc a b c d)
    {x0 x1 : ℝ} (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hne : x0 ≠ 0 ∨ x1 ≠ 0) :
    0 < a * x0 ^ 3 + 3 * b * x0 ^ 2 * x1 + 3 * c * x0 * x1 ^ 2 + d * x1 ^ 3 := by
  rcases hcond with ⟨hb, hc⟩ | hΔ
  · rcases hne with hx0_ne | hx1_ne
    · have h0 : 0 < a * x0 ^ 3 := mul_pos ha (pow_pos (lt_of_le_of_ne hx0 hx0_ne.symm) 3)
      nlinarith [pow_nonneg hx1 3, mul_nonneg (sq_nonneg x0) hx1, mul_nonneg hx0 (sq_nonneg x1)]
    · have h1 : 0 < d * x1 ^ 3 := mul_pos hd (pow_pos (lt_of_le_of_ne hx1 hx1_ne.symm) 3)
      nlinarith [pow_nonneg hx0 3, mul_nonneg (sq_nonneg x0) hx1, mul_nonneg hx0 (sq_nonneg x1)]
  · by_cases hbc : 0 ≤ b ∧ 0 ≤ c
    · rcases hne with hx0_ne | hx1_ne
      · have h0 : 0 < a * x0 ^ 3 := mul_pos ha (pow_pos (lt_of_le_of_ne hx0 hx0_ne.symm) 3)
        nlinarith [pow_nonneg hx1 3, mul_nonneg (sq_nonneg x0) hx1,
          mul_nonneg hx0 (sq_nonneg x1), hbc.1, hbc.2]
      · have h1 : 0 < d * x1 ^ 3 := mul_pos hd (pow_pos (lt_of_le_of_ne hx1 hx1_ne.symm) 3)
        nlinarith [pow_nonneg hx0 3, mul_nonneg (sq_nonneg x0) hx1,
          mul_nonneg hx0 (sq_nonneg x1), hbc.1, hbc.2]
    · by_cases hlt : b ^ 2 < a * c
      · have hid : a * (a * x0 ^ 3 + 3 * b * x0 ^ 2 * x1 + 3 * c * x0 * x1 ^ 2 + d * x1 ^ 3) =
            x0 * ((a * x0 + 3 / 2 * b * x1) ^ 2 + 3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2) +
              a * d * x1 ^ 3 := by ring
        have h4 : 0 < 4 * a * c - 3 * b ^ 2 := by nlinarith [sq_nonneg b]
        have hinner : 0 ≤ (a * x0 + 3 / 2 * b * x1) ^ 2 +
            3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) h4.le) (sq_nonneg _))
        have hrhs : 0 < x0 * ((a * x0 + 3 / 2 * b * x1) ^ 2 +
            3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2) + a * d * x1 ^ 3 := by
          rcases eq_or_ne x1 0 with rfl | hx1_ne
          · have hx0_ne : x0 ≠ 0 := hne.resolve_right (not_not.mpr rfl)
            have hx0_pos : 0 < x0 := lt_of_le_of_ne hx0 hx0_ne.symm
            simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
            positivity
          · have hx1_pos : 0 < x1 := lt_of_le_of_ne hx1 hx1_ne.symm
            exact add_pos_of_nonneg_of_pos (mul_nonneg hx0 hinner) (by positivity)
        rw [← hid] at hrhs
        exact pos_of_mul_pos_right hrhs ha.le
      · push Not at hlt
        set r : ℝ := Real.sqrt (b ^ 2 - a * c)
        set K : ℝ := a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3
        have hr0 : 0 ≤ r := Real.sqrt_nonneg _
        have hr2 : r ^ 2 = b ^ 2 - a * c := Real.sq_sqrt (by linarith)
        have hbr : b < r := lt_sqrt_sub_of_not_nonneg ha hbc hlt
        have hKplus : 0 < K + 2 * r ^ 3 := binary_cubic_kplus_pos ha hd hr0 hbr hr2
        have hKminus : 0 < K - 2 * r ^ 3 := by
          have hprod : 0 < (K - 2 * r ^ 3) * (K + 2 * r ^ 3) := by
            rw [← binaryCubicDisc_mul_sq_eq hr2]; exact mul_pos (sq_pos_of_ne_zero ha.ne') hΔ
          exact pos_of_mul_pos_left hprod hKplus.le
        by_cases hbr2 : 0 ≤ b + 2 * r
        · have hid : a ^ 2 * (a * x0 ^ 3 + 3 * b * x0 ^ 2 * x1 + 3 * c * x0 * x1 ^ 2 +
              d * x1 ^ 3) =
              (a * x0 + (b - r) * x1) ^ 2 * (a * x0 + (b + 2 * r) * x1) +
                (K - 2 * r ^ 3) * x1 ^ 3 := by
            simp only [K]
            linear_combination (3 * b * x1 ^ 3 + 3 * a * x0 * x1 ^ 2) * hr2
          have hpos_lin : 0 ≤ a * x0 + (b + 2 * r) * x1 :=
            add_nonneg (mul_nonneg ha.le hx0) (mul_nonneg hbr2 hx1)
          have hrhs : 0 < (a * x0 + (b - r) * x1) ^ 2 * (a * x0 + (b + 2 * r) * x1) +
              (K - 2 * r ^ 3) * x1 ^ 3 := by
            rcases eq_or_ne x1 0 with rfl | hx1_ne
            · have hx0_ne : x0 ≠ 0 := hne.resolve_right (not_not.mpr rfl)
              have hx0_pos : 0 < x0 := lt_of_le_of_ne hx0 hx0_ne.symm
              simp only [mul_zero, zero_pow (by decide : 3 ≠ 0), add_zero]
              positivity
            · have hx1_pos : 0 < x1 := lt_of_le_of_ne hx1 hx1_ne.symm
              exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hpos_lin)
                (mul_pos hKminus (pow_pos hx1_pos 3))
          rw [← hid] at hrhs
          exact pos_of_mul_pos_right hrhs (sq_nonneg a)
        · push Not at hbr2
          have h4 : 0 < 4 * a * c - 3 * b ^ 2 := by
            have hrb2 : 4 * r ^ 2 < b ^ 2 := by nlinarith [show 0 ≤ -b - 2 * r by linarith]
            nlinarith
          have hid : a * (a * x0 ^ 3 + 3 * b * x0 ^ 2 * x1 + 3 * c * x0 * x1 ^ 2 + d * x1 ^ 3) =
              x0 * ((a * x0 + 3 / 2 * b * x1) ^ 2 + 3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2) +
                a * d * x1 ^ 3 := by ring
          have hinner : 0 ≤ (a * x0 + 3 / 2 * b * x1) ^ 2 +
              3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2 :=
            add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) h4.le) (sq_nonneg _))
          have hrhs : 0 < x0 * ((a * x0 + 3 / 2 * b * x1) ^ 2 +
              3 / 4 * (4 * a * c - 3 * b ^ 2) * x1 ^ 2) + a * d * x1 ^ 3 := by
            rcases eq_or_ne x1 0 with rfl | hx1_ne
            · have hx0_ne : x0 ≠ 0 := hne.resolve_right (not_not.mpr rfl)
              have hx0_pos : 0 < x0 := lt_of_le_of_ne hx0 hx0_ne.symm
              simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
                add_zero]
              positivity
            · have hx1_pos : 0 < x1 := lt_of_le_of_ne hx1 hx1_ne.symm
              exact add_pos_of_nonneg_of_pos (mul_nonneg hx0 hinner) (by positivity)
          rw [← hid] at hrhs
          exact pos_of_mul_pos_right hrhs ha.le

private lemma binary_cubic_disc_nonneg_of_copos {a b c d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hneg : ¬ (0 ≤ b ∧ 0 ≤ c))
    (hcop : ∀ x0 x1 : ℝ, 0 ≤ x0 → 0 ≤ x1 →
      0 ≤ a * x0 ^ 3 + 3 * b * x0 ^ 2 * x1 + 3 * c * x0 * x1 ^ 2 + d * x1 ^ 3) :
    0 ≤ binaryCubicDisc a b c d := by
  by_cases hlt : b ^ 2 < a * c
  · set K : ℝ := a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3
    have hid : a ^ 2 * binaryCubicDisc a b c d = K ^ 2 + 4 * (a * c - b ^ 2) ^ 3 := by
      simp only [binaryCubicDisc, K]; ring
    have hrhs : 0 ≤ a ^ 2 * binaryCubicDisc a b c d := by
      rw [hid]; nlinarith [sq_nonneg K, pow_nonneg (show 0 ≤ a * c - b ^ 2 by linarith) 3]
    exact nonneg_of_mul_nonneg_right hrhs (sq_pos_of_ne_zero ha.ne')
  · push Not at hlt
    set r : ℝ := Real.sqrt (b ^ 2 - a * c)
    set K : ℝ := a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = b ^ 2 - a * c := Real.sq_sqrt (by linarith)
    have hbr : b < r := lt_sqrt_sub_of_not_nonneg ha hneg hlt
    have hKplus : 0 < K + 2 * r ^ 3 := binary_cubic_kplus_pos ha hd hr0 hbr hr2
    have hKminus : 0 ≤ K - 2 * r ^ 3 := by
      have hid : a ^ 2 * (a * (r - b) ^ 3 + 3 * b * (r - b) ^ 2 * a +
          3 * c * (r - b) * a ^ 2 + d * a ^ 3) = a ^ 3 * (K - 2 * r ^ 3) := by
        simp only [K]
        linear_combination (3 * a ^ 3 * r) * hr2
      have hf := hcop (r - b) a (by linarith) ha.le
      have hprod : 0 ≤ a ^ 3 * (K - 2 * r ^ 3) := by
        rw [← hid]; exact mul_nonneg (sq_nonneg a) hf
      exact nonneg_of_mul_nonneg_right hprod (pow_pos ha 3)
    have hprod : 0 ≤ a ^ 2 * binaryCubicDisc a b c d := by
      rw [binaryCubicDisc_mul_sq_eq hr2]; exact mul_nonneg hKminus hKplus.le
    exact nonneg_of_mul_nonneg_right hprod (sq_pos_of_ne_zero ha.ne')

private lemma binary_cubic_disc_pos_of_strict_copos {a b c d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hneg : ¬ (0 ≤ b ∧ 0 ≤ c))
    (hcop : ∀ x0 x1 : ℝ, 0 ≤ x0 → 0 ≤ x1 → (x0 ≠ 0 ∨ x1 ≠ 0) →
      0 < a * x0 ^ 3 + 3 * b * x0 ^ 2 * x1 + 3 * c * x0 * x1 ^ 2 + d * x1 ^ 3) :
    0 < binaryCubicDisc a b c d := by
  by_cases hlt : b ^ 2 < a * c
  · set K : ℝ := a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3
    have hid : a ^ 2 * binaryCubicDisc a b c d = K ^ 2 + 4 * (a * c - b ^ 2) ^ 3 := by
      simp only [binaryCubicDisc, K]; ring
    have hrhs : 0 < a ^ 2 * binaryCubicDisc a b c d := by
      rw [hid]; nlinarith [sq_nonneg K, pow_pos (show 0 < a * c - b ^ 2 by linarith) 3]
    exact pos_of_mul_pos_right hrhs (sq_nonneg a)
  · push Not at hlt
    set r : ℝ := Real.sqrt (b ^ 2 - a * c)
    set K : ℝ := a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = b ^ 2 - a * c := Real.sq_sqrt (by linarith)
    have hbr : b < r := lt_sqrt_sub_of_not_nonneg ha hneg hlt
    have hKplus : 0 < K + 2 * r ^ 3 := binary_cubic_kplus_pos ha hd hr0 hbr hr2
    have hKminus : 0 < K - 2 * r ^ 3 := by
      have hid : a ^ 2 * (a * (r - b) ^ 3 + 3 * b * (r - b) ^ 2 * a +
          3 * c * (r - b) * a ^ 2 + d * a ^ 3) = a ^ 3 * (K - 2 * r ^ 3) := by
        simp only [K]
        linear_combination (3 * a ^ 3 * r) * hr2
      have hf := hcop (r - b) a (by linarith) ha.le (Or.inr ha.ne')
      have hprod : 0 < a ^ 3 * (K - 2 * r ^ 3) := by
        rw [← hid]; exact mul_pos (sq_pos_of_ne_zero ha.ne') hf
      exact pos_of_mul_pos_right hprod (pow_nonneg ha.le 3)
    have hprod : 0 < a ^ 2 * binaryCubicDisc a b c d := by
      rw [binaryCubicDisc_mul_sq_eq hr2]; exact mul_pos hKminus hKplus
    exact pos_of_mul_pos_right hprod (sq_nonneg a)

/-- **Schmidt–Heß / Qi–Song–Zhang strict copositivity criterion for $S_{3,2}$**:
a symmetric order-3 dimension-2 real cubic tensor `A` is strictly copositive if and only if
`0 < A ![0, 0, 0]`, `0 < A ![1, 1, 1]`, and either `0 ≤ A ![0, 0, 1] ∧ 0 ≤ A ![0, 1, 1]` or
`0 < binaryCubicDisc (A ![0, 0, 0]) (A ![0, 0, 1]) (A ![0, 1, 1]) (A ![1, 1, 1])`. -/
theorem isStrictlyCopositive_three_two_iff {A : CubicTensor 3 2 ℝ} (hA : A.IsSymmetric) :
    A.IsStrictlyCopositive ↔
      0 < A ![0, 0, 0] ∧ 0 < A ![1, 1, 1] ∧
        ((0 ≤ A ![0, 0, 1] ∧ 0 ≤ A ![0, 1, 1]) ∨
          0 < binaryCubicDisc (A ![0, 0, 0]) (A ![0, 0, 1]) (A ![0, 1, 1]) (A ![1, 1, 1])) := by
  set a := A ![0, 0, 0]
  set b := A ![0, 0, 1]
  set c := A ![0, 1, 1]
  set d := A ![1, 1, 1]
  constructor
  · intro hcop
    have ha : 0 < a := by
      simpa only [a, show (fun _ : Fin 3 ↦ (0 : Fin 2)) = ![0, 0, 0] from
        funext fun k ↦ by fin_cases k <;> rfl] using hcop.diag_pos 0
    have hd : 0 < d := by
      simpa only [d, show (fun _ : Fin 3 ↦ (1 : Fin 2)) = ![1, 1, 1] from
        funext fun k ↦ by fin_cases k <;> rfl] using hcop.diag_pos 1
    refine ⟨ha, hd, ?_⟩
    by_cases hbc : 0 ≤ b ∧ 0 ≤ c
    · exact Or.inl hbc
    · refine Or.inr (binary_cubic_disc_pos_of_strict_copos ha hd hbc fun x0 x1 hx0 hx1 hne ↦ ?_)
      have hvec_ne : (![x0, x1] : Fin 2 → ℝ) ≠ 0 := fun e ↦ by
        rcases hne with h0 | h1
        · exact h0 (congrFun e 0)
        · exact h1 (congrFun e 1)
      have h := hcop ![x0, x1] (fun i ↦ by fin_cases i <;> simp [hx0, hx1]) hvec_ne
      rwa [homogForm_three_two_eq hA] at h
  · rintro ⟨ha, hd, hcond⟩ x hx0 hx
    rw [homogForm_three_two_eq hA]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hno; push Not at hno
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hno.1, hno.2])
    exact binary_cubic_pos_of_pos ha hd hcond (hx0 0) (hx0 1) hne

/-- **Sharp Schmidt–Heß non-strict copositivity criterion for $S_{3,2}$**:
a symmetric order-3 dimension-2 real cubic tensor `A` is copositive if and only if
`0 ≤ a`, `0 ≤ d`, and either `0 ≤ b ∧ 0 ≤ c`, or `0 < a ∧ 0 < d ∧ 0 ≤ binaryCubicDisc a b c d`,
or `a = 0 ∧ 0 < b ∧ 3 * c ^ 2 ≤ 4 * b * d`, or `d = 0 ∧ 0 < c ∧ 3 * b ^ 2 ≤ 4 * a * c`.
(Including the explicit `a = 0` and `d = 0` quadratic boundary branches avoids the spurious
sufficiency failure at diagonal zeros.) -/
theorem isCopositive_three_two_iff {A : CubicTensor 3 2 ℝ} (hA : A.IsSymmetric) :
    let a := A ![0, 0, 0]
    let b := A ![0, 0, 1]
    let c := A ![0, 1, 1]
    let d := A ![1, 1, 1]
    A.IsCopositive ↔
      0 ≤ a ∧ 0 ≤ d ∧
        ((0 ≤ b ∧ 0 ≤ c) ∨
          (0 < a ∧ 0 < d ∧ 0 ≤ binaryCubicDisc a b c d) ∨
          (a = 0 ∧ 0 < b ∧ 3 * c ^ 2 ≤ 4 * b * d) ∨
          (d = 0 ∧ 0 < c ∧ 3 * b ^ 2 ≤ 4 * a * c)) := by
  dsimp only
  set a := A ![0, 0, 0]
  set b := A ![0, 0, 1]
  set c := A ![0, 1, 1]
  set d := A ![1, 1, 1]
  constructor
  · intro hcop
    have ha : 0 ≤ a := by
      simpa only [a, show (fun _ : Fin 3 ↦ (0 : Fin 2)) = ![0, 0, 0] from
        funext fun k ↦ by fin_cases k <;> rfl] using hcop.diag_nonneg 0
    have hd : 0 ≤ d := by
      simpa only [d, show (fun _ : Fin 3 ↦ (1 : Fin 2)) = ![1, 1, 1] from
        funext fun k ↦ by fin_cases k <;> rfl] using hcop.diag_nonneg 1
    refine ⟨ha, hd, ?_⟩
    have hpoly : ∀ x0 x1 : ℝ, 0 ≤ x0 → 0 ≤ x1 →
        0 ≤ a * x0 ^ 3 + 3 * b * x0 ^ 2 * x1 + 3 * c * x0 * x1 ^ 2 + d * x1 ^ 3 := by
      intro x0 x1 hx0 hx1
      have h := hcop ![x0, x1] (fun i ↦ by fin_cases i <;> simp [hx0, hx1])
      rwa [homogForm_three_two_eq hA] at h
    by_cases hbc : 0 ≤ b ∧ 0 ≤ c
    · exact Or.inl hbc
    rcases ha.eq_or_lt with ha0 | ha_pos
    · have ha0' : a = 0 := ha0.symm
      have hb_ge : 0 ≤ b := by
        by_contra hb_neg; push Not at hb_neg
        set M : ℝ := max 0 c
        have hM : 0 ≤ M := le_max_left 0 c
        set t : ℝ := (3 * M + d + 1) / (-3 * b) + 1
        have ht : 0 < t := by
          have hnum : 0 < 3 * M + d + 1 := by linarith
          have hden : 0 < -3 * b := by linarith
          linarith [div_pos hnum hden]
        have hf := hpoly t 1 ht.le zero_le_one
        have hbt : 3 * b * t = -(3 * M + d + 1) + 3 * b := by
          have hden : (-3 * b : ℝ) ≠ 0 := by linarith
          dsimp only [t]; field_simp [hb_neg.ne]
        have hbt2 : 3 * b * t ^ 2 ≤ 3 * b * t := by
          have : t ≤ t ^ 2 := by nlinarith
          nlinarith
        have hct : c * t ≤ M * t := mul_le_mul_of_nonneg_right (le_max_right 0 c) ht.le
        rw [ha0'] at hf
        nlinarith [show 3 * b * t ^ 2 + 3 * c * t + d ≤ -1 + 3 * b * (1 - t) - 3 * M * (1 - t) +
            0 by linarith]
      rcases hb_ge.eq_or_lt with hb0 | hb_pos
      · have hb0' : b = 0 := hb0.symm
        have hc_ge : 0 ≤ c := by
          by_contra hc_neg; push Not at hc_neg
          set t : ℝ := (d + 1) / (-3 * c)
          have ht : 0 < t := div_pos (by linarith) (by linarith)
          have hf := hpoly t 1 ht.le zero_le_one
          have hct : 3 * c * t = -(d + 1) := by
            dsimp only [t]; field_simp [hc_neg.ne]
          rw [ha0', hb0'] at hf
          linarith [show a * t ^ 3 = 0 by rw [ha0']; ring,
            show 3 * b * t ^ 2 * 1 = 0 by rw [hb0']; ring]
        exact absurd ⟨hb_ge, hc_ge⟩ hbc
      · refine Or.inr (Or.inr (Or.inl ⟨ha0', hb_pos, ?_⟩))
        have hc_neg : c < 0 := by
          by_contra hc'; push Not at hc'; exact hbc ⟨hb_ge, hc'⟩
        have hf := hpoly (-c) (2 * b) (by linarith) (by linarith)
        rw [ha0'] at hf
        have hprod : 0 ≤ 2 * b ^ 2 * (4 * b * d - 3 * c ^ 2) := by
          have hid : 0 * (-c) ^ 3 + 3 * b * (-c) ^ 2 * (2 * b) +
              3 * c * (-c) * (2 * b) ^ 2 + d * (2 * b) ^ 3 =
              2 * b ^ 2 * (4 * b * d - 3 * c ^ 2) := by ring
          linarith
        have h4 : 0 ≤ 4 * b * d - 3 * c ^ 2 :=
          nonneg_of_mul_nonneg_right hprod (by positivity)
        linarith
    rcases hd.eq_or_lt with hd0 | hd_pos
    · have hd0' : d = 0 := hd0.symm
      have hc_ge : 0 ≤ c := by
        by_contra hc_neg; push Not at hc_neg
        set M : ℝ := max 0 b
        have hM : 0 ≤ M := le_max_left 0 b
        set t : ℝ := (3 * M + a + 1) / (-3 * c) + 1
        have ht : 0 < t := by
          have hnum : 0 < 3 * M + a + 1 := by linarith
          have hden : 0 < -3 * c := by linarith
          linarith [div_pos hnum hden]
        have hf := hpoly 1 t zero_le_one ht.le
        have hct : 3 * c * t = -(3 * M + a + 1) + 3 * c := by
          dsimp only [t]; field_simp [hc_neg.ne]
        have hct2 : 3 * c * t ^ 2 ≤ 3 * c * t := by
          have : t ≤ t ^ 2 := by nlinarith
          nlinarith
        have hbt : b * t ≤ M * t := mul_le_mul_of_nonneg_right (le_max_right 0 b) ht.le
        rw [hd0'] at hf
        nlinarith
      rcases hc_ge.eq_or_lt with hc0 | hc_pos
      · have hc0' : c = 0 := hc0.symm
        have hb_ge : 0 ≤ b := by
          by_contra hb_neg; push Not at hb_neg
          set t : ℝ := (a + 1) / (-3 * b)
          have ht : 0 < t := div_pos (by linarith) (by linarith)
          have hf := hpoly 1 t zero_le_one ht.le
          have hbt : 3 * b * t = -(a + 1) := by
            dsimp only [t]; field_simp [hb_neg.ne]
          rw [hd0', hc0'] at hf
          linarith
        exact absurd ⟨hb_ge, hc_ge⟩ hbc
      · refine Or.inr (Or.inr (Or.inr ⟨hd0', hc_pos, ?_⟩))
        have hb_neg : b < 0 := by
          by_contra hb'; push Not at hb'; exact hbc ⟨hb', hc_ge⟩
        have hf := hpoly (2 * c) (-b) (by linarith) (by linarith)
        rw [hd0'] at hf
        have hprod : 0 ≤ 2 * c ^ 2 * (4 * a * c - 3 * b ^ 2) := by
          have hid : a * (2 * c) ^ 3 + 3 * b * (2 * c) ^ 2 * (-b) +
              3 * c * (2 * c) * (-b) ^ 2 + 0 * (-b) ^ 3 =
              2 * c ^ 2 * (4 * a * c - 3 * b ^ 2) := by ring
          linarith
        have h4 : 0 ≤ 4 * a * c - 3 * b ^ 2 :=
          nonneg_of_mul_nonneg_right hprod (by positivity)
        linarith
    exact Or.inr (Or.inl ⟨ha_pos, hd_pos,
      binary_cubic_disc_nonneg_of_copos ha_pos hd_pos hbc hpoly⟩)
  · rintro ⟨ha, hd, ⟨hb, hc⟩ | ⟨ha_pos, hd_pos, hΔ⟩ | ⟨ha0, hb_pos, hbd⟩ | ⟨hd0, hc_pos, hac⟩⟩
      x hx0
    · rw [homogForm_three_two_eq hA]
      nlinarith [pow_nonneg (hx0 0) 3, pow_nonneg (hx0 1) 3,
        mul_nonneg (sq_nonneg (x 0)) (hx0 1), mul_nonneg (hx0 0) (sq_nonneg (x 1))]
    · rw [homogForm_three_two_eq hA]
      exact binary_cubic_nonneg_of_pos ha_pos hd_pos (Or.inr hΔ) (hx0 0) (hx0 1)
    · rw [homogForm_three_two_eq hA]
      have hid : 4 * b * (a * x 0 ^ 3 + 3 * b * x 0 ^ 2 * x 1 + 3 * c * x 0 * x 1 ^ 2 +
          d * x 1 ^ 3) = x 1 * (3 * (2 * b * x 0 + c * x 1) ^ 2 + (4 * b * d - 3 * c ^ 2) *
            x 1 ^ 2) := by
        linear_combination 4 * b * x 0 ^ 3 * ha0
      have hrhs : 0 ≤ x 1 * (3 * (2 * b * x 0 + c * x 1) ^ 2 +
          (4 * b * d - 3 * c ^ 2) * x 1 ^ 2) :=
        mul_nonneg (hx0 1) (by
          nlinarith [sq_nonneg (2 * b * x 0 + c * x 1), sq_nonneg (x 1)])
      rw [← hid] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs (by linarith)
    · rw [homogForm_three_two_eq hA]
      have hid : 4 * c * (a * x 0 ^ 3 + 3 * b * x 0 ^ 2 * x 1 + 3 * c * x 0 * x 1 ^ 2 +
          d * x 1 ^ 3) = x 0 * (3 * (2 * c * x 1 + b * x 0) ^ 2 + (4 * a * c - 3 * b ^ 2) *
            x 0 ^ 2) := by
        linear_combination 4 * c * x 1 ^ 3 * hd0
      have hrhs : 0 ≤ x 0 * (3 * (2 * c * x 1 + b * x 0) ^ 2 +
          (4 * a * c - 3 * b ^ 2) * x 0 ^ 2) :=
        mul_nonneg (hx0 0) (by
          nlinarith [sq_nonneg (2 * c * x 1 + b * x 0), sq_nonneg (x 0)])
      rw [← hid] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs (by linarith)

/-- When both diagonal entries of a symmetric tensor `A : CubicTensor 3 2 ℝ` are strictly
positive, `A` is copositive if and only if `(0 ≤ A ![0, 0, 1] ∧ 0 ≤ A ![0, 1, 1]) ∨
0 ≤ binaryCubicDisc (A ![0, 0, 0]) (A ![0, 0, 1]) (A ![0, 1, 1]) (A ![1, 1, 1])`. -/
theorem isCopositive_three_two_iff_of_diag_pos {A : CubicTensor 3 2 ℝ} (hA : A.IsSymmetric)
    (ha : 0 < A ![0, 0, 0]) (hd : 0 < A ![1, 1, 1]) :
    A.IsCopositive ↔
      (0 ≤ A ![0, 0, 1] ∧ 0 ≤ A ![0, 1, 1]) ∨
        0 ≤ binaryCubicDisc (A ![0, 0, 0]) (A ![0, 0, 1]) (A ![0, 1, 1]) (A ![1, 1, 1]) := by
  have hiff := isCopositive_three_two_iff hA
  dsimp only at hiff
  rw [hiff]
  constructor
  · rintro ⟨_, _, hbc | ⟨_, _, hΔ⟩ | ⟨ha0, _⟩ | ⟨hd0, _⟩⟩
    · exact Or.inl hbc
    · exact Or.inr hΔ
    · linarith
    · linarith
  · intro h
    refine ⟨ha.le, hd.le, ?_⟩
    rcases h with hbc | hΔ
    · exact Or.inl hbc
    · exact Or.inr (Or.inl ⟨ha, hd, hΔ⟩)

end BinaryCubic

section Witnesses

/-- Symmetric tensor in $S_{3,2}$ with entries `(a₀₀₀, a₀₀₁, a₀₁₁, a₁₁₁) = (0, 0, -1, 1)`:
satisfies `a₀₀₀ ≥ 0`, `a₁₁₁ ≥ 0`, and `binaryCubicDisc = 0`, yet fails copositivity. -/
def s32BoundaryNonCoposWitness : CubicTensor 3 2 ℝ :=
  fun idx ↦ if (idx 0).val + (idx 1).val + (idx 2).val = 2 then (-1 : ℝ)
    else if (idx 0).val + (idx 1).val + (idx 2).val = 3 then 1 else 0

/-- Definitional expansion of `CubicTensor.s32BoundaryNonCoposWitness`. -/
theorem s32BoundaryNonCoposWitness_def :
    s32BoundaryNonCoposWitness = fun idx : Fin 3 → Fin 2 ↦
      if (idx 0).val + (idx 1).val + (idx 2).val = 2 then (-1 : ℝ)
      else if (idx 0).val + (idx 1).val + (idx 2).val = 3 then 1 else 0 := by rfl

/-- `s32BoundaryNonCoposWitness` is symmetric. -/
theorem isSymmetric_s32BoundaryNonCoposWitness : s32BoundaryNonCoposWitness.IsSymmetric := by
  intro π idx
  have hsum : (idx (π 0)).val + (idx (π 1)).val + (idx (π 2)).val =
      (idx 0).val + (idx 1).val + (idx 2).val := by
    have heq := Equiv.sum_comp π (fun k : Fin 3 ↦ (idx k).val)
    simpa [Fin.sum_univ_three] using heq
  simp only [s32BoundaryNonCoposWitness_def, Function.comp_apply, hsum]

/-- `s32BoundaryNonCoposWitness` has nonnegative diagonals and nonnegative discriminant `0`,
yet is not copositive (`homogForm ![1, 1] = -2`). -/
theorem s32BoundaryNonCoposWitness_properties :
    0 ≤ s32BoundaryNonCoposWitness ![0, 0, 0] ∧
      0 ≤ s32BoundaryNonCoposWitness ![1, 1, 1] ∧
      0 ≤ binaryCubicDisc (s32BoundaryNonCoposWitness ![0, 0, 0])
        (s32BoundaryNonCoposWitness ![0, 0, 1]) (s32BoundaryNonCoposWitness ![0, 1, 1])
        (s32BoundaryNonCoposWitness ![1, 1, 1]) ∧
      ¬ s32BoundaryNonCoposWitness.IsCopositive := by
  have ha : s32BoundaryNonCoposWitness ![0, 0, 0] = 0 := by
    simp [s32BoundaryNonCoposWitness_def]
  have hb : s32BoundaryNonCoposWitness ![0, 0, 1] = 0 := by
    simp [s32BoundaryNonCoposWitness_def]
  have hc : s32BoundaryNonCoposWitness ![0, 1, 1] = -1 := by
    simp [s32BoundaryNonCoposWitness_def]
  have hd : s32BoundaryNonCoposWitness ![1, 1, 1] = 1 := by
    simp [s32BoundaryNonCoposWitness_def]
  refine ⟨by norm_num [ha], by norm_num [hd], ?_, fun hcop ↦ ?_⟩
  · simp [binaryCubicDisc_def, ha, hb, hc, hd]
  · have h := hcop ![1, 1] (fun i ↦ by fin_cases i <;> norm_num)
    rw [homogForm_three_two_eq isSymmetric_s32BoundaryNonCoposWitness] at h
    norm_num [ha, hb, hc, hd] at h

end Witnesses

end CubicTensor
