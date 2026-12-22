/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.QuadraticForm.TernaryIntegral.Basic

import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Reduction
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Hermite Reduction at Discriminant Fifteen and Binary Norm Sums

This module develops Hermite reduction for positive-definite integral ternary quadratic forms of
discriminant $\le 15$, classifies the three $\mathrm{GL}_3(\mathbb{Z})$-equivalence classes of
discriminant $15$, constructs a modulo-$3$ adjugate invariant separating
$x^2 + xy + 4y^2 + z^2$ from the other two classes, proves representation of all natural numbers
coprime to $15$ by $x^2 + xy + 4y^2 + z^2$, and deduces universality for `(1, 1, 1, 7)` and
half-integer three-norm sums of discriminant $-15$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `TernaryIntegral.TernaryForm.normPlusSqFormFifteen`:
  canonical discriminant-$15$ ternary form $x^2 + x y + 4 y^2 + z^2$.
* `TernaryIntegral.TernaryForm.eisensteinFiveFormFifteen`:
  canonical discriminant-$15$ ternary form $x^2 + x y + y^2 + 5 z^2$.
* `TernaryIntegral.TernaryForm.twoTwoOneFormFifteen`:
  canonical discriminant-$15$ ternary form $x^2 + 2 y^2 + y z + 2 z^2$.

## Main results

* `Nat.exists_sum_three_sq_add_seven_mul_sq`:
  quaternary diagonal universality $x^2 + y^2 + z^2 + 7w^2 = n$ over $\mathbb{Z}$.
* `TernaryIntegral.TernaryForm.exists_eval_eq_one_of_discriminant_le_fifteen`,
  `TernaryIntegral.TernaryForm.exists_reduced_of_discriminant_le_fifteen`:
  Hermite minimum and Schur reduction for positive-definite ternary forms of discriminant $\le 15$.
* `TernaryIntegral.TernaryForm.equiv_reduced_fifteen`:
  exact three-class classification of positive-definite ternary forms of discriminant $15$.
* `Matrix.adjugate_one_one_mul_dotProduct_mulVec_adjugate_emod_three`,
  `Matrix.adjugate_one_one_mul_dotProduct_mulVec_adjugate_emod_three_mem`,
  `TernaryIntegral.TernaryForm.equiv_normPlusSqFormFifteen_of_adjugate_emod_three_eq_one`:
  adjugate modulo-$3$ invariant distinguishing `normPlusSqFormFifteen` at discriminant $15$.
* `TernaryIntegral.TernaryForm.exists_sum_sq_add_mul_add_four_mul_sq_add_sq_of_coprime`:
  every positive integer $m$ coprime to $15$ is represented by $x^2 + xy + 4y^2 + z^2$.
* `Nat.exists_sum_three_quadNormFifteen_half`:
  every odd $r \ge 3$ satisfies $2r = \sum_{i=1}^3 (a_i^2 + a_i b_i + 4 b_i^2)$ with $2 \mid a_i$.

## References

* J. W. S. Cassels, *Rational Quadratic Forms*, London Mathematical Society Monographs 13,
  Academic Press, 1978, Ch. 9.
* L. E. Dickson, *Studies in the Theory of Numbers*, University of Chicago Press, 1930,
  Ch. VII–IX.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed.,
  Grundlehren der mathematischen Wissenschaften 290, Springer-Verlag, 1999, Ch. 15,
  `doi:10.1007/978-1-4757-6568-7`.
* Jingbo Liu, *$g$-invariant on unary Hermitian lattices over imaginary quadratic fields with
  class number $2$ or $3$*, arXiv:2111.10825 (2021) (source licensed under CC BY 4.0).

## Tags

ternary quadratic forms, Hermite reduction, discriminant fifteen, universality, binary norm sums
-/

public section

open scoped Matrix

namespace Nat

/-- Every natural number $n$ is representable by the universal diagonal quaternary form
$x^2 + y^2 + z^2 + 7 w^2 = n$ with $x, y, z, w \in \mathbb{Z}$. -/
theorem exists_sum_three_sq_add_seven_mul_sq (n : ℕ) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + 7 * w ^ 2 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, 0, 0, 0, by simp⟩
    · by_cases h4 : 4 ∣ n
      · obtain ⟨m, rfl⟩ := h4
        obtain ⟨x, y, z, w, hrep⟩ := ih m (by omega)
        refine ⟨2 * x, 2 * y, 2 * z, 2 * w, ?_⟩
        push_cast
        linarith [hrep, show (2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2 + 7 * (2 * w) ^ 2 =
          4 * (x ^ 2 + y ^ 2 + z ^ 2 + 7 * w ^ 2) by ring]
      · by_cases h7 : n % 8 = 7
        · rcases eq_or_ne n 7 with rfl | _
          · exact ⟨0, 0, 0, 1, by norm_num⟩
          · rcases eq_or_ne n 15 with rfl | _
            · exact ⟨2, 2, 0, 1, by norm_num⟩
            · rcases eq_or_ne n 23 with rfl | _
              · exact ⟨4, 0, 0, 1, by norm_num⟩
              · have hge28 : 28 ≤ n := by omega
                have hnot : ¬ (n - 28).IsThreeSquareExceptional :=
                  Nat.not_isThreeSquareExceptional_of_mod_eight_eq_three (by omega)
                obtain ⟨x, y, z, hrep⟩ := (Nat.isSumThreeSquares_iff_int (n - 28)).mp
                  (Nat.isSumThreeSquares_of_not_isThreeSquareExceptional hnot)
                exact ⟨x, y, z, 2, by
                  linarith [hrep, show ((n - 28 : ℕ) : ℤ) = (n : ℤ) - 28 by omega]⟩
        · have hnot : ¬ n.IsThreeSquareExceptional := by
            rw [Nat.isThreeSquareExceptional_iff_mod_eight_eq_seven h4]; exact h7
          obtain ⟨x, y, z, hrep⟩ := (Nat.isSumThreeSquares_iff_int n).mp
            (Nat.isSumThreeSquares_of_not_isThreeSquareExceptional hnot)
          exact ⟨x, y, z, 0, by linarith⟩

end Nat

namespace TernaryIntegral

namespace TernaryForm

private lemma eval_pos_of_isPosDef {f : TernaryForm} (hf : f.IsPosDef) {v : Fin 3 → ℤ}
    (hv : v ≠ 0) : 0 < f.eval v := by
  have hvR : (fun i ↦ (v i : ℝ)) ≠ 0 := fun h ↦
    hv (funext fun i ↦ by have hi : (v i : ℝ) = 0 := congr_fun h i; exact_mod_cast hi)
  have hpos := (isPosDef_iff.mp hf) (fun i ↦ (v i : ℝ)) hvR
  have hcast : f.evalReal (fun i ↦ (v i : ℝ)) = (f.eval v : ℝ) := by
    simp only [evalReal_apply, eval_apply]; push_cast; rfl
  rw [hcast] at hpos
  exact_mod_cast hpos

private lemma discriminant_eq_formula (f : TernaryForm) :
    f.discriminant = 4 * f.a * f.b * f.c + f.r * f.s * f.t -
      f.a * f.r ^ 2 - f.b * f.s ^ 2 - f.c * f.t ^ 2 := by
  have hdet := f.det_gramMatrix
  rw [Matrix.det_fin_three] at hdet
  simp only [gramMatrix_apply] at hdet
  linarith

private def transform (f : TernaryForm) (P : Matrix (Fin 3) (Fin 3) ℤ) : TernaryForm where
  a := f.eval (fun i ↦ P i 0)
  b := f.eval (fun i ↦ P i 1)
  c := f.eval (fun i ↦ P i 2)
  r := (Pᵀ * f.gramMatrix * P) 1 2
  s := (Pᵀ * f.gramMatrix * P) 0 2
  t := (Pᵀ * f.gramMatrix * P) 0 1

private lemma gramMatrix_transform (f : TernaryForm) (P : Matrix (Fin 3) (Fin 3) ℤ) :
    (transform f P).gramMatrix = Pᵀ * f.gramMatrix * P := by
  have hsymm : (Pᵀ * f.gramMatrix * P).IsSymm :=
    Matrix.isSymm_transpose_mul_mul f.gramMatrix_isSymm P
  have hdiag (k : Fin 3) : 2 * f.eval (fun i ↦ P i k) = (Pᵀ * f.gramMatrix * P) k k := by
    rw [f.two_mul_eval]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Fin.sum_univ_three]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [gramMatrix_apply, transform, Fin.isValue]
  · exact hdiag 0
  · rfl
  · rfl
  · exact (hsymm.apply 0 1).symm
  · exact hdiag 1
  · rfl
  · exact (hsymm.apply 0 2).symm
  · exact (hsymm.apply 1 2).symm
  · exact hdiag 2

private lemma eval_transform (f : TernaryForm) (P : Matrix (Fin 3) (Fin 3) ℤ)
    (w : Fin 3 → ℤ) :
    (transform f P).eval w = f.eval (P.mulVec w) := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
  rw [(transform f P).two_mul_eval, f.two_mul_eval, gramMatrix_transform,
    Matrix.dotProduct_congr_transpose_mul_mul]

private lemma equiv_transform (f : TernaryForm) {P : Matrix (Fin 3) (Fin 3) ℤ}
    (hdet : P.det = 1) : Equiv f (transform f P) :=
  equiv_iff.mpr ⟨P, by rw [hdet]; exact isUnit_one, (gramMatrix_transform f P).symm⟩

private lemma exists_smul_and_eval_eq_gcd_sq_mul (f : TernaryForm) (v : Fin 3 → ℤ) :
    ∃ w : Fin 3 → ℤ, v = (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) • w ∧
      f.eval v = (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) ^ 2 * f.eval w := by
  obtain ⟨w, hv, hdot⟩ := Matrix.exists_smul_and_dotProduct_eq_gcd_sq_mul f.gramMatrix v
  refine ⟨w, hv, mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_⟩
  rw [f.two_mul_eval, hdot, ← f.two_mul_eval]; ring

private lemma schur_identity (f : TernaryForm) (x y z : ℤ) :
    4 * f.a * f.eval ![x, y, z] =
      (2 * f.a * x + f.t * y + f.s * z) ^ 2 +
        ((4 * f.a * f.b - f.t ^ 2) * y ^ 2 +
          2 * (2 * f.a * f.r - f.s * f.t) * y * z +
          (4 * f.a * f.c - f.s ^ 2) * z ^ 2) := by
  simp only [eval_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma schur_pos_of_isPosDef {f : TernaryForm} (hf : f.IsPosDef) :
    ∀ y z : ℤ, y ≠ 0 ∨ z ≠ 0 →
      0 < (4 * f.a * f.b - f.t ^ 2) * y ^ 2 +
        2 * (2 * f.a * f.r - f.s * f.t) * y * z +
        (4 * f.a * f.c - f.s ^ 2) * z ^ 2 := by
  have ha : 0 < f.a := (isPosDef_iff_sylvester f).mp hf |>.1
  intro y z hyz
  let w : Fin 3 → ℤ := ![-(f.t * y + f.s * z), 2 * f.a * y, 2 * f.a * z]
  have hw_ne : w ≠ 0 := hyz.elim
    (fun hy h ↦ mul_ne_zero (by omega : 2 * f.a ≠ 0) hy (congr_fun h 1))
    (fun hz h ↦ mul_ne_zero (by omega : 2 * f.a ≠ 0) hz (congr_fun h 2))
  have hpos_w := eval_pos_of_isPosDef hf hw_ne
  have hsw := schur_identity f (-(f.t * y + f.s * z)) (2 * f.a * y) (2 * f.a * z)
  have hid : 4 * f.a * f.eval w =
      4 * f.a ^ 2 * ((4 * f.a * f.b - f.t ^ 2) * y ^ 2 +
        2 * (2 * f.a * f.r - f.s * f.t) * y * z + (4 * f.a * f.c - f.s ^ 2) * z ^ 2) := by
    linear_combination hsw
  nlinarith only [hid, ha, hpos_w]

private lemma transform_block_schur_of_a_pos (h : TernaryForm) (ha : 0 < h.a) (p q r' s' : ℤ) :
    let P : Matrix (Fin 3) (Fin 3) ℤ :=
      Matrix.of ![![1, 0, 0], ![0, p, q], ![0, r', s']]
    (transform h P).a = h.a ∧
      ∀ y z : ℤ,
        (4 * h.a * (transform h P).b - (transform h P).t ^ 2) * y ^ 2 +
        2 * (2 * h.a * (transform h P).r - (transform h P).s * (transform h P).t) * y * z +
        (4 * h.a * (transform h P).c - (transform h P).s ^ 2) * z ^ 2 =
        (4 * h.a * h.b - h.t ^ 2) * (p * y + q * z) ^ 2 +
        2 * (2 * h.a * h.r - h.s * h.t) * (p * y + q * z) * (r' * y + s' * z) +
        (4 * h.a * h.c - h.s ^ 2) * (r' * y + s' * z) ^ 2 := by
  intro P
  have ht_trans : (transform h P).t = h.t * p + h.s * r' := by
    simp [P, transform, Matrix.mul_apply, Fin.sum_univ_three, gramMatrix_apply]
  have hs_trans : (transform h P).s = h.t * q + h.s * s' := by
    simp [P, transform, Matrix.mul_apply, Fin.sum_univ_three, gramMatrix_apply]
  have ha_trans : (transform h P).a = h.a := by
    change h.eval (fun i ↦ P i 0) = h.a
    have hcol : (fun i ↦ P i 0) = ![1, 0, 0] := by ext i; fin_cases i <;> rfl
    rw [hcol]; simp [eval_apply]
  refine ⟨ha_trans, fun y z ↦ ?_⟩
  have heval_trans := eval_transform h P
    ![-((transform h P).t * y + (transform h P).s * z), 2 * h.a * y, 2 * h.a * z]
  have hlhs : 4 * h.a * (transform h P).eval
      ![-((transform h P).t * y + (transform h P).s * z), 2 * h.a * y, 2 * h.a * z] =
      4 * h.a ^ 2 * ((4 * h.a * (transform h P).b - (transform h P).t ^ 2) * y ^ 2 +
        2 * (2 * h.a * (transform h P).r - (transform h P).s * (transform h P).t) * y * z +
        (4 * h.a * (transform h P).c - (transform h P).s ^ 2) * z ^ 2) := by
    simp only [eval_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ha_trans]
    ring
  have hrhs : 4 * h.a * h.eval (P.mulVec
      ![-((transform h P).t * y + (transform h P).s * z), 2 * h.a * y, 2 * h.a * z]) =
      4 * h.a ^ 2 * ((4 * h.a * h.b - h.t ^ 2) * (p * y + q * z) ^ 2 +
        2 * (2 * h.a * h.r - h.s * h.t) * (p * y + q * z) * (r' * y + s' * z) +
        (4 * h.a * h.c - h.s ^ 2) * (r' * y + s' * z) ^ 2) := by
    simp only [P, eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ht_trans, hs_trans]
    ring
  rw [heval_trans, hrhs] at hlhs
  exact (mul_left_cancel₀ (show (4 : ℤ) * h.a ^ 2 ≠ 0 by positivity) hlhs).symm

private lemma exists_schur_reduced_of_a_pos {f₁ : TernaryForm}
    (hf₁_a : 0 < f₁.a) (hf₁_pos : f₁.IsPosDef) :
    ∃ f₃ : TernaryForm, f₃.a = f₁.a ∧ f₃.discriminant = f₁.discriminant ∧
      0 < 4 * f₃.a * f₃.b - f₃.t ^ 2 ∧
      4 * f₃.a * f₃.b - f₃.t ^ 2 ≤ 4 * f₃.a * f₃.c - f₃.s ^ 2 ∧
      4 * (2 * f₃.a * f₃.r - f₃.s * f₃.t) ^ 2 ≤ (4 * f₃.a * f₃.b - f₃.t ^ 2) ^ 2 ∧
      Equiv f₁ f₃ ∧ (∀ w : Fin 3 → ℤ, w ≠ 0 → ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ f₃.eval w = f₁.eval v) := by
  classical
  -- Step 1: Minimal positive value `A_nat` of the binary Schur complement.
  let A₁ := 4 * f₁.a * f₁.b - f₁.t ^ 2
  let E₁ := 2 * f₁.a * f₁.r - f₁.s * f₁.t
  let C₁ := 4 * f₁.a * f₁.c - f₁.s ^ 2
  have hQ₁_pos : ∀ y z : ℤ, y ≠ 0 ∨ z ≠ 0 → 0 < A₁ * y ^ 2 + 2 * E₁ * y * z + C₁ * z ^ 2 :=
    fun y z hyz ↦ by simpa only [A₁, E₁, C₁] using schur_pos_of_isPosDef hf₁_pos y z hyz
  have hexQ : ∃ n : ℕ, 0 < n ∧ ∃ y z : ℤ, (y ≠ 0 ∨ z ≠ 0) ∧
      A₁ * y ^ 2 + 2 * E₁ * y * z + C₁ * z ^ 2 = (n : ℤ) := by
    have hA₁ : 0 < A₁ := by simpa using hQ₁_pos 1 0 (Or.inl one_ne_zero)
    exact ⟨A₁.toNat, by omega, 1, 0, Or.inl one_ne_zero, by simp; omega⟩
  obtain ⟨hA_pos, y₀, z₀, hyz₀, hA_eq⟩ := Nat.find_spec hexQ
  have hA_min : ∀ y z : ℤ, y ≠ 0 ∨ z ≠ 0 →
      (Nat.find hexQ : ℤ) ≤ A₁ * y ^ 2 + 2 * E₁ * y * z + C₁ * z ^ 2 := by
    intro y z hyz
    have hq := hQ₁_pos y z hyz
    have hle := Nat.find_min'
      (m := (A₁ * y ^ 2 + 2 * E₁ * y * z + C₁ * z ^ 2).toNat) hexQ ⟨by omega, y, z, hyz, by omega⟩
    omega
  generalize Nat.find hexQ = A_nat at hA_pos hA_eq hA_min
  -- Step 2: Primitivity of `(y₀, z₀)` and Bézout completion with rounded shear `q_sh`.
  have hgcd2 : Int.gcd y₀ z₀ = 1 := by
    obtain ⟨y', hy'⟩ := Int.gcd_dvd_left y₀ z₀
    obtain ⟨z', hz'⟩ := Int.gcd_dvd_right y₀ z₀
    generalize Int.gcd y₀ z₀ = d at hy' hz'
    have hyz' : y' ≠ 0 ∨ z' ≠ 0 :=
      hyz₀.imp (fun hy h ↦ hy (by rw [hy', h, mul_zero]))
        (fun hz h ↦ hz (by rw [hz', h, mul_zero]))
    have hscale : (A_nat : ℤ) = (d : ℤ) ^ 2 * (A₁ * y' ^ 2 + 2 * E₁ * y' * z' + C₁ * z' ^ 2) := by
      rw [← hA_eq, hy', hz']; ring
    exact Int.eq_one_of_mul_sq_le (by exact_mod_cast hA_pos) (hA_min y' z' hyz') hscale
  have hbez := Int.gcd_eq_gcd_ab y₀ z₀; rw [hgcd2, Nat.cast_one] at hbez
  let u₀ := y₀.gcdA z₀; let v₀' := y₀.gcdB z₀
  have hbez' : y₀ * u₀ + z₀ * v₀' = 1 := hbez.symm
  let E₂ := -A₁ * y₀ * v₀' + E₁ * (y₀ * u₀ - z₀ * v₀') + C₁ * z₀ * u₀
  let q_sh := (2 * -E₂ + (A_nat : ℤ)) / (2 * (A_nat : ℤ))
  have hq_sh : 4 * (E₂ + (A_nat : ℤ) * q_sh) ^ 2 ≤ (A_nat : ℤ) ^ 2 := by
    have h0 := Int.four_mul_sub_mul_ediv_sq_le (-E₂) (m := (A_nat : ℤ)) (by exact_mod_cast hA_pos)
    linarith [h0, show (-E₂ - (A_nat : ℤ) * q_sh) ^ 2 = (E₂ + (A_nat : ℤ) * q_sh) ^ 2 by ring]
  -- Step 3: Apply the `SL₃(ℤ)` block transformation on the `(y, z)` plane.
  let y₁ := y₀ * q_sh - v₀'; let z₁ := z₀ * q_sh + u₀
  let P : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of ![![1, 0, 0], ![0, y₀, y₁], ![0, z₀, z₁]]
  have hP_det : P.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [P, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [y₁, z₁]; linear_combination hbez'
  obtain ⟨hf₃_a, hf₃_Q_raw⟩ := transform_block_schur_of_a_pos f₁ hf₁_a y₀ y₁ z₀ z₁
  set f₃ := transform f₁ P
  -- Step 4: Verify the reduced Schur inequalities on `f₃`.
  have hf₃_Q : ∀ y z : ℤ,
      (4 * f₃.a * f₃.b - f₃.t ^ 2) * y ^ 2 +
        2 * (2 * f₃.a * f₃.r - f₃.s * f₃.t) * y * z +
        (4 * f₃.a * f₃.c - f₃.s ^ 2) * z ^ 2 =
      A₁ * (y₀ * y + y₁ * z) ^ 2 + 2 * E₁ * (y₀ * y + y₁ * z) * (z₀ * y + z₁ * z) +
        C₁ * (z₀ * y + z₁ * z) ^ 2 := fun y z ↦ by
    simpa [f₃, P, A₁, E₁, C₁, hf₃_a] using hf₃_Q_raw y z
  have hA₃_eq : 4 * f₃.a * f₃.b - f₃.t ^ 2 = (A_nat : ℤ) := by simpa [hA_eq] using hf₃_Q 1 0
  have hC₃_eq : 4 * f₃.a * f₃.c - f₃.s ^ 2 =
      A₁ * y₁ ^ 2 + 2 * E₁ * y₁ * z₁ + C₁ * z₁ ^ 2 := by simpa using hf₃_Q 0 1
  have hC₃_ge : (A_nat : ℤ) ≤ 4 * f₃.a * f₃.c - f₃.s ^ 2 := by
    have hne : y₁ ≠ 0 ∨ z₁ ≠ 0 := by
      by_contra! h0
      have hdet : y₀ * z₁ - z₀ * y₁ = y₀ * u₀ + z₀ * v₀' := by dsimp only [y₁, z₁]; ring
      rw [h0.1, h0.2, hbez'] at hdet; norm_num at hdet
    rw [hC₃_eq]; exact hA_min y₁ z₁ hne
  have hE₃_eq : 2 * f₃.a * f₃.r - f₃.s * f₃.t = E₂ + (A_nat : ℤ) * q_sh := by
    have h11 := hf₃_Q 1 1; simp only [one_pow, mul_one] at h11; rw [hA₃_eq, hC₃_eq] at h11
    have hdouble : 2 * (2 * f₃.a * f₃.r - f₃.s * f₃.t) = 2 * (E₂ + (A_nat : ℤ) * q_sh) := by
      dsimp only [E₂, y₁, z₁] at h11 ⊢; linear_combination h11 + (2 * q_sh + 1) * hA_eq
    linarith
  refine ⟨f₃, hf₃_a, (equiv_transform f₁ hP_det).discriminant_eq.symm,
    by rw [hA₃_eq]; exact_mod_cast hA_pos, by rw [hA₃_eq]; exact hC₃_ge,
    by rw [hA₃_eq, hE₃_eq]; exact hq_sh, equiv_transform f₁ hP_det,
    fun w hw ↦ ⟨P.mulVec w, Matrix.mulVec_ne_zero_of_det_eq_one hP_det hw,
      eval_transform f₁ P w⟩⟩

private lemma exists_sign_shear_normalized {f₃ : TernaryForm} (hf₃_a : f₃.a = 1) :
    ∃ g : TernaryForm, g.a = 1 ∧ (g.s = 0 ∨ g.s = 1) ∧ (g.t = 0 ∨ g.t = 1) ∧
      g.discriminant = f₃.discriminant ∧
      4 * g.b - g.t ^ 2 = 4 * f₃.b - f₃.t ^ 2 ∧
      4 * g.c - g.s ^ 2 = 4 * f₃.c - f₃.s ^ 2 ∧
      0 ≤ 2 * g.r - g.s * g.t ∧
      (2 * g.r - g.s * g.t) ^ 2 = (2 * f₃.r - f₃.s * f₃.t) ^ 2 ∧
      Equiv f₃ g := by
  let sg : ℤ := if 0 ≤ 2 * f₃.r - f₃.s * f₃.t then 1 else -1
  have hsg_sq : sg ^ 2 = 1 := by dsimp only [sg]; split_ifs <;> norm_num
  let k₁ := -(f₃.t / 2)
  let k₂ := -(sg * f₃.s / 2)
  let P : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of ![![sg, sg * k₁, sg * k₂], ![0, sg, 0], ![0, 0, 1]]
  have hP_det : P.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [P, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hsg_sq
  let g : TernaryForm :=
    ⟨1, f₃.b + k₁ * f₃.t + k₁ ^ 2, f₃.c + k₂ * (sg * f₃.s) + k₂ ^ 2,
      sg * f₃.r + k₁ * (sg * f₃.s) + k₂ * f₃.t + 2 * k₁ * k₂,
      sg * f₃.s + 2 * k₂, f₃.t + 2 * k₁⟩
  have hgram : Pᵀ * f₃.gramMatrix * P = g.gramMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [P, g, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        gramMatrix_apply, hf₃_a]
    · linear_combination 2 * hsg_sq
    · linear_combination (f₃.t + 2 * k₁) * hsg_sq
    · linear_combination 2 * k₂ * hsg_sq
    · linear_combination (f₃.t + 2 * k₁) * hsg_sq
    · linear_combination (2 * f₃.b + 2 * k₁ * f₃.t + 2 * k₁ ^ 2) * hsg_sq
    · linear_combination (k₂ * f₃.t + 2 * k₁ * k₂) * hsg_sq
    · linear_combination 2 * k₂ * hsg_sq
    · linear_combination (k₂ * f₃.t + 2 * k₁ * k₂) * hsg_sq
    · linear_combination 2 * k₂ ^ 2 * hsg_sq
  have heq : Equiv f₃ g := equiv_iff.mpr ⟨P, by rw [hP_det]; exact isUnit_one, hgram⟩
  have hg_E : 2 * g.r - g.s * g.t = sg * (2 * f₃.r - f₃.s * f₃.t) := by dsimp only [g]; ring
  refine ⟨g, rfl, by dsimp only [g, k₂]; omega, by dsimp only [g, k₁]; omega,
    heq.discriminant_eq.symm, by dsimp only [g]; ring,
    by dsimp only [g]; linear_combination -f₃.s ^ 2 * hsg_sq,
    by rw [hg_E]; dsimp only [sg]; split_ifs <;> omega,
    by rw [hg_E]; linear_combination (2 * f₃.r - f₃.s * f₃.t) ^ 2 * hsg_sq, heq⟩

private lemma not_schur_reduced_min_two {f' : TernaryForm} {A E C d : ℤ}
    (hd : d ≤ 15) (hA : 8 * f'.b - f'.t ^ 2 = A) (hE : 4 * f'.r - f'.s * f'.t = E)
    (hC : 8 * f'.c - f'.s ^ 2 = C) (hAC : A ≤ C) (hE_sq : 4 * E ^ 2 ≤ A ^ 2)
    (hdet : A * C - E ^ 2 = 8 * d) (h3μ2 : 12 ≤ A) (h3A2 : 3 * A ^ 2 ≤ 32 * d) : False := by
  have hA12 : A = 12 := le_antisymm (by nlinarith only [h3A2, hd]) h3μ2
  rw [hA12] at hAC hE_sq hdet
  have hA_eq : 8 * f'.b - f'.t ^ 2 = 12 := by linarith [hA]
  have ht4 : f'.t % 4 = 2 := by
    have h0 : 0 ≤ f'.t % 4 := Int.emod_nonneg f'.t (by decide)
    have h4 : f'.t % 4 < 4 := Int.emod_lt_of_pos f'.t (by decide)
    have hq : f'.t % 4 + 4 * (f'.t / 4) = f'.t := Int.emod_add_mul_ediv f'.t 4
    have hsq : f'.t ^ 2 % 8 = (f'.t % 4) ^ 2 % 8 := by
      conv_lhs => rw [← hq]
      rw [show (f'.t % 4 + 4 * (f'.t / 4)) ^ 2 =
        (f'.t % 4) ^ 2 + 8 * (2 * (f'.t / 4) ^ 2 + (f'.t / 4) * (f'.t % 4)) by ring,
        Int.add_mul_emod_self_left]
    have hmod8 : f'.t ^ 2 % 8 = 4 := by omega
    interval_cases f'.t % 4 <;> simp_all
  set k := f'.t / 2
  have htk : f'.t = 2 * k := by dsimp only [k]; omega
  have hk_odd : k % 2 = 1 := by dsimp only [k]; omega
  have hE_even : E % 2 = 0 := by
    rw [← hE, htk, show 4 * f'.r - f'.s * (2 * k) = 2 * (2 * f'.r - f'.s * k) by ring]
    omega
  have hEl : -6 ≤ E := by nlinarith only [hE_sq]
  have hEr : E ≤ 6 := by nlinarith only [hE_sq]
  have hE_sq24 : 24 ≤ E ^ 2 := by nlinarith only [hAC, hdet, hd]
  have hE6 : E = 6 ∨ E = -6 := by interval_cases E <;> omega
  have hC13 : C = 13 := by rcases hE6 with hEv | hEv <;> rw [hEv] at hdet <;> omega
  have hs_odd : Odd f'.s := by
    rw [Int.odd_iff]
    rw [← hE, htk, show 4 * f'.r - f'.s * (2 * k) = 2 * (2 * f'.r - f'.s * k) by ring] at hE6
    have hmul : (f'.s * k) % 2 = 1 := by rcases hE6 with hEv | hEv <;> omega
    have hk_split : f'.s * k = f'.s * (2 * (k / 2)) + f'.s := by
      have hk1 : k = 2 * (k / 2) + 1 := by omega
      linear_combination f'.s * hk1
    rw [hk_split, show f'.s * (2 * (k / 2)) = 2 * (f'.s * (k / 2)) by ring] at hmul
    omega
  have hs8 : f'.s ^ 2 % 8 = 1 := Int.odd_sq_emod_eight hs_odd
  omega

/-- Hermite minimum theorem for integral ternary quadratic forms: every positive-definite
`f : TernaryForm` with `f.discriminant ≤ 15` represents `1` over `ℤ`. -/
theorem exists_eval_eq_one_of_discriminant_le_fifteen {f : TernaryForm}
    (hf : f.IsPosDef) (hd : f.discriminant ≤ 15) :
    ∃ v : Fin 3 → ℤ, f.eval v = 1 := by
  classical
  -- Step 1: Extract the positive nonzero minimum `μ = f(v₀)` and extend primitive `v₀` to `SL₃(ℤ)`.
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ f.eval v = (n : ℤ) := by
    have he0 : (![1, 0, 0] : Fin 3 → ℤ) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    have hq0 := eval_pos_of_isPosDef hf he0
    exact ⟨(f.eval ![1, 0, 0]).toNat, by omega, ![1, 0, 0], he0, by omega⟩
  obtain ⟨hμ_pos, v₀, hv₀, hμ_eq⟩ := Nat.find_spec hex
  have hμ_min : ∀ v : Fin 3 → ℤ, v ≠ 0 → (Nat.find hex : ℤ) ≤ f.eval v := by
    intro v hv
    have hq_pos := eval_pos_of_isPosDef hf hv
    have hle := Nat.find_min' (m := (f.eval v).toNat) hex ⟨by omega, v, hv, by omega⟩
    omega
  generalize Nat.find hex = μ at hμ_pos hμ_eq hμ_min
  have hgcd : Int.gcd (Int.gcd (v₀ 0) (v₀ 1)) (v₀ 2) = 1 := by
    obtain ⟨w, hv_eq, hscale⟩ := exists_smul_and_eval_eq_gcd_sq_mul f v₀
    have hw_ne : w ≠ 0 := fun h ↦ hv₀ (by rw [hv_eq, h, smul_zero])
    exact Int.eq_one_of_mul_sq_le (by exact_mod_cast hμ_pos) (hμ_min w hw_ne) (hμ_eq ▸ hscale)
  obtain ⟨P, hP_det, hP_col⟩ := Matrix.exists_det_eq_one_col_zero_eq hgcd
  set f₁ := transform f P
  have hf₁_a : f₁.a = (μ : ℤ) := by
    change f.eval (fun i ↦ P i 0) = (μ : ℤ)
    rw [show (fun i ↦ P i 0) = v₀ from funext hP_col, hμ_eq]
  have hf₁_disc : f₁.discriminant = f.discriminant :=
    (equiv_transform f hP_det).discriminant_eq.symm
  have hf₁_min : ∀ w : Fin 3 → ℤ, w ≠ 0 → (μ : ℤ) ≤ f₁.eval w := fun w hw ↦ by
    rw [eval_transform]
    exact hμ_min (P.mulVec w) (Matrix.mulVec_ne_zero_of_det_eq_one hP_det hw)
  have hf₁_pos : f₁.IsPosDef := (equiv_transform f hP_det).isPosDef_iff.mp hf
  -- Step 2: Schur-reduce `f₁` to `f'` and bound `μ ≤ 2`.
  obtain ⟨f', hf'_a, hf'_disc, hA_pos, hAC, hE_sq, _, hf'_val⟩ :=
    exists_schur_reduced_of_a_pos (by omega : 0 < f₁.a) hf₁_pos
  rw [hf₁_a] at hf'_a; rw [hf₁_disc] at hf'_disc; rw [hf'_a] at hA_pos hAC hE_sq
  have hf'_min : ∀ w : Fin 3 → ℤ, w ≠ 0 → (μ : ℤ) ≤ f'.eval w := fun w hw ↦ by
    obtain ⟨v, hv, hfv⟩ := hf'_val w hw; rw [hfv]; exact hf₁_min v hv
  obtain ⟨A, hA⟩ : ∃ A : ℤ, 4 * (μ : ℤ) * f'.b - f'.t ^ 2 = A := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, 2 * (μ : ℤ) * f'.r - f'.s * f'.t = E := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, 4 * (μ : ℤ) * f'.c - f'.s ^ 2 = C := ⟨_, rfl⟩
  rw [hA] at hA_pos hAC hE_sq; rw [hC] at hAC; rw [hE] at hE_sq
  have hdet : A * C - E ^ 2 = 4 * (μ : ℤ) * f.discriminant := by
    have hdf := discriminant_eq_formula f'; rw [hf'_disc, hf'_a] at hdf
    rw [← hA, ← hE, ← hC]; linear_combination -4 * (μ : ℤ) * hdf
  let x := (2 * -(f'.t) + 2 * (μ : ℤ)) / (2 * (2 * (μ : ℤ)))
  have hx_bound : (2 * (μ : ℤ) * x + f'.t) ^ 2 ≤ (μ : ℤ) ^ 2 := by
    have h0 := Int.four_mul_sub_mul_ediv_sq_le (-f'.t) (m := 2 * (μ : ℤ)) (by omega)
    dsimp only [x]
    nlinarith only [h0, show (-f'.t - 2 * (μ : ℤ) * ((2 * -f'.t + 2 * (μ : ℤ)) /
      (2 * (2 * (μ : ℤ))))) ^ 2 = (2 * (μ : ℤ) * ((2 * -f'.t + 2 * (μ : ℤ)) /
      (2 * (2 * (μ : ℤ)))) + f'.t) ^ 2 by ring]
  have hw_ge : (μ : ℤ) ≤ f'.eval ![x, 1, 0] :=
    hf'_min ![x, 1, 0] fun h ↦ one_ne_zero (congr_fun h 1)
  have hschur := schur_identity f' x 1 0; rw [hf'_a] at hschur
  have h3μ2 : 3 * (μ : ℤ) ^ 2 ≤ A := by
    have hid : 4 * (μ : ℤ) * f'.eval ![x, 1, 0] = (2 * (μ : ℤ) * x + f'.t) ^ 2 + A := by
      rw [← hA]; linear_combination hschur
    nlinarith only [hid, hx_bound, hw_ge, hμ_pos]
  have h3A2 : 3 * A ^ 2 ≤ 16 * (μ : ℤ) * f.discriminant := by
    nlinarith only [hA_pos, hAC, hE_sq, hdet]
  have hμ_le2 : μ ≤ 2 := by
    by_contra h3
    have h3i : (3 : ℤ) ≤ (μ : ℤ) := by omega
    have hsq : 9 * (μ : ℤ) ^ 4 ≤ A ^ 2 := by nlinarith only [h3μ2, hμ_pos]
    have h27 : 27 * (μ : ℤ) ^ 4 ≤ 240 * (μ : ℤ) := by nlinarith only [hsq, h3A2, h3i, hd]
    have h9 : (9 : ℤ) ≤ (μ : ℤ) ^ 2 := by nlinarith only [h3i]
    have hcube : (27 : ℤ) ≤ (μ : ℤ) ^ 3 := by
      nlinarith only [h3i, h9, show (μ : ℤ) ^ 3 = (μ : ℤ) * (μ : ℤ) ^ 2 by ring]
    nlinarith only [h27, hcube, h3i,
      show 27 * (μ : ℤ) ^ 4 = (μ : ℤ) * (27 * (μ : ℤ) ^ 3) by ring]
  -- Step 3: Rule out `μ = 2` via congruence obstructions modulo `8`, leaving `μ = 1`.
  rcases show μ = 1 ∨ μ = 2 by omega with rfl | rfl
  · exact ⟨v₀, hμ_eq⟩
  · exfalso
    have hμz : ((2 : ℕ) : ℤ) = 2 := by norm_num
    rw [hμz] at h3μ2 h3A2 hdet hA hE hC
    exact not_schur_reduced_min_two hd (by linarith [hA]) (by linarith [hE]) (by linarith [hC])
      hAC hE_sq hdet (by linarith [h3μ2]) (by linarith [h3A2])

private lemma exists_a_eq_one_of_discriminant_le_fifteen {f : TernaryForm}
    (hf : f.IsPosDef) (hd : f.discriminant ≤ 15) :
    ∃ f₁ : TernaryForm, f₁.a = 1 ∧ f₁.IsPosDef ∧ f₁.discriminant = f.discriminant ∧
      Equiv f f₁ := by
  obtain ⟨v₀, hv₀⟩ := exists_eval_eq_one_of_discriminant_le_fifteen hf hd
  have hgcd₀ : Int.gcd (Int.gcd (v₀ 0) (v₀ 1)) (v₀ 2) = 1 := by
    obtain ⟨w, _, hscale⟩ := exists_smul_and_eval_eq_gcd_sq_mul f v₀
    exact Int.eq_one_of_sq_mul_eq_one (hv₀ ▸ hscale)
  obtain ⟨P, hP_det, hP_col⟩ := Matrix.exists_det_eq_one_col_zero_eq hgcd₀
  refine ⟨transform f P, ?_, (equiv_transform f hP_det).isPosDef_iff.mp hf,
    (equiv_transform f hP_det).discriminant_eq.symm, equiv_transform f hP_det⟩
  change f.eval (fun i ↦ P i 0) = 1
  rw [show (fun i ↦ P i 0) = v₀ from funext hP_col, hv₀]

/-- Schur reduction for positive-definite integral ternary quadratic forms of discriminant
$\le 15$: every such form is $\mathrm{GL}_3(\mathbb{Z})$-equivalent to a reduced form `g` with
`g.a = 1` and `g.s, g.t ∈ {0, 1}`. -/
theorem exists_reduced_of_discriminant_le_fifteen {f : TernaryForm}
    (hf : f.IsPosDef) (hd : f.discriminant ≤ 15) :
    ∃ g : TernaryForm,
      g.a = 1 ∧ (g.s = 0 ∨ g.s = 1) ∧ (g.t = 0 ∨ g.t = 1) ∧
      0 < 4 * g.b - g.t ^ 2 ∧
      4 * g.b - g.t ^ 2 ≤ 4 * g.c - g.s ^ 2 ∧
      0 ≤ 2 * g.r - g.s * g.t ∧
      2 * (2 * g.r - g.s * g.t) ≤ 4 * g.b - g.t ^ 2 ∧
      (4 * g.b - g.t ^ 2) * (4 * g.c - g.s ^ 2) - (2 * g.r - g.s * g.t) ^ 2 =
        4 * f.discriminant ∧
      TernaryForm.Equiv f g := by
  obtain ⟨f₁, hf₁_a, hf₁_pos, hf₁_disc, heq₁⟩ :=
    exists_a_eq_one_of_discriminant_le_fifteen hf hd
  obtain ⟨f₃, hf₃_a, hf₃_disc, hA₃_pos, hAC₃, hE₃_sq, heq₃, _⟩ :=
    exists_schur_reduced_of_a_pos (by omega : 0 < f₁.a) hf₁_pos
  rw [hf₁_a] at hf₃_a
  rw [hf₃_a] at hA₃_pos hAC₃ hE₃_sq
  simp only [mul_one] at hA₃_pos hAC₃ hE₃_sq
  obtain ⟨g, hg_a, hg_s, hg_t, hg_disc, hg_A, hg_C, hg_E_nn, hg_E_sq, heq_g⟩ :=
    exists_sign_shear_normalized hf₃_a
  have hdet_g : (4 * g.b - g.t ^ 2) * (4 * g.c - g.s ^ 2) - (2 * g.r - g.s * g.t) ^ 2 =
      4 * f.discriminant := by
    have hdg := discriminant_eq_formula g
    rw [hg_disc, hf₃_disc, hf₁_disc, hg_a] at hdg
    linear_combination -4 * hdg
  have hg_EA : 2 * (2 * g.r - g.s * g.t) ≤ 4 * g.b - g.t ^ 2 := by
    have h4 : 4 * (2 * g.r - g.s * g.t) ^ 2 ≤ (4 * g.b - g.t ^ 2) ^ 2 := by
      rw [hg_E_sq, hg_A]; exact hE₃_sq
    nlinarith only [hg_E_nn, hg_A, hA₃_pos, h4]
  exact ⟨g, hg_a, hg_s, hg_t, by rw [hg_A]; exact hA₃_pos, by rw [hg_A, hg_C]; exact hAC₃,
    hg_E_nn, hg_EA, hdet_g, heq₁.trans (heq₃.trans heq_g)⟩

/-- Canonical form `x^2 + 4 y^2 + z^2 + x y = (x^2 + x y + 4 y^2) + z^2` of discriminant `15`. -/
@[expose] def normPlusSqFormFifteen : TernaryForm := ⟨1, 4, 1, 0, 0, 1⟩

/-- Defining formula for `TernaryIntegral.TernaryForm.normPlusSqFormFifteen`. -/
theorem normPlusSqFormFifteen_def : normPlusSqFormFifteen = ⟨1, 4, 1, 0, 0, 1⟩ := rfl

/-- The `x^2` coefficient of `normPlusSqFormFifteen` is `1`. -/
@[simp, grind =] theorem normPlusSqFormFifteen_a : normPlusSqFormFifteen.a = 1 := rfl

/-- The `y^2` coefficient of `normPlusSqFormFifteen` is `4`. -/
@[simp, grind =] theorem normPlusSqFormFifteen_b : normPlusSqFormFifteen.b = 4 := rfl

/-- The `z^2` coefficient of `normPlusSqFormFifteen` is `1`. -/
@[simp, grind =] theorem normPlusSqFormFifteen_c : normPlusSqFormFifteen.c = 1 := rfl

/-- The `y z` coefficient of `normPlusSqFormFifteen` is `0`. -/
@[simp, grind =] theorem normPlusSqFormFifteen_r : normPlusSqFormFifteen.r = 0 := rfl

/-- The `x z` coefficient of `normPlusSqFormFifteen` is `0`. -/
@[simp, grind =] theorem normPlusSqFormFifteen_s : normPlusSqFormFifteen.s = 0 := rfl

/-- The `x y` coefficient of `normPlusSqFormFifteen` is `1`. -/
@[simp, grind =] theorem normPlusSqFormFifteen_t : normPlusSqFormFifteen.t = 1 := rfl

/-- The discriminant of `normPlusSqFormFifteen` is `15`. -/
@[simp, grind =] theorem normPlusSqFormFifteen_discriminant :
    normPlusSqFormFifteen.discriminant = 15 := by
  have hdisc := discriminant_eq_formula normPlusSqFormFifteen
  simp only [normPlusSqFormFifteen_a, normPlusSqFormFifteen_b, normPlusSqFormFifteen_c,
    normPlusSqFormFifteen_r, normPlusSqFormFifteen_s, normPlusSqFormFifteen_t] at hdisc
  linarith

/-- Canonical form `x^2 + y^2 + 5 z^2 + x y = (x^2 + x y + y^2) + 5 z^2` of discriminant `15`. -/
@[expose] def eisensteinFiveFormFifteen : TernaryForm := ⟨1, 1, 5, 0, 0, 1⟩

/-- Defining formula for `TernaryIntegral.TernaryForm.eisensteinFiveFormFifteen`. -/
theorem eisensteinFiveFormFifteen_def : eisensteinFiveFormFifteen = ⟨1, 1, 5, 0, 0, 1⟩ := rfl

/-- The `x^2` coefficient of `eisensteinFiveFormFifteen` is `1`. -/
@[simp, grind =] theorem eisensteinFiveFormFifteen_a : eisensteinFiveFormFifteen.a = 1 := rfl

/-- The `y^2` coefficient of `eisensteinFiveFormFifteen` is `1`. -/
@[simp, grind =] theorem eisensteinFiveFormFifteen_b : eisensteinFiveFormFifteen.b = 1 := rfl

/-- The `z^2` coefficient of `eisensteinFiveFormFifteen` is `5`. -/
@[simp, grind =] theorem eisensteinFiveFormFifteen_c : eisensteinFiveFormFifteen.c = 5 := rfl

/-- The `y z` coefficient of `eisensteinFiveFormFifteen` is `0`. -/
@[simp, grind =] theorem eisensteinFiveFormFifteen_r : eisensteinFiveFormFifteen.r = 0 := rfl

/-- The `x z` coefficient of `eisensteinFiveFormFifteen` is `0`. -/
@[simp, grind =] theorem eisensteinFiveFormFifteen_s : eisensteinFiveFormFifteen.s = 0 := rfl

/-- The `x y` coefficient of `eisensteinFiveFormFifteen` is `1`. -/
@[simp, grind =] theorem eisensteinFiveFormFifteen_t : eisensteinFiveFormFifteen.t = 1 := rfl

/-- The discriminant of `eisensteinFiveFormFifteen` is `15`. -/
@[simp, grind =] theorem eisensteinFiveFormFifteen_discriminant :
    eisensteinFiveFormFifteen.discriminant = 15 := by
  have hdisc := discriminant_eq_formula eisensteinFiveFormFifteen
  simp only [eisensteinFiveFormFifteen_a, eisensteinFiveFormFifteen_b, eisensteinFiveFormFifteen_c,
    eisensteinFiveFormFifteen_r, eisensteinFiveFormFifteen_s, eisensteinFiveFormFifteen_t] at hdisc
  linarith

/-- Canonical form `x^2 + 2 y^2 + y z + 2 z^2` of discriminant `15`. -/
@[expose] def twoTwoOneFormFifteen : TernaryForm := ⟨1, 2, 2, 1, 0, 0⟩

/-- Defining formula for `TernaryIntegral.TernaryForm.twoTwoOneFormFifteen`. -/
theorem twoTwoOneFormFifteen_def : twoTwoOneFormFifteen = ⟨1, 2, 2, 1, 0, 0⟩ := rfl

/-- The `x^2` coefficient of `twoTwoOneFormFifteen` is `1`. -/
@[simp, grind =] theorem twoTwoOneFormFifteen_a : twoTwoOneFormFifteen.a = 1 := rfl

/-- The `y^2` coefficient of `twoTwoOneFormFifteen` is `2`. -/
@[simp, grind =] theorem twoTwoOneFormFifteen_b : twoTwoOneFormFifteen.b = 2 := rfl

/-- The `z^2` coefficient of `twoTwoOneFormFifteen` is `2`. -/
@[simp, grind =] theorem twoTwoOneFormFifteen_c : twoTwoOneFormFifteen.c = 2 := rfl

/-- The `y z` coefficient of `twoTwoOneFormFifteen` is `1`. -/
@[simp, grind =] theorem twoTwoOneFormFifteen_r : twoTwoOneFormFifteen.r = 1 := rfl

/-- The `x z` coefficient of `twoTwoOneFormFifteen` is `0`. -/
@[simp, grind =] theorem twoTwoOneFormFifteen_s : twoTwoOneFormFifteen.s = 0 := rfl

/-- The `x y` coefficient of `twoTwoOneFormFifteen` is `0`. -/
@[simp, grind =] theorem twoTwoOneFormFifteen_t : twoTwoOneFormFifteen.t = 0 := rfl

/-- The discriminant of `twoTwoOneFormFifteen` is `15`. -/
@[simp, grind =] theorem twoTwoOneFormFifteen_discriminant :
    twoTwoOneFormFifteen.discriminant = 15 := by
  have hdisc := discriminant_eq_formula twoTwoOneFormFifteen
  simp only [twoTwoOneFormFifteen_a, twoTwoOneFormFifteen_b, twoTwoOneFormFifteen_c,
    twoTwoOneFormFifteen_r, twoTwoOneFormFifteen_s, twoTwoOneFormFifteen_t] at hdisc
  linarith

/-- Every positive-definite integral ternary quadratic form of discriminant `15` is
`GL_3(ℤ)`-equivalent to one of `normPlusSqFormFifteen`, `eisensteinFiveFormFifteen`, or
`twoTwoOneFormFifteen`. -/
theorem equiv_reduced_fifteen {f : TernaryForm} (hf : f.IsPosDef) (hd : f.discriminant = 15) :
    Equiv f normPlusSqFormFifteen ∨
      Equiv f eisensteinFiveFormFifteen ∨
      Equiv f twoTwoOneFormFifteen := by
  obtain ⟨g, ha, hs, ht, hA_pos, hAC, hE_nn, hEA, hdet, heq_fg⟩ :=
    exists_reduced_of_discriminant_le_fifteen hf (by omega)
  rw [hd] at hdet
  obtain ⟨A, hA⟩ : ∃ A : ℤ, 4 * g.b - g.t ^ 2 = A := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, 4 * g.c - g.s ^ 2 = C := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, 2 * g.r - g.s * g.t = E := ⟨_, rfl⟩
  rw [hA] at hA_pos hAC hEA hdet; rw [hC] at hAC hdet; rw [hE] at hE_nn hEA hdet
  have h3A2 : 3 * A ^ 2 ≤ 240 := by nlinarith only [hA_pos, hAC, hE_nn, hEA, hdet]
  have hA_le : A ≤ 8 := by nlinarith only [h3A2]
  have hA_mod : A % 4 = 0 ∨ A % 4 = 3 := by rcases ht with h | h <;> simp [h] at hA <;> omega
  have hA_cases : A = 3 ∨ A = 4 ∨ A = 7 ∨ A = 8 := by omega
  rcases hA_cases with rfl | rfl | rfl | rfl
  -- Case `A = 3`: yields `eisensteinFiveFormFifteen`.
  · have ht1 : g.t = 1 := by rcases ht with h | h <;> simp [h] at hA <;> omega
    have hb1 : g.b = 1 := by rw [ht1] at hA; omega
    have hE0 : E = 0 := by
      have hE_le : E ≤ 1 := by omega
      interval_cases E <;> omega
    have hC20 : C = 20 := by rw [hE0] at hdet; omega
    have hs0 : g.s = 0 := by rcases hs with h | h <;> simp [h, hC20] at hC <;> omega
    have hr0 : g.r = 0 := by rw [ht1, hs0, hE0] at hE; omega
    have hc5 : g.c = 5 := by rw [hs0, hC20] at hC; omega
    have hg_eq : g = eisensteinFiveFormFifteen := by ext <;> simp [ha, hb1, hc5, hr0, hs0, ht1]
    exact Or.inr (Or.inl (hg_eq ▸ heq_fg))
  -- Case `A = 4`: both `(E, C) = (0, 15)` and `(2, 16)` permute to `normPlusSqFormFifteen`.
  · have ht0 : g.t = 0 := by rcases ht with h | h <;> simp [h] at hA <;> omega
    have hb1 : g.b = 1 := by rw [ht0] at hA; omega
    have hE_cases : E = 0 ∨ E = 2 := by
      have hE_le : E ≤ 2 := by omega
      interval_cases E <;> omega
    rcases hE_cases with rfl | rfl
    · have hr0 : g.r = 0 := by rw [ht0] at hE; omega
      have hC15 : C = 15 := by omega
      have hs1 : g.s = 1 := by rcases hs with h | h <;> simp [h, hC15] at hC <;> omega
      have hc4 : g.c = 4 := by rw [hs1, hC15] at hC; omega
      let U : Matrix (Fin 3) (Fin 3) ℤ :=
        Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
      have hU_det : IsUnit U.det := isUnit_iff_exists_inv.mpr ⟨-1, by
        rw [Matrix.det_fin_three]; simp [U]⟩
      have hU_M : Uᵀ * g.gramMatrix * U = normPlusSqFormFifteen.gramMatrix := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U, Matrix.mul_apply, Fin.sum_univ_three, gramMatrix_apply,
            ha, hb1, hc4, hr0, hs1, ht0]
      exact Or.inl (heq_fg.trans (equiv_iff.mpr ⟨U, hU_det, hU_M⟩))
    · have hr1 : g.r = 1 := by rw [ht0] at hE; omega
      have hC16 : C = 16 := by omega
      have hs0 : g.s = 0 := by rcases hs with h | h <;> simp [h, hC16] at hC <;> omega
      have hc4 : g.c = 4 := by rw [hs0, hC16] at hC; omega
      let U : Matrix (Fin 3) (Fin 3) ℤ :=
        Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
      have hU_det : IsUnit U.det := by
        rw [show U.det = 1 by rw [Matrix.det_fin_three]; simp [U]]; exact isUnit_one
      have hU_M : Uᵀ * g.gramMatrix * U = normPlusSqFormFifteen.gramMatrix := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U, Matrix.mul_apply, Fin.sum_univ_three, gramMatrix_apply,
            ha, hb1, hc4, hr1, hs0, ht0]
      exact Or.inl (heq_fg.trans (equiv_iff.mpr ⟨U, hU_det, hU_M⟩))
  -- Case `A = 7`: impossible since `7 ∤ 60 + E^2` for `0 ≤ E ≤ 3`.
  · have hE_le : E ≤ 3 := by omega
    interval_cases E <;> omega
  -- Case `A = 8`: yields `twoTwoOneFormFifteen`.
  · have ht0 : g.t = 0 := by rcases ht with h | h <;> simp [h] at hA <;> omega
    have hb2 : g.b = 2 := by rw [ht0] at hA; omega
    have hE2 : E = 2 := by
      have hE_le : E ≤ 4 := by omega
      interval_cases E <;> omega
    have hr1 : g.r = 1 := by rw [ht0, hE2] at hE; omega
    have hC8 : C = 8 := by rw [hE2] at hdet; omega
    have hs0 : g.s = 0 := by rcases hs with h | h <;> simp [h, hC8] at hC <;> omega
    have hc2 : g.c = 2 := by rw [hs0, hC8] at hC; omega
    have hg_eq : g = twoTwoOneFormFifteen := by ext <;> simp [ha, hb2, hc2, hr1, hs0, ht0]
    exact Or.inr (Or.inr (hg_eq ▸ heq_fg))

end TernaryForm

end TernaryIntegral

namespace Matrix

/-- For any symmetric $3 \times 3$ integer matrix `M` with `3 ∣ M.det` and adjugate
`A = M.adjugate`, the product `A 1 1 * (w ⬝ᵥ A *ᵥ w)` is congruent to
`(w 0 * A 1 0 + w 1 * A 1 1 + w 2 * A 1 2) ^ 2` modulo `3`. -/
theorem adjugate_one_one_mul_dotProduct_mulVec_adjugate_emod_three
    {M : Matrix (Fin 3) (Fin 3) ℤ} (hM : M.IsSymm) (hdvd : 3 ∣ M.det) (w : Fin 3 → ℤ) :
    (M.adjugate 1 1 * (w ⬝ᵥ M.adjugate *ᵥ w)) % 3 =
      (w 0 * M.adjugate 1 0 + w 1 * M.adjugate 1 1 + w 2 * M.adjugate 1 2) ^ 2 % 3 := by
  have h10 : M 1 0 = M 0 1 := hM.apply 0 1
  have h20 : M 2 0 = M 0 2 := hM.apply 0 2
  have h21 : M 2 1 = M 1 2 := hM.apply 1 2
  have hid : M.adjugate 1 1 * (w ⬝ᵥ M.adjugate *ᵥ w) -
      (w 0 * M.adjugate 1 0 + w 1 * M.adjugate 1 1 + w 2 * M.adjugate 1 2) ^ 2 =
      M.det * (M 2 2 * w 0 ^ 2 + M 0 0 * w 2 ^ 2 - 2 * M 0 2 * w 0 * w 2) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.adjugate_apply,
      Matrix.det_fin_three, Matrix.updateRow_apply, h10, h20, h21]
    ring
  obtain ⟨k, hk⟩ := hdvd; rw [hk] at hid
  have hmod : M.adjugate 1 1 * (w ⬝ᵥ M.adjugate *ᵥ w) =
      (w 0 * M.adjugate 1 0 + w 1 * M.adjugate 1 1 + w 2 * M.adjugate 1 2) ^ 2 +
        3 * (k * (M 2 2 * w 0 ^ 2 + M 0 0 * w 2 ^ 2 - 2 * M 0 2 * w 0 * w 2)) := by linarith
  rw [hmod, Int.add_mul_emod_self_left]

/-- For any symmetric $3 \times 3$ integer matrix `M` with `3 ∣ M.det` and adjugate
`A = M.adjugate`, `(A 1 1 * (w ⬝ᵥ A *ᵥ w)) % 3` lies in `{0, 1}`. -/
theorem adjugate_one_one_mul_dotProduct_mulVec_adjugate_emod_three_mem
    {M : Matrix (Fin 3) (Fin 3) ℤ} (hM : M.IsSymm) (hdvd : 3 ∣ M.det) (w : Fin 3 → ℤ) :
    (M.adjugate 1 1 * (w ⬝ᵥ M.adjugate *ᵥ w)) % 3 = 0 ∨
      (M.adjugate 1 1 * (w ⬝ᵥ M.adjugate *ᵥ w)) % 3 = 1 := by
  rw [adjugate_one_one_mul_dotProduct_mulVec_adjugate_emod_three hM hdvd w]
  set s := w 0 * M.adjugate 1 0 + w 1 * M.adjugate 1 1 + w 2 * M.adjugate 1 2
  rw [sq, Int.mul_emod]
  have h0 : 0 ≤ s % 3 := Int.emod_nonneg s (by decide)
  have h3 : s % 3 < 3 := Int.emod_lt_of_pos s (by decide)
  interval_cases s % 3 <;> simp

end Matrix

namespace TernaryIntegral

namespace TernaryForm

private lemma gramMatrix_adjugate_one_one (f : TernaryForm) :
    f.gramMatrix.adjugate 1 1 = 4 * f.a * f.c - f.s ^ 2 := by
  rw [f.adjugate_gramMatrix]; rfl

private lemma not_equiv_of_adjugate_one_one_emod_three {f g : TernaryForm}
    (hd : f.discriminant = 15) (hf11 : f.gramMatrix.adjugate 1 1 % 3 = 1)
    (hg11 : g.gramMatrix.adjugate 1 1 % 3 = 2) : ¬ Equiv f g := by
  rintro ⟨U, _, hM⟩
  let V := U.adjugate
  have hV : g.gramMatrix.adjugate = V * f.gramMatrix.adjugate * Vᵀ := by
    rw [← hM, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
      ← Matrix.adjugate_transpose, Matrix.mul_assoc]
  let w : Fin 3 → ℤ := fun j ↦ V 1 j
  have h11 : g.gramMatrix.adjugate 1 1 = w ⬝ᵥ f.gramMatrix.adjugate *ᵥ w := by
    rw [congrFun (congrFun hV 1) 1]
    simp only [w, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Fin.sum_univ_three]
    ring
  have hdvd : 3 ∣ f.gramMatrix.det := by rw [f.det_gramMatrix, hd]; exact ⟨10, by norm_num⟩
  have hmem := Matrix.adjugate_one_one_mul_dotProduct_mulVec_adjugate_emod_three_mem
    f.gramMatrix_isSymm hdvd w
  rw [← h11, Int.mul_emod, hf11, hg11] at hmem; norm_num at hmem

/-- Any positive-definite ternary form `f` of discriminant `15` satisfying
`f.gramMatrix.adjugate 1 1 % 3 = 1` is `GL_3(ℤ)`-equivalent to `normPlusSqFormFifteen`. -/
theorem equiv_normPlusSqFormFifteen_of_adjugate_emod_three_eq_one {f : TernaryForm}
    (hf : f.IsPosDef) (hd : f.discriminant = 15) (h11 : f.gramMatrix.adjugate 1 1 % 3 = 1) :
    Equiv f normPlusSqFormFifteen := by
  rcases equiv_reduced_fifteen hf hd with h | h | h
  · exact h
  · exfalso
    have heis : eisensteinFiveFormFifteen.gramMatrix.adjugate 1 1 % 3 = 2 := by
      rw [gramMatrix_adjugate_one_one]; simp
    exact not_equiv_of_adjugate_one_one_emod_three hd h11 heis h
  · exfalso
    have htwo : twoTwoOneFormFifteen.gramMatrix.adjugate 1 1 % 3 = 2 := by
      rw [gramMatrix_adjugate_one_one]; simp
    exact not_equiv_of_adjugate_one_one_emod_three hd h11 htwo h

private lemma exists_two_pow_mul_odd (m : ℕ) (hm : 0 < m) :
    ∃ k u : ℕ, Odd u ∧ m = 2 ^ k * u := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨m', rfl⟩ | hm_odd
    · have hm'_pos : 0 < m' := by omega
      obtain ⟨k, u, hu_odd, hm'⟩ := ih m' (by omega) hm'_pos
      refine ⟨k + 1, u, hu_odd, ?_⟩
      rw [pow_succ', mul_assoc, ← hm']; ring
    · exact ⟨0, m, hm_odd, by simp⟩

private lemma coprime_mul_sub_fifteen {k x : ℕ} (hk : 15 < k * x) (hcop : x.Coprime 15) :
    (k * x - 15).Coprime x := by
  refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ?_)
  have h1 : Nat.gcd (k * x - 15) x ∣ (k * x - 15) + 15 := by
    rw [show (k * x - 15) + 15 = k * x by omega]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) k
  have h15 : Nat.gcd (k * x - 15) x ∣ 15 :=
    (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp h1
  have hd : Nat.gcd (k * x - 15) x ∣ Nat.gcd 15 x :=
    Nat.dvd_gcd h15 (Nat.gcd_dvd_right _ _)
  rwa [hcop.symm.gcd_eq_one] at hd

private lemma jacobiSym_neg_fifteen_odd {u : ℕ} (hu : Odd u) :
    jacobiSym (-15 : ℤ) u = jacobiSym (u : ℤ) 15 := by
  rw [jacobiSym.neg 15 hu, show (15 : ℤ) = ((15 : ℕ) : ℤ) by rfl]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hu) with hu4 | hu4
  · rw [ZMod.χ₄_nat_one_mod_four hu4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 15) hu4]
  · rw [ZMod.χ₄_nat_three_mod_four hu4,
      jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 15 % 4 = 3) hu4]
    simp

private lemma jacobiSym_neg_quot_eq_one {k u m p K₀ : ℕ} (hu_odd : Odd u)
    (hu_cop15 : u.Coprime 15) (hm_eq : m = 2 ^ k * u) (hp8 : p % 8 = 1)
    (hp_15 : p ≡ m [MOD 15]) (hu_dvd : u ∣ p + 15)
    (hK₀_int : (p : ℤ) + 15 = 4 * (m : ℤ) * (K₀ : ℤ)) :
    jacobiSym (-(K₀ : ℤ)) p = 1 := by
  have hp4 : p % 4 = 1 := by omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hmod_p : ((2 * (m : ℤ)) ^ 2 * (-(K₀ : ℤ))) % (p : ℤ) =
      (-((15 : ℤ) * (m : ℤ))) % (p : ℤ) := by
    rw [show (2 * (m : ℤ)) ^ 2 * (-(K₀ : ℤ)) = -((15 : ℤ) * (m : ℤ)) + (p : ℤ) * (-(m : ℤ)) by
      linear_combination (m : ℤ) * hK₀_int, Int.add_mul_emod_self_left]
  have hJ_rhs : jacobiSym (-((15 : ℤ) * (m : ℤ))) p = 1 := by
    rw [jacobiSym.neg _ hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul, jacobiSym.mul_left,
      show (m : ℤ) = ((2 : ℤ) ^ k * (u : ℤ)) by exact_mod_cast hm_eq, jacobiSym.mul_left,
      jacobiSym.pow_left, jacobiSym.at_two hp_odd]
    have hχ8 : ZMod.χ₈ p = 1 := by
      rw [ZMod.χ₈_nat_eq_if_mod_eight]; simp [show p % 2 ≠ 0 by omega, hp8]
    rw [hχ8, one_pow, one_mul, show (15 : ℤ) = ((15 : ℕ) : ℤ) by rfl,
      jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 15) hp4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hu_odd hp4]
    have hp_mod_15 : (p : ℤ) % (15 : ℕ) = (m : ℤ) % (15 : ℕ) := by exact_mod_cast hp_15
    have hp_mod_u : (p : ℤ) % (u : ℕ) = (-15 : ℤ) % (u : ℕ) := by
      obtain ⟨q, hq⟩ := hu_dvd
      have hq_int : (p : ℤ) + 15 = (u : ℤ) * (q : ℤ) := by exact_mod_cast hq
      rw [show (p : ℤ) = -15 + (u : ℤ) * (q : ℤ) by linarith [hq_int],
        Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' hp_mod_15, jacobiSym.mod_left' hp_mod_u,
      jacobiSym_neg_fifteen_odd hu_odd, show (m : ℤ) = (2 : ℤ) ^ k * (u : ℤ) by
        exact_mod_cast hm_eq, jacobiSym.mul_left, jacobiSym.pow_left]
    have hJ2_15 : jacobiSym (2 : ℤ) 15 = 1 := by
      rw [jacobiSym.at_two (by decide : Odd 15), ZMod.χ₈_nat_eq_if_mod_eight]; decide
    rw [hJ2_15, one_pow, one_mul, ← sq, jacobiSym.sq_one]
    rw [Int.gcd_natCast_natCast]; exact hu_cop15.gcd_eq_one
  have hJprod : jacobiSym (2 * (m : ℤ)) p ^ 2 * jacobiSym (-(K₀ : ℤ)) p = 1 := by
    rw [← jacobiSym.pow_left, ← jacobiSym.mul_left, jacobiSym.mod_left' hmod_p, hJ_rhs]
  have hJ_le : jacobiSym (-(K₀ : ℤ)) p ≤ 1 :=
    Int.le_of_dvd zero_lt_one ⟨jacobiSym (2 * (m : ℤ)) p ^ 2, by rw [mul_comm, hJprod]⟩
  nlinarith [sq_nonneg (jacobiSym (2 * (m : ℤ)) p)]

private lemma exists_posDef_ternaryForm_fifteen_of_coprime {m : ℕ}
    (hm1 : 1 < m) (hm_cop : m.Coprime 15) :
    ∃ f : TernaryForm,
      f.IsPosDef ∧ f.discriminant = 15 ∧ f.eval ![0, 0, 1] = (m : ℤ) ∧
        f.gramMatrix.adjugate 1 1 % 3 = 1 := by
  -- Step 1: Factor `m = 2^k * u` and form pairwise-coprime CRT moduli `A₂`, `u`, `15`.
  obtain ⟨k, u, hu_odd, hm_eq⟩ := exists_two_pow_mul_odd m (by omega)
  have hu_pos : 0 < u := hu_odd.pos
  have hu_cop15 : u.Coprime 15 := hm_cop.coprime_dvd_left ⟨2 ^ k, by linarith [hm_eq]⟩
  set A₂ := max 8 (4 * 2 ^ k)
  have hA₂_ge8 : 8 ≤ A₂ := le_max_left 8 _
  have ⟨hA₂_dvd8, hA₂_dvd4k, e, he⟩ : 8 ∣ A₂ ∧ 4 * 2 ^ k ∣ A₂ ∧ ∃ e : ℕ, A₂ = 2 ^ e := by
    dsimp only [A₂]
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨by decide, by decide, 3, by decide⟩
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hpow : 8 ≤ 4 * 2 ^ (k' + 1) := by
        have : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by decide)
        rw [pow_succ]; nlinarith
      rw [max_eq_right hpow]
      exact ⟨⟨2 ^ k', by rw [pow_succ]; ring⟩, dvd_rfl, k' + 3, by rw [pow_add]; ring⟩
  have hcop_A₂_u : A₂.Coprime u := by
    rw [he]; exact (Nat.coprime_two_left.mpr hu_odd).pow_left e
  have hcop_A₂_15 : A₂.Coprime 15 := by
    rw [he]; exact (by decide : Nat.Coprime 2 15).pow_left e
  have hcop_A₂u_15 : (A₂ * u).Coprime 15 := hcop_A₂_15.mul_left hu_cop15
  obtain ⟨r₁, hr₁_A₂, hr₁_u⟩ := Nat.chineseRemainder hcop_A₂_u (2 * A₂ - 15) (16 * u - 15)
  obtain ⟨r, hr_A₂u, hr_15⟩ := Nat.chineseRemainder hcop_A₂u_15 r₁ m
  have hr_A₂ : r ≡ 2 * A₂ - 15 [MOD A₂] := (Nat.ModEq.of_mul_right u hr_A₂u).trans hr₁_A₂
  have hr_u : r ≡ 16 * u - 15 [MOD u] := (Nat.ModEq.of_mul_left A₂ hr_A₂u).trans hr₁_u
  have hcop_r : r.Coprime (A₂ * u * 15) := by
    refine ((Nat.Coprime.mul_right ?_ ?_)).mul_right ?_
    · rw [Nat.coprime_iff_gcd_eq_one, hr_A₂.gcd_eq]
      exact (coprime_mul_sub_fifteen (by omega) hcop_A₂_15).gcd_eq_one
    · rw [Nat.coprime_iff_gcd_eq_one, hr_u.gcd_eq]
      exact (coprime_mul_sub_fifteen (by omega) hu_cop15).gcd_eq_one
    · rw [Nat.coprime_iff_gcd_eq_one, hr_15.gcd_eq]; exact hm_cop.gcd_eq_one
  -- Step 2: Select a Dirichlet prime `p > m` with `4m ∣ p + 15` and `p ≡ m (mod 15)`.
  obtain ⟨p, _, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq m
    (mul_ne_zero (mul_ne_zero (by omega) hu_pos.ne') (by decide)) hcop_r
  have hp_A₂u : p ≡ r [MOD A₂ * u] := Nat.ModEq.of_mul_right 15 hp_mod
  have hp_A₂ : p ≡ 2 * A₂ - 15 [MOD A₂] := (Nat.ModEq.of_mul_right u hp_A₂u).trans hr_A₂
  have hp_u : p ≡ 16 * u - 15 [MOD u] := (Nat.ModEq.of_mul_left A₂ hp_A₂u).trans hr_u
  have hp_15 : p ≡ m [MOD 15] := (Nat.ModEq.of_mul_left (A₂ * u) hp_mod).trans hr_15
  have hA₂_dvd : A₂ ∣ p + 15 := Nat.dvd_of_mod_eq_zero <| by
    rw [Nat.add_mod, hp_A₂, ← Nat.add_mod, show (2 * A₂ - 15) + 15 = 2 * A₂ by omega,
      Nat.mul_mod_left]
  have hu_dvd : u ∣ p + 15 := Nat.dvd_of_mod_eq_zero <| by
    rw [Nat.add_mod, hp_u, ← Nat.add_mod, show (16 * u - 15) + 15 = 16 * u by omega,
      Nat.mul_mod_left]
  have hp8 : p % 8 = 1 := by have h8 := dvd_trans hA₂_dvd8 hA₂_dvd; omega
  have h4m_dvd : 4 * m ∣ p + 15 := by
    have h4k_dvd : 4 * 2 ^ k ∣ p + 15 := dvd_trans hA₂_dvd4k hA₂_dvd
    have hcop_4k_u : (4 * 2 ^ k).Coprime u :=
      ((Nat.coprime_two_left.mpr hu_odd).pow_left 2).mul_left
        ((Nat.coprime_two_left.mpr hu_odd).pow_left k)
    rw [hm_eq, ← mul_assoc]; exact hcop_4k_u.mul_dvd_of_dvd_of_dvd h4k_dvd hu_dvd
  obtain ⟨K₀, hK₀⟩ := h4m_dvd
  have hK₀_pos : 0 < K₀ := by
    rcases eq_or_ne K₀ 0 with rfl | h0 <;> [omega; exact Nat.pos_of_ne_zero h0]
  have hK₀_int : (p : ℤ) + 15 = 4 * (m : ℤ) * (K₀ : ℤ) := by exact_mod_cast hK₀
  -- Step 3: Solve `t₀^2 ≡ -K₀ (mod p)` via quadratic reciprocity.
  have hJ_negK : jacobiSym (-(K₀ : ℤ)) p = 1 :=
    jacobiSym_neg_quot_eq_one hu_odd hu_cop15 hm_eq hp8 hp_15 hu_dvd hK₀_int
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨r_sq, hr_sq⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ_negK
  obtain ⟨b, hb⟩ : (p : ℤ) ∣ (r_sq.val : ℤ) ^ 2 + (K₀ : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr_sq]; simp
  set t₀ : ℤ := (r_sq.val : ℤ)
  have hpb : (p : ℤ) * b - t₀ ^ 2 = (K₀ : ℤ) := by linarith
  -- Step 4: Construct the bordered form `⟨p, b, m, 1, 0, 2 * t₀⟩` and verify its invariants.
  let f : TernaryForm := ⟨(p : ℤ), b, (m : ℤ), 1, 0, 2 * t₀⟩
  have hf_disc : f.discriminant = 15 := by
    have hdf := discriminant_eq_formula f; dsimp only [f] at hdf
    linear_combination hdf + 4 * (m : ℤ) * hpb - hK₀_int
  have hf_pos : f.IsPosDef := by
    rw [isPosDef_iff_sylvester]
    refine ⟨by change 0 < (p : ℤ); exact_mod_cast hp_prime.pos, ?_, by rw [hf_disc]; decide⟩
    change 0 < 4 * (p : ℤ) * b - (2 * t₀) ^ 2
    have hK₀_int_pos : (0 : ℤ) < (K₀ : ℤ) := by exact_mod_cast hK₀_pos
    linarith [hpb, hK₀_int_pos,
      show 4 * (p : ℤ) * b - (2 * t₀) ^ 2 = 4 * ((p : ℤ) * b - t₀ ^ 2) by ring]
  have hf11 : f.gramMatrix.adjugate 1 1 % 3 = 1 := by
    rw [gramMatrix_adjugate_one_one]
    have hpm3 : (p : ℤ) % 3 = (m : ℤ) % 3 := by
      exact_mod_cast (show p % 3 = m % 3 by
        rw [← Nat.mod_mod_of_dvd p (by decide : 3 ∣ 15), hp_15,
          Nat.mod_mod_of_dvd m (by decide : 3 ∣ 15)])
    have hm3_ne : (m : ℤ) % 3 ≠ 0 := by
      have : ¬ 3 ∣ m := fun h ↦ by
        have : 3 ∣ m.gcd 15 := Nat.dvd_gcd h (by decide)
        rw [hm_cop.gcd_eq_one] at this; omega
      omega
    rw [show (4 * f.a * f.c - f.s ^ 2) % 3 = (4 * (p : ℤ) * (m : ℤ)) % 3 by simp [f],
      Int.mul_emod, Int.mul_emod (4 : ℤ) (p : ℤ), hpm3]
    have hm0 : 0 ≤ (m : ℤ) % 3 := Int.emod_nonneg _ (by decide)
    have hm3 : (m : ℤ) % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
    interval_cases (m : ℤ) % 3 <;> simp_all
  exact ⟨f, hf_pos, hf_disc, by simp [f, eval_apply], hf11⟩

/-- Every positive natural number $m$ coprime to $15$ is representable by
$x^2 + x y + 4 y^2 + z^2 = m$ over $\mathbb{Z}$. -/
theorem exists_sum_sq_add_mul_add_four_mul_sq_add_sq_of_coprime {m : ℕ}
    (hm_pos : 0 < m) (hm_cop : m.Coprime 15) :
    ∃ x y z : ℤ, x ^ 2 + x * y + 4 * y ^ 2 + z ^ 2 = (m : ℤ) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · exact ⟨1, 0, 0, by norm_num⟩
  · obtain ⟨f, hf_pos, hf_disc, hf_eval, hf11⟩ :=
      exists_posDef_ternaryForm_fifteen_of_coprime (by omega) hm_cop
    have heq : Equiv f normPlusSqFormFifteen :=
      equiv_normPlusSqFormFifteen_of_adjugate_emod_three_eq_one hf_pos hf_disc hf11
    obtain ⟨U, _, hM⟩ := heq.symm
    let v : Fin 3 → ℤ := U *ᵥ ![0, 0, 1]
    have hev : normPlusSqFormFifteen.eval v = f.eval ![0, 0, 1] := by
      apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
      rw [normPlusSqFormFifteen.two_mul_eval, f.two_mul_eval, ← hM,
        Matrix.dotProduct_congr_transpose_mul_mul]
    rw [hf_eval] at hev
    refine ⟨v 0, v 1, v 2, ?_⟩
    have hv_eval : normPlusSqFormFifteen.eval v = v 0 ^ 2 + v 0 * v 1 + 4 * v 1 ^ 2 + v 2 ^ 2 := by
      simp only [eval_apply, normPlusSqFormFifteen_a, normPlusSqFormFifteen_b,
        normPlusSqFormFifteen_c, normPlusSqFormFifteen_r, normPlusSqFormFifteen_s,
        normPlusSqFormFifteen_t]
      ring
    linarith

end TernaryForm

end TernaryIntegral

namespace Nat

private lemma exists_sum_three_quadNormFifteen_half_le_twelve {n : ℕ} (hn : n ≤ 12) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℤ,
      2 ∣ a₁ ∧ 2 ∣ a₂ ∧ 2 ∣ a₃ ∧
      (a₁ ^ 2 + a₁ * b₁ + 4 * b₁ ^ 2) +
        (a₂ ^ 2 + a₂ * b₂ + 4 * b₂ ^ 2) +
        (a₃ ^ 2 + a₃ * b₃ + 4 * b₃ ^ 2) = 4 * (n : ℤ) + 6 := by
  interval_cases n
  · exact ⟨2, -1, 0, 0, 0, 0, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1, 0, 0, 0, 0, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, -1, 2, 0, 2, 0, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, -1, 2, -1, 2, -1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, -1, 2, 1, 2, -1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1, 2, 1, 2, -1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1, 2, 1, 2, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, -1, 0, 0, 0, 0, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, -1, 2, 0, 0, 0, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, -1, 2, 0, 2, 0, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, -1, 2, -1, 2, -1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, -1, 2, 1, 2, -1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, -3, 0, 0, 0, 0, by decide, by decide, by decide, by norm_num⟩

private lemma exists_shift_coprime_fifteen {n : ℕ} (hn : 13 ≤ n) :
    ∃ a₁ b₁ : ℤ, ∃ c : ℕ, c ≤ 12 ∧ 2 ∣ a₁ ∧
      a₁ ^ 2 + a₁ * b₁ + 4 * b₁ ^ 2 = 4 * (c : ℤ) + 6 ∧ (n - c).Coprime 15 := by
  have hcop_p (q : ℕ) (hq : q.Prime) (m : ℕ) : m.Coprime q ↔ m % q ≠ 0 := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  have hcop_iff (m : ℕ) : m.Coprime 15 ↔ m % 3 ≠ 0 ∧ m % 5 ≠ 0 := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.coprime_mul_iff_right,
      hcop_p 3 (by decide) m, hcop_p 5 (by decide) m]
  have h3lt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hn3 : n % 3
  · by_cases hn5 : n % 5 = 1
    · exact ⟨6, -1, 7, by decide, by decide, by norm_num, (hcop_iff _).mpr ⟨by omega, by omega⟩⟩
    · exact ⟨2, 1, 1, by decide, by decide, by norm_num, (hcop_iff _).mpr ⟨by omega, by omega⟩⟩
  · by_cases hn5 : n % 5 = 0
    · exact ⟨6, -3, 12, by decide, by decide, by norm_num, (hcop_iff _).mpr ⟨by omega, by omega⟩⟩
    · exact ⟨2, -1, 0, by decide, by decide, by norm_num, (hcop_iff _).mpr ⟨by omega, by omega⟩⟩
  · by_cases hn5 : n % 5 = 0
    · exact ⟨2, 1, 1, by decide, by decide, by norm_num, (hcop_iff _).mpr ⟨by omega, by omega⟩⟩
    · exact ⟨2, -1, 0, by decide, by decide, by norm_num, (hcop_iff _).mpr ⟨by omega, by omega⟩⟩

/-- For every odd natural number $r \ge 3$, $2r$ is a sum of three values of
$a^2 + a b + 4 b^2$ with even first coordinates $2 \mid a_i$. -/
theorem exists_sum_three_quadNormFifteen_half {r : ℕ} (hr_odd : r % 2 = 1) (hr_ge : 3 ≤ r) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℤ,
      2 ∣ a₁ ∧ 2 ∣ a₂ ∧ 2 ∣ a₃ ∧
      (a₁ ^ 2 + a₁ * b₁ + 4 * b₁ ^ 2) +
        (a₂ ^ 2 + a₂ * b₂ + 4 * b₂ ^ 2) +
        (a₃ ^ 2 + a₃ * b₃ + 4 * b₃ ^ 2) = 2 * (r : ℤ) := by
  set n := (r - 3) / 2
  have hr_eq : (r : ℤ) = 2 * (n : ℤ) + 3 := by dsimp only [n]; omega
  rw [hr_eq, show 2 * (2 * (n : ℤ) + 3) = 4 * (n : ℤ) + 6 by ring]
  by_cases hn12 : n ≤ 12
  · exact exists_sum_three_quadNormFifteen_half_le_twelve hn12
  · have hn13 : 13 ≤ n := by omega
    obtain ⟨a₁, b₁, c, hc12, ha₁, hN₁, hcop⟩ := exists_shift_coprime_fifteen hn13
    have hm_pos : 0 < n - c := by omega
    obtain ⟨x, y, z, hxyz⟩ :=
      TernaryIntegral.TernaryForm.exists_sum_sq_add_mul_add_four_mul_sq_add_sq_of_coprime
        hm_pos hcop
    refine ⟨a₁, b₁, 2 * x, 2 * y, 2 * z, 0, ha₁, ⟨x, rfl⟩, ⟨z, rfl⟩, ?_⟩
    have hsub : ((n - c : ℕ) : ℤ) = (n : ℤ) - (c : ℤ) := by omega
    rw [hsub] at hxyz
    linarith [hN₁, hxyz, show ((2 * x) ^ 2 + (2 * x) * (2 * y) + 4 * (2 * y) ^ 2) +
      ((2 * z) ^ 2 + (2 * z) * 0 + 4 * 0 ^ 2) = 4 * (x ^ 2 + x * y + 4 * y ^ 2 + z ^ 2) by ring]

end Nat
