module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.Algebra.Field.ZMod

/-!
# Three-Row Root-of-Unity Determinants with Coprime Orders

This module develops the $3 \times 3$ unit-row Vandermonde-type determinant
`rootsOfUnity.threeRowDet` and its cofactor vector `rootsOfUnity.threeRowCofactor`, classifies when
`rootsOfUnity.threeRowDet` vanishes on triples of roots of unity of pairwise coprime positive orders
over arbitrary characteristic-zero integral domains (following W. Liu, *Comm. Pure Appl. Math.* 77
(2024), 1126–1146, Lemma 3.5), and derives complex exponential and cofactor hyperplane corollaries
together with non-vacuity and hypothesis-sharpness witnesses:

1. **Three-row unit determinant and cofactor algebra**: over any commutative ring $R$,
   `rootsOfUnity.threeRowDet` evaluates $\det \begin{psmallmatrix} 1 & 1 & 1 \\ a_0 & a_1 & a_2 \\
   b_0 & b_1 & b_2 \end{psmallmatrix} = (a_1 - a_0)(b_2 - b_0) - (a_2 - a_0)(b_1 - b_0)$
   (`rootsOfUnity.threeRowDet_eq`), satisfies skew-symmetry (`rootsOfUnity.threeRowDet_swap`) and
   vanishes in all six degenerate row/column configurations
   (`rootsOfUnity.threeRowDet_eq_zero_of_cases`). Its cofactor vector
   `rootsOfUnity.threeRowCofactor` annihilates $(1, 1, 1)$ and $a$
   (`rootsOfUnity.sum_threeRowCofactor`, `rootsOfUnity.sum_mul_threeRowCofactor`) and pairs with $b$
   to `-rootsOfUnity.threeRowDet a b` (`rootsOfUnity.sum_mul_threeRowCofactor_eq_neg_threeRowDet`).
2. **Classification over $\mathbb{C}$ and characteristic-zero integral domains**: coprime torsion
   triviality in any monoid (`rootsOfUnity.eq_one_of_pow_eq_one_of_coprime`), unit-circle
   conjugation $z \overline{z} = 1$, and quadratic Vandermonde elimination classify vanishing
   determinants over $\mathbb{C}$ (`rootsOfUnity.threeRowDet_eq_zero_iff_complex`), and cyclotomic
   divisibility in $\mathbb{Z}[X]$ transfers the six-case classification to every
   characteristic-zero integral domain (`rootsOfUnity.threeRowDet_eq_zero_iff`,
   `rootsOfUnity.det_threeRow_eq_zero_iff`).
3. **Complex exponential specialization, cofactor hyperplanes, and sharpness**: residue
   classifications for $\exp(2 \pi i l_j / q_j)$ (`rootsOfUnity.threeRowDet_exp_eq_zero_iff`,
   `rootsOfUnity.det_threeRow_exp_eq_zero_iff`, `rootsOfUnity.threeRowDet_exp_fin_eq_zero_iff`),
   cofactor hyperplane separation when two entries of $a$ differ from $1$
   (`rootsOfUnity.sum_mul_threeRowCofactor_ne_zero`,
   `rootsOfUnity.sum_exp_mul_threeRowCofactor_ne_zero`), non-vacuity at $q = (2, 3, 5)$ over
   $\mathbb{C}$ (`rootsOfUnity.exists_threeRowDet_ne_zero_two_three_five_complex`), failure without
   pairwise coprimality at $q = (2, 4, 6)$ over $\mathbb{C}$
   (`rootsOfUnity.exists_threeRowDet_eq_zero_noncoprime_complex`), and failure in positive
   characteristic over $\mathbb{Z} / 31 \mathbb{Z}$ at $q = (2, 3, 5)$
   (`rootsOfUnity.exists_threeRowDet_eq_zero_zmod_thirtyOne`).

## Main declarations

- `rootsOfUnity.threeRowDet`, `rootsOfUnity.threeRowDet_def`, `rootsOfUnity.threeRowDet_eq`,
  `rootsOfUnity.threeRowDet_swap`, `rootsOfUnity.threeRowDet_self`,
  `rootsOfUnity.threeRowDet_eq_zero_of_col_eq`,
  `rootsOfUnity.threeRowDet_eq_zero_of_forall_left_eq_one`,
  `rootsOfUnity.threeRowDet_eq_zero_of_forall_right_eq_one`,
  `rootsOfUnity.threeRowDet_eq_zero_of_eq`,
  `rootsOfUnity.threeRowDet_eq_zero_of_zero_one_eq_one`,
  `rootsOfUnity.threeRowDet_eq_zero_of_zero_two_eq_one`,
  `rootsOfUnity.threeRowDet_eq_zero_of_one_two_eq_one`,
  `rootsOfUnity.threeRowDet_eq_zero_of_cases`: three-row unit determinant and degenerate cases.
- `rootsOfUnity.threeRowCofactor`, `rootsOfUnity.threeRowCofactor_def`,
  `rootsOfUnity.threeRowCofactor_zero`, `rootsOfUnity.threeRowCofactor_one`,
  `rootsOfUnity.threeRowCofactor_two`, `rootsOfUnity.sum_threeRowCofactor`,
  `rootsOfUnity.sum_mul_threeRowCofactor`,
  `rootsOfUnity.sum_mul_threeRowCofactor_eq_neg_threeRowDet`,
  `rootsOfUnity.sum_mul_threeRowCofactor_eq_threeRowDet_swap`,
  `rootsOfUnity.sum_mul_threeRowCofactor_eq_zero_iff`: cofactor vector and orthogonality identities.
- `rootsOfUnity.eq_one_of_pow_eq_one_of_coprime`,
  `rootsOfUnity.threeRowDet_eq_zero_iff_complex`,
  `rootsOfUnity.threeRowDet_eq_zero_iff`,
  `rootsOfUnity.det_threeRow_eq_zero_iff`: coprime torsion triviality and the characteristic-zero
  six-case determinant vanishing theorem.
- `rootsOfUnity.threeRowDet_exp_eq_zero_iff`, `rootsOfUnity.det_threeRow_exp_eq_zero_iff`,
  `rootsOfUnity.threeRowDet_exp_fin_eq_zero_iff`,
  `rootsOfUnity.threeRowCofactor_eq_zero_iff`,
  `rootsOfUnity.threeRowCofactor_two_ne_zero`, `rootsOfUnity.threeRowCofactor_ne_zero`,
  `rootsOfUnity.exists_sum_eq_zero_forall_sum_mul_ne_zero`,
  `rootsOfUnity.exists_sum_eq_zero_forall_sum_exp_mul_ne_zero`,
  `rootsOfUnity.threeRowDet_ne_zero_of_ne_one_pair`,
  `rootsOfUnity.sum_mul_threeRowCofactor_ne_zero_of_ne_one_pair`,
  `rootsOfUnity.sum_mul_threeRowCofactor_ne_zero`,
  `rootsOfUnity.sum_exp_mul_threeRowCofactor_ne_zero`: complex exponential residue classification
  and cofactor hyperplane nonvanishing corollaries.
- `rootsOfUnity.exists_threeRowDet_ne_zero_two_three_five_complex`,
  `rootsOfUnity.exists_threeRowDet_eq_zero_noncoprime_complex`,
  `rootsOfUnity.exists_threeRowDet_eq_zero_zmod_thirtyOne`: non-vacuity and sharpness witnesses.

## References

* Jifeng Chu, Kang Lyu, Chuan-Fu Yang, *Weak separability and partial Fermi isospectrality of
  discrete periodic Schrödinger operators*, arXiv:2511.03940 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Polynomial

namespace rootsOfUnity

section CommRingBasic

variable {R : Type*} [CommRing R]

/-- The $3 \times 3$ unit-row determinant $\det \begin{psmallmatrix} 1 & 1 & 1 \\ a_0 & a_1 & a_2 \\
b_0 & b_1 & b_2 \end{psmallmatrix}$ attached to two triples $a, b : \mathrm{Fin}\,3 \to R$ over a
commutative ring $R$. -/
def threeRowDet (a b : Fin 3 → R) : R :=
  Matrix.det (Matrix.of ![![1, 1, 1], a, b])

/-- Explicit matrix-determinant definition of `rootsOfUnity.threeRowDet`. -/
lemma threeRowDet_def (a b : Fin 3 → R) :
    threeRowDet a b = Matrix.det (Matrix.of ![![1, 1, 1], a, b]) :=
  rfl

/-- Bilinear difference expansion of `rootsOfUnity.threeRowDet`. -/
@[simp, grind =]
theorem threeRowDet_eq (a b : Fin 3 → R) :
    threeRowDet a b = (a 1 - a 0) * (b 2 - b 0) - (a 2 - a 0) * (b 1 - b 0) := by
  rw [threeRowDet_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Swapping the two variable rows negates `rootsOfUnity.threeRowDet`. -/
theorem threeRowDet_swap (a b : Fin 3 → R) : threeRowDet b a = -threeRowDet a b := by
  rw [threeRowDet_eq, threeRowDet_eq]
  ring

/-- When the two variable rows coincide, `rootsOfUnity.threeRowDet` vanishes. -/
theorem threeRowDet_self (a : Fin 3 → R) : threeRowDet a a = 0 := by
  rw [threeRowDet_eq]
  ring

/-- If two distinct columns of `a` and `b` agree, `rootsOfUnity.threeRowDet` vanishes. -/
theorem threeRowDet_eq_zero_of_col_eq {a b : Fin 3 → R} {i j : Fin 3} (hij : i ≠ j)
    (ha : a i = a j) (hb : b i = b j) : threeRowDet a b = 0 := by
  rw [threeRowDet_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij ha hb <;>
    rw [ha, hb] <;> ring

/-- Degenerate case (i): if every entry of `a` equals `1`, `rootsOfUnity.threeRowDet` vanishes. -/
theorem threeRowDet_eq_zero_of_forall_left_eq_one {a b : Fin 3 → R} (ha : ∀ j, a j = 1) :
    threeRowDet a b = 0 := by
  rw [threeRowDet_eq, ha 0, ha 1, ha 2]
  ring

/-- Degenerate case (ii): if every entry of `b` equals `1`, `rootsOfUnity.threeRowDet` vanishes. -/
theorem threeRowDet_eq_zero_of_forall_right_eq_one {a b : Fin 3 → R} (hb : ∀ j, b j = 1) :
    threeRowDet a b = 0 := by
  rw [threeRowDet_eq, hb 0, hb 1, hb 2]
  ring

/-- Degenerate case (iii): if `a = b`, `rootsOfUnity.threeRowDet` vanishes. -/
theorem threeRowDet_eq_zero_of_eq {a b : Fin 3 → R} (hab : a = b) :
    threeRowDet a b = 0 :=
  hab ▸ threeRowDet_self a

/-- Degenerate case (iv): if columns `0` and `1` both equal `1`, `rootsOfUnity.threeRowDet`
vanishes. -/
theorem threeRowDet_eq_zero_of_zero_one_eq_one {a b : Fin 3 → R}
    (h : a 0 = 1 ∧ b 0 = 1 ∧ a 1 = 1 ∧ b 1 = 1) : threeRowDet a b = 0 :=
  threeRowDet_eq_zero_of_col_eq (by decide : (0 : Fin 3) ≠ 1) (h.1.trans h.2.2.1.symm)
    (h.2.1.trans h.2.2.2.symm)

/-- Degenerate case (v): if columns `0` and `2` both equal `1`, `rootsOfUnity.threeRowDet`
vanishes. -/
theorem threeRowDet_eq_zero_of_zero_two_eq_one {a b : Fin 3 → R}
    (h : a 0 = 1 ∧ b 0 = 1 ∧ a 2 = 1 ∧ b 2 = 1) : threeRowDet a b = 0 :=
  threeRowDet_eq_zero_of_col_eq (by decide : (0 : Fin 3) ≠ 2) (h.1.trans h.2.2.1.symm)
    (h.2.1.trans h.2.2.2.symm)

/-- Degenerate case (vi): if columns `1` and `2` both equal `1`, `rootsOfUnity.threeRowDet`
vanishes. -/
theorem threeRowDet_eq_zero_of_one_two_eq_one {a b : Fin 3 → R}
    (h : a 1 = 1 ∧ b 1 = 1 ∧ a 2 = 1 ∧ b 2 = 1) : threeRowDet a b = 0 :=
  threeRowDet_eq_zero_of_col_eq (by decide : (1 : Fin 3) ≠ 2) (h.1.trans h.2.2.1.symm)
    (h.2.1.trans h.2.2.2.symm)

/-- Over any commutative ring, `rootsOfUnity.threeRowDet` vanishes whenever any of the six
degenerate row or column conditions holds. -/
theorem threeRowDet_eq_zero_of_cases {a b : Fin 3 → R}
    (h : (∀ j, a j = 1) ∨ (∀ j, b j = 1) ∨ a = b ∨
      (a 0 = 1 ∧ b 0 = 1 ∧ a 1 = 1 ∧ b 1 = 1) ∨
      (a 0 = 1 ∧ b 0 = 1 ∧ a 2 = 1 ∧ b 2 = 1) ∨
      (a 1 = 1 ∧ b 1 = 1 ∧ a 2 = 1 ∧ b 2 = 1)) :
    threeRowDet a b = 0 := by
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · exact threeRowDet_eq_zero_of_forall_left_eq_one h1
  · exact threeRowDet_eq_zero_of_forall_right_eq_one h2
  · exact threeRowDet_eq_zero_of_eq h3
  · exact threeRowDet_eq_zero_of_zero_one_eq_one h4
  · exact threeRowDet_eq_zero_of_zero_two_eq_one h5
  · exact threeRowDet_eq_zero_of_one_two_eq_one h6

/-- The cofactor vector $(a_1 - a_2, a_2 - a_0, a_0 - a_1)$ orthogonal to $(1, 1, 1)$ and $a$. -/
def threeRowCofactor (a : Fin 3 → R) : Fin 3 → R :=
  ![a 1 - a 2, a 2 - a 0, a 0 - a 1]

/-- Explicit tuple definition of `rootsOfUnity.threeRowCofactor`. -/
lemma threeRowCofactor_def (a : Fin 3 → R) :
    threeRowCofactor a = ![a 1 - a 2, a 2 - a 0, a 0 - a 1] :=
  rfl

/-- Zeroth coordinate of `rootsOfUnity.threeRowCofactor`. -/
@[simp, grind =]
theorem threeRowCofactor_zero (a : Fin 3 → R) : threeRowCofactor a 0 = a 1 - a 2 :=
  rfl

/-- First coordinate of `rootsOfUnity.threeRowCofactor`. -/
@[simp, grind =]
theorem threeRowCofactor_one (a : Fin 3 → R) : threeRowCofactor a 1 = a 2 - a 0 :=
  rfl

/-- Second coordinate of `rootsOfUnity.threeRowCofactor`. -/
@[simp, grind =]
theorem threeRowCofactor_two (a : Fin 3 → R) : threeRowCofactor a 2 = a 0 - a 1 :=
  rfl

/-- The coordinates of `rootsOfUnity.threeRowCofactor` sum to zero. -/
@[simp]
theorem sum_threeRowCofactor (a : Fin 3 → R) : ∑ j, threeRowCofactor a j = 0 := by
  rw [Fin.sum_univ_three, threeRowCofactor_zero, threeRowCofactor_one, threeRowCofactor_two]
  ring

/-- `rootsOfUnity.threeRowCofactor` is orthogonal to `a` under the standard bilinear pairing. -/
@[simp]
theorem sum_mul_threeRowCofactor (a : Fin 3 → R) : ∑ j, a j * threeRowCofactor a j = 0 := by
  rw [Fin.sum_univ_three, threeRowCofactor_zero, threeRowCofactor_one, threeRowCofactor_two]
  ring

/-- Pairing any triple `b` with `rootsOfUnity.threeRowCofactor a` yields `-threeRowDet a b`. -/
theorem sum_mul_threeRowCofactor_eq_neg_threeRowDet (a b : Fin 3 → R) :
    ∑ j, b j * threeRowCofactor a j = -threeRowDet a b := by
  rw [Fin.sum_univ_three, threeRowCofactor_zero, threeRowCofactor_one, threeRowCofactor_two,
    threeRowDet_eq]
  ring

/-- Pairing `b` with `rootsOfUnity.threeRowCofactor a` equals the swapped determinant
`threeRowDet b a`. -/
theorem sum_mul_threeRowCofactor_eq_threeRowDet_swap (a b : Fin 3 → R) :
    ∑ j, b j * threeRowCofactor a j = threeRowDet b a := by
  rw [sum_mul_threeRowCofactor_eq_neg_threeRowDet, threeRowDet_swap, neg_neg]

/-- Pairing `b` with `rootsOfUnity.threeRowCofactor a` vanishes if and only if
`threeRowDet a b = 0`. -/
theorem sum_mul_threeRowCofactor_eq_zero_iff (a b : Fin 3 → R) :
    ∑ j, b j * threeRowCofactor a j = 0 ↔ threeRowDet a b = 0 := by
  rw [sum_mul_threeRowCofactor_eq_neg_threeRowDet, neg_eq_zero]

end CommRingBasic

section MonoidCoprime

/-- In any monoid, an element whose $m$-th and $n$-th powers both equal $1$ for coprime $m, n \in
\mathbb{N}$ must equal $1$. -/
theorem eq_one_of_pow_eq_one_of_coprime {M : Type*} [Monoid M] {x : M} {m n : ℕ}
    (hm : x ^ m = 1) (hn : x ^ n = 1) (hcop : Nat.Coprime m n) : x = 1 :=
  orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)

end MonoidCoprime

section CoprimeDeterminantClassification

private abbrev ThreeRowDegenerate {R : Type*} [One R] (a b : Fin 3 → R) : Prop :=
  (∀ j, a j = 1) ∨ (∀ j, b j = 1) ∨ a = b ∨
    (a 0 = 1 ∧ b 0 = 1 ∧ a 1 = 1 ∧ b 1 = 1) ∨
    (a 0 = 1 ∧ b 0 = 1 ∧ a 2 = 1 ∧ b 2 = 1) ∨
    (a 1 = 1 ∧ b 1 = 1 ∧ a 2 = 1 ∧ b 2 = 1)

private lemma eq_one_or_zero_one_eq_one_of_col_eq {R : Type*} [CommRing R] [IsDomain R]
    {q : Fin 3 → ℕ} (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {a b : Fin 3 → R} (ha : ∀ j, a j ^ q j = 1) (hb : ∀ j, b j ^ q j = 1)
    (hdet : threeRowDet a b = 0) (ha01 : a 0 = a 1) :
    (∀ j, a j = 1) ∨ (a 0 = 1 ∧ b 0 = 1 ∧ a 1 = 1 ∧ b 1 = 1) := by
  have hcop01 : Nat.Coprime (q 0) (q 1) := hq_coprime (by decide : (0 : Fin 3) ≠ 1)
  have ha0 : a 0 = 1 := eq_one_of_pow_eq_one_of_coprime (ha 0) (ha01 ▸ ha 1) hcop01
  have ha1 : a 1 = 1 := ha01.symm.trans ha0
  rw [threeRowDet_eq, ha0, ha1, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
  rcases hdet with ha2 | hb10
  · left
    intro j
    fin_cases j
    · exact ha0
    · exact ha1
    · exact sub_eq_zero.mp ha2
  · right
    have hb01 : b 0 = b 1 := (sub_eq_zero.mp hb10).symm
    have hb0 : b 0 = 1 := eq_one_of_pow_eq_one_of_coprime (hb 0) (hb01 ▸ hb 1) hcop01
    exact ⟨ha0, hb0, ha1, hb01.symm.trans hb0⟩

private lemma mul_star_self_eq_one_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    z * star z = 1 := by
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hn.ne'
  rw [Complex.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]

private lemma threeRowDegenerate_of_pairwise_ne_complex {q : Fin 3 → ℕ}
    (hq_pos : ∀ j, 0 < q j) (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {a b : Fin 3 → ℂ} (ha : ∀ j, a j ^ q j = 1) (hb : ∀ j, b j ^ q j = 1)
    (hdet : threeRowDet a b = 0) (ha01 : a 0 ≠ a 1) (ha02 : a 0 ≠ a 2) (ha12 : a 1 ≠ a 2) :
    ThreeRowDegenerate a b := by
  have h10 : a 1 - a 0 ≠ 0 := sub_ne_zero.mpr ha01.symm
  have h20 : a 2 - a 0 ≠ 0 := sub_ne_zero.mpr ha02.symm
  have h21 : a 2 - a 1 ≠ 0 := sub_ne_zero.mpr ha12.symm
  set c : ℂ := (b 1 - b 0) / (a 1 - a 0)
  set d₀ : ℂ := b 0 - c * a 0
  have hb_lin : ∀ j : Fin 3, b j = d₀ + c * a j := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · dsimp only [d₀]; ring
    · dsimp only [d₀, c]
      calc b 1 = b 0 + (b 1 - b 0) / (a 1 - a 0) * (a 1 - a 0) := by
            rw [div_mul_cancel₀ _ h10]; ring
        _ = b 0 - (b 1 - b 0) / (a 1 - a 0) * a 0 + (b 1 - b 0) / (a 1 - a 0) * a 1 := by ring
    · have hrel : (a 1 - a 0) * (b 2 - b 0) = (a 2 - a 0) * (b 1 - b 0) :=
        sub_eq_zero.mp (threeRowDet_eq a b ▸ hdet)
      have hb20 : b 2 - b 0 = c * (a 2 - a 0) := by
        dsimp only [c]
        rw [div_mul_eq_mul_div, eq_div_iff h10, mul_comm (b 2 - b 0), hrel, mul_comm]
      dsimp only [d₀]
      calc b 2 = b 0 + (b 2 - b 0) := by ring
        _ = b 0 + c * (a 2 - a 0) := by rw [hb20]
        _ = b 0 - c * a 0 + c * a 2 := by ring
  have hcop01 : Nat.Coprime (q 0) (q 1) := hq_coprime (by decide : (0 : Fin 3) ≠ 1)
  by_cases hc : c = 0
  · right; left
    have hb_const : ∀ j : Fin 3, b j = d₀ := fun j ↦ by rw [hb_lin j, hc, zero_mul, add_zero]
    have hd1 : d₀ = 1 := eq_one_of_pow_eq_one_of_coprime
      (hb_const 0 ▸ hb 0) (hb_const 1 ▸ hb 1) hcop01
    exact fun j ↦ (hb_const j).trans hd1
  · right; right; left
    have hquad : ∀ j : Fin 3,
        star d₀ * c * a j ^ 2 + (d₀ * star d₀ + c * star c - 1) * a j + d₀ * star c = 0 := by
      intro j
      have ha_u : a j * star (a j) = 1 := mul_star_self_eq_one_of_pow_eq_one (hq_pos j) (ha j)
      have hb_u : (d₀ + c * a j) * (star d₀ + star (a j) * star c) = 1 := by
        simpa only [hb_lin j, star_add, star_mul] using
          mul_star_self_eq_one_of_pow_eq_one (hq_pos j) (hb j)
      calc star d₀ * c * a j ^ 2 + (d₀ * star d₀ + c * star c - 1) * a j + d₀ * star c
          = (d₀ + c * a j) * (star d₀ * a j + star c * 1) - a j := by ring
        _ = (d₀ + c * a j) * (star d₀ * a j + star c * (a j * star (a j))) - a j := by rw [ha_u]
        _ = (d₀ + c * a j) * (star d₀ + star (a j) * star c) * a j - a j := by ring
        _ = 1 * a j - a j := by rw [hb_u]
        _ = 0 := by ring
    have hvan : star d₀ * c * (a 1 - a 0) * (a 2 - a 0) * (a 2 - a 1) = 0 := by
      calc star d₀ * c * (a 1 - a 0) * (a 2 - a 0) * (a 2 - a 1)
          = (a 1 - a 0) * (star d₀ * c * a 2 ^ 2 + (d₀ * star d₀ + c * star c - 1) * a 2 +
                d₀ * star c) -
              (a 2 - a 0) * (star d₀ * c * a 1 ^ 2 + (d₀ * star d₀ + c * star c - 1) * a 1 +
                d₀ * star c) +
              (a 2 - a 1) * (star d₀ * c * a 0 ^ 2 + (d₀ * star d₀ + c * star c - 1) * a 0 +
                d₀ * star c) := by ring
        _ = (a 1 - a 0) * 0 - (a 2 - a 0) * 0 + (a 2 - a 1) * 0 := by
          rw [hquad 2, hquad 1, hquad 0]
        _ = 0 := by ring
    have hsd : star d₀ = 0 := by
      have h1 := (mul_eq_zero.mp hvan).resolve_right h21
      have h2 := (mul_eq_zero.mp h1).resolve_right h20
      have h3 := (mul_eq_zero.mp h2).resolve_right h10
      exact (mul_eq_zero.mp h3).resolve_right hc
    have hd0 : d₀ = 0 := star_eq_zero.mp hsd
    have hb_mul : ∀ j : Fin 3, b j = c * a j := fun j ↦ by rw [hb_lin j, hd0, zero_add]
    have hc0 : c ^ q 0 = 1 := by
      have h := hb 0
      rw [hb_mul 0, mul_pow, ha 0, mul_one] at h
      exact h
    have hc1 : c ^ q 1 = 1 := by
      have h := hb 1
      rw [hb_mul 1, mul_pow, ha 1, mul_one] at h
      exact h
    have hc_one : c = 1 := eq_one_of_pow_eq_one_of_coprime hc0 hc1 hcop01
    funext j
    rw [hb_mul j, hc_one, one_mul]

/-- Over $\mathbb{C}$, if $q_0, q_1, q_2$ are positive and pairwise coprime and $a_j^{q_j} =
b_j^{q_j} = 1$, then `rootsOfUnity.threeRowDet a b = 0` if and only if $(a, b)$ falls into one of
the six degenerate configurations. -/
theorem threeRowDet_eq_zero_iff_complex {q : Fin 3 → ℕ} (hq_pos : ∀ j, 0 < q j)
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j))) {a b : Fin 3 → ℂ}
    (ha : ∀ j, a j ^ q j = 1) (hb : ∀ j, b j ^ q j = 1) :
    threeRowDet a b = 0 ↔
      (∀ j, a j = 1) ∨ (∀ j, b j = 1) ∨ a = b ∨
        (a 0 = 1 ∧ b 0 = 1 ∧ a 1 = 1 ∧ b 1 = 1) ∨
        (a 0 = 1 ∧ b 0 = 1 ∧ a 2 = 1 ∧ b 2 = 1) ∨
        (a 1 = 1 ∧ b 1 = 1 ∧ a 2 = 1 ∧ b 2 = 1) := by
  refine ⟨fun hdet ↦ ?_, threeRowDet_eq_zero_of_cases⟩
  by_cases ha01 : a 0 = a 1
  · rcases eq_one_or_zero_one_eq_one_of_col_eq hq_coprime ha hb hdet ha01 with h1 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  by_cases ha02 : a 0 = a 2
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have s0 : σ 0 = 0 := by decide
    have s1 : σ 1 = 2 := by decide
    have s2 : σ 2 = 1 := by decide
    have hcop_σ : Pairwise (fun i j ↦ Nat.Coprime (q (σ i)) (q (σ j))) :=
      fun _ _ hij ↦ hq_coprime (σ.injective.ne hij)
    have hdet_σ : threeRowDet (a ∘ σ) (b ∘ σ) = 0 := by
      rw [threeRowDet_eq, Function.comp_apply, Function.comp_apply, Function.comp_apply,
        Function.comp_apply, Function.comp_apply, Function.comp_apply, s0, s1, s2]
      rw [threeRowDet_eq] at hdet
      linear_combination -hdet
    have ha_σ : (a ∘ σ) 0 = (a ∘ σ) 1 := by simpa only [Function.comp_apply, s0, s1] using ha02
    rcases eq_one_or_zero_one_eq_one_of_col_eq hcop_σ (fun j ↦ ha (σ j)) (fun j ↦ hb (σ j))
        hdet_σ ha_σ with h1 | h5
    · exact Or.inl (σ.surjective.forall.mpr h1)
    · change a (σ 0) = 1 ∧ b (σ 0) = 1 ∧ a (σ 1) = 1 ∧ b (σ 1) = 1 at h5
      rw [s0, s1] at h5
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  by_cases ha12 : a 1 = a 2
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    have s0 : σ 0 = 2 := by decide
    have s1 : σ 1 = 1 := by decide
    have s2 : σ 2 = 0 := by decide
    have hcop_σ : Pairwise (fun i j ↦ Nat.Coprime (q (σ i)) (q (σ j))) :=
      fun _ _ hij ↦ hq_coprime (σ.injective.ne hij)
    have hdet_σ : threeRowDet (a ∘ σ) (b ∘ σ) = 0 := by
      rw [threeRowDet_eq, Function.comp_apply, Function.comp_apply, Function.comp_apply,
        Function.comp_apply, Function.comp_apply, Function.comp_apply, s0, s1, s2]
      rw [threeRowDet_eq] at hdet
      linear_combination -hdet
    have ha_σ : (a ∘ σ) 0 = (a ∘ σ) 1 := by
      simpa only [Function.comp_apply, s0, s1] using ha12.symm
    rcases eq_one_or_zero_one_eq_one_of_col_eq hcop_σ (fun j ↦ ha (σ j)) (fun j ↦ hb (σ j))
        hdet_σ ha_σ with h1 | h6
    · exact Or.inl (σ.surjective.forall.mpr h1)
    · change a (σ 0) = 1 ∧ b (σ 0) = 1 ∧ a (σ 1) = 1 ∧ b (σ 1) = 1 at h6
      rw [s0, s1] at h6
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h6.2.2.1, h6.2.2.2, h6.1, h6.2.1⟩))))
  exact threeRowDegenerate_of_pairwise_ne_complex hq_pos hq_coprime ha hb hdet ha01 ha02 ha12

/-- Over any characteristic-zero integral domain $R$, if $q_0, q_1, q_2$ are positive and pairwise
coprime and $a_j^{q_j} = b_j^{q_j} = 1$, then `rootsOfUnity.threeRowDet a b = 0` if and only if
$(a, b)$ falls into one of the six degenerate configurations. -/
theorem threeRowDet_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : Fin 3 → ℕ} (hq_pos : ∀ j, 0 < q j)
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {a b : Fin 3 → R} (ha : ∀ j, a j ^ q j = 1) (hb : ∀ j, b j ^ q j = 1) :
    threeRowDet a b = 0 ↔
      (∀ j, a j = 1) ∨ (∀ j, b j = 1) ∨ a = b ∨
        (a 0 = 1 ∧ b 0 = 1 ∧ a 1 = 1 ∧ b 1 = 1) ∨
        (a 0 = 1 ∧ b 0 = 1 ∧ a 2 = 1 ∧ b 2 = 1) ∨
        (a 1 = 1 ∧ b 1 = 1 ∧ a 2 = 1 ∧ b 2 = 1) := by
  refine ⟨fun hdet ↦ ?_, threeRowDet_eq_zero_of_cases⟩
  set N : ℕ := q 0 * q 1 * q 2
  have hN_pos : 0 < N := Nat.mul_pos (Nat.mul_pos (hq_pos 0) (hq_pos 1)) (hq_pos 2)
  have hdvd : ∀ j : Fin 3, q j ∣ N := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨q 1 * q 2, by dsimp only [N]; ring⟩
    · exact ⟨q 0 * q 2, by dsimp only [N]; ring⟩
    · exact ⟨q 0 * q 1, by dsimp only [N]; ring⟩
  have haN : ∀ j : Fin 3, a j ^ N = 1 := fun j ↦ by
    obtain ⟨k, hk⟩ := hdvd j
    rw [hk, pow_mul, ha j, one_pow]
  have hbN : ∀ j : Fin 3, b j ^ N = 1 := fun j ↦ by
    obtain ⟨k, hk⟩ := hdvd j
    rw [hk, pow_mul, hb j, one_pow]
  obtain ⟨d, hd_ne, -, ζ, hζ, hpow⟩ := exists_isPrimitiveRoot_dvd_of_pow_eq_one (R := R) hN_pos.ne'
  choose u _ hu using fun j : Fin 3 ↦ hpow (a j) (haN j)
  choose v _ hv using fun j : Fin 3 ↦ hpow (b j) (hbN j)
  set ω : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (d : ℂ))
  have hω : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d hd_ne
  have htrans : ∀ P : ℤ[X], Polynomial.aeval ζ P = 0 ↔ Polynomial.aeval ω P = 0 := fun P ↦ by
    rw [hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hd_ne,
      hω.aeval_eq_zero_iff_cyclotomic_int_dvd hd_ne]
  have hpow_one : ∀ e : ℕ, ζ ^ e = 1 ↔ ω ^ e = 1 := fun e ↦ by
    have h := htrans (Polynomial.X ^ e - 1)
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] at h
    exact h
  have hpow_eq : ∀ e₁ e₂ : ℕ, ζ ^ e₁ = ζ ^ e₂ ↔ ω ^ e₁ = ω ^ e₂ := fun e₁ e₂ ↦ by
    have h := htrans (Polynomial.X ^ e₁ - Polynomial.X ^ e₂)
    simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at h
    exact h
  set a' : Fin 3 → ℂ := fun j ↦ ω ^ u j
  set b' : Fin 3 → ℂ := fun j ↦ ω ^ v j
  have ha'_one : ∀ j : Fin 3, a j = 1 ↔ a' j = 1 := fun j ↦ by
    rw [← hu j]
    exact hpow_one (u j)
  have hb'_one : ∀ j : Fin 3, b j = 1 ↔ b' j = 1 := fun j ↦ by
    rw [← hv j]
    exact hpow_one (v j)
  have ha' : ∀ j : Fin 3, a' j ^ q j = 1 := fun j ↦ by
    dsimp only [a']
    rw [← pow_mul, ← hpow_one (u j * q j), pow_mul, hu j, ha j]
  have hb' : ∀ j : Fin 3, b' j ^ q j = 1 := fun j ↦ by
    dsimp only [b']
    rw [← pow_mul, ← hpow_one (v j * q j), pow_mul, hv j, hb j]
  have hdet' : threeRowDet a' b' = 0 := by
    let P : ℤ[X] :=
      (Polynomial.X ^ u 1 - Polynomial.X ^ u 0) * (Polynomial.X ^ v 2 - Polynomial.X ^ v 0) -
        (Polynomial.X ^ u 2 - Polynomial.X ^ u 0) * (Polynomial.X ^ v 1 - Polynomial.X ^ v 0)
    have hζP : Polynomial.aeval ζ P = 0 := by
      rw [threeRowDet_eq] at hdet
      simpa only [P, map_sub, map_mul, map_pow, Polynomial.aeval_X, hu, hv] using hdet
    have hωP : Polynomial.aeval ω P = 0 := (htrans P).mp hζP
    rw [threeRowDet_eq]
    simpa only [P, a', b', map_sub, map_mul, map_pow, Polynomial.aeval_X] using hωP
  rcases (threeRowDet_eq_zero_iff_complex hq_pos hq_coprime ha' hb').mp hdet' with
    h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl fun j ↦ (ha'_one j).mpr (h1 j)
  · exact Or.inr (Or.inl fun j ↦ (hb'_one j).mpr (h2 j))
  · refine Or.inr (Or.inr (Or.inl (funext fun j ↦ ?_)))
    rw [← hu j, ← hv j, hpow_eq]
    exact congrFun h3 j
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(ha'_one 0).mpr h4.1, (hb'_one 0).mpr h4.2.1,
        (ha'_one 1).mpr h4.2.2.1, (hb'_one 1).mpr h4.2.2.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(ha'_one 0).mpr h5.1, (hb'_one 0).mpr h5.2.1,
        (ha'_one 2).mpr h5.2.2.1, (hb'_one 2).mpr h5.2.2.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨(ha'_one 1).mpr h6.1, (hb'_one 1).mpr h6.2.1,
        (ha'_one 2).mpr h6.2.2.1, (hb'_one 2).mpr h6.2.2.2⟩))))

/-- Matrix-determinant formulation of `rootsOfUnity.threeRowDet_eq_zero_iff` directly on
`Matrix.det (Matrix.of ![![1, 1, 1], a, b])`. -/
theorem det_threeRow_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : Fin 3 → ℕ} (hq_pos : ∀ j, 0 < q j)
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {a b : Fin 3 → R} (ha : ∀ j, a j ^ q j = 1) (hb : ∀ j, b j ^ q j = 1) :
    Matrix.det (Matrix.of ![![1, 1, 1], a, b]) = 0 ↔
      (∀ j, a j = 1) ∨ (∀ j, b j = 1) ∨ a = b ∨
        (a 0 = 1 ∧ b 0 = 1 ∧ a 1 = 1 ∧ b 1 = 1) ∨
        (a 0 = 1 ∧ b 0 = 1 ∧ a 2 = 1 ∧ b 2 = 1) ∨
        (a 1 = 1 ∧ b 1 = 1 ∧ a 2 = 1 ∧ b 2 = 1) := by
  rw [← threeRowDet_def]
  exact threeRowDet_eq_zero_iff hq_pos hq_coprime ha hb

end CoprimeDeterminantClassification

section ComplexExponentialAndCofactor

private lemma exp_two_pi_I_mul_div_eq_pow {q m : ℕ} :
    Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) =
      Complex.exp (2 * ↑Real.pi * Complex.I / (q : ℂ)) ^ m := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

private lemma exp_two_pi_I_mul_div_pow_eq_one {q m : ℕ} (hq : 0 < q) :
    Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) ^ q = 1 := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * ↑Real.pi * Complex.I / (q : ℂ))) q :=
    Complex.isPrimitiveRoot_exp q hq.ne'
  rw [exp_two_pi_I_mul_div_eq_pow, ← pow_mul, mul_comm m q, pow_mul, hprim.pow_eq_one, one_pow]

private lemma exp_two_pi_I_mul_div_eq_one_iff {q m : ℕ} (hm : m < q) :
    Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) = 1 ↔ m = 0 := by
  have hq : 0 < q := Nat.zero_lt_of_lt hm
  have hprim : IsPrimitiveRoot (Complex.exp (2 * ↑Real.pi * Complex.I / (q : ℂ))) q :=
    Complex.isPrimitiveRoot_exp q hq.ne'
  rw [exp_two_pi_I_mul_div_eq_pow, hprim.pow_eq_one_iff_dvd]
  exact ⟨fun hdvd ↦ Nat.eq_zero_of_dvd_of_lt hdvd hm, fun hm0 ↦ hm0 ▸ dvd_zero q⟩

private lemma exp_two_pi_I_mul_div_eq_iff {q m m' : ℕ} (hm : m < q) (hm' : m' < q) :
    Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (m' : ℂ) / (q : ℂ)) ↔ m = m' := by
  have hq : 0 < q := Nat.zero_lt_of_lt hm
  have hprim : IsPrimitiveRoot (Complex.exp (2 * ↑Real.pi * Complex.I / (q : ℂ))) q :=
    Complex.isPrimitiveRoot_exp q hq.ne'
  rw [exp_two_pi_I_mul_div_eq_pow, exp_two_pi_I_mul_div_eq_pow]
  exact ⟨hprim.pow_inj hm hm', fun h ↦ h ▸ rfl⟩

/-- Complex exponential classification of vanishing $3 \times 3$ unit-row determinants for pairwise
coprime periods $q_0, q_1, q_2$ and residue triples $l_j, l'_j \in \{0, \dots, q_j - 1\}$. -/
theorem threeRowDet_exp_eq_zero_iff {q : Fin 3 → ℕ}
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {l l' : Fin 3 → ℕ} (hl : ∀ j, l j < q j) (hl' : ∀ j, l' j < q j) :
    threeRowDet
        (fun j ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l j) / ↑(q j)))
        (fun j ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l' j) / ↑(q j))) = 0 ↔
      (∀ j, l j = 0) ∨ (∀ j, l' j = 0) ∨ l = l' ∨
        (l 0 = 0 ∧ l' 0 = 0 ∧ l 1 = 0 ∧ l' 1 = 0) ∨
        (l 0 = 0 ∧ l' 0 = 0 ∧ l 2 = 0 ∧ l' 2 = 0) ∨
        (l 1 = 0 ∧ l' 1 = 0 ∧ l 2 = 0 ∧ l' 2 = 0) := by
  have hq_pos : ∀ j, 0 < q j := fun j ↦ Nat.zero_lt_of_lt (hl j)
  have ha : ∀ j, Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l j) / ↑(q j)) ^ q j = 1 :=
    fun j ↦ exp_two_pi_I_mul_div_pow_eq_one (hq_pos j)
  have hb : ∀ j, Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l' j) / ↑(q j)) ^ q j = 1 :=
    fun j ↦ exp_two_pi_I_mul_div_pow_eq_one (hq_pos j)
  rw [threeRowDet_eq_zero_iff hq_pos hq_coprime ha hb]
  have hl0 : ∀ j,
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l j) / ↑(q j)) = 1 ↔ l j = 0 :=
    fun j ↦ exp_two_pi_I_mul_div_eq_one_iff (hl j)
  have hl'0 : ∀ j,
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l' j) / ↑(q j)) = 1 ↔ l' j = 0 :=
    fun j ↦ exp_two_pi_I_mul_div_eq_one_iff (hl' j)
  have hll' :
      ((fun j ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l j) / ↑(q j))) =
        fun j ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l' j) / ↑(q j))) ↔ l = l' := by
    rw [funext_iff, funext_iff]
    exact forall_congr' fun j ↦ exp_two_pi_I_mul_div_eq_iff (hl j) (hl' j)
  simp only [hl0, hl'0, hll']

/-- Matrix-determinant formulation of `rootsOfUnity.threeRowDet_exp_eq_zero_iff`. -/
theorem det_threeRow_exp_eq_zero_iff {q : Fin 3 → ℕ}
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {l l' : Fin 3 → ℕ} (hl : ∀ j, l j < q j) (hl' : ∀ j, l' j < q j) :
    Matrix.det (Matrix.of ![![1, 1, 1],
        fun j ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l j) / ↑(q j)),
        fun j ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l' j) / ↑(q j))]) = 0 ↔
      (∀ j, l j = 0) ∨ (∀ j, l' j = 0) ∨ l = l' ∨
        (l 0 = 0 ∧ l' 0 = 0 ∧ l 1 = 0 ∧ l' 1 = 0) ∨
        (l 0 = 0 ∧ l' 0 = 0 ∧ l 2 = 0 ∧ l' 2 = 0) ∨
        (l 1 = 0 ∧ l' 1 = 0 ∧ l 2 = 0 ∧ l' 2 = 0) := by
  rw [← threeRowDet_def]
  exact threeRowDet_exp_eq_zero_iff hq_coprime hl hl'

/-- Dependent `Fin (q j)` residue formulation of `rootsOfUnity.threeRowDet_exp_eq_zero_iff`. -/
theorem threeRowDet_exp_fin_eq_zero_iff {q : Fin 3 → ℕ} [∀ j, NeZero (q j)]
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (l l' : ∀ j : Fin 3, Fin (q j)) :
    threeRowDet
        (fun j ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l j : ℕ) / ↑(q j)))
        (fun j ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l' j : ℕ) / ↑(q j))) = 0 ↔
      (∀ j, l j = 0) ∨ (∀ j, l' j = 0) ∨ l = l' ∨
        (l 0 = 0 ∧ l' 0 = 0 ∧ l 1 = 0 ∧ l' 1 = 0) ∨
        (l 0 = 0 ∧ l' 0 = 0 ∧ l 2 = 0 ∧ l' 2 = 0) ∨
        (l 1 = 0 ∧ l' 1 = 0 ∧ l 2 = 0 ∧ l' 2 = 0) := by
  rw [threeRowDet_exp_eq_zero_iff hq_coprime (fun j ↦ (l j).isLt) (fun j ↦ (l' j).isLt)]
  have hll' : ((fun j ↦ (l j : ℕ)) = fun j ↦ (l' j : ℕ)) ↔ l = l' := by
    simp only [funext_iff, Fin.ext_iff]
  simp only [Fin.val_eq_zero_iff, hll']

/-- Over any commutative ring, under pairwise coprime orders $q_0, q_1, q_2$ with $a_j^{q_j} = 1$,
`rootsOfUnity.threeRowCofactor a = 0` if and only if every coordinate of `a` equals `1`. -/
theorem threeRowCofactor_eq_zero_iff {R : Type*} [CommRing R] {q : Fin 3 → ℕ}
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {a : Fin 3 → R} (ha : ∀ j, a j ^ q j = 1) :
    threeRowCofactor a = 0 ↔ ∀ j, a j = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h12 : a 1 = a 2 := sub_eq_zero.mp (congrFun h 0)
    have h01 : a 0 = a 1 := sub_eq_zero.mp (congrFun h 2)
    have ha0 : a 0 = 1 := eq_one_of_pow_eq_one_of_coprime (ha 0) (h01 ▸ ha 1)
      (hq_coprime (by decide : (0 : Fin 3) ≠ 1))
    have ha1 : a 1 = 1 := h01.symm.trans ha0
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ha0
    · exact ha1
    · exact h12.symm.trans ha1
  · funext j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      threeRowCofactor_zero, threeRowCofactor_one, threeRowCofactor_two, h, sub_self, Pi.zero_apply]

/-- Over any commutative ring, if `q 0` and `q 1` are coprime, `a 0 ^ q 0 = a 1 ^ q 1 = 1`, and
`a 0 ≠ 1`, then `threeRowCofactor a 2 = a 0 - a 1 ≠ 0`. -/
theorem threeRowCofactor_two_ne_zero {R : Type*} [CommRing R] {q : Fin 3 → ℕ}
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {a : Fin 3 → R} (ha : ∀ j, a j ^ q j = 1) (ha0 : a 0 ≠ 1) :
    threeRowCofactor a 2 ≠ 0 := by
  rw [threeRowCofactor_two, sub_ne_zero]
  intro h01
  exact ha0 (eq_one_of_pow_eq_one_of_coprime (ha 0) (h01 ▸ ha 1)
    (hq_coprime (by decide : (0 : Fin 3) ≠ 1)))

/-- Under coprime orders, if `a 0 ≠ 1`, the cofactor vector `rootsOfUnity.threeRowCofactor a` is
nonzero. -/
theorem threeRowCofactor_ne_zero {R : Type*} [CommRing R] {q : Fin 3 → ℕ}
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {a : Fin 3 → R} (ha : ∀ j, a j ^ q j = 1) (ha0 : a 0 ≠ 1) :
    threeRowCofactor a ≠ 0 :=
  fun h ↦ ha0 ((threeRowCofactor_eq_zero_iff hq_coprime ha).mp h 0)

/-- Over a characteristic-zero integral domain, for any finite family $(b_i)_{i \in s}$ of triples
with $b_{i, j}^{q_j} = 1$ ($q_0, q_1, q_2$ pairwise coprime) and $\neg (\forall j, b_{i, j} = 1)$,
there exists $z : \mathrm{Fin}\,3 \to R$ with $\sum_j z_j = 0$ and $\sum_j b_{i, j} z_j \ne 0$ for
every $i \in s$. -/
theorem exists_sum_eq_zero_forall_sum_mul_ne_zero {R ι : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {q : Fin 3 → ℕ} (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (s : Finset ι) {b : ι → Fin 3 → R} (hb : ∀ i ∈ s, ∀ j, b i j ^ q j = 1)
    (hb_one : ∀ i ∈ s, ¬ ∀ j, b i j = 1) :
    ∃ z : Fin 3 → R, ∑ j, z j = 0 ∧ ∀ i ∈ s, ∑ j, b i j * z j ≠ 0 := by
  classical
  let z : ℕ → Fin 3 → R := fun m ↦ ![1, (m : R), -(1 + (m : R))]
  have hz_sum : ∀ m : ℕ, ∑ j, z m j = 0 := fun m ↦ by
    rw [Fin.sum_univ_three]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  let U : Finset ℕ := Finset.range (s.card + 1)
  let T : ι → Finset ℕ := fun i ↦ U.filter (fun m ↦ ∑ j, b i j * z m j = 0)
  have hT_card : ∀ i ∈ s, (T i).card ≤ 1 := by
    intro i hi
    refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    have h1 : ∑ j, b i j * z m₁ j = 0 := (Finset.mem_filter.mp hm₁).2
    have h2 : ∑ j, b i j * z m₂ j = 0 := (Finset.mem_filter.mp hm₂).2
    rw [Fin.sum_univ_three] at h1 h2
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h1 h2
    have hdiff : ((m₁ : R) - (m₂ : R)) * (b i 1 - b i 2) = 0 := by
      calc ((m₁ : R) - (m₂ : R)) * (b i 1 - b i 2)
          = (b i 0 * 1 + b i 1 * (m₁ : R) + b i 2 * -(1 + (m₁ : R))) -
              (b i 0 * 1 + b i 1 * (m₂ : R) + b i 2 * -(1 + (m₂ : R))) := by ring
        _ = 0 - 0 := by rw [h1, h2]
        _ = 0 := sub_self 0
    rcases mul_eq_zero.mp hdiff with hm | hb12
    · exact Nat.cast_injective (R := R) (sub_eq_zero.mp hm)
    · have hb02 : b i 0 - b i 2 = 0 := by
        calc b i 0 - b i 2
            = (b i 0 * 1 + b i 1 * (m₁ : R) + b i 2 * -(1 + (m₁ : R))) -
                (m₁ : R) * (b i 1 - b i 2) := by ring
          _ = 0 - (m₁ : R) * 0 := by rw [h1, hb12]
          _ = 0 := by ring
      have hcof : threeRowCofactor (b i) = 0 := by
        funext j
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          threeRowCofactor_zero, threeRowCofactor_one, threeRowCofactor_two, Pi.zero_apply]
        · exact hb12
        · exact neg_eq_zero.mp (by rw [neg_sub]; exact hb02)
        · calc b i 0 - b i 1 = (b i 0 - b i 2) - (b i 1 - b i 2) := by ring
            _ = 0 - 0 := by rw [hb02, hb12]
            _ = 0 := sub_self 0
      exact absurd ((threeRowCofactor_eq_zero_iff hq_coprime (hb i hi)).mp hcof) (hb_one i hi)
  have hlt : (s.biUnion T).card < U.card := by
    calc (s.biUnion T).card ≤ ∑ i ∈ s, (T i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum hT_card
      _ = s.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ < s.card + 1 := Nat.lt_succ_self s.card
      _ = U.card := (Finset.card_range (s.card + 1)).symm
  obtain ⟨m, hmU, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨z m, hz_sum m, fun i hi hzero ↦ hm_not ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hmU, hzero⟩⟩

/-- Complex exponential zero-sum hyperplane avoidance: for pairwise coprime $q_0, q_1, q_2$, there
exists $z : \mathrm{Fin}\,3 \to \mathbb{C}$ with $\sum_j z_j = 0$ such that $\sum_j \exp(2 \pi i l_j
/ q_j) z_j \ne 0$ for every nonzero residue triple $l$ ($l_j < q_j$). -/
theorem exists_sum_eq_zero_forall_sum_exp_mul_ne_zero {q : Fin 3 → ℕ}
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j))) :
    ∃ z : Fin 3 → ℂ, ∑ j, z j = 0 ∧
      ∀ l : Fin 3 → ℕ, (∀ j, l j < q j) → (¬ ∀ j, l j = 0) →
        ∑ j, Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l j) / ↑(q j)) * z j ≠ 0 := by
  by_cases hq_pos : ∀ j, 0 < q j
  · let s : Finset ((ℕ × ℕ) × ℕ) :=
      ((Finset.range (q 0) ×ˢ Finset.range (q 1)) ×ˢ Finset.range (q 2)).filter
        (fun t ↦ ¬ (t.1.1 = 0 ∧ t.1.2 = 0 ∧ t.2 = 0))
    let vec : (ℕ × ℕ) × ℕ → Fin 3 → ℕ := fun t ↦ ![t.1.1, t.1.2, t.2]
    let b : (ℕ × ℕ) × ℕ → Fin 3 → ℂ := fun t j ↦
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑(vec t j) / ↑(q j))
    have hb : ∀ t ∈ s, ∀ j, b t j ^ q j = 1 :=
      fun _ _ j ↦ exp_two_pi_I_mul_div_pow_eq_one (hq_pos j)
    have hb_one : ∀ t ∈ s, ¬ ∀ j, b t j = 1 := by
      intro t ht hall
      have hmem := Finset.mem_filter.mp ht
      have hm01 := Finset.mem_product.mp hmem.1
      have hm0 := Finset.mem_product.mp hm01.1
      have hlt0 : t.1.1 < q 0 := Finset.mem_range.mp hm0.1
      have hlt1 : t.1.2 < q 1 := Finset.mem_range.mp hm0.2
      have hlt2 : t.2 < q 2 := Finset.mem_range.mp hm01.2
      have hz0 : t.1.1 = 0 := (exp_two_pi_I_mul_div_eq_one_iff hlt0).mp (hall 0)
      have hz1 : t.1.2 = 0 := (exp_two_pi_I_mul_div_eq_one_iff hlt1).mp (hall 1)
      have hz2 : t.2 = 0 := (exp_two_pi_I_mul_div_eq_one_iff hlt2).mp (hall 2)
      exact hmem.2 ⟨hz0, hz1, hz2⟩
    obtain ⟨z, hz_sum, hz_ne⟩ :=
      exists_sum_eq_zero_forall_sum_mul_ne_zero hq_coprime s hb hb_one
    refine ⟨z, hz_sum, fun l hl hl_nz ↦ ?_⟩
    let t : (ℕ × ℕ) × ℕ := ((l 0, l 1), l 2)
    have ht : t ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (hl 0), Finset.mem_range.mpr (hl 1)⟩,
        Finset.mem_range.mpr (hl 2)⟩, fun h0 ↦ hl_nz fun j ↦ ?_⟩
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact h0.1
      · exact h0.2.1
      · exact h0.2.2
    have hbl : b t = fun j ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l j) / ↑(q j)) := by
      funext j
      fin_cases j <;> rfl
    simpa only [hbl] using hz_ne t ht
  · refine ⟨0, by simp, fun l hl _ ↦ absurd (fun j ↦ Nat.zero_lt_of_lt (hl j)) hq_pos⟩

/-- Over a characteristic-zero integral domain, if $q_0, q_1, q_2$ are positive and pairwise
coprime, $a_j^{q_j} = b_j^{q_j} = 1$, at least two distinct entries of $a$ differ from $1$, $b$ is
not identically $1$, and $b \ne a$, then `rootsOfUnity.threeRowDet a b ≠ 0`. -/
theorem threeRowDet_ne_zero_of_ne_one_pair {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : Fin 3 → ℕ} (hq_pos : ∀ j, 0 < q j)
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {a b : Fin 3 → R} (ha : ∀ j, a j ^ q j = 1) (hb : ∀ j, b j ^ q j = 1)
    {i k : Fin 3} (hik : i ≠ k) (hai : a i ≠ 1) (hak : a k ≠ 1)
    (hb_one : ¬ ∀ j, b j = 1) (hba : b ≠ a) :
    threeRowDet a b ≠ 0 := by
  rw [Ne, threeRowDet_eq_zero_iff hq_pos hq_coprime ha hb]
  have hnot : ∀ m : Fin 3, ¬ ∀ j : Fin 3, j ≠ m → a j = 1 := fun m hm ↦ by
    by_cases him : i = m
    · exact hak (hm k fun hkm ↦ hik (him.trans hkm.symm))
    · exact hai (hm i him)
  rintro (h1 | h2 | h3 | h4 | h5 | h6)
  · exact hai (h1 i)
  · exact hb_one h2
  · exact hba h3.symm
  · exact hnot 2 fun j hj ↦ by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
      · exact h4.1
      · exact h4.2.2.1
      · exact absurd rfl hj
  · exact hnot 1 fun j hj ↦ by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
      · exact h5.1
      · exact absurd rfl hj
      · exact h5.2.2.1
  · exact hnot 0 fun j hj ↦ by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
      · exact absurd rfl hj
      · exact h6.1
      · exact h6.2.2.1

/-- Cofactor hyperplane separation for any pair of distinct indices $i \ne k$ with $a_i \ne 1$ and
$a_k \ne 1$. -/
theorem sum_mul_threeRowCofactor_ne_zero_of_ne_one_pair {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {q : Fin 3 → ℕ} (hq_pos : ∀ j, 0 < q j)
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {a b : Fin 3 → R} (ha : ∀ j, a j ^ q j = 1) (hb : ∀ j, b j ^ q j = 1)
    {i k : Fin 3} (hik : i ≠ k) (hai : a i ≠ 1) (hak : a k ≠ 1)
    (hb_one : ¬ ∀ j, b j = 1) (hba : b ≠ a) :
    ∑ j, b j * threeRowCofactor a j ≠ 0 := by
  rw [Ne, sum_mul_threeRowCofactor_eq_zero_iff]
  exact threeRowDet_ne_zero_of_ne_one_pair hq_pos hq_coprime ha hb hik hai hak hb_one hba

/-- Cofactor hyperplane separation when $a_0 \ne 1$ and $a_1 \ne 1$: for every $b$ with
$b_j^{q_j} = 1$, $\neg (\forall j, b_j = 1)$, and $b \ne a$, the pairing
`∑ j, b j * threeRowCofactor a j` is nonzero. -/
theorem sum_mul_threeRowCofactor_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : Fin 3 → ℕ} (hq_pos : ∀ j, 0 < q j)
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {a b : Fin 3 → R} (ha : ∀ j, a j ^ q j = 1) (hb : ∀ j, b j ^ q j = 1)
    (ha0 : a 0 ≠ 1) (ha1 : a 1 ≠ 1) (hb_one : ¬ ∀ j, b j = 1) (hba : b ≠ a) :
    ∑ j, b j * threeRowCofactor a j ≠ 0 :=
  sum_mul_threeRowCofactor_ne_zero_of_ne_one_pair hq_pos hq_coprime ha hb
    (by decide : (0 : Fin 3) ≠ 1) ha0 ha1 hb_one hba

/-- Complex exponential cofactor hyperplane separation: for pairwise coprime $q_0, q_1, q_2$ and
residue triples $l, l'$ with $l_j, l'_j < q_j$, if $l_0 \ne 0$, $l_1 \ne 0$, $\neg (\forall j,
l'_j = 0)$, and $l' \ne l$, then `threeRowCofactor` of `j ↦ exp(2πi l_j / q_j)` pairs nontrivially
with `j ↦ exp(2πi l'_j / q_j)`. -/
theorem sum_exp_mul_threeRowCofactor_ne_zero {q : Fin 3 → ℕ}
    (hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {l l' : Fin 3 → ℕ} (hl : ∀ j, l j < q j) (hl' : ∀ j, l' j < q j)
    (hl0 : l 0 ≠ 0) (hl1 : l 1 ≠ 0) (hl'_zero : ¬ ∀ j, l' j = 0) (hll' : l' ≠ l) :
    ∑ j, Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l' j) / ↑(q j)) *
        threeRowCofactor (fun k ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l k) / ↑(q k))) j ≠
      0 := by
  rw [Ne, sum_mul_threeRowCofactor_eq_zero_iff, threeRowDet_exp_eq_zero_iff hq_coprime hl hl']
  rintro (h1 | h2 | h3 | h4 | h5 | h6)
  · exact hl0 (h1 0)
  · exact hl'_zero h2
  · exact hll' h3.symm
  · exact hl0 h4.1
  · exact hl0 h5.1
  · exact hl1 h6.1

end ComplexExponentialAndCofactor

section SharpnessAndNonVacuity

/-- Non-vacuity witness at the pairwise coprime positive orders $q = (2, 3, 5)$ over $\mathbb{C}$,
exhibiting roots of unity $a, b : \mathrm{Fin}\,3 \to \mathbb{C}$ satisfying all hypotheses of
`rootsOfUnity.threeRowDet_eq_zero_iff` and `rootsOfUnity.sum_mul_threeRowCofactor_ne_zero` with
`threeRowDet a b ≠ 0`. -/
theorem exists_threeRowDet_ne_zero_two_three_five_complex :
    ∃ (a b : Fin 3 → ℂ),
      let q : Fin 3 → ℕ := ![2, 3, 5]
      (∀ j, 0 < q j) ∧ Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)) ∧
        (∀ j, a j ^ q j = 1) ∧ (∀ j, b j ^ q j = 1) ∧
        a 0 ≠ 1 ∧ a 1 ≠ 1 ∧ (¬ ∀ j, b j = 1) ∧ b ≠ a ∧
        threeRowDet a b ≠ 0 ∧ ∑ j, b j * threeRowCofactor a j ≠ 0 := by
  let q : Fin 3 → ℕ := ![2, 3, 5]
  let l : Fin 3 → ℕ := ![1, 1, 1]
  let l' : Fin 3 → ℕ := ![1, 2, 0]
  have hq_pos : ∀ j, 0 < q j := by decide
  have hq_coprime : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)) :=
    show ∀ i j : Fin 3, i ≠ j → Nat.Coprime (q i) (q j) by decide
  have hl : ∀ j, l j < q j := by decide
  have hl' : ∀ j, l' j < q j := by decide
  let a : Fin 3 → ℂ := fun j ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l j) / ↑(q j))
  let b : Fin 3 → ℂ := fun j ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑(l' j) / ↑(q j))
  have ha : ∀ j, a j ^ q j = 1 := fun j ↦ exp_two_pi_I_mul_div_pow_eq_one (hq_pos j)
  have hb : ∀ j, b j ^ q j = 1 := fun j ↦ exp_two_pi_I_mul_div_pow_eq_one (hq_pos j)
  have ha0 : a 0 ≠ 1 :=
    (exp_two_pi_I_mul_div_eq_one_iff (hl 0)).not.mpr (by decide : l 0 ≠ 0)
  have ha1 : a 1 ≠ 1 :=
    (exp_two_pi_I_mul_div_eq_one_iff (hl 1)).not.mpr (by decide : l 1 ≠ 0)
  have hb_one : ¬ ∀ j, b j = 1 := fun hall ↦
    (exp_two_pi_I_mul_div_eq_one_iff (hl' 0)).not.mpr (by decide : l' 0 ≠ 0) (hall 0)
  have hba : b ≠ a := fun heq ↦
    (exp_two_pi_I_mul_div_eq_iff (hl' 2) (hl 2)).not.mpr (by decide : l' 2 ≠ l 2) (congrFun heq 2)
  refine ⟨a, b, hq_pos, hq_coprime, ha, hb, ha0, ha1, hb_one, hba,
    threeRowDet_ne_zero_of_ne_one_pair hq_pos hq_coprime ha hb (by decide : (0 : Fin 3) ≠ 1)
      ha0 ha1 hb_one hba,
    sum_mul_threeRowCofactor_ne_zero hq_pos hq_coprime ha hb ha0 ha1 hb_one hba⟩

/-- Sharpness of pairwise coprimality: at the positive non-coprime orders $q = (2, 4, 6)$ over
$\mathbb{C}$, the triples $a = (1, i, -1)$ and $b = (-1, -i, 1)$ satisfy $a_j^{q_j} = b_j^{q_j} = 1$
and `threeRowDet a b = 0`, yet none of the six degenerate configurations holds. -/
theorem exists_threeRowDet_eq_zero_noncoprime_complex :
    let q : Fin 3 → ℕ := ![2, 4, 6]
    let a : Fin 3 → ℂ := ![1, Complex.I, -1]
    let b : Fin 3 → ℂ := ![-1, -Complex.I, 1]
    (∀ j, 0 < q j) ∧ (∀ j, a j ^ q j = 1) ∧ (∀ j, b j ^ q j = 1) ∧ threeRowDet a b = 0 ∧
      ¬ ((∀ j, a j = 1) ∨ (∀ j, b j = 1) ∨ a = b ∨
        (a 0 = 1 ∧ b 0 = 1 ∧ a 1 = 1 ∧ b 1 = 1) ∨
        (a 0 = 1 ∧ b 0 = 1 ∧ a 2 = 1 ∧ b 2 = 1) ∨
        (a 1 = 1 ∧ b 1 = 1 ∧ a 2 = 1 ∧ b 2 = 1)) := by
  dsimp only
  have hneg1 : (-1 : ℂ) ≠ 1 := by norm_num
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [Complex.I_pow_four]
  · intro j
    fin_cases j
    · norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [neg_pow, Even.neg_one_pow ⟨2, rfl⟩, one_mul, Complex.I_pow_four]
    · norm_num
  · rw [threeRowDet_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  · rintro (h1 | h2 | h3 | h4 | h5 | h6)
    · exact hneg1 (by simpa using h1 2)
    · exact hneg1 (by simpa using h2 0)
    · exact hneg1 (by simpa using (congrFun h3 0).symm)
    · exact hneg1 (by simpa using h4.2.1)
    · exact hneg1 (by simpa using h5.2.1)
    · exact hneg1 (by simpa using h6.2.2.1)

/-- Sharpness of `[CharZero R]`: over the prime field `ZMod 31` (an integral domain of
characteristic $31$), at the positive pairwise coprime orders $q = (2, 3, 5)$, the triples
$a = (1, 5, 2)$ and $b = (30, 5, 16)$ satisfy $a_j^{q_j} = b_j^{q_j} = 1$ and
`threeRowDet a b = 0`, yet none of the six degenerate configurations holds. -/
theorem exists_threeRowDet_eq_zero_zmod_thirtyOne :
    IsDomain (ZMod 31) ∧
      let q : Fin 3 → ℕ := ![2, 3, 5]
      let a : Fin 3 → ZMod 31 := ![1, 5, 2]
      let b : Fin 3 → ZMod 31 := ![30, 5, 16]
      (∀ j, 0 < q j) ∧ Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)) ∧
        (∀ j, a j ^ q j = 1) ∧ (∀ j, b j ^ q j = 1) ∧ threeRowDet a b = 0 ∧
        ¬ ((∀ j, a j = 1) ∨ (∀ j, b j = 1) ∨ a = b ∨
          (a 0 = 1 ∧ b 0 = 1 ∧ a 1 = 1 ∧ b 1 = 1) ∨
          (a 0 = 1 ∧ b 0 = 1 ∧ a 2 = 1 ∧ b 2 = 1) ∨
          (a 1 = 1 ∧ b 1 = 1 ∧ a 2 = 1 ∧ b 2 = 1)) := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  refine ⟨inferInstance, ?_⟩
  dsimp only
  have hcop : Pairwise (fun i j : Fin 3 ↦ Nat.Coprime (![2, 3, 5] i) (![2, 3, 5] j)) :=
    show ∀ i j : Fin 3, i ≠ j → Nat.Coprime (![2, 3, 5] i) (![2, 3, 5] j) by decide
  refine ⟨by decide, hcop, by decide, by decide, ?_, ?_⟩
  · rw [threeRowDet_eq]
    decide
  · rintro (h1 | h2 | h3 | h4 | h5 | h6)
    · exact absurd (h1 1) (by decide)
    · exact absurd (h2 0) (by decide)
    · exact absurd (congrFun h3 0) (by decide)
    · exact absurd h4.2.1 (by decide)
    · exact absurd h5.2.1 (by decide)
    · exact absurd h6.1 (by decide)

end SharpnessAndNonVacuity

end rootsOfUnity
