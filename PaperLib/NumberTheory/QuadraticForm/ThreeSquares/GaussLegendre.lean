module

public import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Defs

import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Reduction
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The Gauss–Legendre Three-Square Theorem

This module constructs determinant-$1$ bordered ternary integer matrices and combines Hermite's
$\mathrm{SL}_3(\mathbb{Z})$ unimodular ternary Gram factorization
(`PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Reduction`) with Dirichlet's theorem on
primes in arithmetic progressions and Jacobi reciprocity to prove the unconditional
**Gauss–Legendre Three-Square Theorem** over $\mathbb{N}$ and $\mathbb{Z}$ together with its
parity corollaries.

## Main declarations

- `Matrix.ternaryBordered`, `Matrix.ternaryBordered_def`, `Matrix.isSymm_ternaryBordered`,
  `Matrix.det_ternaryBordered`, `Matrix.det_ternaryBordered_eq_one`,
  `Matrix.dotProduct_mulVec_ternaryBordered_pos`:
  bordered symmetric $3 \times 3$ integer matrices
  $\bigl(\begin{smallmatrix} a & c & 0 \\ c & b & 1 \\ 0 & 1 & m \end{smallmatrix}\bigr)$,
  their determinant identity $m(ab - c^2) - a$, and positive-definiteness criterion.
- `Int.exists_sq_add_sq_add_sq_of_mul_sub_eq_one`, `Nat.exists_prime_gt_and_emod_four_mul_eq`,
  `Nat.isSumThreeSquares_of_mod_four_eq_one`, `Nat.isSumThreeSquares_of_mod_four_eq_two`,
  `Nat.isSumThreeSquares_of_mod_eight_eq_three`,
  `Nat.isSumThreeSquares_of_not_isThreeSquareExceptional`:
  reduction of three-square representability to bordered determinant-$1$ matrices, Dirichlet prime
  selection, congruence cases modulo $4$ and $8$, and $4$-adic descent.
- `Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional`, `Nat.isSumThreeSquares_tfae`,
  `Nat.exists_sq_add_sq_add_sq_iff`, `Int.exists_sq_add_sq_add_sq_natCast_iff`,
  `Int.exists_sq_add_sq_add_sq_iff`, `Int.exists_fin_three_sum_sq_tfae`,
  `Int.exists_fin_three_sum_sq_eq_iff_exists_sq_add_sq_add_sq`,
  `Int.exists_fin_three_sum_sq_eq_iff_isSumThreeSquares_toNat`,
  `Int.exists_fin_three_sum_sq_eq_iff_not_isThreeSquareExceptional_toNat`,
  `Int.exists_fin_three_sum_sq_eq_iff_nonneg_and_forall_ne_four_pow_mul`:
  the unconditional Gauss–Legendre Three-Square Theorem and equivalent characterizations over
  $\mathbb{N}$ and $\mathbb{Z}$.
- `Nat.exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three`,
  `Nat.exists_sq_add_sq_add_two_mul_sq_of_odd`:
  representation of $8n + 3$ as a sum of three odd squares and representation of odd natural
  numbers by $x^2 + y^2 + 2z^2$.

## References

* Rob Burns, *Factorials and Legendre's three-square theorem*, arXiv:2101.01567 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section GaussLegendreTheorem

namespace Matrix

/-- The symmetric bordered $3 \times 3$ integer matrix
$\bigl(\begin{smallmatrix} a & c & 0 \\ c & b & 1 \\ 0 & 1 & m \end{smallmatrix}\bigr)$
associated to $m, a, b, c \in \mathbb{Z}$. -/
def ternaryBordered (m a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![a, c, 0], ![c, b, 1], ![0, 1, m]]

/-- Defining formula for `Matrix.ternaryBordered`. -/
theorem ternaryBordered_def (m a b c : ℤ) :
    ternaryBordered m a b c = Matrix.of ![![a, c, 0], ![c, b, 1], ![0, 1, m]] := rfl

/-- The $(0, 0)$ entry of `Matrix.ternaryBordered m a b c` is $a$. -/
@[simp, grind =] theorem ternaryBordered_zero_zero (m a b c : ℤ) :
    ternaryBordered m a b c 0 0 = a := rfl

/-- The $(0, 1)$ entry of `Matrix.ternaryBordered m a b c` is $c$. -/
@[simp, grind =] theorem ternaryBordered_zero_one (m a b c : ℤ) :
    ternaryBordered m a b c 0 1 = c := rfl

/-- The $(0, 2)$ entry of `Matrix.ternaryBordered m a b c` is $0$. -/
@[simp, grind =] theorem ternaryBordered_zero_two (m a b c : ℤ) :
    ternaryBordered m a b c 0 2 = 0 := rfl

/-- The $(1, 0)$ entry of `Matrix.ternaryBordered m a b c` is $c$. -/
@[simp, grind =] theorem ternaryBordered_one_zero (m a b c : ℤ) :
    ternaryBordered m a b c 1 0 = c := rfl

/-- The $(1, 1)$ entry of `Matrix.ternaryBordered m a b c` is $b$. -/
@[simp, grind =] theorem ternaryBordered_one_one (m a b c : ℤ) :
    ternaryBordered m a b c 1 1 = b := rfl

/-- The $(1, 2)$ entry of `Matrix.ternaryBordered m a b c` is $1$. -/
@[simp, grind =] theorem ternaryBordered_one_two (m a b c : ℤ) :
    ternaryBordered m a b c 1 2 = 1 := rfl

/-- The $(2, 0)$ entry of `Matrix.ternaryBordered m a b c` is $0$. -/
@[simp, grind =] theorem ternaryBordered_two_zero (m a b c : ℤ) :
    ternaryBordered m a b c 2 0 = 0 := rfl

/-- The $(2, 1)$ entry of `Matrix.ternaryBordered m a b c` is $1$. -/
@[simp, grind =] theorem ternaryBordered_two_one (m a b c : ℤ) :
    ternaryBordered m a b c 2 1 = 1 := rfl

/-- The $(2, 2)$ entry of `Matrix.ternaryBordered m a b c` is $m$. -/
@[simp, grind =] theorem ternaryBordered_two_two (m a b c : ℤ) :
    ternaryBordered m a b c 2 2 = m := rfl

/-- For $m, a, b, c \in \mathbb{Z}$, `Matrix.ternaryBordered` at $(m, a, b, c)$ is symmetric. -/
theorem isSymm_ternaryBordered (m a b c : ℤ) : (ternaryBordered m a b c).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- For $m, a, b, c \in \mathbb{Z}$, the determinant of `Matrix.ternaryBordered` at $(m, a, b, c)$
equals $m(ab - c^2) - a$. -/
@[simp, grind =] theorem det_ternaryBordered (m a b c : ℤ) :
    (ternaryBordered m a b c).det = m * (a * b - c ^ 2) - a := by
  rw [Matrix.det_fin_three]; simp only [Fin.isValue, ternaryBordered_zero_zero,
    ternaryBordered_zero_one, ternaryBordered_zero_two, ternaryBordered_one_zero,
    ternaryBordered_one_one, ternaryBordered_one_two, ternaryBordered_two_zero,
    ternaryBordered_two_one, ternaryBordered_two_two]; ring

/-- For $m, a, b, c \in \mathbb{Z}$ with $m(ab - c^2) - a = 1$, `Matrix.ternaryBordered` at
$(m, a, b, c)$ has determinant $1$. -/
theorem det_ternaryBordered_eq_one {m a b c : ℤ} (hdet : m * (a * b - c ^ 2) - a = 1) :
    (ternaryBordered m a b c).det = 1 := by rw [det_ternaryBordered, hdet]

/-- For $m, a, b, c \in \mathbb{Z}$ with $a > 0$, $ab - c^2 > 0$, and $m(ab - c^2) - a = 1$, the
matrix $B$ given by `Matrix.ternaryBordered` at $(m, a, b, c)$ satisfies $v^\top B v > 0$ for all
nonzero $v \in \mathbb{Z}^3$. -/
theorem dotProduct_mulVec_ternaryBordered_pos {m a b c : ℤ} (ha : 0 < a)
    (hq : 0 < a * b - c ^ 2) (hdet : m * (a * b - c ^ 2) - a = 1) {v : Fin 3 → ℤ}
    (hv : v ≠ 0) :
    0 < dotProduct v ((ternaryBordered m a b c).mulVec v) := by
  set q := a * b - c ^ 2
  have hid : a * q * dotProduct v ((ternaryBordered m a b c).mulVec v) =
      q * (a * v 0 + c * v 1) ^ 2 + (q * v 1 + a * v 2) ^ 2 + a * v 2 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      ternaryBordered_zero_zero, ternaryBordered_zero_one, ternaryBordered_zero_two,
      ternaryBordered_one_zero, ternaryBordered_one_one, ternaryBordered_one_two,
      ternaryBordered_two_zero, ternaryBordered_two_one, ternaryBordered_two_two]
    dsimp only [q]
    linear_combination a * v 2 ^ 2 * hdet
  by_contra! hle
  have hnonpos : a * q * dotProduct v ((ternaryBordered m a b c).mulVec v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hq).le hle
  rw [hid] at hnonpos
  have ht1 : 0 ≤ q * (a * v 0 + c * v 1) ^ 2 := mul_nonneg hq.le (sq_nonneg _)
  have ht2 : 0 ≤ (q * v 1 + a * v 2) ^ 2 := sq_nonneg _
  have ht3 : 0 ≤ a * v 2 ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have hz0 : v 2 = 0 :=
    sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith only [hnonpos, ht1, ht2, ht3] : a * v 2 ^ 2 = 0)).resolve_left
        ha.ne')
  have hy0 : v 1 = 0 := by
    have hqy : q * v 1 = 0 := by
      simpa [hz0] using
        sq_eq_zero_iff.mp (by linarith only [hnonpos, ht1, ht2, ht3] : (q * v 1 + a * v 2) ^ 2 = 0)
    exact (mul_eq_zero.mp hqy).resolve_left hq.ne'
  have hx0 : v 0 = 0 := by
    have hqx : (a * v 0 + c * v 1) ^ 2 = 0 :=
      (mul_eq_zero.mp
        (by linarith only [hnonpos, ht1, ht2, ht3] : q * (a * v 0 + c * v 1) ^ 2 = 0)).resolve_left
        hq.ne'
    have hax : a * v 0 = 0 := by simpa [hy0] using sq_eq_zero_iff.mp hqx
    exact (mul_eq_zero.mp hax).resolve_left ha.ne'
  exact hv (by ext i; fin_cases i <;> simp [hx0, hy0, hz0])

end Matrix

namespace Int

/-- For $m, a, b, c \in \mathbb{Z}$, if $a > 0$, $ab - c^2 > 0$, and $m(ab - c^2) - a = 1$, then
$m$ is a sum of three integer squares. -/
theorem exists_sq_add_sq_add_sq_of_mul_sub_eq_one {m a b c : ℤ} (ha : 0 < a)
    (hq : 0 < a * b - c ^ 2) (hdet : m * (a * b - c ^ 2) - a = 1) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  obtain ⟨R, _, hR⟩ := Matrix.exists_transpose_mul_self_of_isSymm_det_eq_one
    (Matrix.isSymm_ternaryBordered m a b c)
    (fun _ hv ↦ Matrix.dotProduct_mulVec_ternaryBordered_pos ha hq hdet hv)
    (Matrix.det_ternaryBordered_eq_one hdet)
  refine ⟨R 0 2, R 1 2, R 2 2, ?_⟩
  have h22 : (R.transpose * R) 2 2 = Matrix.ternaryBordered m a b c 2 2 :=
    congr_fun (congr_fun hR 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.ternaryBordered_two_two] at h22
  linarith [h22, show R 0 2 * R 0 2 + R 1 2 * R 1 2 + R 2 2 * R 2 2 =
    R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2 by ring]

end Int

namespace Nat

/-- For $m, r \in \mathbb{N}$ with $r < 4m$, $r \equiv 1 \pmod 4$, and $\gcd(r, m) = 1$, there
exists a prime $p > m$ with $p \equiv r \pmod{4m}$. -/
theorem exists_prime_gt_and_emod_four_mul_eq {m r : ℕ} (hr_lt : r < 4 * m) (hr4 : r % 4 = 1)
    (hcop : r.Coprime m) :
    ∃ p : ℕ, m < p ∧ p.Prime ∧ p % (4 * m) = r ∧ p % 4 = 1 ∧ Odd p := by
  have ha2 : r.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have ha_cop : r.Coprime (4 * m) := (by simpa using ha2.pow_right 2 : r.Coprime 4).mul_right hcop
  obtain ⟨p, hpm, hp, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq m (by omega : 4 * m ≠ 0) ha_cop
  have hp_rem : p % (4 * m) = r := by
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr_lt] at hp_mod
  have hp4 : p % 4 = 1 := by rw [← Nat.mod_mul_right_mod p 4 m, hp_rem, hr4]
  exact ⟨p, hpm, hp, hp_rem, hp4, Nat.odd_iff.mpr (by omega)⟩

private lemma coprime_of_mul_add_one_eq_mul {r m a b : ℕ} (h : a * r + 1 = b * m) :
    r.Coprime m := by
  refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ?_)
  have hd1 : Nat.gcd r m ∣ a * r := dvd_mul_of_dvd_right (Nat.gcd_dvd_left r m) a
  have hd2 : Nat.gcd r m ∣ b * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_right r m) b
  rw [← h] at hd2
  exact (Nat.dvd_add_right hd1).mp hd2

private lemma exists_dvd_sq_add_of_jacobiSym_neg_eq_one {m p : ℕ} (q : ℤ) (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (m : ℤ) * q - 1) (hJm : jacobiSym (-(m : ℤ)) p = 1) :
    ∃ c : ℤ, (p : ℤ) ∣ c ^ 2 + q := by
  obtain ⟨k, hk⟩ := hdvd
  have hmq_mod : ((m : ℤ) ^ 2 * (-q)) % (p : ℤ) = (-(m : ℤ)) % (p : ℤ) := by
    have hid : (m : ℤ) ^ 2 * (-q) = -(m : ℤ) + (p : ℤ) * (-(m : ℤ) * k) := by
      linear_combination -(m : ℤ) * hk
    rw [hid, Int.add_mul_emod_self_left]
  have hJprod : jacobiSym ((m : ℤ) ^ 2 * (-q)) p = 1 := by
    rw [jacobiSym.mod_left' hmq_mod, hJm]
  rw [jacobiSym.mul_left, jacobiSym.pow_left] at hJprod
  have hJq : jacobiSym (-q) p = 1 := by
    have hsq_nn : 0 ≤ jacobiSym (m : ℤ) p ^ 2 := sq_nonneg _
    have hJq_le : jacobiSym (-q) p ≤ 1 :=
      Int.le_of_dvd zero_lt_one ⟨jacobiSym (m : ℤ) p ^ 2, by rw [mul_comm, hJprod]⟩
    nlinarith only [hJprod, hsq_nn, hJq_le]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJq
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, sq, ← hr]; simp

private lemma isSumThreeSquares_of_prime_mul_eq_add_one {m p q_nat : ℕ} (hp : p.Prime)
    (hq_nat : p + 1 = m * q_nat) (hJm : jacobiSym (-(m : ℤ)) p = 1) :
    m.IsSumThreeSquares := by
  have hq_pos : 0 < (q_nat : ℤ) := by
    rcases eq_or_ne q_nat 0 with rfl | hq0
    · omega
    · exact_mod_cast Nat.pos_of_ne_zero hq0
  have hmk : (m : ℤ) * (q_nat : ℤ) = (p : ℤ) + 1 := by exact_mod_cast hq_nat.symm
  obtain ⟨c, b, hb⟩ :=
    exists_dvd_sq_add_of_jacobiSym_neg_eq_one (q_nat : ℤ) hp ⟨1, by linarith only [hmk]⟩ hJm
  have hqb : (p : ℤ) * b - c ^ 2 = (q_nat : ℤ) := by linarith only [hb]
  rw [isSumThreeSquares_iff_int]
  exact Int.exists_sq_add_sq_add_sq_of_mul_sub_eq_one (a := (p : ℤ)) (b := b) (c := c)
    (by exact_mod_cast hp.pos) (by linarith only [hqb, hq_pos]) (by rw [hqb]; linarith only [hmk])

/-- Every natural number $m$ satisfying $m \equiv 1 \pmod{4}$ is a sum of three squares. -/
theorem isSumThreeSquares_of_mod_four_eq_one {m : ℕ} (hm4 : m % 4 = 1) :
    m.IsSumThreeSquares := by
  rcases eq_or_ne m 1 with rfl | hm_ne
  · exact isSumThreeSquares_one
  · have hcop : (2 * m - 1).Coprime m :=
      coprime_of_mul_add_one_eq_mul (a := 1) (b := 2) (by omega)
    obtain ⟨p, _, hp, hp_rem, hp4, hp_odd⟩ :=
      exists_prime_gt_and_emod_four_mul_eq (by omega) (by omega) hcop
    have hp_dvd : m ∣ p + 1 := by
      refine Nat.dvd_of_mod_eq_zero ?_
      rw [Nat.add_mod, ← Nat.mod_mul_left_mod p 4 m, hp_rem, ← Nat.add_mod,
        show 2 * m - 1 + 1 = m * 2 by omega, Nat.mul_mod_right]
    obtain ⟨q_nat, hq_nat⟩ := hp_dvd
    have hmk : (m : ℤ) * (q_nat : ℤ) = (p : ℤ) + 1 := by exact_mod_cast hq_nat.symm
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    refine isSumThreeSquares_of_prime_mul_eq_add_one hp hq_nat ?_
    rw [jacobiSym.neg (m : ℤ) hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hp4]
    have hp_mod_m : (p : ℤ) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
      rw [show (p : ℤ) = -1 + (m : ℤ) * (q_nat : ℤ) by linarith only [hmk],
        Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' hp_mod_m, jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_one_mod_four hm4]

/-- Every natural number $m$ satisfying $m \equiv 2 \pmod{4}$ is a sum of three squares. -/
theorem isSumThreeSquares_of_mod_four_eq_two {m : ℕ} (hm4 : m % 4 = 2) :
    m.IsSumThreeSquares := by
  have hcop : (m - 1).Coprime m := coprime_of_mul_add_one_eq_mul (a := 1) (b := 1) (by omega)
  obtain ⟨p, _, hp, hp_rem, hp4, hp_odd⟩ :=
    exists_prime_gt_and_emod_four_mul_eq (by omega) (by omega) hcop
  have hp_dvd : m ∣ p + 1 := by
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [Nat.add_mod, ← Nat.mod_mul_left_mod p 4 m, hp_rem, ← Nat.add_mod,
      show m - 1 + 1 = m by omega, Nat.mod_self]
  obtain ⟨q_nat, hq_nat⟩ := hp_dvd
  have hmk : (m : ℤ) * (q_nat : ℤ) = (p : ℤ) + 1 := by exact_mod_cast hq_nat.symm
  set m' := m / 2
  have hm_eq : m = 2 * m' := by omega
  have hm'_odd : Odd m' := Nat.odd_iff.mpr (by omega)
  have hp8_eq : p % 8 = (m - 1) % 8 := by
    rw [← Nat.mod_mod_of_dvd p ⟨m', show 4 * m = 8 * m' by omega⟩, hp_rem]
  refine isSumThreeSquares_of_prime_mul_eq_add_one hp hq_nat ?_
  rw [jacobiSym.neg (m : ℤ) hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul, hm_eq,
    Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.at_two hp_odd,
    ZMod.χ₈_nat_eq_if_mod_eight, jacobiSym.quadratic_reciprocity_one_mod_four' hm'_odd hp4]
  have hp_mod_m' : (p : ℤ) % (m' : ℤ) = (-1 : ℤ) % (m' : ℤ) := by
    have hm'_cast : (m : ℤ) = 2 * (m' : ℤ) := by exact_mod_cast hm_eq
    rw [show (p : ℤ) = -1 + (m' : ℤ) * (2 * (q_nat : ℤ)) by
        rw [hm'_cast] at hmk
        linarith [hmk, show 2 * (m' : ℤ) * (q_nat : ℤ) = (m' : ℤ) * (2 * (q_nat : ℤ)) by ring],
      Int.add_mul_emod_self_left]
  rw [jacobiSym.mod_left' hp_mod_m', jacobiSym.at_neg_one hm'_odd]
  have hp2 : p % 2 ≠ 0 := by omega
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm'_odd) with hm'1 | hm'3
  · rw [ZMod.χ₄_nat_one_mod_four hm'1]; simp [hp2, show p % 8 = 1 by omega]
  · rw [ZMod.χ₄_nat_three_mod_four hm'3]; simp [hp2, show p % 8 = 5 by omega]

/-- Every natural number $m$ satisfying $m \equiv 3 \pmod{8}$ is a sum of three squares. -/
theorem isSumThreeSquares_of_mod_eight_eq_three {m : ℕ} (hm8 : m % 8 = 3) :
    m.IsSumThreeSquares := by
  set r0 := (m - 1) / 2
  have hcop : r0.Coprime m := coprime_of_mul_add_one_eq_mul (a := 2) (b := 1) (by omega)
  obtain ⟨p, _, hp, hp_rem, hp4, hp_odd⟩ :=
    exists_prime_gt_and_emod_four_mul_eq (by omega) (by omega) hcop
  have hp_dvd : m ∣ 2 * p + 1 := by
    have hp_div : 4 * m * (p / (4 * m)) + r0 = p := by
      rw [← hp_rem]; exact Nat.div_add_mod p (4 * m)
    generalize p / (4 * m) = s at hp_div
    have h2r : 2 * r0 + 1 = m := by omega
    exact ⟨8 * s + 1, by linarith⟩
  obtain ⟨q_nat, hq_nat⟩ := hp_dvd
  have hq_odd : q_nat % 2 = 1 := by
    rcases Nat.even_or_odd q_nat with ⟨s, rfl⟩ | hq1
    · rw [show m * (s + s) = 2 * (m * s) by ring] at hq_nat; omega
    · exact Nat.odd_iff.mp hq1
  set q : ℤ := (q_nat : ℤ)
  have hq_pos : 0 < q := by dsimp only [q]; exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hmk : (m : ℤ) * q = 2 * (p : ℤ) + 1 := by dsimp only [q]; exact_mod_cast hq_nat.symm
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hm4 : m % 4 = 3 := by omega
  have hJm : jacobiSym (-(m : ℤ)) p = 1 := by
    rw [jacobiSym.neg (m : ℤ) hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hp4]
    have h2m : jacobiSym 2 m = -1 := by
      rw [jacobiSym.at_two hm_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      have hm2 : m % 2 ≠ 0 := by omega
      simp [hm2, hm8]
    have h2p_m : jacobiSym (2 * (p : ℤ)) m = -1 := by
      have hp_mod_m : (2 * (p : ℤ)) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
        rw [show 2 * (p : ℤ) = -1 + (m : ℤ) * q by linarith only [hmk],
          Int.add_mul_emod_self_left]
      rw [jacobiSym.mod_left' hp_mod_m, jacobiSym.at_neg_one hm_odd,
        ZMod.χ₄_nat_three_mod_four hm4]
    rw [jacobiSym.mul_left, h2m] at h2p_m
    linarith only [h2p_m]
  obtain ⟨c₀, hdvd_p0⟩ :=
    exists_dvd_sq_add_of_jacobiSym_neg_eq_one q hp ⟨2, by linarith only [hmk]⟩ hJm
  set c : ℤ := if c₀ % 2 = 1 then c₀ else c₀ + (p : ℤ)
  have hdvd_p : (p : ℤ) ∣ c ^ 2 + q := by
    by_cases hc0 : c₀ % 2 = 1
    · simpa [c, hc0] using hdvd_p0
    · obtain ⟨k₀, hk₀⟩ := hdvd_p0
      refine ⟨k₀ + 2 * c₀ + (p : ℤ), ?_⟩
      simp only [c, hc0, ↓reduceIte]
      linear_combination hk₀
  have hc_odd : c % 2 = 1 := by
    dsimp only [c]
    split_ifs with hc0
    · exact hc0
    · have hp2 : (p : ℤ) % 2 = 1 := by omega
      omega
  have hdvd_2 : (2 : ℤ) ∣ c ^ 2 + q := by
    have hq2 : q % 2 = 1 := by dsimp only [q]; omega
    have hc_div : c = 2 * (c / 2) + 1 := by omega
    have hq_div : q = 2 * (q / 2) + 1 := by omega
    refine ⟨2 * (c / 2) ^ 2 + 2 * (c / 2) + q / 2 + 1, ?_⟩
    conv_lhs => rw [hc_div, hq_div]
    ring
  have hcop_2p : IsCoprime (2 : ℤ) (p : ℤ) := ⟨((p : ℤ) + 1) / 2, -1, by omega⟩
  obtain ⟨b, hb⟩ := hcop_2p.mul_dvd hdvd_2 hdvd_p
  have hqb : 2 * (p : ℤ) * b - c ^ 2 = q := by linarith only [hb]
  rw [isSumThreeSquares_iff_int]
  exact Int.exists_sq_add_sq_add_sq_of_mul_sub_eq_one (a := 2 * (p : ℤ)) (b := b) (c := c)
    (by omega) (by linarith only [hqb, hq_pos]) (by rw [hqb]; linarith only [hmk])

/-- Every natural number not of the form $4^k (8l + 7)$ with $k, l \in \mathbb{N}$ is representable
as a sum of three squares. -/
theorem isSumThreeSquares_of_not_isThreeSquareExceptional {n : ℕ}
    (hn : ¬ n.IsThreeSquareExceptional) : n.IsSumThreeSquares := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact isSumThreeSquares_zero
    · have hlt4 : n % 4 < 4 := Nat.mod_lt n (by decide)
      interval_cases h4 : n % 4
      · have hn_eq : n = 4 * (n / 4) := by omega
        have hn_lt : n / 4 < n := by omega
        have hnot : ¬ (n / 4).IsThreeSquareExceptional := fun hex ↦
          hn (hn_eq ▸ (four_mul_isThreeSquareExceptional_iff (n / 4)).mpr hex)
        exact hn_eq ▸ (four_mul_isSumThreeSquares_iff (n / 4)).mpr (ih (n / 4) hn_lt hnot)
      · exact isSumThreeSquares_of_mod_four_eq_one h4
      · exact isSumThreeSquares_of_mod_four_eq_two h4
      · have hn7 : n % 8 ≠ 7 := fun h7 ↦ hn (isThreeSquareExceptional_of_mod_eight_eq_seven h7)
        exact isSumThreeSquares_of_mod_eight_eq_three (by omega)

/-- A natural number $n$ is a sum of three squares if and only if $n$ is not of the form
$4^k (8l + 7)$ with $k, l \in \mathbb{N}$ (**Gauss–Legendre Three-Square Theorem**). -/
theorem isSumThreeSquares_iff_not_isThreeSquareExceptional (n : ℕ) :
    n.IsSumThreeSquares ↔ ¬ n.IsThreeSquareExceptional :=
  ⟨fun h hex ↦ hex.not_isSumThreeSquares h, isSumThreeSquares_of_not_isThreeSquareExceptional⟩

/-- For every $n \in \mathbb{N}$, representability of $n$ as a sum of three squares in
$\mathbb{N}$, representability of $(n : \mathbb{Z})$ as a sum of three squares in $\mathbb{Z}$, and
$n \notin \{4^k (8l + 7) \mid k, l \in \mathbb{N}\}$ are mutually equivalent. -/
theorem isSumThreeSquares_tfae (n : ℕ) :
    List.TFAE [n.IsSumThreeSquares, (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)),
      ¬ ∃ k l : ℕ, n = 4 ^ k * (8 * l + 7)] := by
  rw [← isThreeSquareExceptional_iff, ← isSumThreeSquares_iff_int,
    isSumThreeSquares_iff_not_isThreeSquareExceptional]
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> exact Iff.rfl

/-- For every $n \in \mathbb{N}$, there exist $a, b, c \in \mathbb{N}$ with $a^2 + b^2 + c^2 = n$
if and only if there do not exist $k, l \in \mathbb{N}$ with $n = 4^k (8l + 7)$. -/
theorem exists_sq_add_sq_add_sq_iff (n : ℕ) :
    (∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n) ↔ ¬ ∃ k l : ℕ, n = 4 ^ k * (8 * l + 7) := by
  rw [← isSumThreeSquares_iff, ← isThreeSquareExceptional_iff,
    isSumThreeSquares_iff_not_isThreeSquareExceptional]

private lemma sq_mod_four (t : ℕ) : t ^ 2 % 4 = t % 2 := by
  exact_mod_cast Int.sq_emod_four (t : ℤ)

/-- For every $n \in \mathbb{N}$, there exist odd integers $x, y, z \in \mathbb{Z}$ such that
$x^2 + y^2 + z^2 = 8n + 3$. -/
theorem exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three (n : ℕ) :
    ∃ x y z : ℤ, Odd x ∧ Odd y ∧ Odd z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 8 * (n : ℤ) + 3 := by
  have hnot : ¬ (8 * n + 3).IsThreeSquareExceptional :=
    not_isThreeSquareExceptional_of_mod_eight_eq_three (by omega)
  obtain ⟨a, b, c, habc⟩ := isSumThreeSquares_of_not_isThreeSquareExceptional hnot
  have ha8 := sq_emod_eight_mem a
  have hb8 := sq_emod_eight_mem b
  have hc8 := sq_emod_eight_mem c
  have ha4 := sq_mod_four a
  have hb4 := sq_mod_four b
  have hc4 := sq_mod_four c
  refine ⟨a, b, c, Int.odd_iff.mpr (by exact_mod_cast (by omega : a % 2 = 1)),
    Int.odd_iff.mpr (by exact_mod_cast (by omega : b % 2 = 1)),
    Int.odd_iff.mpr (by exact_mod_cast (by omega : c % 2 = 1)), ?_⟩
  exact_mod_cast habc

/-- For every odd $n \in \mathbb{N}$, there exist $x, y, z \in \mathbb{Z}$ such that
$x^2 + y^2 + 2z^2 = n$. -/
theorem exists_sq_add_sq_add_two_mul_sq_of_odd {n : ℕ} (hn : Odd n) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = (n : ℤ) := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
  have hnot : ¬ (2 * n).IsThreeSquareExceptional :=
    not_isThreeSquareExceptional_of_mod_four_eq_two (by omega)
  obtain ⟨a, b, c, habc⟩ := isSumThreeSquares_of_not_isThreeSquareExceptional hnot
  have ha4 := sq_mod_four a
  have hb4 := sq_mod_four b
  have hc4 := sq_mod_four c
  suffices hpair : ∃ u v w : ℕ, u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 0 ∧
      u ^ 2 + v ^ 2 + w ^ 2 = 2 * n by
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := hpair
    obtain ⟨z, rfl⟩ := Nat.dvd_of_mod_eq_zero hw
    set x : ℤ := ((u : ℤ) + (v : ℤ)) / 2
    set y : ℤ := ((u : ℤ) - (v : ℤ)) / 2
    have hux : 2 * x = (u : ℤ) + (v : ℤ) := by dsimp only [x]; omega
    have huy : 2 * y = (u : ℤ) - (v : ℤ) := by dsimp only [y]; omega
    have hcast : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (2 * (z : ℤ)) ^ 2 = 2 * (n : ℤ) := by
      exact_mod_cast huvw
    refine ⟨x, y, z, ?_⟩
    have hid : 4 * (x ^ 2 + y ^ 2 + 2 * (z : ℤ) ^ 2) =
        (2 * x) ^ 2 + (2 * y) ^ 2 + 2 * (2 * (z : ℤ)) ^ 2 := by ring
    have hid2 : ((u : ℤ) + (v : ℤ)) ^ 2 + ((u : ℤ) - (v : ℤ)) ^ 2 + 2 * (2 * (z : ℤ)) ^ 2 =
        2 * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (2 * (z : ℤ)) ^ 2) := by ring
    rw [hux, huy, hid2, hcast] at hid
    linarith only [hid]
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · exact ⟨b, c, a, by omega, by omega, ha0, by linarith only [habc]⟩
  · rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · exact ⟨a, c, b, ha1, by omega, hb0, by linarith only [habc]⟩
    · exact ⟨a, b, c, ha1, hb1, by omega, habc⟩

end Nat

namespace Int

/-- For every $n \in \mathbb{N}$, there exist $x, y, z \in \mathbb{Z}$ with $x^2 + y^2 + z^2 = n$
if and only if there do not exist $k, l \in \mathbb{N}$ with $n = 4^k (8l + 7)$. -/
theorem exists_sq_add_sq_add_sq_natCast_iff (n : ℕ) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) ↔
      ¬ ∃ k l : ℕ, n = 4 ^ k * (8 * l + 7) := by
  rw [← Nat.isSumThreeSquares_iff_int, ← Nat.isThreeSquareExceptional_iff,
    Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional]

/-- An integer $m \in \mathbb{Z}$ is the sum of squares of an indexed triple in $\mathbb{Z}^3$ if
and only if there exist $b_1, b_2, b_3 \in \mathbb{Z}$ such that $b_1^2 + b_2^2 + b_3^2 = m$. -/
theorem exists_fin_three_sum_sq_eq_iff_exists_sq_add_sq_add_sq (m : ℤ) :
    (∃ b : Fin 3 → ℤ, (∑ i, (b i) ^ 2) = m) ↔
      (∃ b₁ b₂ b₃ : ℤ, b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = m) := by
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b 0, b 1, b 2, ?_⟩, fun ⟨b₁, b₂, b₃, hb⟩ ↦ ⟨![b₁, b₂, b₃], ?_⟩⟩
  · simpa only [Fin.sum_univ_three] using hb
  · simpa only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using hb

/-- An integer $m \in \mathbb{Z}$ is the sum of squares of an indexed triple in $\mathbb{Z}^3$ if
and only if $0 \le m$ and `Int.toNat` of $m$ satisfies `Nat.IsSumThreeSquares`. -/
theorem exists_fin_three_sum_sq_eq_iff_isSumThreeSquares_toNat (m : ℤ) :
    (∃ b : Fin 3 → ℤ, (∑ i, (b i) ^ 2) = m) ↔ 0 ≤ m ∧ Nat.IsSumThreeSquares m.toNat := by
  rw [exists_fin_three_sum_sq_eq_iff_exists_sq_add_sq_add_sq, Nat.isSumThreeSquares_iff_int]
  refine ⟨fun ⟨b₁, b₂, b₃, hm⟩ ↦ ?_, fun ⟨hm, b₁, b₂, b₃, hb⟩ ↦ ⟨b₁, b₂, b₃, ?_⟩⟩
  · have hm0 : 0 ≤ m := hm ▸ by positivity
    exact ⟨hm0, b₁, b₂, b₃, by rw [Int.toNat_of_nonneg hm0, hm]⟩
  · rwa [Int.toNat_of_nonneg hm] at hb

/-- An integer $m \in \mathbb{Z}$ is the sum of squares of an indexed triple in $\mathbb{Z}^3$ if
and only if $0 \le m$ and `Int.toNat` of $m$ does not satisfy `Nat.IsThreeSquareExceptional`. -/
theorem exists_fin_three_sum_sq_eq_iff_not_isThreeSquareExceptional_toNat (m : ℤ) :
    (∃ b : Fin 3 → ℤ, (∑ i, (b i) ^ 2) = m) ↔
      0 ≤ m ∧ ¬ Nat.IsThreeSquareExceptional m.toNat := by
  rw [exists_fin_three_sum_sq_eq_iff_isSumThreeSquares_toNat,
    Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional]

/-- An integer $m \in \mathbb{Z}$ is the sum of squares of an indexed triple in $\mathbb{Z}^3$ if
and only if $0 \le m$ and $m \ne 4^k (8l + 7)$ for all $k, l \in \mathbb{N}$. -/
theorem exists_fin_three_sum_sq_eq_iff_nonneg_and_forall_ne_four_pow_mul (m : ℤ) :
    (∃ b : Fin 3 → ℤ, (∑ i, (b i) ^ 2) = m) ↔
      0 ≤ m ∧ ∀ k l : ℕ, m ≠ 4 ^ k * (8 * (l : ℤ) + 7) := by
  rw [exists_fin_three_sum_sq_eq_iff_not_isThreeSquareExceptional_toNat,
    Nat.isThreeSquareExceptional_iff]
  exact and_congr_right fun hm ↦ by
    simp only [← Nat.cast_inj (R := ℤ), Int.toNat_of_nonneg hm, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_add, not_exists, ne_eq]

/-- An integer $m \in \mathbb{Z}$ is representable as $x^2 + y^2 + z^2 = m$ if and only if
$0 \le m$ and $m \ne 4^k (8l + 7)$ for all $k, l \in \mathbb{N}$. -/
theorem exists_sq_add_sq_add_sq_iff (m : ℤ) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = m) ↔
      0 ≤ m ∧ ∀ k l : ℕ, m ≠ 4 ^ k * (8 * (l : ℤ) + 7) := by
  rw [← exists_fin_three_sum_sq_eq_iff_exists_sq_add_sq_add_sq,
    exists_fin_three_sum_sq_eq_iff_nonneg_and_forall_ne_four_pow_mul]

/-- For an arbitrary integer $m \in \mathbb{Z}$, representability as $\sum_{i=0}^{2} b_i^2$,
representability as $x^2 + y^2 + z^2$, nonnegativity with `m.toNat.IsSumThreeSquares`, and
nonnegativity with $m \ne 4^k (8l + 7)$ for all $k, l \in \mathbb{N}$ are mutually equivalent. -/
theorem exists_fin_three_sum_sq_tfae (m : ℤ) :
    List.TFAE [(∃ b : Fin 3 → ℤ, (∑ i, (b i) ^ 2) = m),
      (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = m),
      0 ≤ m ∧ m.toNat.IsSumThreeSquares,
      0 ≤ m ∧ ∀ k l : ℕ, m ≠ 4 ^ k * (8 * (l : ℤ) + 7)] := by
  rw [← exists_fin_three_sum_sq_eq_iff_exists_sq_add_sq_add_sq,
    ← exists_fin_three_sum_sq_eq_iff_isSumThreeSquares_toNat,
    ← exists_fin_three_sum_sq_eq_iff_nonneg_and_forall_ne_four_pow_mul]
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> exact Iff.rfl

end Int

end GaussLegendreTheorem
