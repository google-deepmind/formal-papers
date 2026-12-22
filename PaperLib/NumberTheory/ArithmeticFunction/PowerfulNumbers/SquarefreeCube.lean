module

public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Basic
public import PaperLib.NumberTheory.SmoothNumbers.Pell

import Mathlib.Tactic.Ring

/-!
# Squarefree-Core and Square-Cube Decompositions of Powerful Numbers

This module develops the canonical square-squarefree decomposition $n = a^2 b$ of positive natural
numbers and the refined canonical square-cube decomposition $n = a^2 b^3$ of powerful ($2$-full)
natural numbers with squarefree $b$, building on `PaperLib.Nat.IsRFull` from
`PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Basic` and `Nat.squarefreeCore` /
`Nat.squareRootPart` from `PaperLib.NumberTheory.SmoothNumbers.Pell`:
* `PaperLib.Nat.squarePart n`: the computable quotient-root
  $\lfloor\sqrt{n / \mathrm{squarefreeCore}(n)}\rfloor$, bridged to `Nat.squareRootPart n`,
  satisfying `(squarePart n) ^ 2 * squarefreeCore n = n`, prime-valuation formulas modulo and
  divided by `2`, characterization equivalences `PaperLib.Nat.squarefreeCore_eq_iff` and
  `PaperLib.Nat.squarePart_eq_iff`, and uniqueness `PaperLib.Nat.sq_mul_squarefree_eq_iff` /
  `PaperLib.Nat.existsUnique_sq_mul_squarefree`;
* `PaperLib.Nat.powerfulSquarePart n`: the computable quotient-root
  $\lfloor\sqrt{n / \mathrm{squarefreeCore}(n)^3}\rfloor$, satisfying
  `(powerfulSquarePart n) ^ 2 * (squarefreeCore n) ^ 3 = n` whenever `PaperLib.Nat.IsRFull 2 n`,
  together with prime-valuation formulas, characterizations
  `PaperLib.Nat.isRFull_two_iff_exists_sq_mul_cube` and
  `PaperLib.Nat.isRFull_two_iff_exists_pos_sq_mul_cube`, and uniqueness
  `PaperLib.Nat.sq_mul_cube_eq_iff` / `PaperLib.Nat.existsUnique_sq_mul_cube_of_isRFull_two`;
* cube-divisor quotient preservation (`PaperLib.Nat.div_cube_eq_sq_mul_cube_of_dvd`,
  `PaperLib.Nat.squarefree_div_of_dvd`, `PaperLib.Nat.isRFull_two_div_cube_of_dvd`,
  `PaperLib.Nat.div_cube_eq_of_isRFull_two`,
  `PaperLib.Nat.isRFull_two_div_cube_of_dvd_squarefreeCore`) and the prime-power valuation bound
  `PaperLib.Nat.le_three_mul_factorization_mul_of_pow_dvd_sq_mul_cube` (and its `padicValNat`
  counterpart) for products $a^2 b^3$;
* concrete positive and negative benchmark witnesses at `24 = 2 ^ 2 * 6` and
  `72 = 6 ^ 2 * 2 = 3 ^ 2 * 2 ^ 3`.

## Main declarations

- `PaperLib.Nat.squarePart`, `PaperLib.Nat.squarePart_def`,
  `PaperLib.Nat.squarePart_eq_squareRootPart`, `PaperLib.Nat.squarePart_sq_mul_squarefreeCore`,
  `PaperLib.Nat.sq_mul_squarefree_eq_iff`, `PaperLib.Nat.existsUnique_sq_mul_squarefree`,
  `PaperLib.Nat.squarefreeCore_eq_iff`, `PaperLib.Nat.squarePart_eq_iff`: canonical square part,
  uniqueness, and characterization of $n = a^2 b$ with squarefree $b$
- `PaperLib.Nat.IsRFull.pow`, `PaperLib.Nat.isRFull_pow_of_le`, `PaperLib.Nat.isRFull_two_sq`,
  `PaperLib.Nat.isRFull_two_cube`, `PaperLib.Nat.isRFull_two_sq_mul_cube`: closure of
  `PaperLib.Nat.IsRFull` under powers and square-cube products
- `PaperLib.Nat.powerfulSquarePart`, `PaperLib.Nat.powerfulSquarePart_def`,
  `PaperLib.Nat.powerfulSquarePart_sq_mul_squarefreeCore_cube`,
  `PaperLib.Nat.isRFull_two_iff_exists_sq_mul_cube`,
  `PaperLib.Nat.isRFull_two_iff_exists_pos_sq_mul_cube`, `PaperLib.Nat.sq_mul_cube_eq_iff`,
  `PaperLib.Nat.existsUnique_sq_mul_cube_of_isRFull_two`: canonical square-cube decomposition
  $n = a^2 b^3$ of powerful natural numbers and its uniqueness
- `PaperLib.Nat.squarefree_div_of_dvd`, `PaperLib.Nat.cube_dvd_sq_mul_cube_of_dvd`,
  `PaperLib.Nat.div_cube_eq_sq_mul_cube_of_dvd`, `PaperLib.Nat.isRFull_two_div_cube_of_dvd`,
  `PaperLib.Nat.div_cube_eq_of_isRFull_two`,
  `PaperLib.Nat.isRFull_two_div_cube_of_dvd_squarefreeCore`: preservation of powerfulness and
  squarefree cores under division by cubes of core divisors
- `PaperLib.Nat.le_three_mul_factorization_mul_of_pow_dvd_sq_mul_cube`,
  `PaperLib.Nat.le_three_mul_padicValNat_mul_of_pow_dvd_sq_mul_cube`: prime-valuation bound
  $\delta \le 3 v_p(ab)$ whenever $p^\delta \mid a^2 b^3$
- `PaperLib.Nat.squarefreeCore_seventyTwo`, `PaperLib.Nat.squarePart_seventyTwo`,
  `PaperLib.Nat.powerfulSquarePart_seventyTwo`, `PaperLib.Nat.squarefreeCore_twentyFour`,
  `PaperLib.Nat.squarePart_twentyFour`, `PaperLib.Nat.not_isRFull_two_twentyFour`: concrete
  benchmark decompositions

## References

* Tsz Ho Chan, *Arithmetic progressions among powerful numbers*, arXiv:2210.00281 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat (squarefreeCore squareRootPart squarefreeCore_pos squareRootPart_pos
  squarefree_squarefreeCore squarefreeCore_mul_sq_squareRootPart squareRootPart_sq_mul
  squareRootPart_eq_one_of_squarefree eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq
  squarefreeCore_eq_self_of_squarefree)

/-! ### Canonical Square-Squarefree Decomposition -/

section SquareSquarefree

/-- The squarefree core of `n` vanishes if and only if `n = 0`. -/
@[simp, grind =]
theorem squarefreeCore_eq_zero_iff {n : ℕ} : squarefreeCore n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hn
  exact (squarefreeCore_pos (Nat.pos_of_ne_zero hn)).ne' h

/-- For every nonzero natural number `n ≠ 0`, `squarefreeCore n ≠ 0`. -/
theorem squarefreeCore_ne_zero {n : ℕ} (hn : n ≠ 0) : squarefreeCore n ≠ 0 :=
  squarefreeCore_eq_zero_iff.not.mpr hn

private lemma factorization_eq_squarefreeCore_add_two_mul {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    n.factorization p =
      (squarefreeCore n).factorization p + 2 * (squareRootPart n).factorization p ∧
      (squarefreeCore n).factorization p ≤ 1 := by
  have hsfc : squarefreeCore n ≠ 0 := squarefreeCore_ne_zero hn
  have hsrp : (squareRootPart n) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (squareRootPart_pos (Nat.pos_of_ne_zero hn)).ne'
  refine ⟨?_, (squarefree_squarefreeCore hn).natFactorization_le_one p⟩
  conv_lhs => rw [← squarefreeCore_mul_sq_squareRootPart n]
  rw [Nat.factorization_mul hsfc hsrp, add_apply, Nat.factorization_pow,
    smul_apply, smul_eq_mul]

/-- Prime-factorization formula for `Nat.squarefreeCore`: at every `p : ℕ`, the multiplicity of `p`
in `squarefreeCore n` equals `n.factorization p % 2`. -/
theorem factorization_squarefreeCore (n p : ℕ) :
    (squarefreeCore n).factorization p = n.factorization p % 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨hfac, hle⟩ := factorization_eq_squarefreeCore_add_two_mul hn p
  omega

/-- Prime-factorization formula for `Nat.squareRootPart`: at every `p : ℕ`, the multiplicity of `p`
in `squareRootPart n` equals `n.factorization p / 2`. -/
theorem factorization_squareRootPart (n p : ℕ) :
    (squareRootPart n).factorization p = n.factorization p / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨hfac, hle⟩ := factorization_eq_squarefreeCore_add_two_mul hn p
  omega

/-- The *square part* (largest square-root factor) $a = \lfloor\sqrt{n / b}\rfloor$ of a natural
number `n`, where $b = \mathrm{squarefreeCore}(n)$, satisfying
`(squarePart n) ^ 2 * squarefreeCore n = n` for all `n : ℕ`. -/
@[expose] def squarePart (n : ℕ) : ℕ :=
  (n / squarefreeCore n).sqrt

/-- Explicit definition of `PaperLib.Nat.squarePart`. -/
theorem squarePart_def (n : ℕ) :
    squarePart n = (n / squarefreeCore n).sqrt :=
  rfl

/-- The square part of `0` is `0`. -/
@[simp, grind =]
theorem squarePart_zero : squarePart 0 = 0 := by
  simp [squarePart_def]

/-- The square part of `1` is `1`. -/
@[simp, grind =]
theorem squarePart_one : squarePart 1 = 1 := by
  simp [squarePart_def]

/-- The quotient-root definition `Nat.squarePart` coincides with the prime-factorization product
`Nat.squareRootPart` for every natural number `n`. -/
theorem squarePart_eq_squareRootPart (n : ℕ) :
    squarePart n = squareRootPart n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [squarePart_def]
  have hpos : 0 < squarefreeCore n := squarefreeCore_pos (Nat.pos_of_ne_zero hn)
  have hdiv : n / squarefreeCore n = squareRootPart n * squareRootPart n := by
    have hmul := (squarefreeCore_mul_sq_squareRootPart n).symm
    calc n / squarefreeCore n
      _ = (squarefreeCore n * (squareRootPart n) ^ 2) / squarefreeCore n :=
        congrArg (· / squarefreeCore n) hmul
      _ = squareRootPart n * squareRootPart n := by rw [Nat.mul_div_right _ hpos, sq]
  rw [hdiv, Nat.sqrt_eq]

/-- Canonical square-squarefree identity `(squarePart n) ^ 2 * squarefreeCore n = n` for every
natural number `n`. -/
@[simp, grind =]
theorem squarePart_sq_mul_squarefreeCore (n : ℕ) :
    (squarePart n) ^ 2 * squarefreeCore n = n := by
  rw [squarePart_eq_squareRootPart, mul_comm, squarefreeCore_mul_sq_squareRootPart]

/-- For every positive natural number `0 < n`, `squarePart n` is strictly positive. -/
theorem squarePart_pos {n : ℕ} (hn : 0 < n) : 0 < squarePart n := by
  rw [squarePart_eq_squareRootPart]
  exact squareRootPart_pos hn

/-- The square part of `n` vanishes if and only if `n = 0`. -/
@[simp, grind =]
theorem squarePart_eq_zero_iff {n : ℕ} : squarePart n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hn
  exact (squarePart_pos (Nat.pos_of_ne_zero hn)).ne' h

/-- For every `n : ℕ`, `(squarePart n) ^ 2` divides `n`. -/
theorem sq_squarePart_dvd (n : ℕ) : (squarePart n) ^ 2 ∣ n :=
  ⟨squarefreeCore n, (squarePart_sq_mul_squarefreeCore n).symm⟩

/-- For every `n : ℕ`, `squarePart n` divides `n`. -/
theorem squarePart_dvd (n : ℕ) : squarePart n ∣ n :=
  (dvd_pow_self _ two_ne_zero).trans (sq_squarePart_dvd n)

/-- Prime-factorization formula for `Nat.squarePart`: at every `p : ℕ`, the multiplicity of `p` in
`squarePart n` equals `n.factorization p / 2`. -/
theorem factorization_squarePart (n p : ℕ) :
    (squarePart n).factorization p = n.factorization p / 2 := by
  rw [squarePart_eq_squareRootPart, factorization_squareRootPart]

/-- Square-scaling homogeneity of `Nat.squarePart`: for all `m, n : ℕ`,
`squarePart (m ^ 2 * n) = m * squarePart n`. -/
theorem squarePart_sq_mul (m n : ℕ) :
    squarePart (m ^ 2 * n) = m * squarePart n := by
  rw [squarePart_eq_squareRootPart, squarePart_eq_squareRootPart, squareRootPart_sq_mul]

/-- If `n` is squarefree, then `squarePart n = 1`. -/
theorem squarePart_eq_one_of_squarefree {n : ℕ} (hn : Squarefree n) :
    squarePart n = 1 := by
  rw [squarePart_eq_squareRootPart, squareRootPart_eq_one_of_squarefree hn]

/-- Uniqueness equivalence for square-squarefree products: for positive `a₁, a₂` and squarefree
`b₁, b₂`, `a₁ ^ 2 * b₁ = a₂ ^ 2 * b₂` holds if and only if `a₁ = a₂` and `b₁ = b₂`. -/
theorem sq_mul_squarefree_eq_iff {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂) :
    a₁ ^ 2 * b₁ = a₂ ^ 2 * b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hn₁ : b₁ * a₁ ^ 2 ≠ 0 := mul_ne_zero hb₁.ne_zero (pow_ne_zero 2 ha₁.ne')
  have h1 := eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq hn₁ hb₁ ha₁ rfl
  have h2 := eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq hn₁ hb₂ ha₂
    (by rw [mul_comm b₂, ← h, mul_comm])
  exact ⟨h1.2.trans h2.2.symm, h1.1.trans h2.1.symm⟩

/-- Every positive natural number `n` admits a unique pair `(a, b)` of positive natural numbers
with `b` squarefree and `a ^ 2 * b = n`, namely `(squarePart n, squarefreeCore n)`. -/
theorem existsUnique_sq_mul_squarefree {n : ℕ} (hn : 0 < n) :
    ∃! p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree p.2 ∧ p.1 ^ 2 * p.2 = n := by
  refine ⟨(squarePart n, squarefreeCore n), ⟨squarePart_pos hn, squarefreeCore_pos hn,
    squarefree_squarefreeCore hn.ne', squarePart_sq_mul_squarefreeCore n⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, _, hb, hab⟩
  have heq := (sq_mul_squarefree_eq_iff ha (squarePart_pos hn) hb
    (squarefree_squarefreeCore hn.ne')).mp (hab.trans (squarePart_sq_mul_squarefreeCore n).symm)
  exact Prod.ext heq.1 heq.2

/-- Characterization of `Nat.squarefreeCore`: for any squarefree `b`, `squarefreeCore n = b` if and
only if `a ^ 2 * b = n` for some positive `a : ℕ`. -/
theorem squarefreeCore_eq_iff {n b : ℕ} (hb : Squarefree b) :
    squarefreeCore n = b ↔ ∃ a : ℕ, 0 < a ∧ a ^ 2 * b = n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hn0 : n ≠ 0 := by
      rintro rfl
      exact hb.ne_zero (by simpa using h.symm)
    exact ⟨squarePart n, squarePart_pos (Nat.pos_of_ne_zero hn0),
      by rw [← h, squarePart_sq_mul_squarefreeCore]⟩
  · rintro ⟨a, ha, rfl⟩
    have hn0 : b * a ^ 2 ≠ 0 := mul_ne_zero hb.ne_zero (pow_ne_zero 2 ha.ne')
    exact (eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq (n := a ^ 2 * b)
      (by rwa [mul_comm]) hb ha (mul_comm b (a ^ 2))).1.symm

/-- Characterization of `Nat.squarePart`: for `0 < a`, `squarePart n = a` if and only if
`a ^ 2 * b = n` for some squarefree `b : ℕ`. -/
theorem squarePart_eq_iff {n a : ℕ} (ha : 0 < a) :
    squarePart n = a ↔ ∃ b : ℕ, Squarefree b ∧ a ^ 2 * b = n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hn0 : n ≠ 0 := by
      rintro rfl
      exact ha.ne' (by simpa using h.symm)
    exact ⟨squarefreeCore n, squarefree_squarefreeCore hn0,
      by rw [← h, squarePart_sq_mul_squarefreeCore]⟩
  · rintro ⟨b, hb, rfl⟩
    have hn0 : a ^ 2 * b ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha.ne') hb.ne_zero
    rw [squarePart_eq_squareRootPart]
    exact (eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq hn0 hb ha
      (mul_comm b (a ^ 2))).2.symm

/-- Joint characterization of `(squarePart n, squarefreeCore n)`: for `0 < a` and squarefree `b`,
`squarePart n = a ∧ squarefreeCore n = b` if and only if `a ^ 2 * b = n`. -/
theorem squarePart_and_squarefreeCore_eq_iff {n a b : ℕ} (ha : 0 < a) (hb : Squarefree b) :
    squarePart n = a ∧ squarefreeCore n = b ↔ a ^ 2 * b = n := by
  refine ⟨?_, fun h ↦ ⟨(squarePart_eq_iff ha).mpr ⟨b, hb, h⟩,
    (squarefreeCore_eq_iff hb).mpr ⟨a, ha, h⟩⟩⟩
  rintro ⟨rfl, rfl⟩
  exact squarePart_sq_mul_squarefreeCore n

/-- A nonzero natural number `n` equals its own squarefree core if and only if `n` is
squarefree. -/
theorem squarefreeCore_eq_self_iff {n : ℕ} (hn : n ≠ 0) :
    squarefreeCore n = n ↔ Squarefree n :=
  ⟨fun h ↦ h ▸ squarefree_squarefreeCore hn, squarefreeCore_eq_self_of_squarefree⟩

/-- A nonzero natural number `n` has `squarePart n = 1` if and only if `n` is squarefree. -/
theorem squarePart_eq_one_iff {n : ℕ} (hn : n ≠ 0) :
    squarePart n = 1 ↔ Squarefree n := by
  refine ⟨fun h ↦ ?_, squarePart_eq_one_of_squarefree⟩
  have heq : squarefreeCore n = n := by
    simpa [h] using squarePart_sq_mul_squarefreeCore n
  exact heq ▸ squarefree_squarefreeCore hn

end SquareSquarefree

/-! ### Square-Cube Decomposition of Powerful (`2`-Full) Numbers -/

section PowerfulSquareCube

/-- Any power `n ^ k` of an `r`-full natural number `n` is `r`-full. -/
theorem IsRFull.pow {r n : ℕ} (hn : IsRFull r n) (k : ℕ) : IsRFull r (n ^ k) := by
  induction k with
  | zero => simpa using isRFull_one_right r
  | succ k ih =>
    rw [pow_succ]
    exact isRFull_mul ih hn

/-- Whenever `r ≤ k`, every `k`-th power `a ^ k` is `r`-full. -/
theorem isRFull_pow_of_le {r k : ℕ} (hrk : r ≤ k) (a : ℕ) : IsRFull r (a ^ k) := by
  rw [isRFull_iff]
  intro p hp hdvd
  exact (pow_dvd_pow p hrk).trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hdvd) k)

/-- Every perfect square `a ^ 2` is powerful (`2`-full). -/
theorem isRFull_two_sq (a : ℕ) : IsRFull 2 (a ^ 2) :=
  isRFull_pow_of_le le_rfl a

/-- Every perfect cube `b ^ 3` is powerful (`2`-full). -/
theorem isRFull_two_cube (b : ℕ) : IsRFull 2 (b ^ 3) :=
  isRFull_pow_of_le (by decide) b

/-- Every perfect cube `b ^ 3` is `3`-full. -/
theorem isRFull_three_cube (b : ℕ) : IsRFull 3 (b ^ 3) :=
  isRFull_pow_of_le le_rfl b

/-- Every square-cube product `a ^ 2 * b ^ 3` is powerful (`2`-full). -/
theorem isRFull_two_sq_mul_cube (a b : ℕ) : IsRFull 2 (a ^ 2 * b ^ 3) :=
  isRFull_mul (isRFull_two_sq a) (isRFull_two_cube b)

/-- The *powerful square part* $a = \lfloor\sqrt{n / b^3}\rfloor$ of a natural number `n`, where
$b = \mathrm{squarefreeCore}(n)$, satisfying
`(powerfulSquarePart n) ^ 2 * (squarefreeCore n) ^ 3 = n` whenever `n` is powerful (`2`-full). -/
@[expose] def powerfulSquarePart (n : ℕ) : ℕ :=
  (n / (squarefreeCore n) ^ 3).sqrt

/-- Explicit definition of `PaperLib.Nat.powerfulSquarePart`. -/
theorem powerfulSquarePart_def (n : ℕ) :
    powerfulSquarePart n = (n / (squarefreeCore n) ^ 3).sqrt :=
  rfl

/-- The powerful square part of `0` is `0`. -/
@[simp, grind =]
theorem powerfulSquarePart_zero : powerfulSquarePart 0 = 0 := by
  simp [powerfulSquarePart_def]

/-- The powerful square part of `1` is `1`. -/
@[simp, grind =]
theorem powerfulSquarePart_one : powerfulSquarePart 1 = 1 := by
  simp [powerfulSquarePart_def]

/-- When `n` is powerful (`2`-full), every odd-multiplicity prime factor of `n` has multiplicity at
least `3`, so `squarefreeCore n` divides `squarePart n`. -/
theorem squarefreeCore_dvd_squarePart {n : ℕ} (hn : IsRFull 2 n) :
    squarefreeCore n ∣ squarePart n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hsfc : squarefreeCore n ≠ 0 := squarefreeCore_ne_zero hn0
  have hsp : squarePart n ≠ 0 := (squarePart_pos (Nat.pos_of_ne_zero hn0)).ne'
  rw [← Nat.factorization_le_iff_dvd hsfc hsp]
  intro p
  rw [factorization_squarefreeCore, factorization_squarePart]
  by_cases hp : p.Prime
  · by_cases hpn : p ∣ n
    · have h2 : 2 ≤ n.factorization p := (isRFull_iff_le_factorization hn0).mp hn p hp hpn
      omega
    · have hnot : ¬ 1 ≤ n.factorization p := mt (hp.dvd_iff_one_le_factorization hn0).mpr hpn
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]

/-- For any powerful (`2`-full) natural number `n`,
`powerfulSquarePart n = squarePart n / squarefreeCore n`. -/
theorem powerfulSquarePart_eq_squarePart_div_squarefreeCore {n : ℕ} (hn : IsRFull 2 n) :
    powerfulSquarePart n = squarePart n / squarefreeCore n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hdvd : squarefreeCore n ∣ squarePart n := squarefreeCore_dvd_squarePart hn
  set a := squarePart n / squarefreeCore n
  have hsp : squarePart n = a * squarefreeCore n := (Nat.div_mul_cancel hdvd).symm
  have hn_eq : (squarefreeCore n) ^ 3 * (a * a) = n := by
    calc (squarefreeCore n) ^ 3 * (a * a)
      _ = (a * squarefreeCore n) ^ 2 * squarefreeCore n := by ring
      _ = (squarePart n) ^ 2 * squarefreeCore n := by rw [← hsp]
      _ = n := squarePart_sq_mul_squarefreeCore n
  have hc_pos : 0 < (squarefreeCore n) ^ 3 :=
    pow_pos (squarefreeCore_pos (Nat.pos_of_ne_zero hn0)) 3
  have hdiv : n / (squarefreeCore n) ^ 3 = a * a := by
    calc n / (squarefreeCore n) ^ 3
      _ = ((squarefreeCore n) ^ 3 * (a * a)) / (squarefreeCore n) ^ 3 :=
        congrArg (· / (squarefreeCore n) ^ 3) hn_eq.symm
      _ = a * a := Nat.mul_div_right _ hc_pos
  rw [powerfulSquarePart_def, hdiv, Nat.sqrt_eq]

/-- For any powerful (`2`-full) natural number `n`,
`powerfulSquarePart n * squarefreeCore n = squarePart n`. -/
theorem powerfulSquarePart_mul_squarefreeCore {n : ℕ} (hn : IsRFull 2 n) :
    powerfulSquarePart n * squarefreeCore n = squarePart n := by
  rw [powerfulSquarePart_eq_squarePart_div_squarefreeCore hn]
  exact Nat.div_mul_cancel (squarefreeCore_dvd_squarePart hn)

/-- Canonical square-cube identity: for every powerful (`2`-full) natural number `n`,
`(powerfulSquarePart n) ^ 2 * (squarefreeCore n) ^ 3 = n`. -/
theorem powerfulSquarePart_sq_mul_squarefreeCore_cube {n : ℕ} (hn : IsRFull 2 n) :
    (powerfulSquarePart n) ^ 2 * (squarefreeCore n) ^ 3 = n := by
  calc (powerfulSquarePart n) ^ 2 * (squarefreeCore n) ^ 3
    _ = (powerfulSquarePart n * squarefreeCore n) ^ 2 * squarefreeCore n := by ring
    _ = (squarePart n) ^ 2 * squarefreeCore n := by rw [powerfulSquarePart_mul_squarefreeCore hn]
    _ = n := squarePart_sq_mul_squarefreeCore n

/-- For every powerful (`2`-full) natural number `n`, `(squarefreeCore n) ^ 3` divides `n`. -/
theorem cube_squarefreeCore_dvd {n : ℕ} (hn : IsRFull 2 n) :
    (squarefreeCore n) ^ 3 ∣ n :=
  ⟨(powerfulSquarePart n) ^ 2, by rw [mul_comm, powerfulSquarePart_sq_mul_squarefreeCore_cube hn]⟩

/-- For every positive powerful (`2`-full) natural number `n`, `powerfulSquarePart n` is strictly
positive. -/
theorem powerfulSquarePart_pos {n : ℕ} (hn0 : 0 < n) (hn : IsRFull 2 n) :
    0 < powerfulSquarePart n := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hn0.ne' ?_
  simpa [h0] using (powerfulSquarePart_sq_mul_squarefreeCore_cube hn).symm

/-- Prime-factorization formula for `Nat.powerfulSquarePart` on a powerful (`2`-full) natural
number `n`: at every `p : ℕ`, `(powerfulSquarePart n).factorization p` equals
`(n.factorization p - 3 * (squarefreeCore n).factorization p) / 2`. -/
theorem factorization_powerfulSquarePart {n : ℕ} (hn : IsRFull 2 n) (p : ℕ) :
    (powerfulSquarePart n).factorization p =
      (n.factorization p - 3 * (squarefreeCore n).factorization p) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have ha0 : (powerfulSquarePart n) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (powerfulSquarePart_pos (Nat.pos_of_ne_zero hn0) hn).ne'
  have hb0 : (squarefreeCore n) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (squarefreeCore_ne_zero hn0)
  have hfac : n.factorization p =
      2 * (powerfulSquarePart n).factorization p + 3 * (squarefreeCore n).factorization p := by
    conv_lhs => rw [← powerfulSquarePart_sq_mul_squarefreeCore_cube hn]
    rw [Nat.factorization_mul ha0 hb0, add_apply, Nat.factorization_pow,
      Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  omega

/-- A positive natural number `n` is powerful (`2`-full) if and only if `n = a ^ 2 * b ^ 3` for
some positive natural numbers `a, b` with `b` squarefree. -/
theorem isRFull_two_iff_exists_sq_mul_cube {n : ℕ} (hn : 0 < n) :
    IsRFull 2 n ↔ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ a ^ 2 * b ^ 3 = n := by
  refine ⟨fun hfull ↦ ⟨powerfulSquarePart n, squarefreeCore n, powerfulSquarePart_pos hn hfull,
    squarefreeCore_pos hn, squarefree_squarefreeCore hn.ne',
    powerfulSquarePart_sq_mul_squarefreeCore_cube hfull⟩, ?_⟩
  rintro ⟨a, b, _, _, _, rfl⟩
  exact isRFull_two_sq_mul_cube a b

/-- A positive natural number `n` is powerful (`2`-full) if and only if `n = a ^ 2 * b ^ 3` for
some positive natural numbers `a, b`. -/
theorem isRFull_two_iff_exists_pos_sq_mul_cube {n : ℕ} (hn : 0 < n) :
    IsRFull 2 n ↔ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 * b ^ 3 = n := by
  refine ⟨fun hfull ↦ ?_, ?_⟩
  · obtain ⟨a, b, ha, hb, _, hab⟩ := (isRFull_two_iff_exists_sq_mul_cube hn).mp hfull
    exact ⟨a, b, ha, hb, hab⟩
  · rintro ⟨a, b, _, _, rfl⟩
    exact isRFull_two_sq_mul_cube a b

/-- A natural number `n` (including `0`) is powerful (`2`-full) if and only if `n = a ^ 2 * b ^ 3`
for some natural numbers `a, b`. -/
theorem isRFull_two_iff_exists_eq_sq_mul_cube {n : ℕ} :
    IsRFull 2 n ↔ ∃ a b : ℕ, n = a ^ 2 * b ^ 3 :=
  ⟨fun hn ↦ ⟨powerfulSquarePart n, squarefreeCore n,
    (powerfulSquarePart_sq_mul_squarefreeCore_cube hn).symm⟩,
    by rintro ⟨a, b, rfl⟩; exact isRFull_two_sq_mul_cube a b⟩

/-- Uniqueness equivalence for square-cube products with squarefree cube base: for positive
`a₁, a₂` and squarefree `b₁, b₂`, `a₁ ^ 2 * b₁ ^ 3 = a₂ ^ 2 * b₂ ^ 3` holds if and only if
`a₁ = a₂` and `b₁ = b₂`. -/
theorem sq_mul_cube_eq_iff {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂) :
    a₁ ^ 2 * b₁ ^ 3 = a₂ ^ 2 * b₂ ^ 3 ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hb₁_pos : 0 < b₁ := Nat.pos_of_ne_zero hb₁.ne_zero
  have hb₂_pos : 0 < b₂ := Nat.pos_of_ne_zero hb₂.ne_zero
  have hsq : (a₁ * b₁) ^ 2 * b₁ = (a₂ * b₂) ^ 2 * b₂ := by
    calc (a₁ * b₁) ^ 2 * b₁ = a₁ ^ 2 * b₁ ^ 3 := by ring
      _ = a₂ ^ 2 * b₂ ^ 3 := h
      _ = (a₂ * b₂) ^ 2 * b₂ := by ring
  obtain ⟨hab, rfl⟩ :=
    (sq_mul_squarefree_eq_iff (mul_pos ha₁ hb₁_pos) (mul_pos ha₂ hb₂_pos) hb₁ hb₂).mp hsq
  exact ⟨Nat.mul_right_cancel hb₁_pos hab, rfl⟩

/-- Every positive powerful (`2`-full) natural number `n` admits a unique pair `(a, b)` of positive
natural numbers with `b` squarefree and `a ^ 2 * b ^ 3 = n`, namely
`(powerfulSquarePart n, squarefreeCore n)`. -/
theorem existsUnique_sq_mul_cube_of_isRFull_two {n : ℕ} (hn0 : 0 < n) (hn : IsRFull 2 n) :
    ∃! p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree p.2 ∧ p.1 ^ 2 * p.2 ^ 3 = n := by
  refine ⟨(powerfulSquarePart n, squarefreeCore n),
    ⟨powerfulSquarePart_pos hn0 hn, squarefreeCore_pos hn0, squarefree_squarefreeCore hn0.ne',
      powerfulSquarePart_sq_mul_squarefreeCore_cube hn⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, _, hb, hab⟩
  have heq := (sq_mul_cube_eq_iff ha (powerfulSquarePart_pos hn0 hn) hb
    (squarefree_squarefreeCore hn0.ne')).mp
    (hab.trans (powerfulSquarePart_sq_mul_squarefreeCore_cube hn).symm)
  exact Prod.ext heq.1 heq.2

/-- Extracting `squarefreeCore` from `a ^ 2 * b ^ 3` when `0 < a` and `b` is squarefree yields
`b`. -/
theorem squarefreeCore_sq_mul_cube_of_squarefree {a b : ℕ} (ha : 0 < a) (hb : Squarefree b) :
    squarefreeCore (a ^ 2 * b ^ 3) = b := by
  refine (squarefreeCore_eq_iff hb).mpr ⟨a * b, mul_pos ha (Nat.pos_of_ne_zero hb.ne_zero), ?_⟩
  ring

/-- Extracting `powerfulSquarePart` from `a ^ 2 * b ^ 3` when `b` is squarefree yields `a`. -/
theorem powerfulSquarePart_sq_mul_cube_of_squarefree (a : ℕ) {b : ℕ} (hb : Squarefree b) :
    powerfulSquarePart (a ^ 2 * b ^ 3) = a := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have ha : 0 < a := Nat.pos_of_ne_zero ha0
  have hn0 : 0 < a ^ 2 * b ^ 3 :=
    mul_pos (pow_pos ha 2) (pow_pos (Nat.pos_of_ne_zero hb.ne_zero) 3)
  have hfull : IsRFull 2 (a ^ 2 * b ^ 3) := isRFull_two_sq_mul_cube a b
  exact ((sq_mul_cube_eq_iff (powerfulSquarePart_pos hn0 hfull) ha
    (squarefree_squarefreeCore hn0.ne') hb).mp
    (powerfulSquarePart_sq_mul_squarefreeCore_cube hfull)).1

/-- Joint characterization of `(powerfulSquarePart n, squarefreeCore n)` on powerful numbers: for
`0 < a` and squarefree `b`, `IsRFull 2 n ∧ powerfulSquarePart n = a ∧ squarefreeCore n = b` holds
if and only if `a ^ 2 * b ^ 3 = n`. -/
theorem powerfulSquarePart_and_squarefreeCore_eq_iff {n a b : ℕ} (ha : 0 < a) (hb : Squarefree b) :
    IsRFull 2 n ∧ powerfulSquarePart n = a ∧ squarefreeCore n = b ↔ a ^ 2 * b ^ 3 = n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hn, rfl, rfl⟩
    exact powerfulSquarePart_sq_mul_squarefreeCore_cube hn
  · rintro rfl
    exact ⟨isRFull_two_sq_mul_cube a b, powerfulSquarePart_sq_mul_cube_of_squarefree a hb,
      squarefreeCore_sq_mul_cube_of_squarefree ha hb⟩

end PowerfulSquareCube

/-! ### Cube-Divisor Quotients and Valuation Bounds -/

section DivisibilityAndValuations

/-- Any quotient `b / d` of a squarefree natural number `b` by a divisor `d ∣ b` is squarefree. -/
theorem squarefree_div_of_dvd {b d : ℕ} (hb : Squarefree b) (hdb : d ∣ b) :
    Squarefree (b / d) :=
  hb.squarefree_of_dvd (Nat.div_dvd_of_dvd hdb)

/-- If `p ∣ b`, then `p ^ 3` divides `a ^ 2 * b ^ 3`. -/
theorem cube_dvd_sq_mul_cube_of_dvd {a b p : ℕ} (hpb : p ∣ b) :
    p ^ 3 ∣ a ^ 2 * b ^ 3 :=
  (pow_dvd_pow_of_dvd hpb 3).trans (dvd_mul_left (b ^ 3) (a ^ 2))

/-- Dividing `a ^ 2 * b ^ 3` by `p ^ 3` for a divisor `p ∣ b` yields `a ^ 2 * (b / p) ^ 3`. -/
theorem div_cube_eq_sq_mul_cube_of_dvd {a b p : ℕ} (hpb : p ∣ b) :
    (a ^ 2 * b ^ 3) / p ^ 3 = a ^ 2 * (b / p) ^ 3 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain rfl : b = 0 := zero_dvd_iff.mp hpb
    simp
  have hp_pos : 0 < p ^ 3 := pow_pos (Nat.pos_of_ne_zero hp0) 3
  have hb_eq : b = p * (b / p) := (Nat.mul_div_cancel' hpb).symm
  have hprod : a ^ 2 * b ^ 3 = p ^ 3 * (a ^ 2 * (b / p) ^ 3) := by
    conv_lhs => rw [hb_eq]
    ring
  rw [hprod, Nat.mul_div_right _ hp_pos]

/-- Dividing `a ^ 2 * b ^ 3` by `p ^ 3` for a divisor `p ∣ b` preserves powerfulness (`2`-fullness).
-/
theorem isRFull_two_div_cube_of_dvd {a b p : ℕ} (hpb : p ∣ b) :
    IsRFull 2 ((a ^ 2 * b ^ 3) / p ^ 3) := by
  rw [div_cube_eq_sq_mul_cube_of_dvd hpb]
  exact isRFull_two_sq_mul_cube a (b / p)

/-- If `n` is powerful (`2`-full) and `p ∣ squarefreeCore n`, then `p ^ 3 ∣ n`. -/
theorem cube_dvd_of_isRFull_two_of_dvd_squarefreeCore {n p : ℕ} (hn : IsRFull 2 n)
    (hp : p ∣ squarefreeCore n) : p ^ 3 ∣ n := by
  rw [← powerfulSquarePart_sq_mul_squarefreeCore_cube hn]
  exact cube_dvd_sq_mul_cube_of_dvd hp

/-- If `n` is powerful (`2`-full) and `p ∣ squarefreeCore n`, then
`n / p ^ 3 = (powerfulSquarePart n) ^ 2 * (squarefreeCore n / p) ^ 3`. -/
theorem div_cube_eq_of_isRFull_two {n p : ℕ} (hn : IsRFull 2 n)
    (hp : p ∣ squarefreeCore n) :
    n / p ^ 3 = (powerfulSquarePart n) ^ 2 * (squarefreeCore n / p) ^ 3 := by
  calc n / p ^ 3
    _ = ((powerfulSquarePart n) ^ 2 * (squarefreeCore n) ^ 3) / p ^ 3 :=
      congrArg (· / p ^ 3) (powerfulSquarePart_sq_mul_squarefreeCore_cube hn).symm
    _ = (powerfulSquarePart n) ^ 2 * (squarefreeCore n / p) ^ 3 :=
      div_cube_eq_sq_mul_cube_of_dvd hp

/-- If `n` is powerful (`2`-full) and `p ∣ squarefreeCore n`, then `n / p ^ 3` remains powerful
(`2`-full). -/
theorem isRFull_two_div_cube_of_dvd_squarefreeCore {n p : ℕ} (hn : IsRFull 2 n)
    (hp : p ∣ squarefreeCore n) : IsRFull 2 (n / p ^ 3) := by
  rw [div_cube_eq_of_isRFull_two hn hp]
  exact isRFull_two_sq_mul_cube _ _

/-- If `n > 0` is powerful (`2`-full) and `p ∣ squarefreeCore n`, then dividing `n` by `p ^ 3`
divides its squarefree core by `p`. -/
theorem squarefreeCore_div_cube_of_isRFull_two {n p : ℕ} (hn0 : 0 < n) (hn : IsRFull 2 n)
    (hp : p ∣ squarefreeCore n) :
    squarefreeCore (n / p ^ 3) = squarefreeCore n / p := by
  rw [div_cube_eq_of_isRFull_two hn hp]
  exact squarefreeCore_sq_mul_cube_of_squarefree (powerfulSquarePart_pos hn0 hn)
    (squarefree_div_of_dvd (squarefree_squarefreeCore hn0.ne') hp)

/-- If `n > 0` is powerful (`2`-full) and `p ∣ squarefreeCore n`, then dividing `n` by `p ^ 3`
preserves `powerfulSquarePart`. -/
theorem powerfulSquarePart_div_cube_of_isRFull_two {n p : ℕ} (hn0 : 0 < n) (hn : IsRFull 2 n)
    (hp : p ∣ squarefreeCore n) :
    powerfulSquarePart (n / p ^ 3) = powerfulSquarePart n := by
  rw [div_cube_eq_of_isRFull_two hn hp]
  exact powerfulSquarePart_sq_mul_cube_of_squarefree (powerfulSquarePart n)
    (squarefree_div_of_dvd (squarefree_squarefreeCore hn0.ne') hp)

/-- Prime-power divisibility bound for square-cube products: if `a, b > 0`, `p` is prime, and
`p ^ δ ∣ a ^ 2 * b ^ 3`, then `δ ≤ 3 * (a * b).factorization p`. -/
theorem le_three_mul_factorization_mul_of_pow_dvd_sq_mul_cube {a b p δ : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hdvd : p ^ δ ∣ a ^ 2 * b ^ 3) :
    δ ≤ 3 * (a * b).factorization p := by
  have hprod0 : a ^ 2 * b ^ 3 ≠ 0 := (mul_pos (pow_pos ha 2) (pow_pos hb 3)).ne'
  have hle : δ ≤ (a ^ 2 * b ^ 3).factorization p :=
    (hp.pow_dvd_iff_le_factorization hprod0).mp hdvd
  rw [Nat.factorization_mul (pow_ne_zero 2 ha.ne') (pow_ne_zero 3 hb.ne'), add_apply,
    Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul] at hle
  rw [Nat.factorization_mul ha.ne' hb.ne', add_apply]
  omega

/-- `padicValNat` formulation of
`PaperLib.Nat.le_three_mul_factorization_mul_of_pow_dvd_sq_mul_cube`: if `a, b > 0`, `p` is prime,
and `p ^ δ ∣ a ^ 2 * b ^ 3`, then `δ ≤ 3 * padicValNat p (a * b)`. -/
theorem le_three_mul_padicValNat_mul_of_pow_dvd_sq_mul_cube {a b p δ : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hdvd : p ^ δ ∣ a ^ 2 * b ^ 3) :
    δ ≤ 3 * padicValNat p (a * b) := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def (a * b) hp]
  exact le_three_mul_factorization_mul_of_pow_dvd_sq_mul_cube ha hb hp hdvd

end DivisibilityAndValuations

/-! ### Concrete Benchmark Decompositions -/

section Witnesses

/-- Benchmark witness: `squarefreeCore 72 = 2` (`72 = 6 ^ 2 * 2`). -/
theorem squarefreeCore_seventyTwo : squarefreeCore 72 = 2 :=
  (squarefreeCore_eq_iff Nat.prime_two.squarefree).mpr ⟨6, by decide, by decide⟩

/-- Benchmark witness: `squarePart 72 = 6` (`72 = 6 ^ 2 * 2`). -/
theorem squarePart_seventyTwo : squarePart 72 = 6 :=
  (squarePart_eq_iff (by decide)).mpr ⟨2, Nat.prime_two.squarefree, by decide⟩

/-- Benchmark witness: `powerfulSquarePart 72 = 3` (`72 = 3 ^ 2 * 2 ^ 3`). -/
theorem powerfulSquarePart_seventyTwo : powerfulSquarePart 72 = 3 := by
  have h72 : (72 : ℕ) = 3 ^ 2 * 2 ^ 3 := rfl
  rw [h72]
  exact powerfulSquarePart_sq_mul_cube_of_squarefree 3 Nat.prime_two.squarefree

/-- Benchmark witness: `squarefreeCore 24 = 6` (`24 = 2 ^ 2 * 6`). -/
theorem squarefreeCore_twentyFour : squarefreeCore 24 = 6 :=
  (squarefreeCore_eq_iff (isRFree_two_iff_squarefree.mp isRFree_two_six)).mpr
    ⟨2, by decide, by decide⟩

/-- Benchmark witness: `squarePart 24 = 2` (`24 = 2 ^ 2 * 6`). -/
theorem squarePart_twentyFour : squarePart 24 = 2 :=
  (squarePart_eq_iff (by decide)).mpr ⟨6, isRFree_two_iff_squarefree.mp isRFree_two_six, by decide⟩

/-- Negative witness: `24 = 2 ^ 3 * 3` is not powerful (`2`-full) because `3 ∣ 24` and
`¬ 3 ^ 2 ∣ 24`. -/
theorem not_isRFull_two_twentyFour : ¬ IsRFull 2 24 :=
  not_isRFull_of_prime_dvd_of_not_pow_dvd Nat.prime_three (by decide) (by decide)

end Witnesses

end PaperLib.Nat
