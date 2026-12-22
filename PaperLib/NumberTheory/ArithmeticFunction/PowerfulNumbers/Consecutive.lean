module

public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.SquarefreeCube
public import PaperLib.RingTheory.UniqueFactorizationDomain.Powerful

import Mathlib.Tactic.Positivity

/-!
# Powerful-Number Bridges and Consecutive Powerful Conjectures

This module bridges the monoid predicate `PaperLib.Monoid.IsPowerful`
(`PaperLib.RingTheory.UniqueFactorizationDomain.Powerful`) with the canonical `r`-full predicates
`PaperLib.Nat.IsRFull 2` and `PaperLib.Int.IsRFull 2` and Golomb square--cube carriers
`PaperLib.Nat.powerfulSquarePart` and `Nat.squarefreeCore`
(`PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Basic`,
`PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.SquarefreeCube`), and formalizes
canonical open conjectures on consecutive powerful numbers and shifted powers under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Bridges over `ℕ`**: equivalence
   `PaperLib.Monoid.IsPowerful n ↔ 0 < n ∧ PaperLib.Nat.IsRFull 2 n`,
   factorization characterization, power-product closure, and transfer of Golomb's unique
   `a ^ 2 * b ^ 3` representation (`PaperLib.Nat.existsUnique_sq_mul_cube_of_isPowerful`,
   `PaperLib.Nat.powerfulSquarePart_sq_mul_squarefreeCore_cube_of_isPowerful`) from
   `SquarefreeCube`.
2. **Positive powerful integers (`PaperLib.Int.IsPowerfulPos`)**: defined directly via
   `0 < z ∧ PaperLib.Int.IsRFull 2 z`, with bridges to `PaperLib.Monoid.IsPowerful z.natAbs`,
   `PaperLib.Monoid.IsPowerful z`, prime-square divisibility, multiplicative/power closure, and
   Golomb's `a ^ 2 * b ^ 3` representation over `ℤ`.
3. **Canonical open conjectures and conditional implications**:
   - `PaperLib.Nat.ErdosMollinWalshConjecture`: no three consecutive positive integers are all
     powerful (P. Erdős, *Publ. Math. Debrecen* 23 (1976), 271–282; R. A. Mollin and P. G. Walsh,
     *Internat. J. Math. Math. Sci.* 9 (1986), 801–806), together with its `IsRFull 2` bridge and
     the consecutive powerful pair benchmark `(8, 9)`.
   - `PaperLib.Nat.PowSubOneNotPowerfulConjecture`: `x ^ n - 1` is never powerful for `x > 1` and
     `n > 2` (J. She, 2025), together with its `IsRFull 2` bridge, conditional implications for
     cube-centered powerful triplets and the `a > 2` regime of Catalan's equation, and sharpness of
     `n > 2` at `3 ^ 2 - 1 = 8`.

## Main declarations

- `PaperLib.Nat.isPowerful_iff_pos_and_isRFull_two`, `PaperLib.Nat.pos_of_isPowerful`,
  `PaperLib.Nat.isRFull_two_of_isPowerful`, `PaperLib.Nat.not_isPowerful_of_prime`,
  `PaperLib.Nat.isPowerful_iff_factorization`, `PaperLib.Nat.isPowerful_pow_of_two_le`,
  `PaperLib.Nat.isPowerful_sq_mul_cube`,
  `PaperLib.Nat.powerfulSquarePart_sq_mul_squarefreeCore_cube_of_isPowerful`,
  `PaperLib.Nat.isPowerful_iff_exists_sq_mul_cube_squarefree`,
  `PaperLib.Nat.existsUnique_sq_mul_cube_of_isPowerful`, `PaperLib.Nat.not_isPowerful_ten`:
  bridges between `PaperLib.Monoid.IsPowerful` and `PaperLib.Nat.IsRFull 2` / Golomb
  square--cube carriers.
- `PaperLib.Int.IsPowerfulPos`, `PaperLib.Int.isPowerfulPos_def`,
  `PaperLib.Int.isPowerfulPos_iff`, `PaperLib.Int.isPowerfulPos_iff_monoid_isPowerful_natAbs`,
  `PaperLib.Int.isPowerfulPos_iff_monoid_isPowerful`, `PaperLib.Int.isPowerfulPos_natCast_iff`,
  `PaperLib.Int.isPowerfulPos_iff_dvd`, `PaperLib.Int.IsPowerfulPos.pos`,
  `PaperLib.Int.IsPowerfulPos.ne_zero`, `PaperLib.Int.IsPowerfulPos.isRFull_two`,
  `PaperLib.Int.isPowerfulPos_one`, `PaperLib.Int.not_isPowerfulPos_zero`,
  `PaperLib.Int.IsPowerfulPos.mul`, `PaperLib.Int.IsPowerfulPos.pow`,
  `PaperLib.Int.isPowerfulPos_sq_mul_cube`,
  `PaperLib.Int.isPowerfulPos_iff_exists_sq_mul_cube_squarefree`:
  positive powerful integers bridged to `PaperLib.Int.IsRFull 2` and
  `PaperLib.Monoid.IsPowerful`.
- `PaperLib.Nat.ErdosMollinWalshConjecture`, `PaperLib.Nat.erdosMollinWalshConjecture_def`,
  `PaperLib.Nat.erdosMollinWalshConjecture_iff`,
  `PaperLib.Nat.erdosMollinWalshConjecture_iff_isRFull_two`,
  `PaperLib.Nat.exists_isPowerful_and_succ_isPowerful`,
  `PaperLib.Nat.PowSubOneNotPowerfulConjecture`,
  `PaperLib.Nat.powSubOneNotPowerfulConjecture_def`,
  `PaperLib.Nat.powSubOneNotPowerfulConjecture_iff`,
  `PaperLib.Nat.powSubOneNotPowerfulConjecture_iff_isRFull_two`,
  `PaperLib.Nat.PowSubOneNotPowerfulConjecture.not_powerful_triplet_around_cube`,
  `PaperLib.Nat.PowSubOneNotPowerfulConjecture.pow_ne_pow_add_one`,
  `PaperLib.Nat.isPowerful_three_sq_sub_one`:
  canonical open-conjecture predicates, conditional implications, and sharpness witnesses.

## References

* Jialai She, *Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square
  Factors*, arXiv:2507.16828 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Bridges between `PaperLib.Monoid.IsPowerful` and `PaperLib.Nat.IsRFull 2` -/

namespace PaperLib.Nat

/-- A natural number `n` satisfies `PaperLib.Monoid.IsPowerful n` if and only if `0 < n` and
`PaperLib.Nat.IsRFull 2 n`. -/
theorem isPowerful_iff_pos_and_isRFull_two {n : ℕ} :
    PaperLib.Monoid.IsPowerful n ↔ 0 < n ∧ IsRFull 2 n := by
  rw [PaperLib.Nat.isPowerful_iff, _root_.Nat.pos_iff_ne_zero, isRFull_iff]

/-- Every powerful natural number is positive. -/
theorem pos_of_isPowerful {n : ℕ} (hn : PaperLib.Monoid.IsPowerful n) : 0 < n :=
  _root_.Nat.pos_of_ne_zero hn.ne_zero

/-- Every powerful natural number is `2`-full (`PaperLib.Nat.IsRFull 2`). -/
theorem isRFull_two_of_isPowerful {n : ℕ} (hn : PaperLib.Monoid.IsPowerful n) : IsRFull 2 n :=
  (isPowerful_iff_pos_and_isRFull_two.mp hn).2

/-- No prime number is powerful. -/
theorem not_isPowerful_of_prime {p : ℕ} (hp : p.Prime) : ¬ PaperLib.Monoid.IsPowerful p :=
  fun h ↦ not_isRFull_prime hp (by decide) (isRFull_two_of_isPowerful h)

/-- Factorization characterization of powerfulness: `n` is powerful if and only if `0 < n` and
every prime-power exponent `n.factorization p` is either `0` or at least `2`. -/
theorem isPowerful_iff_factorization {n : ℕ} :
    PaperLib.Monoid.IsPowerful n ↔
      0 < n ∧ ∀ p : ℕ, n.factorization p = 0 ∨ 2 ≤ n.factorization p := by
  rw [isPowerful_iff_pos_and_isRFull_two]
  refine and_congr_right fun hn ↦ ?_
  rw [isRFull_iff_le_factorization hn.ne']
  refine ⟨fun h p ↦ ?_, fun h p hp hpn ↦ ?_⟩
  · by_cases hp : p.Prime
    · by_cases hpn : p ∣ n
      · exact Or.inr (h p hp hpn)
      · exact Or.inl (_root_.Nat.factorization_eq_zero_of_not_dvd hpn)
    · exact Or.inl (_root_.Nat.factorization_eq_zero_of_not_prime n hp)
  · have hpos : 0 < n.factorization p := hp.factorization_pos_of_dvd hn.ne' hpn
    exact (h p).resolve_left hpos.ne'

/-- For `0 < x` and `2 ≤ k`, the perfect power `x ^ k` is powerful. -/
theorem isPowerful_pow_of_two_le {x k : ℕ} (hx : 0 < x) (hk : 2 ≤ k) :
    PaperLib.Monoid.IsPowerful (x ^ k) :=
  PaperLib.Monoid.isPowerful_pow_of_ne_zero hx.ne' hk

/-- Every product `a ^ 2 * b ^ 3` with `0 < a` and `0 < b` is powerful. -/
theorem isPowerful_sq_mul_cube {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PaperLib.Monoid.IsPowerful (a ^ 2 * b ^ 3) :=
  (isPowerful_pow_of_two_le ha (by decide)).mul (isPowerful_pow_of_two_le hb (by decide))

/-- Canonical Golomb identity for `PaperLib.Monoid.IsPowerful`: every powerful natural number `n`
equals `(PaperLib.Nat.powerfulSquarePart n) ^ 2 * (Nat.squarefreeCore n) ^ 3`. -/
theorem powerfulSquarePart_sq_mul_squarefreeCore_cube_of_isPowerful
    {n : ℕ} (hn : PaperLib.Monoid.IsPowerful n) :
    (powerfulSquarePart n) ^ 2 * (_root_.Nat.squarefreeCore n) ^ 3 = n :=
  powerfulSquarePart_sq_mul_squarefreeCore_cube (isRFull_two_of_isPowerful hn)

/-- Golomb's existence characterization for `PaperLib.Monoid.IsPowerful`: a natural number `n` is
powerful if and only if `n = a ^ 2 * b ^ 3` for positive `a, b` with `b` squarefree. -/
theorem isPowerful_iff_exists_sq_mul_cube_squarefree {n : ℕ} :
    PaperLib.Monoid.IsPowerful n ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ n = a ^ 2 * b ^ 3 := by
  constructor
  · intro hn
    obtain ⟨a, b, ha, hb, hsf, heq⟩ :=
      (isRFull_two_iff_exists_sq_mul_cube (pos_of_isPowerful hn)).mp
        (isRFull_two_of_isPowerful hn)
    exact ⟨a, b, ha, hb, hsf, heq.symm⟩
  · rintro ⟨a, b, ha, hb, _, rfl⟩
    exact isPowerful_sq_mul_cube ha hb

/-- Golomb's unique `a ^ 2 * b ^ 3` representation theorem for `PaperLib.Monoid.IsPowerful`: every
powerful natural number `n` admits a unique pair `(a, b) : ℕ × ℕ` with `0 < a`, `0 < b`,
`Squarefree b`, and `a ^ 2 * b ^ 3 = n`. -/
theorem existsUnique_sq_mul_cube_of_isPowerful {n : ℕ} (hn : PaperLib.Monoid.IsPowerful n) :
    ∃! p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree p.2 ∧ p.1 ^ 2 * p.2 ^ 3 = n :=
  existsUnique_sq_mul_cube_of_isRFull_two (pos_of_isPowerful hn) (isRFull_two_of_isPowerful hn)

/-- `10 = 2 * 5` is not powerful (showing the consecutive powerful pair `(8, 9)` does not extend
to `10`). -/
theorem not_isPowerful_ten : ¬ PaperLib.Monoid.IsPowerful 10 := by
  intro h
  have h4 : 2 ^ 2 ∣ 10 :=
    (isRFull_iff.mp (isRFull_two_of_isPowerful h)) 2 _root_.Nat.prime_two (by decide)
  revert h4
  decide

end PaperLib.Nat

/-! ### 2. Positive Powerful Integers -/

namespace PaperLib.Int

/-- An integer `z` is a **positive powerful integer** if `0 < z` and
`PaperLib.Int.IsRFull 2 z`. -/
@[expose]
def IsPowerfulPos (z : ℤ) : Prop :=
  0 < z ∧ IsRFull 2 z

/-- Definitional equality for `PaperLib.Int.IsPowerfulPos`. -/
lemma isPowerfulPos_def (z : ℤ) :
    IsPowerfulPos z = (0 < z ∧ IsRFull 2 z) :=
  rfl

/-- Unfolding characterization of `PaperLib.Int.IsPowerfulPos` via `PaperLib.Int.IsRFull 2`. -/
theorem isPowerfulPos_iff {z : ℤ} :
    IsPowerfulPos z ↔ 0 < z ∧ IsRFull 2 z :=
  Iff.rfl

/-- Bridge between `PaperLib.Int.IsPowerfulPos` and `PaperLib.Monoid.IsPowerful z.natAbs`. -/
theorem isPowerfulPos_iff_monoid_isPowerful_natAbs {z : ℤ} :
    IsPowerfulPos z ↔ 0 < z ∧ PaperLib.Monoid.IsPowerful z.natAbs := by
  rw [isPowerfulPos_iff, isRFull_natAbs_iff, PaperLib.Nat.isPowerful_iff_pos_and_isRFull_two]
  constructor
  · rintro ⟨hz, hr⟩
    exact ⟨hz, _root_.Int.natAbs_pos.mpr hz.ne', hr⟩
  · rintro ⟨hz, _, hr⟩
    exact ⟨hz, hr⟩

/-- Bridge between `PaperLib.Int.IsPowerfulPos` and `PaperLib.Monoid.IsPowerful` over `ℤ`. -/
theorem isPowerfulPos_iff_monoid_isPowerful {z : ℤ} :
    IsPowerfulPos z ↔ 0 < z ∧ PaperLib.Monoid.IsPowerful z := by
  rw [isPowerfulPos_iff, isRFull_iff, PaperLib.Monoid.isPowerful_iff]
  refine and_congr_right fun hz ↦ ?_
  simp only [hz.ne', ne_eq, not_false_eq_true, true_and]
  constructor
  · intro h p hp hpz
    have hp_nat : p.natAbs.Prime :=
      _root_.Nat.prime_iff_prime_int.mpr ((_root_.Int.associated_natAbs p).prime_iff.mp hp.prime)
    have hdvd_nat : (p.natAbs : ℤ) ∣ z := _root_.Int.natAbs_dvd.mpr hpz
    have hsq : ((p.natAbs : ℤ) ^ 2) ∣ z := h p.natAbs hp_nat hdvd_nat
    simpa [_root_.Int.natAbs_sq] using hsq
  · intro h p hp hpz
    exact h (p : ℤ) (_root_.Nat.prime_iff_prime_int.mp hp).irreducible hpz

/-- Compatibility of `PaperLib.Int.IsPowerfulPos` with `Nat.cast`. -/
@[simp]
theorem isPowerfulPos_natCast_iff {n : ℕ} :
    IsPowerfulPos (n : ℤ) ↔ PaperLib.Monoid.IsPowerful n := by
  rw [isPowerfulPos_iff, _root_.Int.natCast_pos, isRFull_natCast_iff,
    PaperLib.Nat.isPowerful_iff_pos_and_isRFull_two]

/-- Every positive powerful integer is positive. -/
theorem IsPowerfulPos.pos {z : ℤ} (hz : IsPowerfulPos z) : 0 < z :=
  hz.1

/-- Every positive powerful integer is nonzero. -/
theorem IsPowerfulPos.ne_zero {z : ℤ} (hz : IsPowerfulPos z) : z ≠ 0 :=
  hz.pos.ne'

/-- Every positive powerful integer satisfies `PaperLib.Int.IsRFull 2`. -/
theorem IsPowerfulPos.isRFull_two {z : ℤ} (hz : IsPowerfulPos z) : IsRFull 2 z :=
  hz.2

/-- `1` is a positive powerful integer. -/
@[simp]
theorem isPowerfulPos_one : IsPowerfulPos 1 :=
  isPowerfulPos_natCast_iff.mpr PaperLib.Nat.isPowerful_one

/-- `0` is not a positive powerful integer. -/
@[simp]
theorem not_isPowerfulPos_zero : ¬ IsPowerfulPos 0 :=
  fun h ↦ _root_.Int.lt_irrefl 0 h.pos

/-- Divisibility characterization of `PaperLib.Int.IsPowerfulPos`: `z` is a positive powerful
integer if and only if `0 < z` and `(p : ℤ) ^ 2 ∣ z` for every prime `p : ℕ` with
`(p : ℤ) ∣ z`. -/
theorem isPowerfulPos_iff_dvd {z : ℤ} :
    IsPowerfulPos z ↔ 0 < z ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ z → (p : ℤ) ^ 2 ∣ z := by
  rw [isPowerfulPos_iff, isRFull_iff]

/-- The product of two positive powerful integers is a positive powerful integer. -/
theorem IsPowerfulPos.mul {w z : ℤ} (hw : IsPowerfulPos w) (hz : IsPowerfulPos z) :
    IsPowerfulPos (w * z) := by
  rw [isPowerfulPos_iff_monoid_isPowerful_natAbs] at hw hz ⊢
  exact ⟨_root_.Int.mul_pos hw.1 hz.1, by rw [_root_.Int.natAbs_mul]; exact hw.2.mul hz.2⟩

/-- Any natural-number power of a positive powerful integer is a positive powerful integer. -/
theorem IsPowerfulPos.pow {z : ℤ} (hz : IsPowerfulPos z) (k : ℕ) :
    IsPowerfulPos (z ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_ne k 1 with rfl | hk1
    · simpa using hz
    · rw [isPowerfulPos_iff_monoid_isPowerful_natAbs] at hz ⊢
      exact ⟨pow_pos hz.1 k, by rw [_root_.Int.natAbs_pow]; exact hz.2.pow (by omega)⟩

/-- For positive integers `a > 0` and `b > 0`, `a ^ 2 * b ^ 3` is a positive powerful integer. -/
theorem isPowerfulPos_sq_mul_cube {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    IsPowerfulPos (a ^ 2 * b ^ 3) := by
  rw [isPowerfulPos_iff_monoid_isPowerful_natAbs]
  refine ⟨mul_pos (sq_pos_of_pos ha) (pow_pos hb 3), ?_⟩
  rw [_root_.Int.natAbs_mul, _root_.Int.natAbs_pow, _root_.Int.natAbs_pow]
  exact PaperLib.Nat.isPowerful_sq_mul_cube
    (_root_.Int.natAbs_pos.mpr ha.ne') (_root_.Int.natAbs_pos.mpr hb.ne')

/-- Golomb's representation theorem over `ℤ`: an integer `z` is a positive powerful integer if
and only if `0 < z` and `z = a ^ 2 * b ^ 3` for some integers `a, b` with `b` squarefree. -/
theorem isPowerfulPos_iff_exists_sq_mul_cube_squarefree {z : ℤ} :
    IsPowerfulPos z ↔ 0 < z ∧ ∃ a b : ℤ, Squarefree b ∧ z = a ^ 2 * b ^ 3 := by
  constructor
  · intro hz
    refine ⟨hz.pos, ?_⟩
    obtain ⟨a, b, -, -, hb_sf, hab⟩ :=
      (PaperLib.Nat.isRFull_two_iff_exists_sq_mul_cube
        (_root_.Int.natAbs_pos.mpr hz.ne_zero)).mp
        (isRFull_natAbs_iff.mp hz.isRFull_two)
    refine ⟨(a : ℤ), (b : ℤ), _root_.Int.squarefree_natCast.mpr hb_sf, ?_⟩
    have hcast : ((z.natAbs : ℕ) : ℤ) = (a : ℤ) ^ 2 * (b : ℤ) ^ 3 := by
      exact_mod_cast hab.symm
    rwa [_root_.Int.natAbs_of_nonneg hz.pos.le] at hcast
  · rintro ⟨hz_pos, a, b, -, hz_eq⟩
    rw [isPowerfulPos_iff_monoid_isPowerful_natAbs]
    refine ⟨hz_pos, ?_⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hz_eq
      omega
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hz_eq
      omega
    rw [hz_eq, _root_.Int.natAbs_mul, _root_.Int.natAbs_pow, _root_.Int.natAbs_pow]
    exact PaperLib.Nat.isPowerful_sq_mul_cube
      (_root_.Int.natAbs_pos.mpr ha0) (_root_.Int.natAbs_pos.mpr hb0)

end PaperLib.Int

/-! ### 3. Canonical Open Conjectures and Conditional Implications -/

namespace PaperLib.Nat

/-- **The Erdős–Mollin–Walsh conjecture** (P. Erdős, *Publ. Math. Debrecen* 23 (1976), 271–282;
R. A. Mollin and P. G. Walsh, *Internat. J. Math. Math. Sci.* 9 (1986), 801–806): there exist no
three consecutive positive integers that are all powerful. -/
@[expose]
def ErdosMollinWalshConjecture : Prop :=
  ¬ ∃ n : ℕ,
    PaperLib.Monoid.IsPowerful n ∧ PaperLib.Monoid.IsPowerful (n + 1) ∧
      PaperLib.Monoid.IsPowerful (n + 2)

/-- Definitional equality for `PaperLib.Nat.ErdosMollinWalshConjecture`. -/
lemma erdosMollinWalshConjecture_def :
    ErdosMollinWalshConjecture =
      (¬ ∃ n : ℕ,
        PaperLib.Monoid.IsPowerful n ∧ PaperLib.Monoid.IsPowerful (n + 1) ∧
          PaperLib.Monoid.IsPowerful (n + 2)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.ErdosMollinWalshConjecture`. -/
theorem erdosMollinWalshConjecture_iff :
    ErdosMollinWalshConjecture ↔
      ¬ ∃ n : ℕ,
        PaperLib.Monoid.IsPowerful n ∧ PaperLib.Monoid.IsPowerful (n + 1) ∧
          PaperLib.Monoid.IsPowerful (n + 2) :=
  Iff.rfl

/-- Equivalent `PaperLib.Nat.IsRFull 2` formulation of
`PaperLib.Nat.ErdosMollinWalshConjecture`. -/
theorem erdosMollinWalshConjecture_iff_isRFull_two :
    ErdosMollinWalshConjecture ↔
      ¬ ∃ n : ℕ, 0 < n ∧ IsRFull 2 n ∧ IsRFull 2 (n + 1) ∧ IsRFull 2 (n + 2) := by
  rw [erdosMollinWalshConjecture_iff]
  refine not_congr (exists_congr fun n ↦ ?_)
  simp only [isPowerful_iff_pos_and_isRFull_two]
  constructor
  · rintro ⟨⟨hn0, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hn0, h0, h1, h2⟩
  · rintro ⟨hn0, h0, h1, h2⟩
    exact ⟨⟨hn0, h0⟩, ⟨by omega, h1⟩, ⟨by omega, h2⟩⟩

/-- Two-consecutive benchmark: there exist consecutive powerful natural numbers, witnessed by `8`
and `9`. -/
theorem exists_isPowerful_and_succ_isPowerful :
    ∃ n : ℕ, PaperLib.Monoid.IsPowerful n ∧ PaperLib.Monoid.IsPowerful (n + 1) :=
  ⟨8, PaperLib.Nat.isPowerful_eight, PaperLib.Nat.isPowerful_nine⟩

/-- **The $x^n - 1$ non-powerfulness conjecture** (J. She, 2025): for every integer `x > 1` and
every exponent `n > 2`, the integer `x ^ n - 1` is not powerful. -/
@[expose]
def PowSubOneNotPowerfulConjecture : Prop :=
  ∀ x n : ℕ, 1 < x → 2 < n → ¬ PaperLib.Monoid.IsPowerful (x ^ n - 1)

/-- Definitional equality for `PaperLib.Nat.PowSubOneNotPowerfulConjecture`. -/
lemma powSubOneNotPowerfulConjecture_def :
    PowSubOneNotPowerfulConjecture =
      (∀ x n : ℕ, 1 < x → 2 < n → ¬ PaperLib.Monoid.IsPowerful (x ^ n - 1)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.PowSubOneNotPowerfulConjecture`. -/
theorem powSubOneNotPowerfulConjecture_iff :
    PowSubOneNotPowerfulConjecture ↔
      ∀ x n : ℕ, 1 < x → 2 < n → ¬ PaperLib.Monoid.IsPowerful (x ^ n - 1) :=
  Iff.rfl

/-- Equivalent `PaperLib.Nat.IsRFull 2` formulation of
`PaperLib.Nat.PowSubOneNotPowerfulConjecture`. -/
theorem powSubOneNotPowerfulConjecture_iff_isRFull_two :
    PowSubOneNotPowerfulConjecture ↔
      ∀ x n : ℕ, 1 < x → 2 < n → ¬ IsRFull 2 (x ^ n - 1) := by
  rw [powSubOneNotPowerfulConjecture_iff]
  refine forall₄_congr fun x n hx hn ↦ ?_
  have hgt : 1 < x ^ n := one_lt_pow₀ hx (by omega)
  rw [isPowerful_iff_pos_and_isRFull_two]
  exact not_congr ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- Assuming `PaperLib.Nat.PowSubOneNotPowerfulConjecture`, no integer `x` yields a consecutive
triplet `(x ^ 3 - 1, x ^ 3, x ^ 3 + 1)` of positive powerful integers. -/
theorem PowSubOneNotPowerfulConjecture.not_powerful_triplet_around_cube
    (hconj : PowSubOneNotPowerfulConjecture) :
    ∀ x : ℤ,
      ¬ (PaperLib.Int.IsPowerfulPos (x ^ 3 - 1) ∧ PaperLib.Int.IsPowerfulPos (x ^ 3) ∧
          PaperLib.Int.IsPowerfulPos (x ^ 3 + 1)) := by
  intro x h
  have h1 := h.1
  have hx3 : (1 : ℤ) < x ^ 3 := by
    have hpos := h1.pos
    omega
  have hx1 : (1 : ℤ) < x := by
    by_contra! hle
    rcases le_or_gt x 0 with hx0 | hx0
    · have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      have hcube : x ^ 3 ≤ 0 := by
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos hx2 hx0
      omega
    · have hx_eq : x = 1 := by omega
      subst hx_eq
      simp at hx3
  set m : ℕ := x.toNat
  have hm_cast : (m : ℤ) = x := _root_.Int.toNat_of_nonneg (by omega)
  have hm_gt : 1 < m := by omega
  have hm3_ge : 1 ≤ m ^ 3 := _root_.Nat.one_le_pow 3 m (by omega)
  have hpow_cast : x ^ 3 - 1 = ((m ^ 3 - 1 : ℕ) : ℤ) := by
    rw [← hm_cast, _root_.Int.natCast_sub hm3_ge, _root_.Nat.cast_pow, _root_.Nat.cast_one]
  rw [hpow_cast, PaperLib.Int.isPowerfulPos_natCast_iff] at h1
  exact hconj m 3 hm_gt (by decide) h1

/-- Assuming `PaperLib.Nat.PowSubOneNotPowerfulConjecture`, `x ^ a ≠ y ^ b + 1` whenever
`1 < x`, `1 < y`, `2 < a`, and `1 < b` (the `a > 2` regime of Catalan's equation / Mihăilescu's
theorem). -/
theorem PowSubOneNotPowerfulConjecture.pow_ne_pow_add_one
    (hconj : PowSubOneNotPowerfulConjecture) {x y a b : ℕ}
    (hx : 1 < x) (hy : 1 < y) (ha : 2 < a) (hb : 1 < b) : x ^ a ≠ y ^ b + 1 := by
  intro heq
  have hsub : x ^ a - 1 = y ^ b := by omega
  have hpow : PaperLib.Monoid.IsPowerful (x ^ a - 1) := by
    rw [hsub]
    exact isPowerful_pow_of_two_le (by omega) hb
  exact hconj x a hx ha hpow

/-- Sharpness of the exponent bound `2 < n` in `PaperLib.Nat.PowSubOneNotPowerfulConjecture`: at
`n = 2` and `x = 3`, `3 ^ 2 - 1 = 8` is powerful. -/
theorem isPowerful_three_sq_sub_one : PaperLib.Monoid.IsPowerful (3 ^ 2 - 1) := by
  simpa using PaperLib.Nat.isPowerful_eight

end PaperLib.Nat
