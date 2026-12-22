module

public import TauCeti.NumberTheory.AbcConjecture

import Mathlib.Tactic.NormNum.Prime

/-!
# Constant-One Explicit `abc` Conjectures and Baker's `7 / 4` Inequality

This module formalizes the constant-`1` explicit `abc` conjecture at an arbitrary real exponent
`κ` (`PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent κ`) and Alan Baker's explicit
`7 / 4`-exponent `abc` conjecture (`PaperLib.NumberTheory.BakerExplicitAbcConjecture`) in
`namespace PaperLib.NumberTheory`, extending `TauCeti.NumberTheory.AbcConjecture`. All
characterizations, monotonicity laws, qualitative `abc` implications, positive benchmark witnesses,
algebraic radical evaluations, and Reyssat sharpness obstructions are proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.NumberTheory.ExplicitAbcBoundAt`: pointwise constant-`1` explicit `abc` predicate
  `max (max A B) C < rad(A B C) ^ κ` on natural-number triples.
- `PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent`: global constant-`1` explicit `abc`
  predicate at exponent `κ` over coprime positive integer triples `A + B = C`.
- `PaperLib.NumberTheory.BakerExplicitAbcConjecture`: Alan Baker's constant-`1` explicit `abc`
  conjecture at exponent `7 / 4` (`C ^ 4 < rad(A B C) ^ 7`).

## Main results

- `PaperLib.NumberTheory.explicitAbcBoundAt_def`, `PaperLib.NumberTheory.explicitAbcBoundAt_iff`,
  `PaperLib.NumberTheory.explicitAbcBoundAt_comm`,
  `PaperLib.NumberTheory.explicitAbcBoundAt_iff_lt_of_add_eq`,
  `PaperLib.NumberTheory.two_le_radical_of_add_eq`,
  `PaperLib.NumberTheory.ExplicitAbcBoundAt.mono`,
  `PaperLib.NumberTheory.ExplicitAbcBoundAt.of_le_of_lt`,
  `PaperLib.NumberTheory.explicitAbcBoundAt_of_le_radical_of_one_lt`: sum-order reduction, lower
  bound `2 ≤ rad(A B C)` on positive triples, and exponent monotonicity.
- `PaperLib.NumberTheory.explicitAbcConjectureWithExponent_def`,
  `PaperLib.NumberTheory.explicitAbcConjectureWithExponent_iff`,
  `PaperLib.NumberTheory.explicitAbcConjectureWithExponent_iff_forall_at`,
  `PaperLib.NumberTheory.explicitAbcConjectureWithExponent_iff_lt`,
  `PaperLib.NumberTheory.explicitAbcBoundAt_div_iff_pow_lt_pow`,
  `PaperLib.NumberTheory.explicitAbcBoundAt_div_iff_pow_lt_pow_of_add_eq`,
  `PaperLib.NumberTheory.explicitAbcConjectureWithExponent_div_iff_pow_lt_pow`,
  `PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent.mono`,
  `PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent.max_natAbs_lt_of_int_triple`,
  `PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent.max_natAbs_le_of_int_triple`,
  `PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent.abcConjectureWithExponent`:
  characterizations, rational-exponent integer-power equivalences, signed coprime integer triple
  consequences, and implication to `TauCeti.AbcConjectureWithExponent κ`.
- `PaperLib.NumberTheory.bakerExplicitAbcConjecture_def`,
  `PaperLib.NumberTheory.bakerExplicitAbcConjecture_iff`,
  `PaperLib.NumberTheory.explicitAbcBoundAt_seven_fourths_iff_pow_four_lt_pow_seven`,
  `PaperLib.NumberTheory.bakerExplicitAbcConjecture_iff_lt`,
  `PaperLib.NumberTheory.bakerExplicitAbcConjecture_iff_pow_four_lt_pow_seven`,
  `PaperLib.NumberTheory.BakerExplicitAbcConjecture.explicitAbcBoundAt`,
  `PaperLib.NumberTheory.BakerExplicitAbcConjecture.lt`,
  `PaperLib.NumberTheory.BakerExplicitAbcConjecture.max_lt`,
  `PaperLib.NumberTheory.BakerExplicitAbcConjecture.pow_four_lt_pow_seven`,
  `PaperLib.NumberTheory.BakerExplicitAbcConjecture.max_pow_four_lt_pow_seven`,
  `PaperLib.NumberTheory.BakerExplicitAbcConjecture.max_natAbs_lt_of_int_triple`,
  `PaperLib.NumberTheory.BakerExplicitAbcConjecture.max_natAbs_pow_four_lt_pow_seven_of_int_triple`,
  `PaperLib.NumberTheory.BakerExplicitAbcConjecture.abcConjectureWithExponent`:
  characterizations and eliminators for Alan Baker's `7 / 4` conjecture.
- `PaperLib.NumberTheory.radical_one_one_two`, `PaperLib.NumberTheory.radical_one_eight_nine`,
  `PaperLib.NumberTheory.radical_three_125_128`, `PaperLib.NumberTheory.radical_reyssat`,
  `PaperLib.NumberTheory.reyssat_triple_spec`,
  `PaperLib.NumberTheory.explicitAbcBoundAt_seven_fourths_one_one_two`,
  `PaperLib.NumberTheory.explicitAbcBoundAt_seven_fourths_one_eight_nine`,
  `PaperLib.NumberTheory.explicitAbcBoundAt_seven_fourths_three_125_128`,
  `PaperLib.NumberTheory.explicitAbcBoundAt_seven_fourths_reyssat`,
  `PaperLib.NumberTheory.not_explicitAbcBoundAt_one_one_one_two`,
  `PaperLib.NumberTheory.not_explicitAbcBoundAt_one_one_eight_nine`,
  `PaperLib.NumberTheory.not_explicitAbcBoundAt_seven_fifths_three_125_128`,
  `PaperLib.NumberTheory.not_explicitAbcBoundAt_eight_fifths_reyssat`,
  `PaperLib.NumberTheory.not_explicitAbcConjectureWithExponent_eight_fifths`,
  `PaperLib.NumberTheory.not_explicitAbcConjectureWithExponent_of_le_eight_fifths`,
  `PaperLib.NumberTheory.not_explicitAbcConjectureWithExponent_three_halves`,
  `PaperLib.NumberTheory.not_explicitAbcConjectureWithExponent_of_le_one`: algebraic evaluations of
  benchmark radicals and E. Reyssat's triple `2 + 3 ^ 10 * 109 = 23 ^ 5 = 6436343`
  (`rad = 15042`), positive witnesses at `κ = 7 / 4`, and unconditional refutations for `κ ≤ 8 / 5`.

## References

- A. Baker, *Logarithmic forms and the abc-conjecture*, in *Number Theory (Eger, 1996)*,
  Walter de Gruyter, Berlin, 1998, pp. 37–44.
- A. Baker, *Experiments on the abc-conjecture*, Publ. Math. Debrecen 65 (2004), 253–260.
- J. Oesterlé, *Nouvelles approches du « théorème » de Fermat*, Séminaire Bourbaki, exposé 694
  (1988), Astérisque 161–162, 165–186.
- C. L. Stewart and R. Tijdeman, *On the Oesterlé–Masser conjecture*, Monatsh. Math. 102 (1986),
  251–257.
* Luis H. Gallardo, Joshua Zelinsky, *A Note on a Result of Makowski*, arXiv:2310.07077 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open UniqueFactorizationMonoid TauCeti

namespace PaperLib.NumberTheory

/-! ### Pointwise and Global Constant-One Explicit `abc` Predicates -/

section ExplicitAbc

/-- **Pointwise constant-`1` explicit `abc` bound at exponent `κ`**: a natural-number triple
`(A, B, C)` satisfies `max (max A B) C < rad(A B C) ^ κ`, where `rad` is
`UniqueFactorizationMonoid.radical` on `ℕ`. -/
@[expose] def ExplicitAbcBoundAt (κ : ℝ) (A B C : ℕ) : Prop :=
  ((max (max A B) C : ℕ) : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ κ

/-- Definitional equality for `PaperLib.NumberTheory.ExplicitAbcBoundAt`. -/
theorem explicitAbcBoundAt_def (κ : ℝ) (A B C : ℕ) :
    ExplicitAbcBoundAt κ A B C =
      (((max (max A B) C : ℕ) : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ κ) := rfl

/-- Unfolding characterization of `PaperLib.NumberTheory.ExplicitAbcBoundAt`. -/
@[simp, grind =]
theorem explicitAbcBoundAt_iff (κ : ℝ) (A B C : ℕ) :
    ExplicitAbcBoundAt κ A B C ↔
      ((max (max A B) C : ℕ) : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ κ := Iff.rfl

/-- Symmetry of `PaperLib.NumberTheory.ExplicitAbcBoundAt` in the first two entries `A` and `B`. -/
theorem explicitAbcBoundAt_comm (κ : ℝ) (A B C : ℕ) :
    ExplicitAbcBoundAt κ A B C ↔ ExplicitAbcBoundAt κ B A C := by
  have hmax : max (max A B) C = max (max B A) C := by rw [max_comm A B]
  have hmul : A * B * C = B * A * C := by ring
  rw [explicitAbcBoundAt_iff, explicitAbcBoundAt_iff, hmax, hmul]

/-- When `A + B = C` in `ℕ`, the largest entry of `(A, B, C)` is `C`, so
`ExplicitAbcBoundAt κ A B C` reduces to `(C : ℝ) < rad(A B C) ^ κ`. -/
theorem explicitAbcBoundAt_iff_lt_of_add_eq {κ : ℝ} {A B C : ℕ} (hABC : A + B = C) :
    ExplicitAbcBoundAt κ A B C ↔ (C : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ κ := by
  have hmax : max (max A B) C = C := by omega
  rw [explicitAbcBoundAt_iff, hmax]

/-- Every positive natural-number triple `A + B = C` (`0 < A`, `0 < B`) satisfies
`2 ≤ rad(A B C)`. -/
theorem two_le_radical_of_add_eq {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hABC : A + B = C) : 2 ≤ radical (A * B * C) := by
  rw [Nat.two_le_radical_iff]
  have hC : 2 ≤ C := by omega
  have hAB : 1 ≤ A * B := Nat.mul_pos hA hB
  calc 2 = 1 * 2 := by norm_num
    _ ≤ 1 * C := Nat.mul_le_mul_left 1 hC
    _ ≤ A * B * C := Nat.mul_le_mul_right C hAB

/-- **Upward exponent monotonicity of `PaperLib.NumberTheory.ExplicitAbcBoundAt`**: since
`1 ≤ rad(A B C)` for every natural-number triple `(A, B, C)`, a bound at exponent `κ` implies the
bound at any larger exponent `κ' ≥ κ`. -/
theorem ExplicitAbcBoundAt.mono {κ κ' : ℝ} {A B C : ℕ}
    (h : ExplicitAbcBoundAt κ A B C) (hκ : κ ≤ κ') : ExplicitAbcBoundAt κ' A B C := by
  rw [explicitAbcBoundAt_iff] at h ⊢
  have hR : (1 : ℝ) ≤ ((radical (A * B * C) : ℕ) : ℝ) := by
    exact_mod_cast Nat.radical_pos (A * B * C)
  exact h.trans_le (Real.rpow_le_rpow_of_exponent_le hR hκ)

/-- Strict exponent upgrade on positive triples `A + B = C`: since `2 ≤ rad(A B C)`, the weak
inequality `(C : ℝ) ≤ rad(A B C) ^ κ` upgrades to `ExplicitAbcBoundAt κ' A B C` for every
`κ' > κ`. -/
theorem ExplicitAbcBoundAt.of_le_of_lt {κ κ' : ℝ} {A B C : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hABC : A + B = C)
    (hle : (C : ℝ) ≤ ((radical (A * B * C) : ℕ) : ℝ) ^ κ) (hκ : κ < κ') :
    ExplicitAbcBoundAt κ' A B C := by
  rw [explicitAbcBoundAt_iff_lt_of_add_eq hABC]
  have hR2 : (2 : ℝ) ≤ ((radical (A * B * C) : ℕ) : ℝ) := by
    exact_mod_cast two_le_radical_of_add_eq hA hB hABC
  exact hle.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith) hκ)

/-- Any positive integer triple `A + B = C` with `C ≤ rad(A B C)` satisfies
`ExplicitAbcBoundAt κ A B C` for every exponent `κ > 1`. -/
theorem explicitAbcBoundAt_of_le_radical_of_one_lt {κ : ℝ} {A B C : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hABC : A + B = C)
    (hle : C ≤ radical (A * B * C)) (hκ : 1 < κ) :
    ExplicitAbcBoundAt κ A B C := by
  refine ExplicitAbcBoundAt.of_le_of_lt hA hB hABC ?_ hκ
  rw [Real.rpow_one]
  exact_mod_cast hle

/-- **Constant-`1` explicit `abc` conjecture with exponent `κ`**: every triple of positive integers
`A, B, C` with `A + B = C` and `Nat.Coprime A B` satisfies
`max (max A B) C < rad(A B C) ^ κ`. -/
@[expose] def ExplicitAbcConjectureWithExponent (κ : ℝ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A + B = C → A.Coprime B →
    ((max (max A B) C : ℕ) : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ κ

/-- Definitional equality for `PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent`. -/
theorem explicitAbcConjectureWithExponent_def (κ : ℝ) :
    ExplicitAbcConjectureWithExponent κ =
      (∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A + B = C → A.Coprime B →
        ((max (max A B) C : ℕ) : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ κ) := rfl

/-- Unfolding characterization of `PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent`. -/
@[grind =]
theorem explicitAbcConjectureWithExponent_iff (κ : ℝ) :
    ExplicitAbcConjectureWithExponent κ ↔
      ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A + B = C → A.Coprime B →
        ((max (max A B) C : ℕ) : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ κ := Iff.rfl

/-- Characterization of `PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent` via the pointwise
predicate `PaperLib.NumberTheory.ExplicitAbcBoundAt`. -/
theorem explicitAbcConjectureWithExponent_iff_forall_at (κ : ℝ) :
    ExplicitAbcConjectureWithExponent κ ↔
      ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A + B = C → A.Coprime B →
        ExplicitAbcBoundAt κ A B C := Iff.rfl

/-- Equivalent positive-sum characterization of
`PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent`: since `0 < A` and `A + B = C` imply
`0 < C` and `max (max A B) C = C`, it suffices to require `(C : ℝ) < rad(A B C) ^ κ` for all
coprime positive `A` and `B` with `A + B = C`. -/
theorem explicitAbcConjectureWithExponent_iff_lt (κ : ℝ) :
    ExplicitAbcConjectureWithExponent κ ↔
      ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C → A.Coprime B →
        (C : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ κ := by
  refine ⟨fun h A B C hA hB hABC hcop ↦ ?_, fun h A B C hA hB _ hABC hcop ↦ ?_⟩
  · exact (explicitAbcBoundAt_iff_lt_of_add_eq hABC).mp (h A B C hA hB (by omega) hABC hcop)
  · exact (explicitAbcBoundAt_iff_lt_of_add_eq hABC).mpr (h A B C hA hB hABC hcop)

/-- Pointwise eliminator from `ExplicitAbcConjectureWithExponent κ` to
`ExplicitAbcBoundAt κ A B C`. -/
theorem ExplicitAbcConjectureWithExponent.explicitAbcBoundAt {κ : ℝ}
    (h : ExplicitAbcConjectureWithExponent κ) {A B C : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hABC : A + B = C) (hcop : A.Coprime B) :
    ExplicitAbcBoundAt κ A B C :=
  h A B C hA hB (by omega) hABC hcop

/-- Eliminator from `ExplicitAbcConjectureWithExponent κ` bounding `max (max A B) C`. -/
theorem ExplicitAbcConjectureWithExponent.max_lt {κ : ℝ}
    (h : ExplicitAbcConjectureWithExponent κ) {A B C : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hABC : A + B = C) (hcop : A.Coprime B) :
    ((max (max A B) C : ℕ) : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ κ :=
  h A B C hA hB (by omega) hABC hcop

/-- Eliminator from `ExplicitAbcConjectureWithExponent κ` bounding `C`. -/
theorem ExplicitAbcConjectureWithExponent.lt {κ : ℝ}
    (h : ExplicitAbcConjectureWithExponent κ) {A B C : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hABC : A + B = C) (hcop : A.Coprime B) :
    (C : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ κ :=
  (explicitAbcConjectureWithExponent_iff_lt κ).mp h A B C hA hB hABC hcop

/-- **Rational exponent characterization of `PaperLib.NumberTheory.ExplicitAbcBoundAt`**: for
natural numbers `p, q` with `0 < q`, `ExplicitAbcBoundAt (p / q) A B C` is equivalent to the exact
natural-number power inequality `(max (max A B) C) ^ q < rad(A B C) ^ p`. -/
theorem explicitAbcBoundAt_div_iff_pow_lt_pow {p q A B C : ℕ} (hq : 0 < q) :
    ExplicitAbcBoundAt ((p : ℝ) / (q : ℝ)) A B C ↔
      (max (max A B) C) ^ q < (radical (A * B * C)) ^ p := by
  rw [explicitAbcBoundAt_iff]
  set M : ℕ := max (max A B) C
  set R : ℕ := radical (A * B * C)
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hrpow0 : (0 : ℝ) ≤ (R : ℝ) ^ ((p : ℝ) / (q : ℝ)) := Real.rpow_nonneg hR0 _
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hrpow_pow : ((R : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (R : ℝ) ^ p := by
    rw [← Real.rpow_natCast ((R : ℝ) ^ ((p : ℝ) / (q : ℝ))) q, ← Real.rpow_mul hR0,
      div_mul_cancel₀ _ hq_ne, Real.rpow_natCast]
  rw [← pow_lt_pow_iff_left₀ hM0 hrpow0 hq.ne', hrpow_pow]
  exact_mod_cast Iff.rfl

/-- Rational exponent characterization of `PaperLib.NumberTheory.ExplicitAbcBoundAt` when
`A + B = C`. -/
theorem explicitAbcBoundAt_div_iff_pow_lt_pow_of_add_eq {p q A B C : ℕ}
    (hq : 0 < q) (hABC : A + B = C) :
    ExplicitAbcBoundAt ((p : ℝ) / (q : ℝ)) A B C ↔ C ^ q < (radical (A * B * C)) ^ p := by
  have hmax : max (max A B) C = C := by omega
  rw [explicitAbcBoundAt_div_iff_pow_lt_pow hq, hmax]

/-- **Rational exponent characterization of
`PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent`**: for `p, q : ℕ` with `0 < q`,
`ExplicitAbcConjectureWithExponent (p / q)` holds if and only if `C ^ q < rad(A B C) ^ p` for
every coprime positive integer triple `A + B = C`. -/
theorem explicitAbcConjectureWithExponent_div_iff_pow_lt_pow {p q : ℕ} (hq : 0 < q) :
    ExplicitAbcConjectureWithExponent ((p : ℝ) / (q : ℝ)) ↔
      ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C → A.Coprime B →
        C ^ q < (radical (A * B * C)) ^ p := by
  refine ⟨fun h A B C hA hB hABC hcop ↦ ?_, fun h A B C hA hB _ hABC hcop ↦ ?_⟩
  · exact (explicitAbcBoundAt_div_iff_pow_lt_pow_of_add_eq hq hABC).mp
      (h.explicitAbcBoundAt hA hB hABC hcop)
  · exact (explicitAbcBoundAt_div_iff_pow_lt_pow_of_add_eq hq hABC).mpr
      (h A B C hA hB hABC hcop)

/-- **Upward exponent monotonicity of `PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent`**: a
constant-`1` explicit `abc` bound at exponent `κ` implies the bound at any larger exponent
`κ' ≥ κ`. -/
theorem ExplicitAbcConjectureWithExponent.mono {κ κ' : ℝ}
    (h : ExplicitAbcConjectureWithExponent κ) (hκ : κ ≤ κ') :
    ExplicitAbcConjectureWithExponent κ' :=
  fun A B C hA hB hC hABC hcop ↦ ExplicitAbcBoundAt.mono (h A B C hA hB hC hABC hcop) hκ

/-- **Signed nonzero coprime integer triple reduction**: under
`ExplicitAbcConjectureWithExponent κ`, every triple of nonzero integers `a, b, c : ℤ` with
`a + b = c` and `IsCoprime a b` satisfies
`max (max |a| |b|) |c| < rad(|a| |b| |c|) ^ κ`. -/
theorem ExplicitAbcConjectureWithExponent.max_natAbs_lt_of_int_triple {κ : ℝ}
    (h : ExplicitAbcConjectureWithExponent κ) {a b c : ℤ} (habc : a + b = c)
    (hcop : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((max (max a.natAbs b.natAbs) c.natAbs : ℕ) : ℝ) <
      ((radical (a.natAbs * b.natAbs * c.natAbs) : ℕ) : ℝ) ^ κ := by
  have hxy : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have ha0 : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hb0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hc0 : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hcases : a.natAbs + b.natAbs = c.natAbs ∨ a.natAbs + c.natAbs = b.natAbs ∨
      b.natAbs + c.natAbs = a.natAbs := by omega
  rcases hcases with hsum | hsum | hsum
  · have hmax : max (max a.natAbs b.natAbs) c.natAbs = c.natAbs := by omega
    rw [hmax]
    exact h.lt ha0 hb0 hsum hxy
  · rw [← hsum, add_comm, Nat.coprime_add_self_right] at hxy
    have hmax : max (max a.natAbs b.natAbs) c.natAbs = b.natAbs := by omega
    have hmul : a.natAbs * b.natAbs * c.natAbs = a.natAbs * c.natAbs * b.natAbs := by ring
    rw [hmax, hmul]
    exact h.lt ha0 hc0 hsum hxy
  · rw [Nat.coprime_comm, ← hsum, add_comm, Nat.coprime_add_self_right] at hxy
    have hmax : max (max a.natAbs b.natAbs) c.natAbs = a.natAbs := by omega
    have hmul : a.natAbs * b.natAbs * c.natAbs = b.natAbs * c.natAbs * a.natAbs := by ring
    rw [hmax, hmul]
    exact h.lt hb0 hc0 hsum hxy

/-- **Signed coprime integer triple non-strict bound (allowing zeros)**: under
`ExplicitAbcConjectureWithExponent κ`, every coprime integer triple `a + b = c` satisfies
`max (max |a| |b|) |c| ≤ rad(|a b c|) ^ κ`. -/
theorem ExplicitAbcConjectureWithExponent.max_natAbs_le_of_int_triple {κ : ℝ}
    (h : ExplicitAbcConjectureWithExponent κ) {a b c : ℤ} (habc : a + b = c)
    (hcop : IsCoprime a b) :
    ((max (max a.natAbs b.natAbs) c.natAbs : ℕ) : ℝ) ≤
      ((radical (a * b * c).natAbs : ℕ) : ℝ) ^ κ := by
  rw [Int.natAbs_mul, Int.natAbs_mul]
  by_cases h0 : a = 0 ∨ b = 0 ∨ c = 0
  · have hxy : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
    have hle : max (max a.natAbs b.natAbs) c.natAbs ≤ 1 := by
      rcases h0 with rfl | rfl | rfl
      · simp only [Int.natAbs_zero, Nat.coprime_zero_left] at hxy
        omega
      · simp only [Int.natAbs_zero, Nat.coprime_zero_right] at hxy
        omega
      · have heq : b.natAbs = a.natAbs := by omega
        rw [heq, Nat.coprime_self] at hxy
        omega
    have hprod : a.natAbs * b.natAbs * c.natAbs = 0 := by
      rcases h0 with rfl | rfl | rfl <;> simp
    rw [hprod, radical_zero, Nat.cast_one, Real.one_rpow]
    exact_mod_cast hle
  · push Not at h0
    exact (h.max_natAbs_lt_of_int_triple habc hcop h0.1 h0.2.1 h0.2.2).le

/-- **Qualitative `abc` consequence**: `PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent κ`
implies the qualitative `abc` conjecture with exponent `κ` (`TauCeti.AbcConjectureWithExponent κ`),
witnessed with multiplicative constant `C = 1` for every `ε > 0`. -/
theorem ExplicitAbcConjectureWithExponent.abcConjectureWithExponent {κ : ℝ}
    (h : ExplicitAbcConjectureWithExponent κ) : AbcConjectureWithExponent κ := by
  rw [abcConjectureWithExponent_iff_nat]
  refine fun ε hε ↦ ⟨1, fun a b c ha hb hab habc ↦ ?_⟩
  rw [one_mul]
  have hR : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.radical_pos (a * b * c)
  exact (h.lt ha hb habc hab).le.trans (Real.rpow_le_rpow_of_exponent_le hR (by linarith))

end ExplicitAbc

/-! ### Baker's Explicit `7 / 4` Conjecture -/

section BakerConjecture

/-- **Alan Baker's constant-`1` explicit `abc` conjecture** (`κ = 7 / 4`): every triple of
positive integers `A, B, C` with `A + B = C` and `Nat.Coprime A B` satisfies
`max (max A B) C < rad(A B C) ^ (7 / 4)`, equivalently `C ^ 4 < rad(A B C) ^ 7`.

References:
* A. Baker, *Logarithmic forms and the abc-conjecture*, in *Number Theory (Eger, 1996)*,
  Walter de Gruyter, Berlin, 1998, pp. 37–44.
* A. Baker, *Experiments on the abc-conjecture*, Publ. Math. Debrecen 65 (2004), 253–260. -/
@[expose] def BakerExplicitAbcConjecture : Prop :=
  ExplicitAbcConjectureWithExponent (7 / 4)

/-- Definitional equality for `PaperLib.NumberTheory.BakerExplicitAbcConjecture`. -/
theorem bakerExplicitAbcConjecture_def :
    BakerExplicitAbcConjecture = ExplicitAbcConjectureWithExponent (7 / 4) := rfl

/-- Unfolding characterization of `PaperLib.NumberTheory.BakerExplicitAbcConjecture` via
`PaperLib.NumberTheory.ExplicitAbcConjectureWithExponent`. -/
@[simp, grind =]
theorem bakerExplicitAbcConjecture_iff :
    BakerExplicitAbcConjecture ↔ ExplicitAbcConjectureWithExponent (7 / 4) := Iff.rfl

/-- Pointwise integer-power characterization at Baker's exponent `7 / 4`:
`ExplicitAbcBoundAt (7 / 4) A B C` holds if and only if
`(max (max A B) C) ^ 4 < rad(A B C) ^ 7`. -/
theorem explicitAbcBoundAt_seven_fourths_iff_pow_four_lt_pow_seven (A B C : ℕ) :
    ExplicitAbcBoundAt (7 / 4) A B C ↔
      (max (max A B) C) ^ 4 < (radical (A * B * C)) ^ 7 := by
  have hexp : (7 / 4 : ℝ) = ((7 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by norm_num
  rw [hexp]
  exact explicitAbcBoundAt_div_iff_pow_lt_pow (by norm_num)

/-- Characterization of `PaperLib.NumberTheory.BakerExplicitAbcConjecture` in terms of
`C < rad(A B C) ^ (7 / 4)` on coprime positive integer triples `A + B = C`. -/
theorem bakerExplicitAbcConjecture_iff_lt :
    BakerExplicitAbcConjecture ↔
      ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C → A.Coprime B →
        (C : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ ((7 : ℝ) / 4) :=
  explicitAbcConjectureWithExponent_iff_lt (7 / 4)

/-- **Polynomial characterization of `PaperLib.NumberTheory.BakerExplicitAbcConjecture`**: Baker's
explicit `7 / 4` conjecture holds if and only if `C ^ 4 < rad(A B C) ^ 7` for all coprime positive
integer triples `A + B = C`. -/
theorem bakerExplicitAbcConjecture_iff_pow_four_lt_pow_seven :
    BakerExplicitAbcConjecture ↔
      ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C → A.Coprime B →
        C ^ 4 < (radical (A * B * C)) ^ 7 := by
  rw [bakerExplicitAbcConjecture_def]
  have hexp : (7 / 4 : ℝ) = ((7 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by norm_num
  rw [hexp]
  exact explicitAbcConjectureWithExponent_div_iff_pow_lt_pow (by norm_num)

/-- Pointwise eliminator from `BakerExplicitAbcConjecture` to `ExplicitAbcBoundAt (7 / 4) A B C`. -/
theorem BakerExplicitAbcConjecture.explicitAbcBoundAt (h : BakerExplicitAbcConjecture)
    {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hABC : A + B = C) (hcop : A.Coprime B) :
    ExplicitAbcBoundAt (7 / 4) A B C :=
  ExplicitAbcConjectureWithExponent.explicitAbcBoundAt h hA hB hABC hcop

/-- Real-power eliminator `C < rad(A B C) ^ (7 / 4)` from `BakerExplicitAbcConjecture`. -/
theorem BakerExplicitAbcConjecture.lt (h : BakerExplicitAbcConjecture)
    {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hABC : A + B = C) (hcop : A.Coprime B) :
    (C : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ ((7 : ℝ) / 4) :=
  bakerExplicitAbcConjecture_iff_lt.mp h A B C hA hB hABC hcop

/-- Real-power eliminator `max (max A B) C < rad(A B C) ^ (7 / 4)` from
`BakerExplicitAbcConjecture`. -/
theorem BakerExplicitAbcConjecture.max_lt (h : BakerExplicitAbcConjecture)
    {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hABC : A + B = C) (hcop : A.Coprime B) :
    ((max (max A B) C : ℕ) : ℝ) < ((radical (A * B * C) : ℕ) : ℝ) ^ ((7 : ℝ) / 4) :=
  ExplicitAbcConjectureWithExponent.max_lt h hA hB hABC hcop

/-- Exact natural-power eliminator `C ^ 4 < rad(A B C) ^ 7` from `BakerExplicitAbcConjecture`. -/
theorem BakerExplicitAbcConjecture.pow_four_lt_pow_seven (h : BakerExplicitAbcConjecture)
    {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hABC : A + B = C) (hcop : A.Coprime B) :
    C ^ 4 < (radical (A * B * C)) ^ 7 :=
  bakerExplicitAbcConjecture_iff_pow_four_lt_pow_seven.mp h A B C hA hB hABC hcop

/-- Exact natural-power eliminator `(max (max A B) C) ^ 4 < rad(A B C) ^ 7` from
`BakerExplicitAbcConjecture`. -/
theorem BakerExplicitAbcConjecture.max_pow_four_lt_pow_seven (h : BakerExplicitAbcConjecture)
    {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hABC : A + B = C) (hcop : A.Coprime B) :
    (max (max A B) C) ^ 4 < (radical (A * B * C)) ^ 7 :=
  (explicitAbcBoundAt_seven_fourths_iff_pow_four_lt_pow_seven A B C).mp
    (h.explicitAbcBoundAt hA hB hABC hcop)

/-- Signed nonzero coprime integer consequence `max (max |a| |b|) |c| < rad(|a| |b| |c|) ^ (7 / 4)`
under `BakerExplicitAbcConjecture`. -/
theorem BakerExplicitAbcConjecture.max_natAbs_lt_of_int_triple (h : BakerExplicitAbcConjecture)
    {a b c : ℤ} (habc : a + b = c) (hcop : IsCoprime a b)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((max (max a.natAbs b.natAbs) c.natAbs : ℕ) : ℝ) <
      ((radical (a.natAbs * b.natAbs * c.natAbs) : ℕ) : ℝ) ^ ((7 : ℝ) / 4) :=
  ExplicitAbcConjectureWithExponent.max_natAbs_lt_of_int_triple h habc hcop ha hb hc

/-- Signed nonzero coprime integer polynomial consequence
`(max (max |a| |b|) |c|) ^ 4 < rad(|a| |b| |c|) ^ 7` under `BakerExplicitAbcConjecture`. -/
theorem BakerExplicitAbcConjecture.max_natAbs_pow_four_lt_pow_seven_of_int_triple
    (h : BakerExplicitAbcConjecture) {a b c : ℤ} (habc : a + b = c) (hcop : IsCoprime a b)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (max (max a.natAbs b.natAbs) c.natAbs) ^ 4 <
      (radical (a.natAbs * b.natAbs * c.natAbs)) ^ 7 :=
  (explicitAbcBoundAt_seven_fourths_iff_pow_four_lt_pow_seven _ _ _).mp
    (h.max_natAbs_lt_of_int_triple habc hcop ha hb hc)

/-- `BakerExplicitAbcConjecture` implies the qualitative `abc` conjecture with exponent `7 / 4`
(`TauCeti.AbcConjectureWithExponent (7 / 4)`). -/
theorem BakerExplicitAbcConjecture.abcConjectureWithExponent (h : BakerExplicitAbcConjecture) :
    AbcConjectureWithExponent (7 / 4) :=
  ExplicitAbcConjectureWithExponent.abcConjectureWithExponent h

end BakerConjecture

/-! ### Unconditional Positive Witnesses, Reyssat's Triple, and Exponent Sharpness -/

section WitnessesAndSharpness

private theorem radical_of_nat_prime {p : ℕ} (hp : p.Prime) : radical p = p := by
  simpa using radical_of_prime hp.prime

private theorem isRelPrime_of_coprime {a b : ℕ} (h : a.Coprime b) : IsRelPrime a b :=
  fun _ hda hdb ↦ isUnit_of_dvd_one (h ▸ Nat.dvd_gcd hda hdb)

private theorem coprime_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q :=
  (Nat.coprime_primes hp hq).mpr hne

/-- Exact radical evaluation `rad(1 * 1 * 2) = 2` on the base triple `(1, 1, 2)`. -/
theorem radical_one_one_two : radical (1 * 1 * 2) = 2 := by
  change radical 2 = 2
  exact radical_of_nat_prime Nat.prime_two

/-- Exact radical evaluation `rad(1 * 8 * 9) = 6` on Catalan's triple `(1, 8, 9)`. -/
theorem radical_one_eight_nine : radical (1 * 8 * 9) = 6 := by
  have hmul : 1 * 8 * 9 = 2 ^ 3 * 3 ^ 2 := by norm_num
  have hcop : (2 ^ 3).Coprime (3 ^ 2) :=
    ((coprime_of_prime_ne Nat.prime_two Nat.prime_three (by norm_num)).pow_left 3).pow_right 2
  rw [hmul, radical_mul (isRelPrime_of_coprime hcop),
    radical_pow 2 (by norm_num), radical_pow 3 (by norm_num),
    radical_of_nat_prime Nat.prime_two, radical_of_nat_prime Nat.prime_three]
  norm_num

/-- Exact radical evaluation `rad(3 * 125 * 128) = 30` on `(3, 5 ^ 3, 2 ^ 7)`. -/
theorem radical_three_125_128 : radical (3 * 125 * 128) = 30 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hmul : 3 * 125 * 128 = 3 * 5 ^ 3 * 2 ^ 7 := by norm_num
  have hcop1 : Nat.Coprime 3 (5 ^ 3) :=
    (coprime_of_prime_ne Nat.prime_three hp5 (by norm_num)).pow_right 3
  have hcop2 : (3 * 5 ^ 3).Coprime (2 ^ 7) :=
    ((coprime_of_prime_ne Nat.prime_three Nat.prime_two (by norm_num)).mul_left
      ((coprime_of_prime_ne hp5 Nat.prime_two (by norm_num)).pow_left 3)).pow_right 7
  rw [hmul, radical_mul (isRelPrime_of_coprime hcop2), radical_mul (isRelPrime_of_coprime hcop1),
    radical_pow 5 (by norm_num), radical_pow 2 (by norm_num),
    radical_of_nat_prime Nat.prime_three, radical_of_nat_prime hp5,
    radical_of_nat_prime Nat.prime_two]
  norm_num

/-- **Algebraic radical of E. Reyssat's high-quality `abc` triple `(2, 3 ^ 10 * 109, 23 ^ 5)`**:
since `2, 3, 109, 23` are pairwise distinct primes,
`rad(2 * (3 ^ 10 * 109) * 23 ^ 5) = 2 * 3 * 109 * 23 = 15042`. -/
theorem radical_reyssat : radical (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 := by
  have hp23 : Nat.Prime 23 := by norm_num
  have hp109 : Nat.Prime 109 := by norm_num
  have hcop_3_109 : (3 ^ 10).Coprime 109 :=
    (coprime_of_prime_ne Nat.prime_three hp109 (by norm_num)).pow_left 10
  have hcop_2_mid : Nat.Coprime 2 (3 ^ 10 * 109) :=
    ((coprime_of_prime_ne Nat.prime_two Nat.prime_three (by norm_num)).pow_right 10).mul_right
      (coprime_of_prime_ne Nat.prime_two hp109 (by norm_num))
  have hcop_left_23 : (2 * (3 ^ 10 * 109)).Coprime (23 ^ 5) :=
    ((coprime_of_prime_ne Nat.prime_two hp23 (by norm_num)).mul_left
      (((coprime_of_prime_ne Nat.prime_three hp23 (by norm_num)).pow_left 10).mul_left
        (coprime_of_prime_ne hp109 hp23 (by norm_num)))).pow_right 5
  rw [radical_mul (isRelPrime_of_coprime hcop_left_23),
    radical_mul (isRelPrime_of_coprime hcop_2_mid),
    radical_mul (isRelPrime_of_coprime hcop_3_109),
    radical_pow 3 (by norm_num), radical_pow 23 (by norm_num),
    radical_of_nat_prime Nat.prime_two, radical_of_nat_prime Nat.prime_three,
    radical_of_nat_prime hp109, radical_of_nat_prime hp23]
  norm_num

/-- **Complete specification of E. Reyssat's `abc` triple `(2, 3 ^ 10 * 109, 23 ^ 5)`**:
positivity, coprimality `Nat.Coprime 2 (3 ^ 10 * 109)`, sum `2 + 3 ^ 10 * 109 = 23 ^ 5 = 6436343`,
and radical `rad(2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042`. -/
theorem reyssat_triple_spec :
    0 < (2 : ℕ) ∧ 0 < 3 ^ 10 * 109 ∧ Nat.Coprime 2 (3 ^ 10 * 109) ∧
      2 + 3 ^ 10 * 109 = 23 ^ 5 ∧ (23 : ℕ) ^ 5 = 6436343 ∧
      radical (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 := by
  have hp109 : Nat.Prime 109 := by norm_num
  have hcop : Nat.Coprime 2 (3 ^ 10 * 109) :=
    ((coprime_of_prime_ne Nat.prime_two Nat.prime_three (by norm_num)).pow_right 10).mul_right
      (coprime_of_prime_ne Nat.prime_two hp109 (by norm_num))
  exact ⟨by decide, by norm_num, hcop, by norm_num, by norm_num, radical_reyssat⟩

/-- **Positive witness `(1, 1, 2)` at `κ = 7 / 4`**: `2 ^ 4 = 16 < 128 = 2 ^ 7`. -/
theorem explicitAbcBoundAt_seven_fourths_one_one_two :
    ExplicitAbcBoundAt (7 / 4) 1 1 2 := by
  rw [explicitAbcBoundAt_seven_fourths_iff_pow_four_lt_pow_seven, radical_one_one_two]
  norm_num

/-- **Positive witness `(1, 8, 9)` at `κ = 7 / 4`** (Catalan's triple `1 + 2 ^ 3 = 3 ^ 2`):
`9 ^ 4 = 6561 < 279936 = 6 ^ 7`. -/
theorem explicitAbcBoundAt_seven_fourths_one_eight_nine :
    ExplicitAbcBoundAt (7 / 4) 1 8 9 := by
  rw [explicitAbcBoundAt_seven_fourths_iff_pow_four_lt_pow_seven, radical_one_eight_nine]
  norm_num

/-- **Positive witness `(3, 125, 128)` at `κ = 7 / 4`** (`3 + 5 ^ 3 = 2 ^ 7`):
`128 ^ 4 = 268435456 < 21870000000 = 30 ^ 7`. -/
theorem explicitAbcBoundAt_seven_fourths_three_125_128 :
    ExplicitAbcBoundAt (7 / 4) 3 125 128 := by
  rw [explicitAbcBoundAt_seven_fourths_iff_pow_four_lt_pow_seven, radical_three_125_128]
  norm_num

/-- **Positive witness on Reyssat's triple `(2, 3 ^ 10 * 109, 23 ^ 5)` at `κ = 7 / 4`**: despite
having logarithmic quality `≈ 1.62991`, Reyssat's triple satisfies `(23 ^ 5) ^ 4 < 15042 ^ 7` and
hence satisfies Baker's constant-`1` explicit `abc` bound at `κ = 7 / 4`. -/
theorem explicitAbcBoundAt_seven_fourths_reyssat :
    ExplicitAbcBoundAt (7 / 4) 2 (3 ^ 10 * 109) (23 ^ 5) := by
  rw [explicitAbcBoundAt_seven_fourths_iff_pow_four_lt_pow_seven, radical_reyssat]
  norm_num

/-- **Pointwise negative witness at `κ = 1` on `(1, 1, 2)`**: `2 < 2 ^ 1` is false. -/
theorem not_explicitAbcBoundAt_one_one_one_two :
    ¬ ExplicitAbcBoundAt 1 1 1 2 := by
  rw [explicitAbcBoundAt_iff, radical_one_one_two, Real.rpow_one]
  norm_num

/-- **Pointwise negative witness at `κ = 1` on Catalan's triple `(1, 8, 9)`**: `9 > 6 = rad(72)`. -/
theorem not_explicitAbcBoundAt_one_one_eight_nine :
    ¬ ExplicitAbcBoundAt 1 1 8 9 := by
  rw [explicitAbcBoundAt_iff, radical_one_eight_nine, Real.rpow_one]
  norm_num

/-- **Pointwise negative witness at `κ = 7 / 5` on `(3, 125, 128)`**:
`128 ^ 5 = 34359738368 > 21870000000 = 30 ^ 7`. -/
theorem not_explicitAbcBoundAt_seven_fifths_three_125_128 :
    ¬ ExplicitAbcBoundAt (7 / 5) 3 125 128 := by
  have hexp : (7 / 5 : ℝ) = ((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  rw [hexp, explicitAbcBoundAt_div_iff_pow_lt_pow (by norm_num), radical_three_125_128]
  norm_num

/-- **Pointwise refutation at `κ = 8 / 5` on Reyssat's triple `(2, 3 ^ 10 * 109, 23 ^ 5)`**:
`(23 ^ 5) ^ 5 = 23 ^ 25 > 15042 ^ 8`. -/
theorem not_explicitAbcBoundAt_eight_fifths_reyssat :
    ¬ ExplicitAbcBoundAt (8 / 5) 2 (3 ^ 10 * 109) (23 ^ 5) := by
  have hexp : (8 / 5 : ℝ) = ((8 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  rw [hexp, explicitAbcBoundAt_div_iff_pow_lt_pow (by norm_num), radical_reyssat]
  norm_num

/-- **Refutation of the constant-`1` explicit `abc` conjecture at `κ = 8 / 5`**: E. Reyssat's
coprime triple `2 + 3 ^ 10 * 109 = 23 ^ 5` has `(23 ^ 5) ^ 5 > 15042 ^ 8 = rad(A B C) ^ 8`. -/
theorem not_explicitAbcConjectureWithExponent_eight_fifths :
    ¬ ExplicitAbcConjectureWithExponent (8 / 5) := fun h ↦ by
  have hp109 : Nat.Prime 109 := by norm_num
  have hcop : Nat.Coprime 2 (3 ^ 10 * 109) :=
    ((coprime_of_prime_ne Nat.prime_two Nat.prime_three (by norm_num)).pow_right 10).mul_right
      (coprime_of_prime_ne Nat.prime_two hp109 (by norm_num))
  exact not_explicitAbcBoundAt_eight_fifths_reyssat
    (h.explicitAbcBoundAt (by norm_num) (by norm_num) (by norm_num) hcop)

/-- **Exponent-sharpness obstruction (`κ ≤ 8 / 5`)**: the constant-`1` explicit `abc` conjecture
with exponent `κ` is false for every real `κ ≤ 8 / 5`. -/
theorem not_explicitAbcConjectureWithExponent_of_le_eight_fifths {κ : ℝ} (hκ : κ ≤ 8 / 5) :
    ¬ ExplicitAbcConjectureWithExponent κ :=
  fun h ↦ not_explicitAbcConjectureWithExponent_eight_fifths (h.mono hκ)

/-- **Refutation of the constant-`1` explicit `abc` conjecture at `κ = 3 / 2`**: immediate from
`not_explicitAbcConjectureWithExponent_of_le_eight_fifths` since `3 / 2 ≤ 8 / 5`. -/
theorem not_explicitAbcConjectureWithExponent_three_halves :
    ¬ ExplicitAbcConjectureWithExponent (3 / 2) :=
  not_explicitAbcConjectureWithExponent_of_le_eight_fifths (by norm_num)

/-- **Refutation of the constant-`1` explicit `abc` conjecture for `κ ≤ 1`**: immediate from
`not_explicitAbcConjectureWithExponent_of_le_eight_fifths` (and already witnessed on Catalan's
triple `1 + 8 = 9` with `9 > 6 = rad(72)`). -/
theorem not_explicitAbcConjectureWithExponent_of_le_one {κ : ℝ} (hκ : κ ≤ 1) :
    ¬ ExplicitAbcConjectureWithExponent κ :=
  not_explicitAbcConjectureWithExponent_of_le_eight_fifths (by linarith)

end WitnessesAndSharpness

end PaperLib.NumberTheory
