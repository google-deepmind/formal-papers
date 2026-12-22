module

public import PaperLib.Combinatorics.Words.Christoffel

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard Factorization of Lower Christoffel Words

This module develops the theory of the standard factorization of lower Christoffel words over
`Bool` (`false` representing $0$ and `true` representing $1$) under standard Lean axioms,
following Jean-Pierre Borel and François Laubie (*Quelques mots sur la droite projective réelle*,
J. Théor. Nombres Bordeaux 5(1), 23--51, 1993) and Jean Berstel, Aaron Lauve, Christophe
Reutenauer, and Franco V. Saliola (*Combinatorics on Words: Christoffel Words and Repetitions in
Words*, CRM Monograph Series 27, American Mathematical Society, 2008).

Every lower Christoffel word $w$ of length at least $2$ splits uniquely as a concatenation
$w = u v$ of two shorter lower Christoffel words $u$ and $v$. At the level of coprime parameter
pairs $(a, b)$ with $a + b \ge 2$, this concatenation corresponds to the Farey--Christoffel tree
splitting $(a, b) = (a_1 + a_2, b_1 + b_2)$ characterized by the unimodular determinant relation
$b_1 a_2 + 1 = a_1 b_2$.

## Main declarations

- `List.IsLowerChristoffel`, `List.isLowerChristoffel_def`, `List.isLowerChristoffel_iff`:
  predicate characterizing lower Christoffel words (including the alphabet letters `[false]` for
  $(1, 0)$ and `[true]` for $(0, 1)$) as `List.lowerChristoffel a b` for coprime $(a, b)$ with
  $0 < a + b$.
- `List.isLowerChristoffel_false`, `List.isLowerChristoffel_true`,
  `List.IsLowerChristoffel.ne_nil`, `List.IsLowerChristoffel.of_coprime`:
  base-letter witnesses, nonemptiness, and coprime constructor.
- `List.count_true_take_lowerChristoffel`, `List.lowerChristoffel_inj_of_pos`:
  exact `1`-count $\lfloor n b / (a + b) \rfloor$ on prefixes of length $n \le a + b$, and
  injectivity of `List.lowerChristoffel` on positive total lengths.
- `List.lowerChristoffel_add_eq_append`:
  sufficient unimodular condition $b_1 a_2 + 1 = a_1 b_2$ for the concatenation identity
  `lowerChristoffel (a₁ + a₂) (b₁ + b₂) = lowerChristoffel a₁ b₁ ++ lowerChristoffel a₂ b₂`.
- `List.eq_of_lowerChristoffel_eq_append`:
  converse unimodular characterization showing that any decomposition of a coprime lower
  Christoffel word as a concatenation of two coprime lower Christoffel words satisfies
  $a = a_1 + a_2$, $b = b_1 + b_2$, and $b_1 a_2 + 1 = a_1 b_2$.
- `List.existsUnique_lowerChristoffel_factorization`:
  existence and uniqueness of the standard factorization $w = u v$ into lower Christoffel words
  for every lower Christoffel word $w$ of length $|w| \ge 2$.
- `List.not_isLowerChristoffel_true_false`, `List.lowerChristoffel_two_three_factorization`:
  non-example (`[true, false]` is not a lower Christoffel word) and explicit length-$5$
  standard factorization example.

## References

* Mikihiro Fujiwara, *Farey Structure in Modulo Krinkle Tilings: Mediant Splicing and Generation
  of Prototiles from a Single Edge*, arXiv:2609.01270 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace List

/-! ### Lower Christoffel word predicate and basic properties -/

/-- A binary word `w : List Bool` is a lower Christoffel word (including the single-letter words
`[false]` for `(1, 0)` and `[true]` for `(0, 1)`) if `w = lowerChristoffel a b` for some coprime
natural numbers `a` and `b` with `0 < a + b`. -/
def IsLowerChristoffel (w : List Bool) : Prop :=
  ∃ a b : ℕ, 0 < a + b ∧ Nat.Coprime a b ∧ w = lowerChristoffel a b

/-- Unapplied definitional characterization of `List.IsLowerChristoffel`. -/
theorem isLowerChristoffel_def (w : List Bool) :
    IsLowerChristoffel w =
      (∃ a b : ℕ, 0 < a + b ∧ Nat.Coprime a b ∧ w = lowerChristoffel a b) := by
  rfl

/-- Logical equivalence unfolding `List.IsLowerChristoffel w`. -/
theorem isLowerChristoffel_iff {w : List Bool} :
    IsLowerChristoffel w ↔ ∃ a b : ℕ, 0 < a + b ∧ Nat.Coprime a b ∧ w = lowerChristoffel a b :=
  Iff.rfl

/-- The single-letter word `[false]` (`0`) is the lower Christoffel word of `(1, 0)`. -/
theorem isLowerChristoffel_false : IsLowerChristoffel [false] :=
  ⟨1, 0, by omega, (Nat.coprime_zero_right 1).mpr rfl, by decide⟩

/-- The single-letter word `[true]` (`1`) is the lower Christoffel word of `(0, 1)`. -/
theorem isLowerChristoffel_true : IsLowerChristoffel [true] :=
  ⟨0, 1, by omega, (Nat.coprime_zero_left 1).mpr rfl, by decide⟩

/-- Every lower Christoffel word is nonempty. -/
theorem IsLowerChristoffel.ne_nil {w : List Bool} (h : IsLowerChristoffel w) : w ≠ [] := by
  rcases h with ⟨a, b, hpos, _, rfl⟩
  intro hnil
  have hlen := congrArg length hnil
  simp only [length_lowerChristoffel, length_nil] at hlen
  omega

/-- For coprime `a, b : ℕ` with `0 < a + b`, `lowerChristoffel a b` satisfies
`IsLowerChristoffel`. -/
theorem IsLowerChristoffel.of_coprime {a b : ℕ} (hpos : 0 < a + b) (hcop : Nat.Coprime a b) :
    IsLowerChristoffel (lowerChristoffel a b) :=
  ⟨a, b, hpos, hcop, rfl⟩

/-! ### Prefix one-counts and parameter injectivity -/

private lemma div_step_mono (a b n : ℕ) :
    (n * b) / (a + b) ≤ ((n + 1) * b) / (a + b) :=
  Nat.div_le_div_right (Nat.mul_le_mul_right b (Nat.le_succ n))

private lemma div_step_le_succ (a b n : ℕ) :
    ((n + 1) * b) / (a + b) ≤ (n * b) / (a + b) + 1 := by
  by_cases h0 : a + b = 0
  · simp [h0]
  · have hpos : 0 < a + b := Nat.pos_of_ne_zero h0
    have hmul : (n + 1) * b ≤ n * b + (a + b) := by linarith
    exact (Nat.div_le_div_right hmul).trans_eq (Nat.add_div_right (n * b) hpos)

/-- For any parameters `a, b : ℕ` and prefix length `n ≤ a + b`, the number of `true` (`1`)
letters in the length-`n` prefix of `lowerChristoffel a b` equals `(n * b) / (a + b)`. -/
theorem count_true_take_lowerChristoffel (a b : ℕ) {n : ℕ} (hn : n ≤ a + b) :
    ((lowerChristoffel a b).take n).count true = (n * b) / (a + b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : n < (lowerChristoffel a b).length := by
      simp only [length_lowerChristoffel]; omega
    rw [take_succ_eq_append_getElem hlt, count_append, ih (Nat.le_of_succ_le hn),
      getElem_lowerChristoffel a b (by omega)]
    have hmono := div_step_mono a b n
    have hstep := div_step_le_succ a b n
    by_cases hgt : ((n + 1) * b) / (a + b) > (n * b) / (a + b)
    · rw [decide_eq_true hgt]
      have hc : ([true] : List Bool).count true = 1 := rfl
      rw [hc]; omega
    · rw [decide_eq_false hgt]
      have hc : ([false] : List Bool).count true = 0 := rfl
      rw [hc]; omega

/-- Two lower Christoffel words of positive total lengths are equal only if their parameter pairs
coincide. -/
theorem lowerChristoffel_inj_of_pos {a₁ b₁ a₂ b₂ : ℕ} (h₁ : 0 < a₁ + b₁) (h₂ : 0 < a₂ + b₂)
    (heq : lowerChristoffel a₁ b₁ = lowerChristoffel a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hlen : a₁ + b₁ = a₂ + b₂ := by
    have := congrArg length heq
    simpa only [length_lowerChristoffel] using this
  have hb : b₁ = b₂ := by
    have := congrArg countTrue heq
    simpa only [countTrue_lowerChristoffel h₁, countTrue_lowerChristoffel h₂] using this
  exact ⟨by omega, hb⟩

/-! ### Unimodular concatenation of lower Christoffel words -/

private lemma div_eq_left_of_det {a₁ b₁ a₂ b₂ j : ℕ} (h₁ : 0 < a₁ + b₁) (h₂ : 0 < a₂ + b₂)
    (hdet : b₁ * a₂ + 1 = a₁ * b₂) (hj : j ≤ a₁ + b₁) :
    (j * (b₁ + b₂)) / (a₁ + a₂ + (b₁ + b₂)) = (j * b₁) / (a₁ + b₁) := by
  set k₁ := a₁ + b₁
  set k₂ := a₂ + b₂
  set b := b₁ + b₂
  have hk_eq : a₁ + a₂ + (b₁ + b₂) = k₁ + k₂ := by omega
  rw [hk_eq]
  set k := k₁ + k₂
  have hk_pos : 0 < k := by omega
  have hrel : k₁ * b = b₁ * k + 1 := by
    dsimp only [k₁, k₂, b, k]; linarith
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · rw [hrel, Nat.mul_comm b₁ k, Nat.mul_add_div hk_pos,
      Nat.div_eq_of_lt (by omega : 1 < k), Nat.add_zero, Nat.mul_div_right b₁ h₁]
  · set q := (j * b₁) / k₁
    set r := (j * b₁) % k₁
    have hdiv : k₁ * q + r = j * b₁ := Nat.div_add_mod (j * b₁) k₁
    have hr_lt : r < k₁ := Nat.mod_lt (j * b₁) h₁
    have hmul : k₁ * (j * b) = (k₁ * k) * q + (r * k + j) := by
      calc k₁ * (j * b) = j * (k₁ * b) := by ring
        _ = j * (b₁ * k + 1) := by rw [hrel]
        _ = (j * b₁) * k + j := by ring
        _ = (k₁ * q + r) * k + j := by rw [← hdiv]
        _ = (k₁ * k) * q + (r * k + j) := by ring
    have hrem_lt : r * k + j < k₁ * k := by
      have hk_gt : j < k := by omega
      have hr1 : (r + 1) * k ≤ k₁ * k := Nat.mul_le_mul_right k hr_lt
      linarith
    rw [← Nat.mul_div_mul_left (j * b) k h₁, hmul,
      Nat.mul_add_div (Nat.mul_pos h₁ hk_pos), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

private lemma div_eq_right_of_det {a₁ b₁ a₂ b₂ i : ℕ} (h₁ : 0 < a₁ + b₁) (h₂ : 0 < a₂ + b₂)
    (hdet : b₁ * a₂ + 1 = a₁ * b₂) (hi : i ≤ a₂ + b₂) :
    ((a₁ + b₁ + i) * (b₁ + b₂)) / (a₁ + a₂ + (b₁ + b₂)) = b₁ + (i * b₂) / (a₂ + b₂) := by
  set k₁ := a₁ + b₁
  set k₂ := a₂ + b₂
  set b := b₁ + b₂
  have hk_eq : a₁ + a₂ + (b₁ + b₂) = k₁ + k₂ := by omega
  rw [hk_eq]
  set k := k₁ + k₂
  have hk_pos : 0 < k := by omega
  have hrel₁ : k₁ * b = b₁ * k + 1 := by
    dsimp only [k₁, k₂, b, k]; linarith
  have hrel₂ : k₂ * b + 1 = b₂ * k := by
    dsimp only [k₁, k₂, b, k]; linarith
  rcases eq_or_lt_of_le hi with rfl | hi_lt
  · change (k * b) / k = b₁ + (k₂ * b₂) / k₂
    rw [Nat.mul_div_right b hk_pos, Nat.mul_div_right b₂ h₂]
  · set q₂ := (i * b₂) / k₂
    set r₂ := (i * b₂) % k₂
    have hdiv₂ : k₂ * q₂ + r₂ = i * b₂ := Nat.div_add_mod (i * b₂) k₂
    have hr₂_lt : r₂ < k₂ := Nat.mod_lt (i * b₂) h₂
    have hsum : k₂ * ((k₁ + i) * b) + i = (k₂ * k) * (b₁ + q₂) + (k₂ + r₂ * k) := by
      calc k₂ * ((k₁ + i) * b) + i
          = k₂ * (k₁ * b) + i * (k₂ * b + 1) := by ring
        _ = k₂ * (b₁ * k + 1) + i * (b₂ * k) := by rw [hrel₁, hrel₂]
        _ = k₂ * b₁ * k + k₂ + (i * b₂) * k := by ring
        _ = k₂ * b₁ * k + k₂ + (k₂ * q₂ + r₂) * k := by rw [← hdiv₂]
        _ = (k₂ * k) * (b₁ + q₂) + (k₂ + r₂ * k) := by ring
    have hi_le : i ≤ k₂ + r₂ * k := by omega
    have hmul : k₂ * ((k₁ + i) * b) = (k₂ * k) * (b₁ + q₂) + (k₂ + r₂ * k - i) := by omega
    have hrem_lt : k₂ + r₂ * k - i < k₂ * k := by
      have hk₂_lt : k₂ < k := by omega
      have hr1 : (r₂ + 1) * k ≤ k₂ * k := Nat.mul_le_mul_right k hr₂_lt
      exact (Nat.sub_le _ _).trans_lt (by linarith)
    rw [← Nat.mul_div_mul_left ((k₁ + i) * b) k h₂, hmul,
      Nat.mul_add_div (Nat.mul_pos h₂ hk_pos), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

/-- **Christoffel Concatenation Theorem**: whenever `(a₁, b₁)` and `(a₂, b₂)` have positive total
lengths and satisfy `b₁ * a₂ + 1 = a₁ * b₂`, the lower Christoffel word of `(a₁ + a₂, b₁ + b₂)` is
the concatenation `lowerChristoffel a₁ b₁ ++ lowerChristoffel a₂ b₂`. -/
theorem lowerChristoffel_add_eq_append {a₁ b₁ a₂ b₂ : ℕ} (h₁ : 0 < a₁ + b₁) (h₂ : 0 < a₂ + b₂)
    (hdet : b₁ * a₂ + 1 = a₁ * b₂) :
    lowerChristoffel (a₁ + a₂) (b₁ + b₂) = lowerChristoffel a₁ b₁ ++ lowerChristoffel a₂ b₂ := by
  have hlen : (lowerChristoffel (a₁ + a₂) (b₁ + b₂)).length =
      (lowerChristoffel a₁ b₁ ++ lowerChristoffel a₂ b₂).length := by
    simp only [length_lowerChristoffel, length_append]; omega
  refine ext_getElem hlen fun n hn hn' ↦ ?_
  have hn_tot : n < a₁ + a₂ + (b₁ + b₂) := by simpa only [length_lowerChristoffel] using hn
  rw [getElem_lowerChristoffel (a₁ + a₂) (b₁ + b₂) hn_tot]
  by_cases hleft : n < a₁ + b₁
  · have hleft' : n < (lowerChristoffel a₁ b₁).length := by
      simpa only [length_lowerChristoffel] using hleft
    rw [getElem_append_left hleft', getElem_lowerChristoffel a₁ b₁ hleft,
      div_eq_left_of_det h₁ h₂ hdet (by omega : n + 1 ≤ a₁ + b₁),
      div_eq_left_of_det h₁ h₂ hdet (Nat.le_of_lt hleft)]
  · have hge : (lowerChristoffel a₁ b₁).length ≤ n := by
      simp only [length_lowerChristoffel]; omega
    set i := n - (a₁ + b₁)
    have hi_lt : i < a₂ + b₂ := by omega
    have hn_eq : n = a₁ + b₁ + i := by omega
    rw [getElem_append_right hge]
    simp only [length_lowerChristoffel]
    change decide (((n + 1) * (b₁ + b₂)) / (a₁ + a₂ + (b₁ + b₂)) >
        (n * (b₁ + b₂)) / (a₁ + a₂ + (b₁ + b₂))) =
      (lowerChristoffel a₂ b₂)[i]'(by simpa only [length_lowerChristoffel] using hi_lt)
    rw [getElem_lowerChristoffel a₂ b₂ hi_lt, hn_eq,
      show a₁ + b₁ + i + 1 = a₁ + b₁ + (i + 1) by omega,
      div_eq_right_of_det h₁ h₂ hdet (by omega : i + 1 ≤ a₂ + b₂),
      div_eq_right_of_det h₁ h₂ hdet (Nat.le_of_lt hi_lt)]
    congr 1
    exact propext (by omega)

/-! ### Converse characterization and unique standard factorization -/

private lemma exists_pos_lt_mul_mod_eq_one {b k : ℕ} (hk : 2 ≤ k) (hcop : Nat.Coprime b k) :
    ∃ j, 1 ≤ j ∧ j < k ∧ (j * b) % k = 1 := by
  set x : ℤ := Nat.gcdA b k % (k : ℤ)
  have hx_nn : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have hx_lt : x < (k : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hbez : (b : ℤ) * Nat.gcdA b k + (k : ℤ) * Nat.gcdB b k = 1 := by
    have := Nat.gcd_eq_gcd_ab b k
    rw [hcop.gcd_eq_one] at this
    push_cast at this
    linarith
  have hmod_int : (x * (b : ℤ)) % (k : ℤ) = 1 := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
      show Nat.gcdA b k * (b : ℤ) = 1 + (k : ℤ) * (-Nat.gcdB b k) by linarith,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmod_nat : (x.toNat * b) % k = 1 := by
    have hcast : (((x.toNat * b) % k : ℕ) : ℤ) = (x * (b : ℤ)) % (k : ℤ) := by
      rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hx_nn]
    omega
  have hj_pos : 1 ≤ x.toNat := by
    by_contra hj0
    have h0 : x.toNat = 0 := by omega
    rw [h0, Nat.zero_mul, Nat.zero_mod] at hmod_nat
    omega
  exact ⟨x.toNat, hj_pos, by omega, hmod_nat⟩

private lemma eq_of_mul_mod_eq_of_coprime {b k j₁ j₂ : ℕ} (hcop : Nat.Coprime b k)
    (hj₁ : j₁ < k) (hj₂ : j₂ < k) (hmod : (j₁ * b) % k = (j₂ * b) % k) : j₁ = j₂ := by
  have hdvd_of_le : ∀ u v : ℕ, u ≤ v → v < k → (v * b) % k = (u * b) % k → v = u := by
    intro u v huv hvk hm
    set d := v - u
    have hv : v = d + u := (Nat.sub_add_cancel huv).symm
    have hdvd : k ∣ d * b := by
      have h1 := Nat.div_add_mod (v * b) k
      have h2 := Nat.div_add_mod (u * b) k
      have hmul : v * b = d * b + u * b := by rw [hv, Nat.add_mul]
      refine ⟨(v * b) / k - (u * b) / k, ?_⟩
      have hq_le : (u * b) / k ≤ (v * b) / k :=
        Nat.div_le_div_right (Nat.mul_le_mul_right b huv)
      rw [Nat.mul_sub_left_distrib]
      omega
    have hdvd_d : k ∣ d := hcop.symm.dvd_of_dvd_mul_right hdvd
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · omega
    · have := Nat.le_of_dvd hd_pos hdvd_d; omega
  rcases le_total j₁ j₂ with hle | hle
  · exact (hdvd_of_le j₁ j₂ hle hj₂ hmod.symm).symm
  · exact hdvd_of_le j₂ j₁ hle hj₁ hmod

private lemma coprime_of_det_eq_one {a₁ b₁ a₂ b₂ : ℕ} (hdet : b₁ * a₂ + 1 = a₁ * b₂) :
    Nat.Coprime a₁ b₁ ∧ Nat.Coprime a₂ b₂ := by
  refine ⟨Nat.dvd_one.mp ?_, Nat.dvd_one.mp ?_⟩
  · exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a₁ b₁) a₂)).mp
      (hdet ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left a₁ b₁) b₂)
  · exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a₂ b₂) b₁)).mp
      (hdet ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_right a₂ b₂) a₁)

/-- **Converse Christoffel Concatenation Theorem**: if a lower Christoffel word of coprime
parameters `(a, b)` equals the concatenation of two lower Christoffel words of coprime parameters
`(a₁, b₁)` and `(a₂, b₂)` with positive lengths, then `a = a₁ + a₂`, `b = b₁ + b₂`, and
`b₁ * a₂ + 1 = a₁ * b₂`. -/
theorem eq_of_lowerChristoffel_eq_append {a b a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : 0 < a₁ + b₁) (h₂ : 0 < a₂ + b₂)
    (hc₁ : Nat.Coprime a₁ b₁) (hc₂ : Nat.Coprime a₂ b₂) (hc : Nat.Coprime a b)
    (heq : lowerChristoffel a b = lowerChristoffel a₁ b₁ ++ lowerChristoffel a₂ b₂) :
    a = a₁ + a₂ ∧ b = b₁ + b₂ ∧ b₁ * a₂ + 1 = a₁ * b₂ := by
  set k₁ := a₁ + b₁; set k₂ := a₂ + b₂; set k := a + b
  have hk_eq : k = k₁ + k₂ := by
    simpa only [length_lowerChristoffel, length_append] using congrArg length heq
  have hk_ge : 2 ≤ k := by omega
  have hb_eq : b = b₁ + b₂ := by
    simpa only [countTrue_lowerChristoffel (by omega : 0 < a + b), countTrue_append,
      countTrue_lowerChristoffel h₁, countTrue_lowerChristoffel h₂] using congrArg countTrue heq
  have ha_eq : a = a₁ + a₂ := by omega
  have htake_left : ∀ n ≤ k₁, (n * b) / k = (n * b₁) / k₁ := fun n hn ↦ by
    have htk := congrArg (fun l ↦ (l.take n).count true) heq
    rwa [take_append_of_le_length (by simpa only [length_lowerChristoffel] using hn),
      count_true_take_lowerChristoffel a b (by omega),
      count_true_take_lowerChristoffel a₁ b₁ hn] at htk
  have htake_right : ∀ m ≤ k₂, ((k₁ + m) * b) / k = b₁ + (m * b₂) / k₂ := fun m hm ↦ by
    have htk := congrArg (fun l ↦ (l.take (k₁ + m)).count true) heq
    rwa [count_true_take_lowerChristoffel a b (by omega : k₁ + m ≤ k), take_append,
      take_of_length_le (by simp only [length_lowerChristoffel]; omega),
      length_lowerChristoffel, show a₁ + b₁ = k₁ from rfl, Nat.add_sub_cancel_left,
      count_append, ← countTrue_def, countTrue_lowerChristoffel h₁,
      count_true_take_lowerChristoffel a₂ b₂ hm] at htk
  have hcop_kb : Nat.Coprime k b := by simpa [k, Nat.coprime_add_self_left] using hc
  have hcop_k₁ : Nat.Coprime k₁ b₁ := by simpa [k₁, Nat.coprime_add_self_left] using hc₁
  have hcop_k₂ : Nat.Coprime k₂ b₂ := by simpa [k₂, Nat.coprime_add_self_left] using hc₂
  set Δ : ℤ := (k₁ : ℤ) * b - (b₁ : ℤ) * k
  have hΔ_pos : 1 ≤ Δ := by
    have hk₁_div : (k₁ * b) / k = b₁ := by
      rw [htake_left k₁ (le_refl k₁), Nat.mul_div_cancel_left b₁ h₁]
    have hle_mul : k * b₁ ≤ k₁ * b := hk₁_div ▸ Nat.mul_div_le (k₁ * b) k
    have hΔ_ne : Δ ≠ 0 := fun h0 ↦ by
      have heq_mul : k * b₁ = k₁ * b := by
        have h0' : (k₁ : ℤ) * b - (b₁ : ℤ) * k = 0 := h0
        exact_mod_cast (by linarith : (k : ℤ) * b₁ = (k₁ : ℤ) * b)
      have := Nat.le_of_dvd h₁ (hcop_kb.dvd_of_dvd_mul_right ⟨b₁, heq_mul.symm⟩)
      omega
    have hle_z : (b₁ : ℤ) * k ≤ (k₁ : ℤ) * b := by
      have : (k : ℤ) * b₁ ≤ (k₁ : ℤ) * b := by exact_mod_cast hle_mul
      linarith
    change 1 ≤ (k₁ : ℤ) * b - (b₁ : ℤ) * k
    have hne_z : (k₁ : ℤ) * b - (b₁ : ℤ) * k ≠ 0 := hΔ_ne
    omega
  rcases exists_pos_lt_mul_mod_eq_one hk_ge hcop_kb.symm with ⟨j, hj1, hjk, hjmod⟩
  set q := (j * b) / k
  have hj_div : k * q + 1 = j * b := hjmod ▸ Nat.div_add_mod (j * b) k
  have hΔ_one : Δ = 1 := by
    rcases le_or_gt j k₁ with hjk₁ | hjk₁
    · have hq₁ : (j * b₁) / k₁ = q := (htake_left j hjk₁).symm
      set r₁ := (j * b₁) % k₁
      have hr₁_div : k₁ * q + r₁ = j * b₁ := hq₁ ▸ Nat.div_add_mod (j * b₁) k₁
      have hid : (j : ℤ) * Δ + (r₁ : ℤ) * k = k₁ := by
        have hj_z : (k : ℤ) * q + 1 = (j : ℤ) * b := by exact_mod_cast hj_div
        have hr₁_z : (k₁ : ℤ) * q + r₁ = (j : ℤ) * b₁ := by exact_mod_cast hr₁_div
        calc (j : ℤ) * Δ + (r₁ : ℤ) * k
            = (k₁ : ℤ) * ((j : ℤ) * b) - (j : ℤ) * b₁ * k + (r₁ : ℤ) * k := by
                dsimp only [Δ]; ring
          _ = (k₁ : ℤ) * ((k : ℤ) * q + 1) - ((k₁ : ℤ) * q + r₁) * k + (r₁ : ℤ) * k := by
                rw [← hj_z, ← hr₁_z]
          _ = k₁ := by ring
      have hr₁_zero : r₁ = 0 := by
        by_contra hr₁_ne
        have hr₁_pos : (1 : ℤ) ≤ r₁ := by omega
        have hjΔ_pos : (1 : ℤ) ≤ (j : ℤ) * Δ := by
          simpa using mul_le_mul (by omega : (1 : ℤ) ≤ j) hΔ_pos (by omega) (by omega)
        have hk_le : (k : ℤ) ≤ (r₁ : ℤ) * k := le_mul_of_one_le_left (by omega) hr₁_pos
        linarith [show (k₁ : ℤ) < k by omega]
      have hdvd_j : k₁ ∣ j := hcop_k₁.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hr₁_zero)
      have hj_eq : j = k₁ := by have := Nat.le_of_dvd hj1 hdvd_j; omega
      rw [hj_eq, hr₁_zero] at hid
      simp only [Nat.cast_zero, zero_mul, add_zero] at hid
      exact mul_left_cancel₀ (by omega : (k₁ : ℤ) ≠ 0) (by rw [hid, mul_one])
    · set m := j - k₁
      have hm1 : 1 ≤ m := by omega
      have hmk₂ : m < k₂ := by omega
      have hj_m : j = k₁ + m := by omega
      set q₂ := (m * b₂) / k₂; set r₂ := (m * b₂) % k₂
      have hq_eq : q = b₁ + q₂ := by
        change (j * b) / k = b₁ + q₂; rw [hj_m, htake_right m (Nat.le_of_lt hmk₂)]
      have hr₂_div : k₂ * q₂ + r₂ = m * b₂ := Nat.div_add_mod (m * b₂) k₂
      set s := k₂ - m
      have hs1 : 1 ≤ s := by omega
      have hid₂ : (s : ℤ) * Δ + (r₂ : ℤ) * k = k₂ := by
        have hj_z : (k : ℤ) * ((b₁ : ℤ) + q₂) + 1 = ((k₁ : ℤ) + m) * b := by
          exact_mod_cast (show k * (b₁ + q₂) + 1 = (k₁ + m) * b by
            rw [← hq_eq, ← hj_m]; exact hj_div)
        have hr₂_z : (k₂ : ℤ) * q₂ + r₂ = (m : ℤ) * b₂ := by exact_mod_cast hr₂_div
        have hk_z : (k : ℤ) = (k₁ : ℤ) + ((m : ℤ) + s) := by omega
        have hk₂_z : (k₂ : ℤ) = (m : ℤ) + s := by omega
        have hb_z : (b : ℤ) = (b₁ : ℤ) + b₂ := by exact_mod_cast hb_eq
        have hpoly : (s : ℤ) * ((k₁ : ℤ) * b - (b₁ : ℤ) * k) + (r₂ : ℤ) * k =
            (k₂ : ℤ) * (((k₁ : ℤ) + m) * b - (k : ℤ) * ((b₁ : ℤ) + q₂)) := by
          rw [show (r₂ : ℤ) = (m : ℤ) * b₂ - (k₂ : ℤ) * q₂ by linarith, hk_z, hk₂_z, hb_z]; ring
        dsimp only [Δ]
        rw [hpoly, show ((k₁ : ℤ) + m) * b - (k : ℤ) * ((b₁ : ℤ) + q₂) = 1 by linarith, mul_one]
      have hr₂_zero : r₂ = 0 := by
        by_contra hr₂_ne
        have hr₂_pos : (1 : ℤ) ≤ r₂ := by omega
        have hsΔ_pos : (1 : ℤ) ≤ (s : ℤ) * Δ := by
          simpa using mul_le_mul (by omega : (1 : ℤ) ≤ s) hΔ_pos (by omega) (by omega)
        have hk_le : (k : ℤ) ≤ (r₂ : ℤ) * k := le_mul_of_one_le_left (by omega) hr₂_pos
        linarith [show (k₂ : ℤ) < k by omega]
      have hdvd_m : k₂ ∣ m := hcop_k₂.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hr₂_zero)
      have := Nat.le_of_dvd hm1 hdvd_m
      omega
  have hdet_z : (a₁ : ℤ) * b₂ - (b₁ : ℤ) * a₂ = 1 := by
    have hΔ_expand : Δ = (a₁ : ℤ) * b₂ - (b₁ : ℤ) * a₂ := by
      dsimp only [Δ, k₁, k]; rw [ha_eq, hb_eq]; push_cast; ring
    linarith
  exact ⟨ha_eq, hb_eq, by omega⟩

/-- **Standard Factorization Theorem for Lower Christoffel Words**: every lower Christoffel word
`w` of length at least `2` admits a unique decomposition `w = u ++ v` into two lower Christoffel
words `u` and `v`. -/
theorem existsUnique_lowerChristoffel_factorization {w : List Bool}
    (hw : IsLowerChristoffel w) (hlen : 2 ≤ w.length) :
    ∃! uv : List Bool × List Bool,
      IsLowerChristoffel uv.1 ∧ IsLowerChristoffel uv.2 ∧ w = uv.1 ++ uv.2 := by
  rcases hw with ⟨a, b, _, hcop, rfl⟩
  set k := a + b
  have hk : 2 ≤ k := by simpa only [length_lowerChristoffel] using hlen
  have ha_pos : 1 ≤ a := by
    by_contra ha0; have ha' : a = 0 := by omega
    subst ha'; have := (Nat.coprime_zero_left b).mp hcop; omega
  have hb_pos : 1 ≤ b := by
    by_contra hb0; have hb' : b = 0 := by omega
    subst hb'; have := (Nat.coprime_zero_right a).mp hcop; omega
  have hcop_bk : Nat.Coprime b k := by simpa [k, Nat.coprime_add_self_right] using hcop.symm
  rcases exists_pos_lt_mul_mod_eq_one hk hcop_bk with ⟨k₁, hk₁_pos, hk₁_lt, hk₁_mod⟩
  set b₁ := (k₁ * b) / k
  have hb₁_div : k * b₁ + 1 = k₁ * b := hk₁_mod ▸ Nat.div_add_mod (k₁ * b) k
  have hb₁_lt_k₁ : b₁ < k₁ := by
    refine (Nat.mul_lt_mul_left (by omega : 0 < k)).mp ?_
    have : k₁ * b < k * k₁ :=
      Nat.mul_comm k k₁ ▸ Nat.mul_lt_mul_of_pos_left (by omega : b < k) hk₁_pos
    omega
  have hb₁_lt_b : b₁ < b := by
    refine (Nat.mul_lt_mul_left (by omega : 0 < k)).mp ?_
    have : k₁ * b < k * b := Nat.mul_lt_mul_of_pos_right hk₁_lt hb_pos
    omega
  set a₁ := k₁ - b₁
  have hk₁_sum : a₁ + b₁ = k₁ := Nat.sub_add_cancel (Nat.le_of_lt hb₁_lt_k₁)
  have hab₁_rel : a * b₁ + 1 = a₁ * b := by
    have : (a + b) * b₁ + 1 = (a₁ + b₁) * b := by rwa [hk₁_sum]
    linarith
  have ha₁_le_a : a₁ ≤ a := by
    refine Nat.le_of_mul_le_mul_right ?_ hb_pos
    calc a₁ * b = a * b₁ + 1 := hab₁_rel.symm
      _ ≤ a * b₁ + a := by omega
      _ = a * (b₁ + 1) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left a hb₁_lt_b
  set a₂ := a - a₁; set b₂ := b - b₁
  have ha_sum : a₁ + a₂ = a := Nat.add_sub_of_le ha₁_le_a
  have hb_sum : b₁ + b₂ = b := Nat.add_sub_of_le (Nat.le_of_lt hb₁_lt_b)
  have h₂_pos : 0 < a₂ + b₂ := by omega
  have hdet : b₁ * a₂ + 1 = a₁ * b₂ := by
    have : (a₁ + a₂) * b₁ + 1 = a₁ * (b₁ + b₂) := by rwa [ha_sum, hb_sum]
    linarith
  have ⟨hc₁, hc₂⟩ := coprime_of_det_eq_one hdet
  refine ⟨(lowerChristoffel a₁ b₁, lowerChristoffel a₂ b₂),
    ⟨IsLowerChristoffel.of_coprime (by omega) hc₁,
      IsLowerChristoffel.of_coprime h₂_pos hc₂, ?_⟩, ?_⟩
  · rw [← ha_sum, ← hb_sum]
    exact lowerChristoffel_add_eq_append (by omega) h₂_pos hdet
  · rintro ⟨u', v'⟩ ⟨⟨a₁', b₁', h₁', hc₁', rfl⟩, ⟨a₂', b₂', h₂', hc₂', rfl⟩, heq'⟩
    have ⟨ha', hb', hdet'⟩ := eq_of_lowerChristoffel_eq_append h₁' h₂' hc₁' hc₂' hcop heq'
    set k₁' := a₁' + b₁'
    have hk₁'_lt : k₁' < k := by omega
    have hk₁'_rel : k * b₁' + 1 = k₁' * b := by
      have : (a₁' + a₂' + (b₁' + b₂')) * b₁' + 1 = (a₁' + b₁') * (b₁' + b₂') := by linarith
      simpa only [← ha', ← hb'] using this
    have hk₁'_mod : (k₁' * b) % k = 1 := by
      rw [← hk₁'_rel, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have hk₁_eq : k₁' = k₁ :=
      eq_of_mul_mod_eq_of_coprime hcop_bk hk₁'_lt hk₁_lt (hk₁'_mod.trans hk₁_mod.symm)
    have hb₁_eq : b₁' = b₁ := by
      rw [hk₁_eq] at hk₁'_rel
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by omega : k * b₁' = k * b₁)
    have ha₁_eq : a₁' = a₁ := by omega
    have ha₂_eq : a₂' = a₂ := by omega
    have hb₂_eq : b₂' = b₂ := by omega
    subst ha₁_eq hb₁_eq ha₂_eq hb₂_eq
    rfl

/-! ### Examples -/

/-- Order matters for lower Christoffel words: `[true, false]` (`10`) is not a lower Christoffel
word, whereas `lowerChristoffel 1 1 = [false, true]` (`01`). -/
theorem not_isLowerChristoffel_true_false : ¬ IsLowerChristoffel [true, false] := by
  rintro ⟨a, b, hpos, _, heq⟩
  have hlen : 2 = a + b := by
    simpa only [length_lowerChristoffel, length_cons, length_nil] using congrArg length heq
  have hb : 1 = b := by
    have := congrArg countTrue heq
    have hc : countTrue [true, false] = 1 := rfl
    rwa [hc, countTrue_lowerChristoffel hpos] at this
  have ha : a = 1 := by omega
  have hb' : b = 1 := by omega
  rw [ha, hb', lowerChristoffel_one_one] at heq
  exact absurd heq (by decide)

/-- Standard factorization of `lowerChristoffel 2 3` (`01011`) into the lower Christoffel words
`lowerChristoffel 1 1` (`01`) and `lowerChristoffel 1 2` (`011`). -/
theorem lowerChristoffel_two_three_factorization :
    IsLowerChristoffel (lowerChristoffel 1 1) ∧
      IsLowerChristoffel (lowerChristoffel 1 2) ∧
      lowerChristoffel 2 3 = lowerChristoffel 1 1 ++ lowerChristoffel 1 2 :=
  ⟨IsLowerChristoffel.of_coprime (by omega) (by decide),
    IsLowerChristoffel.of_coprime (by omega) (by decide),
    lowerChristoffel_add_eq_append (a₁ := 1) (b₁ := 1) (a₂ := 1) (b₂ := 2)
      (by omega) (by omega) rfl⟩

end List
