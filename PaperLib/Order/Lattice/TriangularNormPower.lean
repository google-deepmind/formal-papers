module

public import PaperLib.Order.Lattice.ResiduatedTriangularNorm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Iterated Triangular Norms, Zero Divisors, and the Hamacher Product

This module develops the theory of $n$-ary extensions and iterated powers of triangular norms on
the real unit interval $[0, 1]$, establishes the equivalence between zero divisors and nilpotent
elements (Klement--Mesiar--Pap), evaluates the $n$-ary extensions of the Gödel, product, and
Łukasiewicz t-norms, constructs the Hamacher product t-norm $T_{\mathrm{H}}$ together with its
continuity, residuation, dominance bounds, and closed-form $n$-ary formulas, and classifies zero
divisors and nilpotent elements across the canonical triangular norms.

## Main declarations

- `isTNorm_iff_right_mono_one_right`: characterization of `IsTNorm` via right-handed associativity,
  monotonicity in the second argument, commutativity, and right neutrality of $1$.
- `TNorm.nary`, `TNorm.npow`: the $n$-ary extension $T^{(n)}(a_1, \dots, a_n)$ and $n$-th t-norm
  power $a_T^{(n)}$.
- `TNorm.IsZeroDivisor`, `TNorm.HasZeroDivisors`, `TNorm.HasNoZeroDivisors`,
  `TNorm.IsNilpotentElement`, `TNorm.HasNilpotentElements`: predicates for zero divisors and
  nilpotent elements of a triangular norm.
- `TNorm.hasZeroDivisors_iff_hasNilpotentElements`: Klement--Mesiar--Pap theorem that a t-norm has
  zero divisors if and only if it has nilpotent elements.
- `TNorm.nary_godel_succ`, `TNorm.nary_product`, `TNorm.coe_nary_lukasiewicz`: closed-form $n$-ary
  formulas for $T_{\mathrm{G}}$, $T_{\mathrm{P}}$, and $T_{\mathrm{L}}$.
- `TNorm.hamacher`, `ResiduatedTNorm.hamacher`, `TNorm.coe_nary_hamacher_inv`,
  `TNorm.coe_nary_hamacher_div`: the Hamacher product t-norm $T_{\mathrm{H}}$, its continuity,
  residuation, dominance bounds $T_{\mathrm{P}} \le T_{\mathrm{H}} \le T_{\mathrm{G}}$, and its
  reciprocal-sum and rational $n$-ary formulas.

## References

* Joseph McDonald, *Direct and ordinal products realized by triangular norm operators with no
  zero divisors*, arXiv:2306.01145 (2023) (source licensed under CC BY 4.0).
-/

public section

section IteratedTNorm

open unitInterval

/-- Equivalence between `IsTNorm` and the right-sided axiomatization requiring right-handed
associativity, monotonicity in the second argument, commutativity, and right neutrality of $1$. -/
theorem isTNorm_iff_right_mono_one_right {T : unitInterval → unitInterval → unitInterval} :
    IsTNorm T ↔ (∀ a b c, T a (T b c) = T (T a b) c) ∧
      (∀ a b c, b ≤ c → T a b ≤ T a c) ∧
      (∀ a b, T a b = T b a) ∧
      (∀ a, T a 1 = a) := by
  rw [isTNorm_iff]
  refine ⟨fun ⟨hassoc, hcomm, hmono, hone⟩ ↦ ⟨fun a b c ↦ (hassoc a b c).symm,
      fun a _ _ hbc ↦ hmono le_rfl hbc, hcomm, fun a ↦ (hcomm a 1).trans (hone a)⟩, ?_⟩
  rintro ⟨hassoc, hrmono, hcomm, hone⟩
  refine ⟨fun x y z ↦ (hassoc x y z).symm, hcomm, fun ⦃x₁ x₂ y₁ y₂⦄ hx hy ↦ ?_,
    fun x ↦ (hcomm 1 x).trans (hone x)⟩
  calc
    T x₁ y₁ ≤ T x₁ y₂ := hrmono x₁ y₁ y₂ hy
    _ = T y₂ x₁ := hcomm x₁ y₂
    _ ≤ T y₂ x₂ := hrmono y₂ x₁ x₂ hx
    _ = T x₂ y₂ := hcomm y₂ x₂

namespace TNorm

/-- The $n$-ary extension $T^{(n)} : [0, 1]^n \to [0, 1]$ of a triangular norm $T$, defined
recursively by $T^{(0)}() = 1$ and
$T^{(n+1)}(a_1, \dots, a_n, a_{n+1}) = T\bigl(T^{(n)}(a_1, \dots, a_n), a_{n+1}\bigr)$. -/
@[expose]
def nary (T : TNorm) : ∀ {n : ℕ}, (Fin n → unitInterval) → unitInterval
  | 0, _ => 1
  | _ + 1, a => T (T.nary (a ∘ Fin.castSucc)) (a (Fin.last _))

/-- Base case of the $n$-ary extension: $T^{(0)}() = 1$. -/
@[simp, grind =]
lemma nary_zero (T : TNorm) (a : Fin 0 → unitInterval) : T.nary a = 1 := rfl

/-- Recursive step of the $n$-ary extension:
$T^{(n+1)}(a) = T\bigl(T^{(n)}(a \circ \mathrm{castSucc}), a(\mathrm{last}\,n)\bigr)$. -/
@[simp, grind =]
lemma nary_succ (T : TNorm) {n : ℕ} (a : Fin (n + 1) → unitInterval) :
    T.nary a = T (T.nary (a ∘ Fin.castSucc)) (a (Fin.last n)) := rfl

/-- Unary evaluation of the $n$-ary extension: $T^{(1)}(a) = a(0)$. -/
lemma nary_one (T : TNorm) (a : Fin 1 → unitInterval) : T.nary a = a 0 := by
  rw [nary_succ, nary_zero, T.one_left]; rfl

/-- Binary evaluation of the $n$-ary extension: $T^{(2)}(a) = T(a(0), a(1))$. -/
lemma nary_two (T : TNorm) (a : Fin 2 → unitInterval) : T.nary a = T (a 0) (a 1) := by
  rw [nary_succ, nary_one]; rfl

/-- Coordinatewise monotonicity of the $n$-ary extension $T^{(n)}$. -/
lemma nary_mono (T : TNorm) {n : ℕ} {a b : Fin n → unitInterval} (h : ∀ i, a i ≤ b i) :
    T.nary a ≤ T.nary b := by
  induction n with
  | zero => rw [nary_zero, nary_zero]
  | succ n ih =>
    rw [nary_succ, nary_succ]
    exact T.mono (ih fun i ↦ h i.castSucc) (h (Fin.last n))

/-- Zero is absorbing in any coordinate of the $n$-ary extension $T^{(n)}$. -/
lemma nary_eq_zero_of_exists_eq_zero (T : TNorm) {n : ℕ} {a : Fin n → unitInterval}
    (h : ∃ i, a i = 0) : T.nary a = 0 := by
  induction n with
  | zero => rcases h with ⟨i, -⟩; exact Fin.elim0 i
  | succ n ih =>
    rcases h with ⟨i, hi⟩
    rw [nary_succ]
    exact Fin.lastCases (motive := fun j ↦ a j = 0 →
        T (T.nary (a ∘ Fin.castSucc)) (a (Fin.last n)) = 0)
      (fun hlast ↦ by rw [hlast, T.zero_right])
      (fun j hj ↦ by rw [ih ⟨j, hj⟩, T.zero_left]) i hi

/-- If $T^{(n)}(a) > 0$, then every coordinate $a_i$ is strictly positive. -/
lemma pos_of_nary_pos (T : TNorm) {n : ℕ} {a : Fin n → unitInterval} (h : 0 < T.nary a)
    (i : Fin n) : 0 < a i := by
  rw [unitInterval.pos_iff_ne_zero]
  intro hai
  exact h.ne' (T.nary_eq_zero_of_exists_eq_zero ⟨i, hai⟩)

/-- The $n$-ary extension $T^{(n)}(a)$ equals $1$ if and only if $a_i = 1$ for all $i$. -/
lemma nary_eq_one_iff (T : TNorm) {n : ℕ} {a : Fin n → unitInterval} :
    T.nary a = 1 ↔ ∀ i, a i = 1 := by
  induction n with
  | zero => simp only [nary_zero, IsEmpty.forall_iff]
  | succ n ih =>
    rw [nary_succ, T.eq_one_iff, ih, Fin.forall_iff_castSucc, and_comm]
    rfl

/-- The $n$-th t-norm power $a_T^{(n)} = T^{(n)}(a, \dots, a)$ of $a \in [0, 1]$. -/
@[expose]
def npow (T : TNorm) (n : ℕ) (a : unitInterval) : unitInterval :=
  T.nary (fun _ : Fin n ↦ a)

/-- Definitional expansion of `TNorm.npow` in terms of `TNorm.nary`. -/
lemma npow_def (T : TNorm) (n : ℕ) (a : unitInterval) :
    T.npow n a = T.nary (fun _ : Fin n ↦ a) := rfl

/-- Zeroth t-norm power: $a_T^{(0)} = 1$. -/
@[simp, grind =]
lemma npow_zero (T : TNorm) (a : unitInterval) : T.npow 0 a = 1 := rfl

/-- Successor law for t-norm powers: $a_T^{(n+1)} = T(a_T^{(n)}, a)$. -/
@[simp, grind =]
lemma npow_succ (T : TNorm) (n : ℕ) (a : unitInterval) :
    T.npow (n + 1) a = T (T.npow n a) a := rfl

/-- First t-norm power: $a_T^{(1)} = a$. -/
lemma npow_one (T : TNorm) (a : unitInterval) : T.npow 1 a = a := T.one_left a

/-- Second t-norm power: $a_T^{(2)} = T(a, a)$. -/
lemma npow_two (T : TNorm) (a : unitInterval) : T.npow 2 a = T a a := by
  rw [npow_succ, npow_one]

/-- Evaluating `TNorm.nary` on the constant tuple `(fun _ ↦ a)` recovers `T.npow n a`. -/
lemma nary_const_eq_npow (T : TNorm) (n : ℕ) (a : unitInterval) :
    T.nary (fun _ : Fin n ↦ a) = T.npow n a := rfl

/-- Every positive t-norm power is bounded above by the base element: $a_T^{(n)} \le a$ for
$n > 0$. -/
lemma npow_le_self_of_pos (T : TNorm) {n : ℕ} (hn : 0 < n) (a : unitInterval) :
    T.npow n a ≤ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [npow_succ]
  exact T.le_right _ a

/-- T-norm powers are antitone in the exponent: $m \le n \implies a_T^{(n)} \le a_T^{(m)}$. -/
lemma npow_antitone (T : TNorm) (a : unitInterval) : Antitone (fun n : ℕ ↦ T.npow n a) :=
  antitone_nat_of_succ_le fun n ↦ T.le_left (T.npow n a) a

/-- An element $a \in (0, 1)$ is a zero divisor of a t-norm $T$ if there exists $b \in (0, 1)$
with $T(a, b) = 0$. -/
@[expose]
def IsZeroDivisor (T : TNorm) (a : unitInterval) : Prop :=
  0 < a ∧ a < 1 ∧ ∃ b : unitInterval, 0 < b ∧ b < 1 ∧ T a b = 0

/-- Definitional unfolding of `TNorm.IsZeroDivisor`. -/
lemma isZeroDivisor_iff (T : TNorm) {a : unitInterval} :
    T.IsZeroDivisor a ↔ 0 < a ∧ a < 1 ∧ ∃ b : unitInterval, 0 < b ∧ b < 1 ∧ T a b = 0 := Iff.rfl

/-- A t-norm $T$ has zero divisors if at least one element of $(0, 1)$ is a zero divisor of $T$. -/
@[expose]
def HasZeroDivisors (T : TNorm) : Prop := ∃ a : unitInterval, T.IsZeroDivisor a

/-- Definitional unfolding of `TNorm.HasZeroDivisors`. -/
lemma hasZeroDivisors_iff (T : TNorm) :
    T.HasZeroDivisors ↔ ∃ a : unitInterval, T.IsZeroDivisor a := Iff.rfl

/-- A t-norm $T$ has no zero divisors if no element of $(0, 1)$ is a zero divisor of $T$. -/
@[expose]
def HasNoZeroDivisors (T : TNorm) : Prop := ¬ T.HasZeroDivisors

/-- Definitional unfolding of `TNorm.HasNoZeroDivisors`. -/
lemma hasNoZeroDivisors_iff (T : TNorm) : T.HasNoZeroDivisors ↔ ¬ T.HasZeroDivisors := Iff.rfl

/-- A t-norm $T$ has no zero divisors if and only if $T(a, b) > 0$ whenever $a > 0$ and $b > 0$. -/
theorem hasNoZeroDivisors_iff_pos (T : TNorm) :
    T.HasNoZeroDivisors ↔ ∀ a b : unitInterval, 0 < a → 0 < b → 0 < T a b := by
  rw [hasNoZeroDivisors_iff, hasZeroDivisors_iff]
  refine ⟨fun h a b ha hb ↦ ?_, fun h ⟨a, ha0, _, b, hb0, _, hab⟩ ↦ (h a b ha0 hb0).ne' hab⟩
  rcases eq_or_lt_of_le (le_one' (t := a)) with rfl | ha1
  · rwa [T.one_left]
  · rcases eq_or_lt_of_le (le_one' (t := b)) with rfl | hb1
    · rwa [T.one_right]
    · rw [unitInterval.pos_iff_ne_zero]
      intro hab
      exact h ⟨a, ha, ha1, b, hb, hb1, hab⟩

/-- A t-norm $T$ has no zero divisors if and only if $T(a, b) = 0$ implies $a = 0$ or $b = 0$. -/
theorem hasNoZeroDivisors_iff_eq_zero (T : TNorm) :
    T.HasNoZeroDivisors ↔ ∀ a b : unitInterval, T a b = 0 → a = 0 ∨ b = 0 := by
  rw [T.hasNoZeroDivisors_iff_pos]
  refine ⟨fun h a b hab ↦ ?_, fun h a b ha hb ↦ ?_⟩
  · by_contra! hne
    exact (h a b (unitInterval.pos_iff_ne_zero.mpr hne.1)
      (unitInterval.pos_iff_ne_zero.mpr hne.2)).ne' hab
  · rw [unitInterval.pos_iff_ne_zero]
    intro hab
    rcases h a b hab with rfl | rfl
    · exact ha.ne rfl
    · exact hb.ne rfl

/-- For a t-norm $T$ without zero divisors, $T(a, b) > 0$ iff $a > 0$ and $b > 0$. -/
theorem HasNoZeroDivisors.pos_iff {T : TNorm} (hT : T.HasNoZeroDivisors) {a b : unitInterval} :
    0 < T a b ↔ 0 < a ∧ 0 < b := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ (T.hasNoZeroDivisors_iff_pos.mp hT) a b ha hb⟩
  · rw [unitInterval.pos_iff_ne_zero]
    rintro rfl; rw [T.zero_left] at h; exact lt_irrefl 0 h
  · rw [unitInterval.pos_iff_ne_zero]
    rintro rfl; rw [T.zero_right] at h; exact lt_irrefl 0 h

/-- For a t-norm $T$ without zero divisors, $T^{(n)}(a) > 0$ iff $a_i > 0$ for all $i$. -/
theorem HasNoZeroDivisors.nary_pos_iff {T : TNorm} (hT : T.HasNoZeroDivisors) {n : ℕ}
    {a : Fin n → unitInterval} : 0 < T.nary a ↔ ∀ i, 0 < a i := by
  refine ⟨fun h i ↦ T.pos_of_nary_pos h i, fun ha ↦ ?_⟩
  induction n with
  | zero => rw [nary_zero]; exact zero_lt_one
  | succ n ih =>
    rw [nary_succ, hT.pos_iff]
    exact ⟨ih fun i ↦ ha i.castSucc, ha (Fin.last n)⟩

/-- An element $a \in (0, 1)$ is a nilpotent element of a t-norm $T$ if there exists $n > 0$ such
that $T^{(n)}(a, \dots, a) = 0$. -/
@[expose]
def IsNilpotentElement (T : TNorm) (a : unitInterval) : Prop :=
  0 < a ∧ a < 1 ∧ ∃ n : ℕ, 0 < n ∧ T.nary (fun _ : Fin n ↦ a) = 0

/-- Definitional unfolding of `TNorm.IsNilpotentElement`. -/
lemma isNilpotentElement_iff (T : TNorm) {a : unitInterval} :
    T.IsNilpotentElement a ↔
      0 < a ∧ a < 1 ∧ ∃ n : ℕ, 0 < n ∧ T.nary (fun _ : Fin n ↦ a) = 0 := Iff.rfl

/-- Characterization of `TNorm.IsNilpotentElement` in terms of `TNorm.npow`. -/
lemma isNilpotentElement_iff_npow (T : TNorm) {a : unitInterval} :
    T.IsNilpotentElement a ↔ 0 < a ∧ a < 1 ∧ ∃ n : ℕ, 0 < n ∧ T.npow n a = 0 := Iff.rfl

/-- A t-norm $T$ has nilpotent elements if at least one element of $(0, 1)$ is nilpotent for
$T$. -/
@[expose]
def HasNilpotentElements (T : TNorm) : Prop := ∃ a : unitInterval, T.IsNilpotentElement a

/-- Definitional unfolding of `TNorm.HasNilpotentElements`. -/
lemma hasNilpotentElements_iff (T : TNorm) :
    T.HasNilpotentElements ↔ ∃ a : unitInterval, T.IsNilpotentElement a := Iff.rfl

/-- Klement--Mesiar--Pap equivalence: a t-norm $T$ has zero divisors if and only if $T$ has
nilpotent elements. -/
theorem hasZeroDivisors_iff_hasNilpotentElements (T : TNorm) :
    T.HasZeroDivisors ↔ T.HasNilpotentElements := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha0, ha1, b, hb0, _, hab⟩
    refine ⟨min a b, lt_min ha0 hb0, min_lt_of_left_lt ha1, 2, Nat.zero_lt_two, ?_⟩
    rw [nary_const_eq_npow, npow_two]
    exact le_antisymm
      ((T.mono (min_le_left a b) (min_le_right a b)).trans hab.le) nonneg'
  · rintro ⟨a, ha0, _, n, _, hna⟩
    by_contra hno
    have hT : T.HasNoZeroDivisors := hno
    exact ((hT.nary_pos_iff.mpr fun _ ↦ ha0).ne') hna

/-- A t-norm $T$ has no zero divisors if and only if $T$ has no nilpotent elements. -/
theorem hasNoZeroDivisors_iff_not_hasNilpotentElements (T : TNorm) :
    T.HasNoZeroDivisors ↔ ¬ T.HasNilpotentElements := by
  rw [hasNoZeroDivisors_iff, hasZeroDivisors_iff_hasNilpotentElements]

/-! ### Canonical $n$-ary evaluations -/

/-- Closed-form $(n + 1)$-ary extension of the Gödel t-norm as the coordinatewise minimum over
`Fin (n + 1)`. -/
theorem nary_godel_succ {n : ℕ} (a : Fin (n + 1) → unitInterval) :
    godel.nary a = Finset.univ.inf' Finset.univ_nonempty a := by
  induction n with
  | zero =>
    rw [nary_one]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp only [huniv, Finset.inf'_singleton]
  | succ n ih =>
    rw [nary_succ, godel_apply, ih]
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      refine Fin.lastCases (min_le_right _ _) (fun j ↦ ?_) i
      exact (min_le_left _ _).trans (Finset.inf'_le (a ∘ Fin.castSucc) (Finset.mem_univ j))
    · refine le_min_iff.mpr ⟨?_, Finset.inf'_le a (Finset.mem_univ (Fin.last (n + 1)))⟩
      exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
        Finset.inf'_le a (Finset.mem_univ j.castSucc)

/-- Real-valued $(n + 1)$-ary extension of the Gödel t-norm. -/
theorem coe_nary_godel_succ {n : ℕ} (a : Fin (n + 1) → unitInterval) :
    (godel.nary a : ℝ) = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (a i : ℝ)) := by
  rw [nary_godel_succ]
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    exact Subtype.coe_le_coe.mpr (Finset.inf'_le a (Finset.mem_univ i))
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
    rw [hi]
    exact Finset.inf'_le (fun j ↦ (a j : ℝ)) (Finset.mem_univ i)

/-- Closed-form $n$-ary extension of the product t-norm as the product $\prod_{i} a_i$. -/
theorem nary_product {n : ℕ} (a : Fin n → unitInterval) :
    product.nary a = ∏ i : Fin n, a i := by
  induction n with
  | zero => rw [nary_zero, Fin.prod_univ_zero]
  | succ n ih => rw [nary_succ, product_apply, ih, Fin.prod_univ_castSucc]; rfl

/-- Real-valued $n$-ary extension of the product t-norm as $\prod_{i} a_i$. -/
theorem coe_nary_product {n : ℕ} (a : Fin n → unitInterval) :
    (product.nary a : ℝ) = ∏ i : Fin n, (a i : ℝ) := by
  rw [nary_product]
  exact map_prod unitInterval.submonoid.subtype a Finset.univ

/-- Closed-form real-valued $n$-ary extension of the Łukasiewicz t-norm:
$T_{\mathrm{L}}^{(n)}(a) = \max\bigl(\sum_{i=1}^n a_i - (n - 1), 0\bigr)$ for all
$n \in \mathbb{N}$. -/
theorem coe_nary_lukasiewicz {n : ℕ} (a : Fin n → unitInterval) :
    (lukasiewicz.nary a : ℝ) = max ((∑ i : Fin n, (a i : ℝ)) - ((n : ℝ) - 1)) 0 := by
  induction n with
  | zero =>
    rw [nary_zero, Fin.sum_univ_zero, Nat.cast_zero]
    norm_num
  | succ n ih =>
    rw [nary_succ, coe_lukasiewicz, ih, Fin.sum_univ_castSucc, Nat.cast_succ]
    simp only [Function.comp_apply, max_def]
    split_ifs <;> linarith [(a (Fin.last n)).property.1, (a (Fin.last n)).property.2]

/-! ### Zero-divisor and nilpotency classification -/

/-- The Gödel t-norm $T_{\mathrm{G}}$ has no zero divisors. -/
theorem hasNoZeroDivisors_godel : godel.HasNoZeroDivisors :=
  godel.hasNoZeroDivisors_iff_pos.mpr fun _ _ ha hb ↦ lt_min ha hb

/-- The Gödel t-norm $T_{\mathrm{G}}$ has no nilpotent elements. -/
theorem not_hasNilpotentElements_godel : ¬ godel.HasNilpotentElements :=
  godel.hasNoZeroDivisors_iff_not_hasNilpotentElements.mp hasNoZeroDivisors_godel

/-- The product t-norm $T_{\mathrm{P}}$ has no zero divisors. -/
theorem hasNoZeroDivisors_product : product.HasNoZeroDivisors := by
  rw [product.hasNoZeroDivisors_iff_pos]
  intro a b ha hb
  rw [product_apply, ← coe_pos]
  exact mul_pos (coe_pos.mpr ha) (coe_pos.mpr hb)

/-- The product t-norm $T_{\mathrm{P}}$ has no nilpotent elements. -/
theorem not_hasNilpotentElements_product : ¬ product.HasNilpotentElements :=
  product.hasNoZeroDivisors_iff_not_hasNilpotentElements.mp hasNoZeroDivisors_product

private lemma halfUnitInterval_pos : 0 < halfUnitInterval :=
  unitInterval.pos_iff_ne_zero.mpr halfUnitInterval_ne_zero

private lemma halfUnitInterval_lt_one : halfUnitInterval < 1 :=
  unitInterval.lt_one_iff_ne_one.mpr halfUnitInterval_ne_one

/-- The midpoint $1/2 \in (0, 1)$ is a zero divisor of the Łukasiewicz t-norm $T_{\mathrm{L}}$. -/
theorem isZeroDivisor_lukasiewicz_half : lukasiewicz.IsZeroDivisor halfUnitInterval := by
  refine ⟨halfUnitInterval_pos, halfUnitInterval_lt_one,
    halfUnitInterval, halfUnitInterval_pos, halfUnitInterval_lt_one, ?_⟩
  apply Subtype.ext
  rw [coe_lukasiewicz, coe_halfUnitInterval]
  norm_num

/-- The Łukasiewicz t-norm $T_{\mathrm{L}}$ has zero divisors. -/
theorem hasZeroDivisors_lukasiewicz : lukasiewicz.HasZeroDivisors :=
  ⟨halfUnitInterval, isZeroDivisor_lukasiewicz_half⟩

/-- The Łukasiewicz t-norm $T_{\mathrm{L}}$ has nilpotent elements. -/
theorem hasNilpotentElements_lukasiewicz : lukasiewicz.HasNilpotentElements :=
  lukasiewicz.hasZeroDivisors_iff_hasNilpotentElements.mp hasZeroDivisors_lukasiewicz

/-- Fodor's nilpotent minimum t-norm $T_{\mathrm{NM}}$ has zero divisors. -/
theorem hasZeroDivisors_nilpotentMin : nilpotentMin.HasZeroDivisors := by
  refine ⟨halfUnitInterval, halfUnitInterval_pos, halfUnitInterval_lt_one,
    halfUnitInterval, halfUnitInterval_pos, halfUnitInterval_lt_one, ?_⟩
  classical
  rw [nilpotentMin_apply, coe_halfUnitInterval]
  norm_num

/-- Fodor's nilpotent minimum t-norm $T_{\mathrm{NM}}$ has nilpotent elements. -/
theorem hasNilpotentElements_nilpotentMin : nilpotentMin.HasNilpotentElements :=
  nilpotentMin.hasZeroDivisors_iff_hasNilpotentElements.mp hasZeroDivisors_nilpotentMin

/-- The drastic t-norm $T_{\mathrm{D}}$ has zero divisors. -/
theorem hasZeroDivisors_drastic : drastic.HasZeroDivisors := by
  refine ⟨halfUnitInterval, halfUnitInterval_pos, halfUnitInterval_lt_one,
    halfUnitInterval, halfUnitInterval_pos, halfUnitInterval_lt_one, ?_⟩
  apply drastic_eq_zero_of_max_ne_one
  rw [max_self]
  exact halfUnitInterval_ne_one

/-- The drastic t-norm $T_{\mathrm{D}}$ has nilpotent elements. -/
theorem hasNilpotentElements_drastic : drastic.HasNilpotentElements :=
  drastic.hasZeroDivisors_iff_hasNilpotentElements.mp hasZeroDivisors_drastic

/-! ### The Hamacher product t-norm -/

/-- Strict positivity of the Hamacher denominator $x + y - x y$ for all $(x, y) \in [0, 1]^2$
distinct from $(0, 0)$. -/
lemma hamacher_denom_pos {x y : unitInterval} (h : ¬ (x = 0 ∧ y = 0)) :
    0 < (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) := by
  rcases not_and_or.mp h with hx | hy
  · have hx0 : 0 < (x : ℝ) := coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hx)
    have hy1 : 0 ≤ (y : ℝ) * (1 - (x : ℝ)) := mul_nonneg y.property.1 (sub_nonneg.mpr x.property.2)
    linarith
  · have hy0 : 0 < (y : ℝ) := coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hy)
    have hx1 : 0 ≤ (x : ℝ) * (1 - (y : ℝ)) := mul_nonneg x.property.1 (sub_nonneg.mpr y.property.2)
    linarith

private lemma hamacher_val_mem (x y : unitInterval) [Decidable (x = 0 ∧ y = 0)] :
    (if x = 0 ∧ y = 0 then (0 : ℝ) else
      (x : ℝ) * (y : ℝ) / ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ))) ∈ unitInterval := by
  split_ifs with h
  · exact unitInterval.zero_mem
  · have hpos : 0 < (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) := hamacher_denom_pos h
    exact unitInterval.div_mem (mul_nonneg x.property.1 y.property.1) hpos.le
      (by nlinarith [x.property.1, x.property.2, y.property.1, y.property.2])

private noncomputable def hamacherFun (x y : unitInterval) : unitInterval := by
  classical exact ⟨if x = 0 ∧ y = 0 then 0 else
    (x : ℝ) * (y : ℝ) / ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ)), hamacher_val_mem x y⟩

private lemma coe_hamacherFun (x y : unitInterval) [Decidable (x = 0 ∧ y = 0)] :
    (hamacherFun x y : ℝ) = if x = 0 ∧ y = 0 then 0 else
      (x : ℝ) * (y : ℝ) / ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ)) := by
  classical dsimp [hamacherFun]; split_ifs <;> rfl

private lemma coe_hamacherFun_zero_left (y : unitInterval) :
    (hamacherFun 0 y : ℝ) = 0 := by
  classical rw [coe_hamacherFun]; split_ifs <;> simp

private lemma coe_hamacherFun_zero_right (x : unitInterval) :
    (hamacherFun x 0 : ℝ) = 0 := by
  classical rw [coe_hamacherFun]; split_ifs <;> simp

private lemma hamacherFun_zero_left (y : unitInterval) : hamacherFun 0 y = 0 :=
  Subtype.ext (coe_hamacherFun_zero_left y)

private lemma hamacherFun_zero_right (x : unitInterval) : hamacherFun x 0 = 0 :=
  Subtype.ext (coe_hamacherFun_zero_right x)

private lemma coe_hamacherFun_of_ne_zero {x y : unitInterval} (hx : x ≠ 0) (hy : y ≠ 0) :
    (hamacherFun x y : ℝ) = (1 + ((x : ℝ)⁻¹ - 1) + ((y : ℝ)⁻¹ - 1))⁻¹ := by
  classical
  have hnot : ¬ (x = 0 ∧ y = 0) := fun h ↦ hx h.1
  rw [coe_hamacherFun, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  have hx0 : (x : ℝ) ≠ 0 := coe_ne_zero.mpr hx
  have hy0 : (y : ℝ) ≠ 0 := coe_ne_zero.mpr hy
  have hinv : 1 + ((x : ℝ)⁻¹ - 1) + ((y : ℝ)⁻¹ - 1) =
      ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ)) / ((x : ℝ) * (y : ℝ)) := by
    field_simp
    ring
  rw [hinv, inv_div]

private lemma hamacherFun_ne_zero_of_ne_zero {x y : unitInterval} (hx : x ≠ 0) (hy : y ≠ 0) :
    hamacherFun x y ≠ 0 := by
  rw [← coe_ne_zero, coe_hamacherFun_of_ne_zero hx hy]
  have hx1 : 0 ≤ (x : ℝ)⁻¹ - 1 := by
    rw [sub_nonneg, one_le_inv₀ (coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hx))]
    exact x.property.2
  have hy1 : 0 ≤ (y : ℝ)⁻¹ - 1 := by
    rw [sub_nonneg, one_le_inv₀ (coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hy))]
    exact y.property.2
  exact inv_ne_zero (by linarith)

private lemma hamacherFun_comm (x y : unitInterval) : hamacherFun x y = hamacherFun y x := by
  classical
  apply Subtype.ext
  rw [coe_hamacherFun, coe_hamacherFun]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso; exact h₂ ⟨h₁.2, h₁.1⟩
  · exfalso; exact h₁ ⟨h₂.2, h₂.1⟩
  · ring

private lemma hamacherFun_one_left (x : unitInterval) : hamacherFun 1 x = x := by
  by_cases hx : x = 0
  · subst hx; exact hamacherFun_zero_right 1
  · apply Subtype.ext
    rw [coe_hamacherFun_of_ne_zero one_ne_zero hx]
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1, inv_one, sub_self, add_zero]
    ring_nf
    exact inv_inv (x : ℝ)

private lemma hamacherFun_assoc (x y z : unitInterval) :
    hamacherFun (hamacherFun x y) z = hamacherFun x (hamacherFun y z) := by
  by_cases hx : x = 0
  · subst hx; simp only [hamacherFun_zero_left]
  · by_cases hy : y = 0
    · subst hy; simp only [hamacherFun_zero_right, hamacherFun_zero_left]
    · by_cases hz : z = 0
      · subst hz; simp only [hamacherFun_zero_right]
      · have hxy : hamacherFun x y ≠ 0 := hamacherFun_ne_zero_of_ne_zero hx hy
        have hyz : hamacherFun y z ≠ 0 := hamacherFun_ne_zero_of_ne_zero hy hz
        apply Subtype.ext
        rw [coe_hamacherFun_of_ne_zero hxy hz, coe_hamacherFun_of_ne_zero hx hyz,
          coe_hamacherFun_of_ne_zero hx hy, coe_hamacherFun_of_ne_zero hy hz,
          inv_inv, inv_inv]
        ring

private lemma hamacherFun_mono {x₁ x₂ y₁ y₂ : unitInterval} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    hamacherFun x₁ y₁ ≤ hamacherFun x₂ y₂ := by
  by_cases hx₁ : x₁ = 0
  · subst hx₁; rw [hamacherFun_zero_left]; exact nonneg'
  · by_cases hy₁ : y₁ = 0
    · subst hy₁; rw [hamacherFun_zero_right]; exact nonneg'
    · have hx₁_pos : 0 < x₁ := unitInterval.pos_iff_ne_zero.mpr hx₁
      have hy₁_pos : 0 < y₁ := unitInterval.pos_iff_ne_zero.mpr hy₁
      have hx₂ : x₂ ≠ 0 := (hx₁_pos.trans_le hx).ne'
      have hy₂ : y₂ ≠ 0 := (hy₁_pos.trans_le hy).ne'
      rw [← Subtype.coe_le_coe, coe_hamacherFun_of_ne_zero hx₁ hy₁,
        coe_hamacherFun_of_ne_zero hx₂ hy₂]
      have hx_inv : (x₂ : ℝ)⁻¹ ≤ (x₁ : ℝ)⁻¹ := inv_anti₀ (coe_pos.mpr hx₁_pos) hx
      have hy_inv : (y₂ : ℝ)⁻¹ ≤ (y₁ : ℝ)⁻¹ := inv_anti₀ (coe_pos.mpr hy₁_pos) hy
      have hx₂_ge : 0 ≤ (x₂ : ℝ)⁻¹ - 1 := by
        rw [sub_nonneg, one_le_inv₀ (coe_pos.mpr (hx₁_pos.trans_le hx))]
        exact x₂.property.2
      have hy₂_ge : 0 ≤ (y₂ : ℝ)⁻¹ - 1 := by
        rw [sub_nonneg, one_le_inv₀ (coe_pos.mpr (hy₁_pos.trans_le hy))]
        exact y₂.property.2
      exact inv_anti₀ (by linarith) (by linarith)

/-- The Hamacher product triangular norm $T_{\mathrm{H}}(x, y)$ on $[0, 1]$, defined as $0$ if
$x = y = 0$ and $\frac{x y}{x + y - x y}$ otherwise. -/
noncomputable def hamacher : TNorm where
  toFun := hamacherFun
  assoc' x y z := hamacherFun_assoc x y z
  comm' x y := hamacherFun_comm x y
  mono' _ _ _ _ hx hy := hamacherFun_mono hx hy
  one_left' x := hamacherFun_one_left x

private lemma hamacher_eq_hamacherFun (x y : unitInterval) :
    hamacher x y = hamacherFun x y := rfl

/-- Real-valued piecewise formula for the Hamacher product t-norm $T_{\mathrm{H}}$. -/
@[simp, grind =]
lemma coe_hamacher (x y : unitInterval) [Decidable (x = 0 ∧ y = 0)] :
    (hamacher x y : ℝ) = if x = 0 ∧ y = 0 then 0 else
      (x : ℝ) * (y : ℝ) / ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ)) :=
  coe_hamacherFun x y

/-- Real-valued formula for the Hamacher product t-norm on strictly positive arguments:
$T_{\mathrm{H}}(x, y) = \frac{x y}{x + y - x y}$ whenever $x > 0$ and $y > 0$. -/
lemma coe_hamacher_of_pos {x y : unitInterval} (hx : 0 < x) (hy : 0 < y) :
    (hamacher x y : ℝ) = (x : ℝ) * (y : ℝ) / ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ)) := by
  have hx0 : (x : ℝ) ≠ 0 := (coe_pos.mpr hx).ne'
  have hy0 : (y : ℝ) ≠ 0 := (coe_pos.mpr hy).ne'
  rw [hamacher_eq_hamacherFun, coe_hamacherFun_of_ne_zero hx.ne' hy.ne']
  have hinv : 1 + ((x : ℝ)⁻¹ - 1) + ((y : ℝ)⁻¹ - 1) =
      ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ)) / ((x : ℝ) * (y : ℝ)) := by
    field_simp
    ring
  rw [hinv, inv_div]

/-- The Hamacher product $T_{\mathrm{H}}(x, y)$ equals $0$ if and only if $x = 0$ or $y = 0$. -/
@[simp]
lemma hamacher_eq_zero_iff {x y : unitInterval} : hamacher x y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne
    rw [hamacher_eq_hamacherFun] at h
    exact hamacherFun_ne_zero_of_ne_zero hne.1 hne.2 h
  · rintro (rfl | rfl)
    · exact hamacher.zero_left y
    · exact hamacher.zero_right x

/-- The Hamacher product t-norm $T_{\mathrm{H}}$ has no zero divisors. -/
theorem hasNoZeroDivisors_hamacher : hamacher.HasNoZeroDivisors :=
  hamacher.hasNoZeroDivisors_iff_eq_zero.mpr fun _ _ ↦ hamacher_eq_zero_iff.mp

/-- The Hamacher product t-norm $T_{\mathrm{H}}$ has no nilpotent elements. -/
theorem not_hasNilpotentElements_hamacher : ¬ hamacher.HasNilpotentElements :=
  hamacher.hasNoZeroDivisors_iff_not_hasNilpotentElements.mp hasNoZeroDivisors_hamacher

/-- The product t-norm is weaker than the Hamacher product t-norm:
$T_{\mathrm{P}} \le T_{\mathrm{H}}$. -/
theorem product_le_hamacher : product ≤ hamacher := by
  classical
  intro x y
  rw [← Subtype.coe_le_coe, coe_product, coe_hamacher]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hpos : 0 < (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) := hamacher_denom_pos h
    rw [le_div_iff₀ hpos]
    have hden_le : (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) ≤ 1 := by
      nlinarith [x.property.2, y.property.2]
    nlinarith [mul_nonneg x.property.1 y.property.1]

/-- The Hamacher product t-norm is weaker than the Gödel t-norm:
$T_{\mathrm{H}} \le T_{\mathrm{G}}$. -/
theorem hamacher_le_godel : hamacher ≤ godel := le_godel hamacher

/-- The Hamacher product t-norm $T_{\mathrm{H}}$ is jointly continuous on $[0, 1]^2$. -/
theorem continuous_hamacher :
    Continuous (fun p : unitInterval × unitInterval ↦ hamacher p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_subtype_rng]
  by_cases hp : p = (0, 0)
  · subst hp
    have h0 : (hamacher 0 0 : ℝ) = 0 := by rw [hamacher.zero_left]; rfl
    simp only [h0]
    refine squeeze_zero (g := fun q : unitInterval × unitInterval ↦ (min q.1 q.2 : ℝ))
      (fun q ↦ (hamacher q.1 q.2).property.1)
      (fun q ↦ Subtype.coe_le_coe.mpr (hamacher.le_min q.1 q.2)) ?_
    have hcont : Continuous (fun q : unitInterval × unitInterval ↦ (min q.1 q.2 : ℝ)) :=
      continuous_fst.subtypeVal.min continuous_snd.subtypeVal
    have hlim : Filter.Tendsto (fun q : unitInterval × unitInterval ↦ (min q.1 q.2 : ℝ))
        (nhds ((0 : unitInterval), (0 : unitInterval)))
        (nhds (min (0 : unitInterval) (0 : unitInterval) : ℝ)) := hcont.continuousAt
    have hmin0 : (min (0 : unitInterval) (0 : unitInterval) : ℝ) = 0 := by rw [min_self]; rfl
    rwa [hmin0] at hlim
  · have hnot : ¬ (p.1 = 0 ∧ p.2 = 0) := fun h ↦ hp (Prod.ext h.1 h.2)
    have hden_pos : 0 < (p.1 : ℝ) + (p.2 : ℝ) - (p.1 : ℝ) * (p.2 : ℝ) := hamacher_denom_pos hnot
    have hrat_cont : ContinuousAt
        (fun q : unitInterval × unitInterval ↦
          (q.1 : ℝ) * (q.2 : ℝ) / ((q.1 : ℝ) + (q.2 : ℝ) - (q.1 : ℝ) * (q.2 : ℝ))) p := by
      refine ContinuousAt.div ?_ ?_ hden_pos.ne'
      · exact (continuous_fst.subtypeVal.mul continuous_snd.subtypeVal).continuousAt
      · exact ((continuous_fst.subtypeVal.add continuous_snd.subtypeVal).sub
          (continuous_fst.subtypeVal.mul continuous_snd.subtypeVal)).continuousAt
    classical
    have hev : (fun q : unitInterval × unitInterval ↦
          (q.1 : ℝ) * (q.2 : ℝ) / ((q.1 : ℝ) + (q.2 : ℝ) - (q.1 : ℝ) * (q.2 : ℝ))) =ᶠ[nhds p]
        fun q : unitInterval × unitInterval ↦ (hamacher q.1 q.2 : ℝ) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq
      have hq0 : ¬ (q.1 = 0 ∧ q.2 = 0) := fun h ↦ hq (Prod.ext h.1 h.2)
      symm
      rw [coe_hamacher, ite_eq_right_iff]
      exact fun h ↦ (hq0 h).elim
    exact hrat_cont.congr hev

/-- The Hamacher product t-norm $T_{\mathrm{H}}$ is residuated. -/
theorem isResiduated_hamacher : hamacher.IsResiduated :=
  hamacher.isResiduated_of_continuous continuous_hamacher

/-! ### Closed-form $n$-ary Hamacher formulas -/

/-- Zero is absorbing in the $n$-ary Hamacher product: if some coordinate $a_i = 0$, then
$T_{\mathrm{H}}^{(n)}(a) = 0$. -/
theorem nary_hamacher_eq_zero_of_exists_eq_zero {n : ℕ} {a : Fin n → unitInterval}
    (h : ∃ i, a i = 0) : hamacher.nary a = 0 :=
  hamacher.nary_eq_zero_of_exists_eq_zero h

/-- Strict positivity of the reciprocal-sum denominator $\sum_{i=1}^n a_i^{-1} - (n - 1)$ for
$n \ge 1$ and $a_i \in (0, 1]$. -/
theorem hamacher_nary_inv_denom_pos {n : ℕ} (hn : 0 < n) {a : Fin n → unitInterval}
    (ha : ∀ i, 0 < a i) : 0 < (∑ i : Fin n, ((a i : ℝ))⁻¹) - ((n : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 : ∀ i : Fin (k + 1), (1 : ℝ) ≤ ((a i : ℝ))⁻¹ := fun i ↦
    (one_le_inv₀ (coe_pos.mpr (ha i))).mpr (a i).property.2
  have hsum : ((k + 1 : ℕ) : ℝ) ≤ ∑ i : Fin (k + 1), ((a i : ℝ))⁻¹ := by
    calc
      ((k + 1 : ℕ) : ℝ) = ∑ _ : Fin (k + 1), (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin (k + 1), ((a i : ℝ))⁻¹ := Finset.sum_le_sum fun i _ ↦ h1 i
  linarith

private lemma prod_mul_inv_sum_eq_erase_sum {n : ℕ} {a : Fin n → unitInterval}
    (ha : ∀ i, 0 < a i) :
    (∏ j : Fin n, (a j : ℝ)) * ((∑ i : Fin n, ((a i : ℝ))⁻¹) - ((n : ℝ) - 1)) =
      (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (a j : ℝ)) -
        ((n : ℝ) - 1) * ∏ i : Fin n, (a i : ℝ) := by
  rw [mul_sub, Finset.mul_sum]
  have hterm : ∀ i : Fin n,
      (∏ j : Fin n, (a j : ℝ)) * ((a i : ℝ))⁻¹ = ∏ j ∈ Finset.univ.erase i, (a j : ℝ) := by
    intro i
    have hai : (a i : ℝ) ≠ 0 := (coe_pos.mpr (ha i)).ne'
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (a j : ℝ)) (Finset.mem_univ i),
      mul_comm (a i : ℝ), mul_assoc, mul_inv_cancel₀ hai, mul_one]
  simp_rw [hterm]
  ring

/-- Strict positivity of the rational denominator
$\sum_{i=1}^n \prod_{j \neq i} a_j - (n - 1) \prod_{i=1}^n a_i$ for $n \ge 1$ and
$a_i \in (0, 1]$. -/
theorem hamacher_nary_div_denom_pos {n : ℕ} (hn : 0 < n) {a : Fin n → unitInterval}
    (ha : ∀ i, 0 < a i) :
    0 < (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (a j : ℝ)) -
      ((n : ℝ) - 1) * ∏ i : Fin n, (a i : ℝ) := by
  rw [← prod_mul_inv_sum_eq_erase_sum ha]
  have hprod : 0 < ∏ j : Fin n, (a j : ℝ) :=
    Finset.prod_pos fun j _ ↦ coe_pos.mpr (ha j)
  exact mul_pos hprod (hamacher_nary_inv_denom_pos hn ha)

/-- Closed-form reciprocal-sum formula for the $n$-ary Hamacher product when $n \ge 1$ and
$a_i > 0$ for all $i$:
$T_{\mathrm{H}}^{(n)}(a) = \bigl(\sum_{i=1}^n a_i^{-1} - (n - 1)\bigr)^{-1}$. -/
theorem coe_nary_hamacher_inv {n : ℕ} (hn : 0 < n) {a : Fin n → unitInterval}
    (ha : ∀ i, 0 < a i) :
    (hamacher.nary a : ℝ) = ((∑ i : Fin n, ((a i : ℝ))⁻¹) - ((n : ℝ) - 1))⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero =>
    rw [nary_one, Fin.sum_univ_one, Nat.cast_one, sub_self, sub_zero, inv_inv]
  | succ k ih =>
    have ha_init : ∀ i : Fin (k + 1), 0 < (a ∘ Fin.castSucc) i := fun i ↦ ha i.castSucc
    have hn_pos : 0 < hamacher.nary (a ∘ Fin.castSucc) :=
      hasNoZeroDivisors_hamacher.nary_pos_iff.mpr ha_init
    have hlast_pos : 0 < a (Fin.last (k + 1)) := ha (Fin.last (k + 1))
    rw [nary_succ, hamacher_eq_hamacherFun,
      coe_hamacherFun_of_ne_zero hn_pos.ne' hlast_pos.ne',
      ih (Nat.succ_pos k) ha_init, inv_inv, Fin.sum_univ_castSucc (n := k + 1),
      Nat.cast_succ (k + 1), Nat.cast_succ k]
    simp only [Function.comp_apply]
    congr 1
    ring

/-- Closed-form rational formula for the $n$-ary Hamacher product when $n \ge 1$ and $a_i > 0$ for
all $i$: $T_{\mathrm{H}}^{(n)}(a) = \prod_{i=1}^n a_i \big/
\bigl(\sum_{i=1}^n \prod_{j \neq i} a_j - (n - 1)\prod_{i=1}^n a_i\bigr)$. -/
theorem coe_nary_hamacher_div {n : ℕ} (hn : 0 < n) {a : Fin n → unitInterval}
    (ha : ∀ i, 0 < a i) :
    (hamacher.nary a : ℝ) = (∏ i : Fin n, (a i : ℝ)) /
      ((∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (a j : ℝ)) -
        ((n : ℝ) - 1) * ∏ i : Fin n, (a i : ℝ)) := by
  rw [coe_nary_hamacher_inv hn ha, ← prod_mul_inv_sum_eq_erase_sum ha]
  have hprod : (∏ i : Fin n, (a i : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ coe_pos.mpr (ha i)).ne'
  rw [div_mul_eq_div_div, div_self hprod, one_div]

end TNorm

namespace ResiduatedTNorm

/-- The Hamacher product t-norm bundled as a `ResiduatedTNorm`. -/
@[expose]
noncomputable def hamacher : ResiduatedTNorm :=
  ofIsResiduated TNorm.hamacher TNorm.isResiduated_hamacher

/-- Underlying `TNorm` of `ResiduatedTNorm.hamacher`. -/
@[simp, grind =]
lemma hamacher_toTNorm : hamacher.toTNorm = TNorm.hamacher := rfl

/-- Real-valued piecewise formula for `ResiduatedTNorm.hamacher`. -/
@[simp, grind =]
lemma coe_hamacher (x y : unitInterval) [Decidable (x = 0 ∧ y = 0)] :
    (ResiduatedTNorm.hamacher x y : ℝ) = if x = 0 ∧ y = 0 then 0 else
      (x : ℝ) * (y : ℝ) / ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ)) :=
  TNorm.coe_hamacher x y

end ResiduatedTNorm

end IteratedTNorm
