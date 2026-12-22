module

public import PaperLib.Combinatorics.Words.FractionalPower
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Power-Free Infinite Words and Pseudoperiodic Binary Words

This module defines $\beta$-free and $\beta^+$-free right-infinite words
(`InfiniteWord.IsPowerFreeInf`, `InfiniteWord.IsStrictPowerFreeInf`) on top of
`List.IsPowerFreeWord` and `List.IsStrictPowerFreeWord`, defines $(p_1, \ldots, p_t)$-pseudoperiodic
(`InfiniteWord.IsPseudoperiodic`), proves monotonicity, prefix characterizations, and concrete
witnesses (including $2^+$-freeness of `TauCeti.thueMorse` and non-pseudoperiodicity of
`TauCeti.thueMorse` for period list `[1, 2]`), and states Meleshko–Ochem–Shallit–Shan's
$3^+$-free pseudoperiodicity conjecture and its coprime specialization.

## Main declarations

- `InfiniteWord.IsPowerFreeInf`, `InfiniteWord.IsStrictPowerFreeInf`,
  `InfiniteWord.isPowerFreeInf_iff_forall_infPrefix`,
  `InfiniteWord.isStrictPowerFreeInf_iff_forall_infPrefix`,
  `InfiniteWord.isStrictPowerFreeInf_two_thueMorse`.
- `InfiniteWord.IsPseudoperiodic`, `InfiniteWord.IsPseudoperiodic.mono`,
  `InfiniteWord.isPseudoperiodic_const`, `InfiniteWord.not_isPseudoperiodic_thueMorse_one_two`.
- `InfiniteWord.MeleshkoPseudoperiodicConjecture`,
  `InfiniteWord.MeleshkoPseudoperiodicCoprimeConjecture`.

## References

* Jeffrey Shallit, Arseny M. Shur, Stefan Zorcic, *Power-free complementary binary morphisms*,
  arXiv:2310.15064 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace InfiniteWord

section PowerFreeInf

variable {α : Type*}

/-- A right-infinite word `x : ℕ → α` is `β`-free if every finite factor of `x` is
`List.IsPowerFreeWord β`. -/
@[expose] def IsPowerFreeInf (β : ℝ) (x : ℕ → α) : Prop :=
  ∀ w : List α, List.IsFactorOfInf w x → List.IsPowerFreeWord β w

lemma isPowerFreeInf_def (β : ℝ) (x : ℕ → α) :
    IsPowerFreeInf β x = ∀ w : List α, List.IsFactorOfInf w x → List.IsPowerFreeWord β w := rfl

lemma isPowerFreeInf_iff {β : ℝ} {x : ℕ → α} :
    IsPowerFreeInf β x ↔ ∀ w : List α, List.IsFactorOfInf w x → List.IsPowerFreeWord β w :=
  Iff.rfl

/-- A right-infinite word `x : ℕ → α` is `β^+`-free if every finite factor of `x` is
`List.IsStrictPowerFreeWord β`. -/
@[expose] def IsStrictPowerFreeInf (β : ℝ) (x : ℕ → α) : Prop :=
  ∀ w : List α, List.IsFactorOfInf w x → List.IsStrictPowerFreeWord β w

lemma isStrictPowerFreeInf_def (β : ℝ) (x : ℕ → α) :
    IsStrictPowerFreeInf β x =
      ∀ w : List α, List.IsFactorOfInf w x → List.IsStrictPowerFreeWord β w := rfl

lemma isStrictPowerFreeInf_iff {β : ℝ} {x : ℕ → α} :
    IsStrictPowerFreeInf β x ↔
      ∀ w : List α, List.IsFactorOfInf w x → List.IsStrictPowerFreeWord β w :=
  Iff.rfl

/-- `x` is `β`-free iff every finite prefix `List.infPrefix x n` is `β`-free. -/
theorem isPowerFreeInf_iff_forall_infPrefix {β : ℝ} {x : ℕ → α} :
    IsPowerFreeInf β x ↔ ∀ n : ℕ, List.IsPowerFreeWord β (List.infPrefix x n) := by
  refine ⟨fun hx n ↦ hx _ (List.isFactorOfInf_infPrefix x n), fun h w hw ↦ ?_⟩
  obtain ⟨n, hn⟩ := List.isFactorOfInf_iff_exists_infix_infPrefix.mp hw
  exact (h n).of_infix hn

/-- `x` is `β^+`-free iff every finite prefix `List.infPrefix x n` is `β^+`-free. -/
theorem isStrictPowerFreeInf_iff_forall_infPrefix {β : ℝ} {x : ℕ → α} :
    IsStrictPowerFreeInf β x ↔ ∀ n : ℕ, List.IsStrictPowerFreeWord β (List.infPrefix x n) := by
  refine ⟨fun hx n ↦ hx _ (List.isFactorOfInf_infPrefix x n), fun h w hw ↦ ?_⟩
  obtain ⟨n, hn⟩ := List.isFactorOfInf_iff_exists_infix_infPrefix.mp hw
  exact (h n).of_infix hn

lemma IsPowerFreeInf.mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {x : ℕ → α} (hx : IsPowerFreeInf β₁ x) :
    IsPowerFreeInf β₂ x := fun w hw ↦ (hx w hw).mono hβ

lemma IsStrictPowerFreeInf.mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {x : ℕ → α}
    (hx : IsStrictPowerFreeInf β₁ x) : IsStrictPowerFreeInf β₂ x := fun w hw ↦ (hx w hw).mono hβ

lemma IsPowerFreeInf.isStrictPowerFreeInf {β : ℝ} {x : ℕ → α} (hx : IsPowerFreeInf β x) :
    IsStrictPowerFreeInf β x := fun w hw ↦ (hx w hw).isStrictPowerFreeWord

lemma IsStrictPowerFreeInf.isPowerFreeInf_of_lt {β₁ β₂ : ℝ} (hβ : β₁ < β₂) {x : ℕ → α}
    (hx : IsStrictPowerFreeInf β₁ x) : IsPowerFreeInf β₂ x :=
  fun w hw ↦ (hx w hw).isPowerFreeWord_of_lt hβ

/-- The infinite Thue–Morse word `TauCeti.thueMorse` is `2^+`-free. -/
theorem isStrictPowerFreeInf_two_thueMorse : IsStrictPowerFreeInf 2 TauCeti.thueMorse := by
  intro w hw
  rw [List.isStrictPowerFreeWord_two_iff_isOverlapFreeWord, List.isOverlapFreeWord_iff]
  intro u huw
  exact List.isOverlapFreeInf_thueMorse u (hw.of_infix huw)

end PowerFreeInf

section Pseudoperiodic

variable {α : Type*}

/-- A right-infinite word `x : ℕ → α` is `periods`-pseudoperiodic if every position `i` matches
`x (i + p)` for at least one period `p ∈ periods`. -/
@[expose] def IsPseudoperiodic (x : ℕ → α) (periods : List ℕ) : Prop :=
  ∀ i : ℕ, ∃ p ∈ periods, x i = x (i + p)

lemma isPseudoperiodic_def (x : ℕ → α) (periods : List ℕ) :
    IsPseudoperiodic x periods = ∀ i : ℕ, ∃ p ∈ periods, x i = x (i + p) := rfl

lemma isPseudoperiodic_iff {x : ℕ → α} {periods : List ℕ} :
    IsPseudoperiodic x periods ↔ ∀ i : ℕ, ∃ p ∈ periods, x i = x (i + p) := Iff.rfl

/-- Pseudoperiodicity is monotone under enlarging the allowed period list. -/
lemma IsPseudoperiodic.mono {x : ℕ → α} {ps qs : List ℕ} (hsub : ∀ p ∈ ps, p ∈ qs)
    (hx : IsPseudoperiodic x ps) : IsPseudoperiodic x qs := by
  intro i; obtain ⟨p, hp, heq⟩ := hx i; exact ⟨p, hsub p hp, heq⟩

lemma isPseudoperiodic_nil_iff {x : ℕ → α} : IsPseudoperiodic x [] ↔ False := by
  simp [isPseudoperiodic_iff]

lemma isPseudoperiodic_cons_iff {x : ℕ → α} {p : ℕ} {ps : List ℕ} :
    IsPseudoperiodic x (p :: ps) ↔ ∀ i : ℕ, x i = x (i + p) ∨ ∃ q ∈ ps, x i = x (i + q) := by
  simp [isPseudoperiodic_iff]

/-- Every constant right-infinite word is pseudoperiodic for any nonempty period list. -/
theorem isPseudoperiodic_const (c : α) {periods : List ℕ} (hne : periods ≠ []) :
    IsPseudoperiodic (fun _ : ℕ ↦ c) periods := by
  obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact fun _ ↦ ⟨p, List.mem_cons_self, rfl⟩

/-- Any modular sequence `i ↦ f (i % q)` is `[q]`-pseudoperiodic. -/
theorem isPseudoperiodic_mod (q : ℕ) (f : ℕ → α) :
    IsPseudoperiodic (fun i ↦ f (i % q)) [q] := fun i ↦
  ⟨q, List.mem_singleton_self q, by simp [Nat.add_mod_right]⟩

/-- Negative witness: `TauCeti.thueMorse` is not `[1, 2]`-pseudoperiodic (fails at `i = 0`). -/
theorem not_isPseudoperiodic_thueMorse_one_two : ¬ IsPseudoperiodic TauCeti.thueMorse [1, 2] := by
  intro h
  obtain ⟨p, hp, heq⟩ := h 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have h0 : TauCeti.thueMorse 0 = false := TauCeti.thueMorse_zero
    have h1 : TauCeti.thueMorse 1 = true := TauCeti.thueMorse_one
    simp_all
  · have h0 : TauCeti.thueMorse 0 = false := TauCeti.thueMorse_zero
    have h2 : TauCeti.thueMorse 2 = true := by
      simpa using TauCeti.thueMorse_two_pow 1
    simp_all

end Pseudoperiodic

section Conjecture

/-- **Meleshko–Ochem–Shallit–Shan Conjecture 34**: for all positive integers `1 ≤ a < b` with
`b ≠ 2 * a`, there exists an infinite binary `3^+`-free `[a, b]`-pseudoperiodic word. -/
@[expose] def MeleshkoPseudoperiodicConjecture : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a < b → b ≠ 2 * a →
    ∃ x : ℕ → Bool, IsStrictPowerFreeInf 3 x ∧ IsPseudoperiodic x [a, b]

lemma meleshkoPseudoperiodicConjecture_def :
    MeleshkoPseudoperiodicConjecture =
      (∀ a b : ℕ, 1 ≤ a → a < b → b ≠ 2 * a →
        ∃ x : ℕ → Bool, IsStrictPowerFreeInf 3 x ∧ IsPseudoperiodic x [a, b]) := rfl

lemma meleshkoPseudoperiodicConjecture_iff :
    MeleshkoPseudoperiodicConjecture ↔
      ∀ a b : ℕ, 1 ≤ a → a < b → b ≠ 2 * a →
        ∃ x : ℕ → Bool, IsStrictPowerFreeInf 3 x ∧ IsPseudoperiodic x [a, b] := Iff.rfl

/-- **Coprime specialization of Meleshko–Ochem–Shallit–Shan Conjecture 34**: restriction to
relatively prime pairs `Nat.Coprime a b`. -/
@[expose] def MeleshkoPseudoperiodicCoprimeConjecture : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a < b → b ≠ 2 * a → Nat.Coprime a b →
    ∃ x : ℕ → Bool, IsStrictPowerFreeInf 3 x ∧ IsPseudoperiodic x [a, b]

lemma meleshkoPseudoperiodicCoprimeConjecture_def :
    MeleshkoPseudoperiodicCoprimeConjecture =
      (∀ a b : ℕ, 1 ≤ a → a < b → b ≠ 2 * a → Nat.Coprime a b →
        ∃ x : ℕ → Bool, IsStrictPowerFreeInf 3 x ∧ IsPseudoperiodic x [a, b]) := rfl

lemma meleshkoPseudoperiodicCoprimeConjecture_iff :
    MeleshkoPseudoperiodicCoprimeConjecture ↔
      ∀ a b : ℕ, 1 ≤ a → a < b → b ≠ 2 * a → Nat.Coprime a b →
        ∃ x : ℕ → Bool, IsStrictPowerFreeInf 3 x ∧ IsPseudoperiodic x [a, b] := Iff.rfl

/-- The general conjecture immediately implies its coprime specialization. -/
theorem meleshkoPseudoperiodicConjecture_imp_coprime :
    MeleshkoPseudoperiodicConjecture → MeleshkoPseudoperiodicCoprimeConjecture :=
  fun h a b h1 hab h2 _ ↦ h a b h1 hab h2

end Conjecture

end InfiniteWord
