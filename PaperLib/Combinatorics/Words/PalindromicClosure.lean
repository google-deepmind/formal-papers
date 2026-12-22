module

public import PaperLib.Combinatorics.Words.Christoffel
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.List.Rotate

/-!
# Right Palindromic Closure, Iterated Palindromization, and Justin's Formula

This module develops right palindromic closure $w^{(+)}$, de Luca's iterated palindromization
$\mathrm{Pal} : \Sigma^* \to \Sigma^*$, products of two palindromes, and Justin's left and right
insertion morphisms $\mu_x, \tilde{\mu}_x$ over arbitrary alphabets `α : Type*`, following
de Luca (1997), Droubay–Justin–Pirillo (2001), Justin (2005), and de Luca–Mignosi (1994).

## Main declarations

- `List.rightPalClosure`: inductive right palindromic closure $w^{(+)}$, with
  `List.rightPalClosure_eq_self_of_palindrome`, `List.palindrome_rightPalClosure`,
  `List.prefix_rightPalClosure`, `List.length_le_rightPalClosure`,
  `List.length_rightPalClosure_le`, unique shortest palindromic extension
  (`List.length_rightPalClosure_le_of_prefix_of_palindrome`,
  `List.eq_rightPalClosure_of_prefix_of_palindrome_of_length_eq`), the longest palindromic suffix
  formula `List.rightPalClosure_eq_of_longest_palindrome_suffix`, and injective alphabet map
  equivariance `List.rightPalClosure_map_of_injective`.
- `List.iteratedPal`: iterated palindromization $\mathrm{Pal}(u)$ defined by right recursion along
  `u`, with `List.palindrome_iteratedPal`, `List.iteratedPal_eq_nil_iff`,
  `List.mem_iteratedPal_iff`, and `List.iteratedPal_map_of_injective`.
- `List.IsTwoPalindrome`: predicate asserting $w = p_1 \cdot p_2$ for palindromes $p_1, p_2$,
  with `List.isTwoPalindrome_of_palindrome`, `List.isTwoPalindrome_reverse_iff`,
  `List.isTwoPalindrome_map`, and `List.isTwoPalindrome_map_iff_of_injective`.
- `List.justinLeft`, `List.justinRight`: Justin's insertion morphisms $\mu_x, \tilde{\mu}_x$, shift
  and reversal identities (`List.justinLeft_append_singleton`, `List.rotate_one_justinLeft`,
  `List.justinLeft_reverse`, `List.justinRight_reverse`,
  `List.justinLeft_append_singleton_reverse`), injectivity (`List.justinLeft_injective`,
  `List.justinRight_injective`), palindrome reflection (`List.palindrome_justinLeft_append_iff`,
  `List.palindrome_cons_justinRight_iff`), Justin's formula (`List.iteratedPal_cons`,
  `List.iteratedPal_cons_justinRight`), `List.iteratedPal_injective`, first-letter separation
  (`List.justinLeft_separating`, `List.iteratedPal_first_letter_separating`), two-palindrome
  invariance (`List.isTwoPalindrome_justinLeft_iff`, `List.isTwoPalindrome_justinRight_iff`), and
  the two-letter central theorem (`List.isPrimitive_cons_append_singleton`,
  `List.mem_eq_or_eq_of_palindrome_of_isTwoPalindrome`).

## References

* Mélodie Lapointe, Nathan Plourde-Hébert, *Perfectly Clustering Words and Iterated Palindromes
  over a Ternary Alphabet*, arXiv:2406.16410 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace List

variable {α β : Type*}

/-! ### Private list helpers -/

private lemma palindrome_iff_map_of_injective {f : α → β} (hf : Function.Injective f)
    {w : List α} : (w.map f).Palindrome ↔ w.Palindrome := by
  refine ⟨fun h ↦ Palindrome.of_reverse_eq ?_, fun h ↦ h.map f⟩
  apply List.map_injective_iff.mpr hf
  simpa [List.map_reverse] using h.reverse_eq

private lemma head_eq_getLast_of_palindrome {w : List α} (hw : w.Palindrome) (hne : w ≠ []) :
    w.head hne = w.getLast hne := by
  cases w using reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton l a =>
    cases l with
    | nil => simp
    | cons x xs =>
      have hrev := hw.reverse_eq
      simp only [cons_append, reverse_cons, reverse_append, reverse_nil, nil_append] at hrev
      have hhead := congrArg head? hrev
      simp only [head?_cons, Option.some.injEq] at hhead
      simpa using hhead.symm

private lemma eq_of_cons_append_singleton_palindrome {a b : α} {m : List α}
    (h : (a :: (m ++ [b])).Palindrome) : a = b := by
  have hrev := h.reverse_eq
  simp only [reverse_cons, reverse_append, reverse_nil, nil_append, cons_append] at hrev
  exact (cons.inj hrev).1.symm

private lemma palindrome_of_cons_append_singleton {a : α} {m : List α}
    (h : (a :: (m ++ [a])).Palindrome) : m.Palindrome := by
  have hrev := h.reverse_eq
  simp only [reverse_cons, reverse_append, reverse_nil, nil_append, cons_append] at hrev
  exact Palindrome.of_reverse_eq (append_cancel_right (cons.inj hrev).2)

private lemma mem_eq_of_append_singleton_eq_cons {a : α} {l : List α} (h : l ++ [a] = a :: l) :
    ∀ z ∈ l, z = a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [cons_append, cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    intro z hz
    rcases mem_cons.mp hz with rfl | hmem
    · rfl
    · exact ih htail z hmem

private lemma rotate_gcd_eq_self_aux {w : List α} {a b : ℕ}
    (ha : w.rotate a = w) (hb : w.rotate b = w) : w.rotate (Nat.gcd a b) = w := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simpa using hb
    · have hmul : ∀ q : ℕ, w.rotate (a * q) = w := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ihq => rw [Nat.mul_succ, ← rotate_rotate, ihq, ha]
      have hrem : w.rotate (b % a) = w := by
        calc
          w.rotate (b % a) = (w.rotate (a * (b / a))).rotate (b % a) := by rw [hmul]
          _ = w.rotate (a * (b / a) + b % a) := rotate_rotate w _ _
          _ = w.rotate b := by rw [Nat.div_add_mod]
          _ = w := hb
      rw [Nat.gcd_rec a b]
      exact ih (b % a) (Nat.mod_lt b ha_pos) hrem ha

private lemma prefix_of_prefix_append_singleton_of_ne {u m : List α} {a : α}
    (hpref : u <+: m ++ [a]) (hne : u ≠ m ++ [a]) : u <+: m := by
  rcases hpref with ⟨t, ht⟩
  cases t using reverseRecOn with
  | nil =>
    simp only [append_nil] at ht
    exact absurd ht hne
  | append_singleton r b =>
    rw [← append_assoc] at ht
    have hrev := congrArg List.reverse ht
    simp only [reverse_append, reverse_cons, reverse_nil, nil_append, cons_append,
      cons.injEq] at hrev
    exact ⟨r, reverse_injective (by simpa [reverse_append] using hrev.2)⟩

/-! ### Right palindromic closure -/

section RightPalClosure

variable [DecidableEq α]

/-- The right palindromic closure $w^{(+)}$ of a finite word `w : List α`, defined inductively by
`[] ↦ []` and `(a :: v) ↦ if (a :: v).Palindrome then a :: v else a :: v^{(+)} ++ [a]`. -/
def rightPalClosure : List α → List α
  | [] => []
  | a :: v => if (a :: v).Palindrome then a :: v else a :: (rightPalClosure v ++ [a])

lemma rightPalClosure_def (w : List α) :
    rightPalClosure w = match w with
      | [] => []
      | a :: v => if (a :: v).Palindrome then a :: v else a :: (rightPalClosure v ++ [a]) := by
  cases w <;> rfl

@[simp, grind =]
lemma rightPalClosure_nil : rightPalClosure ([] : List α) = [] := by
  rw [rightPalClosure_def]

@[simp]
lemma rightPalClosure_cons (a : α) (v : List α) :
    rightPalClosure (a :: v) =
      if (a :: v).Palindrome then a :: v else a :: (rightPalClosure v ++ [a]) := by
  conv_lhs => rw [rightPalClosure_def]

/-- The right palindromic closure of a palindrome is the word itself. -/
lemma rightPalClosure_eq_self_of_palindrome {w : List α} (hw : w.Palindrome) :
    rightPalClosure w = w := by
  cases w with
  | nil => exact rightPalClosure_nil
  | cons a v => simp [hw]

/-- The right palindromic closure `rightPalClosure w` is always a palindrome. -/
theorem palindrome_rightPalClosure (w : List α) : (rightPalClosure w).Palindrome := by
  induction w with
  | nil => exact Palindrome.nil
  | cons a v ih =>
    rw [rightPalClosure_cons]
    split_ifs with h
    · exact h
    · exact Palindrome.cons_concat a ih

/-- Every word `w` is a prefix of its right palindromic closure `rightPalClosure w`. -/
theorem prefix_rightPalClosure (w : List α) : w <+: rightPalClosure w := by
  induction w with
  | nil => exact nil_prefix
  | cons a v ih =>
    rw [rightPalClosure_cons]
    split_ifs with h
    · exact prefix_rfl
    · exact (cons_prefix_cons.mpr ⟨rfl, ih⟩).trans
        (prefix_append (a :: rightPalClosure v) [a])

/-- Length lower bound: `w.length ≤ (rightPalClosure w).length`. -/
theorem length_le_rightPalClosure (w : List α) : w.length ≤ (rightPalClosure w).length :=
  (prefix_rightPalClosure w).length_le

/-- Membership in `rightPalClosure w` coincides with membership in `w`. -/
@[simp, grind =]
theorem mem_rightPalClosure_iff {w : List α} {x : α} : x ∈ rightPalClosure w ↔ x ∈ w := by
  induction w with
  | nil => simp
  | cons a v ih =>
    rw [rightPalClosure_cons]
    split_ifs with h
    · rfl
    · simp only [mem_cons, mem_append, ih]
      tauto

/-- `rightPalClosure w = []` if and only if `w = []`. -/
@[simp, grind =]
theorem rightPalClosure_eq_nil_iff {w : List α} : rightPalClosure w = [] ↔ w = [] := by
  constructor
  · intro h
    have hlen := length_le_rightPalClosure w
    rw [h, length_nil] at hlen
    exact eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  · rintro rfl
    exact rightPalClosure_nil

/-- Extremality of right palindromic closure: if `v` is a palindrome having `w` as a prefix, then
`(rightPalClosure w).length ≤ v.length`. -/
theorem length_rightPalClosure_le_of_prefix_of_palindrome {w v : List α}
    (hp : w <+: v) (hv : v.Palindrome) : (rightPalClosure w).length ≤ v.length := by
  induction w generalizing v with
  | nil => simp
  | cons a u ih =>
    rw [rightPalClosure_cons]
    split_ifs with hpal
    · exact hp.length_le
    · cases hv with
      | nil => exact absurd hp (by simp)
      | singleton x =>
        rcases hp with ⟨t, ht⟩
        cases u with
        | nil => exact absurd (Palindrome.singleton a) hpal
        | cons _ _ => simp at ht
      | cons_concat x hm =>
        rename_i m
        have ha : a = x := by
          rcases hp with ⟨t, ht⟩
          simp only [cons_append, cons.injEq] at ht
          exact ht.1
        subst ha
        have hup : u <+: m ++ [a] := (cons_prefix_cons.mp hp).2
        have hne : u ≠ m ++ [a] := fun heq ↦ hpal (heq ▸ Palindrome.cons_concat a hm)
        have hih := ih (prefix_of_prefix_append_singleton_of_ne hup hne) hm
        simp only [length_cons, length_append]
        omega

/-- Length upper bound: `(rightPalClosure w).length ≤ 2 * w.length`. -/
theorem length_rightPalClosure_le (w : List α) : (rightPalClosure w).length ≤ 2 * w.length := by
  have h := length_rightPalClosure_le_of_prefix_of_palindrome
    (prefix_append w w.reverse) (Palindrome.append_reverse w)
  simpa [Nat.two_mul] using h

/-- Uniqueness of shortest palindromic extension: any palindrome `v` having `w` as a prefix and
the same length as `rightPalClosure w` equals `rightPalClosure w`. -/
theorem eq_rightPalClosure_of_prefix_of_palindrome_of_length_eq {w v : List α}
    (hp : w <+: v) (hv : v.Palindrome) (hlen : v.length = (rightPalClosure w).length) :
    v = rightPalClosure w := by
  induction w generalizing v with
  | nil =>
    simp only [rightPalClosure_nil, length_nil] at hlen ⊢
    exact eq_nil_of_length_eq_zero hlen
  | cons a u ih =>
    rw [rightPalClosure_cons] at hlen ⊢
    split_ifs with hpal
    · exact (hp.eq_of_length (by simpa [hpal] using hlen.symm)).symm
    · cases hv with
      | nil => exact absurd hp (by simp)
      | singleton x =>
        cases u with
        | nil => exact absurd (Palindrome.singleton a) hpal
        | cons _ _ =>
          rcases hp with ⟨t, ht⟩
          simp at ht
      | cons_concat x hm =>
        rename_i m
        have ha : a = x := by
          rcases hp with ⟨t, ht⟩
          simp only [cons_append, cons.injEq] at ht
          exact ht.1
        subst ha
        have hup : u <+: m ++ [a] := (cons_prefix_cons.mp hp).2
        have hne : u ≠ m ++ [a] := fun heq ↦ hpal (heq ▸ Palindrome.cons_concat a hm)
        have hum := prefix_of_prefix_append_singleton_of_ne hup hne
        simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hpal), length_cons, length_append,
          length_nil] at hlen
        have hih := ih hum hm (by omega)
        rw [hih]

/-- Longest palindromic suffix formula: if `w = p ++ s` where `s` is a longest palindromic suffix
of `w`, then `rightPalClosure w = p ++ s ++ p.reverse`. -/
theorem rightPalClosure_eq_of_longest_palindrome_suffix {w p s : List α}
    (hw : w = p ++ s) (hs : s.Palindrome)
    (hmax : ∀ p' s', w = p' ++ s' → s'.Palindrome → s'.length ≤ s.length) :
    rightPalClosure w = p ++ s ++ p.reverse := by
  let v := p ++ s ++ p.reverse
  have hv_pal : v.Palindrome := by
    apply Palindrome.of_reverse_eq
    simp [v, reverse_append, hs.reverse_eq, append_assoc]
  have hv_pref : w <+: v := by
    rw [hw]
    exact prefix_append (p ++ s) p.reverse
  rcases prefix_rightPalClosure w with ⟨r, hr⟩
  have hr_len : r.length ≤ w.length := by
    have h2 := length_rightPalClosure_le w
    rw [← hr, length_append] at h2
    omega
  have hclo_pal := palindrome_rightPalClosure w
  have hrev_eq : w ++ r = r.reverse ++ w.reverse := by
    calc
      w ++ r = rightPalClosure w := hr
      _ = (rightPalClosure w).reverse := hclo_pal.reverse_eq.symm
      _ = (w ++ r).reverse := by rw [hr]
      _ = r.reverse ++ w.reverse := reverse_append
  have hr_pref : r.reverse <+: w := by
    have hp1 : r.reverse <+: r.reverse ++ w.reverse := prefix_append r.reverse w.reverse
    rw [← hrev_eq] at hp1
    exact (isPrefix_append_of_length (by simpa using hr_len)).mp hp1
  rcases hr_pref with ⟨s', hs'w⟩
  have hs'_pal : s'.Palindrome := by
    have h1 : rightPalClosure w = r.reverse ++ s' ++ r := by
      rw [← hr, ← hs'w, append_assoc]
    have hpal_decomp : r.reverse ++ s' ++ r = (r.reverse ++ s' ++ r).reverse := by
      rw [← h1]
      exact hclo_pal.reverse_eq.symm
    simp only [reverse_append, reverse_reverse, append_assoc] at hpal_decomp
    exact Palindrome.of_reverse_eq (append_cancel_right (append_cancel_left hpal_decomp)).symm
  have hs'_le : s'.length ≤ s.length := hmax r.reverse s' hs'w.symm hs'_pal
  have hlen_w : w.length = p.length + s.length := by rw [hw, length_append]
  have hlen_w' : w.length = r.length + s'.length := by
    rw [← hs'w, length_append, length_reverse]
  have hle_len : (rightPalClosure w).length ≤ v.length :=
    length_rightPalClosure_le_of_prefix_of_palindrome hv_pref hv_pal
  have hv_le : v.length ≤ (rightPalClosure w).length := by
    have h1 : v.length = w.length + p.length := by
      simp only [v, hw, length_append, length_reverse, Nat.add_assoc]
    have h2 : (rightPalClosure w).length = w.length + r.length := by
      rw [← hr, length_append]
    omega
  exact (eq_rightPalClosure_of_prefix_of_palindrome_of_length_eq hv_pref hv_pal
    (le_antisymm hv_le hle_len)).symm

/-- Equivariance of `rightPalClosure` under injective alphabet maps. -/
theorem rightPalClosure_map_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (w : List α) : rightPalClosure (w.map f) = (rightPalClosure w).map f := by
  induction w with
  | nil => simp
  | cons a v ih =>
    rw [map_cons, rightPalClosure_cons, rightPalClosure_cons]
    have hiff : (f a :: v.map f).Palindrome ↔ (a :: v).Palindrome := by
      simpa only [map_cons] using palindrome_iff_map_of_injective hf (w := a :: v)
    by_cases hpal : (a :: v).Palindrome
    · simp [hpal, hiff.mpr hpal]
    · simp [hpal, mt hiff.mp hpal, ih]

end RightPalClosure

/-! ### Iterated palindromization -/

section IteratedPal

variable [DecidableEq α]

/-- De Luca's iterated palindromization $\mathrm{Pal}(u)$ defined recursively on the right by
$\mathrm{Pal}(\varepsilon) = \varepsilon$ and
$\mathrm{Pal}(u \cdot x) = (\mathrm{Pal}(u) \cdot x)^{(+)}$. -/
def iteratedPal (u : List α) : List α :=
  u.foldl (fun p x ↦ rightPalClosure (p ++ [x])) []

lemma iteratedPal_def (u : List α) :
    iteratedPal u = u.foldl (fun p x ↦ rightPalClosure (p ++ [x])) [] := by
  unfold iteratedPal; rfl

@[simp, grind =]
lemma iteratedPal_nil : iteratedPal ([] : List α) = [] := by
  unfold iteratedPal; rfl

@[simp, grind =]
lemma iteratedPal_append_singleton (u : List α) (x : α) :
    iteratedPal (u ++ [x]) = rightPalClosure (iteratedPal u ++ [x]) := by
  simp only [iteratedPal, foldl_concat]

@[simp, grind =]
lemma iteratedPal_singleton (x : α) : iteratedPal [x] = [x] := by
  rw [← nil_append [x], iteratedPal_append_singleton, iteratedPal_nil, nil_append,
    rightPalClosure_cons]
  simp [Palindrome.singleton]

/-- Every iterated palindrome `iteratedPal u` is a palindrome. -/
theorem palindrome_iteratedPal (u : List α) : (iteratedPal u).Palindrome := by
  induction u using reverseRecOn with
  | nil => simp [Palindrome.nil]
  | append_singleton v x _ =>
    rw [iteratedPal_append_singleton]
    exact palindrome_rightPalClosure _

/-- `iteratedPal u = []` if and only if `u = []`. -/
@[simp, grind =]
theorem iteratedPal_eq_nil_iff {u : List α} : iteratedPal u = [] ↔ u = [] := by
  cases u using reverseRecOn with
  | nil => simp
  | append_singleton v x =>
    simp only [iteratedPal_append_singleton, rightPalClosure_eq_nil_iff, append_eq_nil_iff,
      cons_ne_nil, and_false]

/-- A letter `x` occurs in `iteratedPal u` if and only if `x` occurs in `u`. -/
@[simp, grind =]
theorem mem_iteratedPal_iff {u : List α} {x : α} : x ∈ iteratedPal u ↔ x ∈ u := by
  induction u using reverseRecOn with
  | nil => simp
  | append_singleton v y ih => simp [ih]

/-- Equivariance of `iteratedPal` under injective alphabet maps. -/
theorem iteratedPal_map_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (u : List α) : iteratedPal (u.map f) = (iteratedPal u).map f := by
  induction u using reverseRecOn with
  | nil => simp
  | append_singleton v x ih =>
    rw [map_append, map_singleton, iteratedPal_append_singleton, iteratedPal_append_singleton,
      ih, ← map_singleton, ← map_append, rightPalClosure_map_of_injective hf]

end IteratedPal

/-! ### Products of two palindromes -/

section TwoPalindrome

/-- A word `w : List α` is a product of two palindromes if `w = p₁ ++ p₂` for palindromes
`p₁` and `p₂`. -/
def IsTwoPalindrome (w : List α) : Prop :=
  ∃ p₁ p₂, p₁.Palindrome ∧ p₂.Palindrome ∧ w = p₁ ++ p₂

lemma isTwoPalindrome_def (w : List α) :
    IsTwoPalindrome w = ∃ p₁ p₂, p₁.Palindrome ∧ p₂.Palindrome ∧ w = p₁ ++ p₂ := by
  unfold IsTwoPalindrome; rfl

lemma isTwoPalindrome_iff {w : List α} :
    IsTwoPalindrome w ↔ ∃ p₁ p₂, p₁.Palindrome ∧ p₂.Palindrome ∧ w = p₁ ++ p₂ := by
  unfold IsTwoPalindrome; rfl

@[simp]
lemma isTwoPalindrome_nil : IsTwoPalindrome ([] : List α) :=
  ⟨[], [], Palindrome.nil, Palindrome.nil, rfl⟩

@[simp]
lemma isTwoPalindrome_singleton (a : α) : IsTwoPalindrome [a] :=
  ⟨[a], [], Palindrome.singleton a, Palindrome.nil, rfl⟩

/-- Every palindrome is a product of two palindromes. -/
theorem isTwoPalindrome_of_palindrome {w : List α} (hw : w.Palindrome) : w.IsTwoPalindrome :=
  ⟨w, [], hw, Palindrome.nil, by simp⟩

/-- Being a product of two palindromes is invariant under reversal. -/
@[simp, grind =]
theorem isTwoPalindrome_reverse_iff {w : List α} :
    w.reverse.IsTwoPalindrome ↔ w.IsTwoPalindrome := by
  have fwd : ∀ u : List α, u.IsTwoPalindrome → u.reverse.IsTwoPalindrome := by
    rintro u ⟨p₁, p₂, hp₁, hp₂, rfl⟩
    refine ⟨p₂, p₁, hp₂, hp₁, ?_⟩
    rw [reverse_append, hp₂.reverse_eq, hp₁.reverse_eq]
  constructor
  · intro h
    simpa using fwd w.reverse h
  · exact fwd w

/-- Any map between alphabets preserves products of two palindromes. -/
theorem isTwoPalindrome_map (f : α → β) {w : List α} (hw : w.IsTwoPalindrome) :
    (w.map f).IsTwoPalindrome := by
  rcases hw with ⟨p₁, p₂, hp₁, hp₂, rfl⟩
  exact ⟨p₁.map f, p₂.map f, hp₁.map f, hp₂.map f, map_append⟩

/-- An injective alphabet map preserves and reflects products of two palindromes. -/
theorem isTwoPalindrome_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {w : List α} : (w.map f).IsTwoPalindrome ↔ w.IsTwoPalindrome := by
  refine ⟨fun h ↦ ?_, isTwoPalindrome_map f⟩
  rcases h with ⟨q₁, q₂, hq₁, hq₂, heq⟩
  refine ⟨w.take q₁.length, w.drop q₁.length, ?_, ?_, (take_append_drop q₁.length w).symm⟩
  · apply (palindrome_iff_map_of_injective hf).mp
    have htake : (w.take q₁.length).map f = q₁ := by rw [map_take, heq, take_left]
    rwa [htake]
  · apply (palindrome_iff_map_of_injective hf).mp
    have hdrop : (w.drop q₁.length).map f = q₂ := by rw [map_drop, heq, drop_left]
    rwa [hdrop]

end TwoPalindrome

/-! ### Justin's morphisms, Justin's formula, and two-letter central theorem -/

section Justin

variable [DecidableEq α]

/-- Justin's left insertion morphism $\mu_x : \Sigma^* \to \Sigma^*$, mapping $x \mapsto x$ and
$y \mapsto x y$ for $y \neq x$. -/
def justinLeft (x : α) (w : List α) : List α :=
  w.flatMap fun y ↦ if y = x then [x] else [x, y]

/-- Justin's right insertion morphism $\tilde{\mu}_x : \Sigma^* \to \Sigma^*$, mapping
$x \mapsto x$ and $y \mapsto y x$ for $y \neq x$. -/
def justinRight (x : α) (w : List α) : List α :=
  w.flatMap fun y ↦ if y = x then [x] else [y, x]

lemma justinLeft_def (x : α) (w : List α) :
    justinLeft x w = w.flatMap (fun y ↦ if y = x then [x] else [x, y]) := by
  unfold justinLeft; rfl

lemma justinRight_def (x : α) (w : List α) :
    justinRight x w = w.flatMap (fun y ↦ if y = x then [x] else [y, x]) := by
  unfold justinRight; rfl

@[simp, grind =]
lemma justinLeft_nil (x : α) : justinLeft x [] = [] := by
  unfold justinLeft; rfl

@[simp, grind =]
lemma justinRight_nil (x : α) : justinRight x [] = [] := by
  unfold justinRight; rfl

@[simp]
lemma justinLeft_cons (x y : α) (w : List α) :
    justinLeft x (y :: w) = (if y = x then [x] else [x, y]) ++ justinLeft x w := by
  unfold justinLeft; rfl

@[simp]
lemma justinRight_cons (x y : α) (w : List α) :
    justinRight x (y :: w) = (if y = x then [x] else [y, x]) ++ justinRight x w := by
  unfold justinRight; rfl

lemma justinLeft_singleton (x y : α) :
    justinLeft x [y] = if y = x then [x] else [x, y] := by
  simp [justinLeft_cons]

lemma justinRight_singleton (x y : α) :
    justinRight x [y] = if y = x then [x] else [y, x] := by
  simp [justinRight_cons]

@[simp, grind =]
lemma justinLeft_append (x : α) (u v : List α) :
    justinLeft x (u ++ v) = justinLeft x u ++ justinLeft x v := by
  simp only [justinLeft, flatMap_append]

@[simp, grind =]
lemma justinRight_append (x : α) (u v : List α) :
    justinRight x (u ++ v) = justinRight x u ++ justinRight x v := by
  simp only [justinRight, flatMap_append]

@[simp, grind =]
lemma justinLeft_eq_nil_iff {x : α} {w : List α} : justinLeft x w = [] ↔ w = [] := by
  cases w with
  | nil => simp
  | cons y v =>
    rw [justinLeft_cons]
    split_ifs <;> simp

@[simp, grind =]
lemma justinRight_eq_nil_iff {x : α} {w : List α} : justinRight x w = [] ↔ w = [] := by
  cases w with
  | nil => simp
  | cons y v =>
    rw [justinRight_cons]
    split_ifs <;> simp

lemma length_le_justinLeft (x : α) (w : List α) : w.length ≤ (justinLeft x w).length := by
  induction w with
  | nil => simp
  | cons y v ih =>
    rw [justinLeft_cons, length_cons, length_append]
    split_ifs <;> simp <;> omega

lemma length_le_justinRight (x : α) (w : List α) : w.length ≤ (justinRight x w).length := by
  induction w with
  | nil => simp
  | cons y v ih =>
    rw [justinRight_cons, length_cons, length_append]
    split_ifs <;> simp <;> omega

/-- Shift identity relating `justinLeft` and `justinRight`:
`justinLeft x w ++ [x] = x :: justinRight x w`. -/
theorem justinLeft_append_singleton (x : α) (w : List α) :
    justinLeft x w ++ [x] = x :: justinRight x w := by
  induction w with
  | nil => simp
  | cons y v ih =>
    rw [justinLeft_cons, justinRight_cons]
    split_ifs with h
    · subst h
      simp only [cons_append, cons.injEq, true_and]
      exact ih
    · simp only [cons_append, cons.injEq, true_and]
      exact ih

/-- Cyclic rotation identity: `(justinLeft x w).rotate 1 = justinRight x w`. -/
theorem rotate_one_justinLeft (x : α) (w : List α) :
    (justinLeft x w).rotate 1 = justinRight x w := by
  cases w with
  | nil => simp
  | cons y v =>
    have hhead : ∃ t, justinLeft x (y :: v) = x :: t := by
      rw [justinLeft_cons]
      split_ifs
      · exact ⟨justinLeft x v, rfl⟩
      · exact ⟨y :: justinLeft x v, rfl⟩
    rcases hhead with ⟨t, ht⟩
    have hshift := justinLeft_append_singleton x (y :: v)
    rw [ht, cons_append, cons.injEq] at hshift
    rw [ht, rotate_cons_succ, rotate_zero, hshift.2]

/-- Reversal duality for `justinLeft`: `(justinLeft x w).reverse = justinRight x w.reverse`. -/
theorem justinLeft_reverse (x : α) (w : List α) :
    (justinLeft x w).reverse = justinRight x w.reverse := by
  induction w with
  | nil => simp
  | cons y v ih =>
    rw [justinLeft_cons, reverse_append, ih, reverse_cons, justinRight_append,
      justinRight_singleton]
    split_ifs <;> simp

/-- Reversal duality for `justinRight`: `(justinRight x w).reverse = justinLeft x w.reverse`. -/
theorem justinRight_reverse (x : α) (w : List α) :
    (justinRight x w).reverse = justinLeft x w.reverse := by
  have h := congrArg List.reverse (justinLeft_reverse x w.reverse)
  simpa using h.symm

/-- Reversal identity `(justinLeft x w ++ [x]).reverse = justinLeft x w.reverse ++ [x]`. -/
theorem justinLeft_append_singleton_reverse (x : α) (w : List α) :
    (justinLeft x w ++ [x]).reverse = justinLeft x w.reverse ++ [x] := by
  rw [reverse_append, reverse_singleton, justinLeft_reverse, singleton_append,
    ← justinLeft_append_singleton]

/-- `justinRight x` is injective. -/
theorem justinRight_injective (x : α) : Function.Injective (justinRight x) := by
  intro u
  induction u with
  | nil =>
    intro v hv
    exact (justinRight_eq_nil_iff.mp hv.symm).symm
  | cons y u' ih =>
    intro v hv
    cases v with
    | nil =>
      rw [justinRight_nil] at hv
      exact absurd hv (by simp [justinRight_cons]; split_ifs <;> simp)
    | cons z v' =>
      rw [justinRight_cons, justinRight_cons] at hv
      split_ifs at hv with hy hz hz
      · subst hy; subst hz
        simp only [singleton_append, cons.injEq, true_and] at hv
        rw [ih hv]
      · subst hy
        simp only [cons_append, cons.injEq] at hv
        exact absurd hv.1.symm hz
      · subst hz
        simp only [cons_append, cons.injEq] at hv
        exact absurd hv.1 hy
      · simp only [cons_append, cons.injEq] at hv
        rcases hv with ⟨rfl, -, htail⟩
        rw [ih htail]

/-- `justinLeft x` is injective. -/
theorem justinLeft_injective (x : α) : Function.Injective (justinLeft x) := by
  intro u v huv
  have hrev := congrArg List.reverse huv
  rw [justinLeft_reverse, justinLeft_reverse] at hrev
  exact reverse_injective (justinRight_injective x hrev)

/-- Palindrome reflection for `justinLeft`:
`(justinLeft x w ++ [x]).Palindrome ↔ w.Palindrome`. -/
@[simp, grind =]
theorem palindrome_justinLeft_append_iff (x : α) (w : List α) :
    (justinLeft x w ++ [x]).Palindrome ↔ w.Palindrome := by
  rw [Palindrome.iff_reverse_eq, Palindrome.iff_reverse_eq, justinLeft_append_singleton_reverse]
  exact ⟨fun h ↦ justinLeft_injective x (append_cancel_right h), fun h ↦ by rw [h]⟩

/-- Palindrome reflection for `justinRight`:
`(x :: justinRight x w).Palindrome ↔ w.Palindrome`. -/
@[simp, grind =]
theorem palindrome_cons_justinRight_iff (x : α) (w : List α) :
    (x :: justinRight x w).Palindrome ↔ w.Palindrome := by
  rw [← justinLeft_append_singleton, palindrome_justinLeft_append_iff]

private lemma rightPalClosure_justinLeft_append_singleton (x : α) (v : List α) :
    rightPalClosure (justinLeft x v ++ [x]) = justinLeft x (rightPalClosure v) ++ [x] := by
  induction v with
  | nil => simp [Palindrome.singleton]
  | cons a u ih =>
    rw [rightPalClosure_cons (a := a) (v := u)]
    split_ifs with hpal
    · exact rightPalClosure_eq_self_of_palindrome ((palindrome_justinLeft_append_iff x _).mpr hpal)
    · have hnot : ¬ (justinLeft x (a :: u) ++ [x]).Palindrome :=
        fun h ↦ hpal ((palindrome_justinLeft_append_iff x (a :: u)).mp h)
      by_cases hax : a = x
      · subst hax
        have hstep : justinLeft a (a :: u) ++ [a] = a :: (justinLeft a u ++ [a]) := by
          simp [justinLeft_cons]
        rw [hstep, rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ absurd (hstep ▸ h) hnot),
          ih]
        simp [justinLeft_cons, append_assoc]
      · have hstep : justinLeft x (a :: u) ++ [x] = x :: a :: (justinLeft x u ++ [x]) := by
          simp [justinLeft_cons, hax]
        have hnot2 : ¬ (a :: (justinLeft x u ++ [x])).Palindrome := by
          intro hp
          have heq := head_eq_getLast_of_palindrome hp (cons_ne_nil a _)
          have hlast : (a :: (justinLeft x u ++ [x])).getLast (cons_ne_nil a _) = x := by simp
          exact hax (by simpa using heq.trans hlast)
        rw [hstep, rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ absurd (hstep ▸ h) hnot),
          rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2), ih]
        simp [justinLeft_cons, hax, append_assoc]

private lemma rightPalClosure_justinLeft_append_ne (x y : α) (hy : y ≠ x) (v : List α) :
    rightPalClosure (justinLeft x (v ++ [y])) =
      justinLeft x (rightPalClosure (v ++ [y])) ++ [x] := by
  induction v with
  | nil =>
    have hne : ¬ [x, y].Palindrome := by
      intro hp
      have heq := head_eq_getLast_of_palindrome hp (cons_ne_nil x _)
      exact hy.symm (by simpa using heq)
    simp [hy, rightPalClosure_cons, hne, Palindrome.singleton]
  | cons a u ih =>
    rw [cons_append, rightPalClosure_cons (a := a) (v := u ++ [y])]
    split_ifs with hpal
    · have hay : a = y := eq_of_cons_append_singleton_palindrome hpal
      subst hay
      have hupal : u.Palindrome := palindrome_of_cons_append_singleton hpal
      have hstep : justinLeft x (a :: (u ++ [a])) =
          x :: (a :: ((justinLeft x u ++ [x]) ++ [a])) := by
        simp [justinLeft_cons, justinLeft_append, hy, append_assoc]
      have hnot1 : ¬ (x :: (a :: ((justinLeft x u ++ [x]) ++ [a]))).Palindrome := by
        intro hp
        have heq := head_eq_getLast_of_palindrome hp (cons_ne_nil x _)
        have hlast :
            (x :: (a :: ((justinLeft x u ++ [x]) ++ [a]))).getLast (cons_ne_nil x _) = a := by
          simp
        exact hy (by simpa using (heq.trans hlast).symm)
      have hpal2 : (a :: ((justinLeft x u ++ [x]) ++ [a])).Palindrome :=
        Palindrome.cons_concat a ((palindrome_justinLeft_append_iff x u).mpr hupal)
      rw [hstep, rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
        rightPalClosure_eq_self_of_palindrome hpal2]
      simp [append_assoc]
    · by_cases hax : a = x
      · subst hax
        have hstep : justinLeft a (a :: (u ++ [y])) = a :: justinLeft a (u ++ [y]) := by
          simp [justinLeft_cons]
        have hnot1 : ¬ (a :: justinLeft a (u ++ [y])).Palindrome := by
          intro hp
          have hlast : (a :: justinLeft a (u ++ [y])).getLast (cons_ne_nil a _) = y := by
            simp [justinLeft_append, hy]
          have heq := head_eq_getLast_of_palindrome hp (cons_ne_nil a _)
          exact hy (by simpa using (heq.trans hlast).symm)
        rw [hstep, rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1), ih]
        simp [justinLeft_cons, justinLeft_append, append_assoc]
      · have hstep : justinLeft x (a :: (u ++ [y])) = x :: a :: justinLeft x (u ++ [y]) := by
          simp [justinLeft_cons, hax]
        have hnot1 : ¬ (x :: a :: justinLeft x (u ++ [y])).Palindrome := by
          intro hp
          have hlast : (x :: a :: justinLeft x (u ++ [y])).getLast (cons_ne_nil x _) = y := by
            simp [justinLeft_append, hy]
          have heq := head_eq_getLast_of_palindrome hp (cons_ne_nil x _)
          exact hy (by simpa using (heq.trans hlast).symm)
        have hnot2 : ¬ (a :: justinLeft x (u ++ [y])).Palindrome := by
          intro hp
          have hdecomp : a :: justinLeft x (u ++ [y]) = a :: ((justinLeft x u ++ [x]) ++ [y]) := by
            simp [justinLeft_append, hy, append_assoc]
          rw [hdecomp] at hp
          have hay : a = y := eq_of_cons_append_singleton_palindrome hp
          subst hay
          have hupal : u.Palindrome :=
            (palindrome_justinLeft_append_iff x u).mp (palindrome_of_cons_append_singleton hp)
          exact hpal (Palindrome.cons_concat a hupal)
        rw [hstep, rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
          rightPalClosure_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2), ih]
        simp [justinLeft_cons, justinLeft_append, hax, append_assoc]

/-- **Justin's formula** (left form):
`iteratedPal (x :: u) = justinLeft x (iteratedPal u) ++ [x]`. -/
theorem iteratedPal_cons (x : α) (u : List α) :
    iteratedPal (x :: u) = justinLeft x (iteratedPal u) ++ [x] := by
  induction u using reverseRecOn with
  | nil => simp
  | append_singleton v y ih =>
    rw [← cons_append, iteratedPal_append_singleton, iteratedPal_append_singleton, ih]
    by_cases hy : y = x
    · subst hy
      have harg : justinLeft y (iteratedPal v) ++ [y] ++ [y] =
          justinLeft y (iteratedPal v ++ [y]) ++ [y] := by
        simp [justinLeft_append, append_assoc]
      rw [harg, rightPalClosure_justinLeft_append_singleton]
    · have harg : justinLeft x (iteratedPal v) ++ [x] ++ [y] =
          justinLeft x (iteratedPal v ++ [y]) := by
        simp [justinLeft_append, hy]
      rw [harg, rightPalClosure_justinLeft_append_ne x y hy]

/-- **Justin's formula** (right form):
`iteratedPal (x :: u) = x :: justinRight x (iteratedPal u)`. -/
theorem iteratedPal_cons_justinRight (x : α) (u : List α) :
    iteratedPal (x :: u) = x :: justinRight x (iteratedPal u) := by
  rw [iteratedPal_cons, justinLeft_append_singleton]

/-- De Luca's iterated palindromization `iteratedPal : List α → List α` is injective. -/
theorem iteratedPal_injective : Function.Injective (iteratedPal (α := α)) := by
  intro u
  induction u with
  | nil =>
    intro v hv
    exact (iteratedPal_eq_nil_iff.mp hv.symm).symm
  | cons x u' ih =>
    intro v hv
    cases v with
    | nil =>
      rw [iteratedPal_nil, iteratedPal_cons_justinRight] at hv
      exact absurd hv (cons_ne_nil _ _)
    | cons y v' =>
      rw [iteratedPal_cons_justinRight, iteratedPal_cons_justinRight] at hv
      rcases cons.inj hv with ⟨rfl, htail⟩
      rw [ih (justinRight_injective x htail)]

/-- Every contiguous length-`2` factor `[y₁, y₂]` of `justinLeft x w ++ [x]` contains `x`. -/
theorem justinLeft_separating {x : α} {w : List α} {y₁ y₂ : α}
    (h : [y₁, y₂] <:+: justinLeft x w ++ [x]) : y₁ = x ∨ y₂ = x := by
  induction w with
  | nil =>
    rcases h with ⟨s, t, hst⟩
    have hlen := congrArg List.length hst
    simp only [justinLeft_nil, nil_append, length_append, length_cons, length_nil] at hlen
    omega
  | cons z v ih =>
    rw [justinLeft_cons] at h
    split_ifs at h with hzx
    · subst hzx
      simp only [cons_append] at h
      rcases h with ⟨s, t, hst⟩
      cases s with
      | nil =>
        simp only [nil_append, cons_append, cons.injEq] at hst
        exact Or.inl hst.1
      | cons s₀ s' =>
        simp only [cons_append, cons.injEq] at hst
        exact ih ⟨s', t, hst.2⟩
    · simp only [cons_append] at h
      rcases h with ⟨s, t, hst⟩
      cases s with
      | nil =>
        simp only [nil_append, cons_append, cons.injEq] at hst
        exact Or.inl hst.1
      | cons s₀ s' =>
        cases s' with
        | nil =>
          simp only [cons_append, nil_append, cons.injEq] at hst
          rw [justinLeft_append_singleton] at hst
          simp only [cons.injEq] at hst
          exact Or.inr hst.2.2.1
        | cons s₁ s'' =>
          simp only [cons_append, cons.injEq] at hst
          exact ih ⟨s'', t, hst.2.2⟩

/-- Separating first letter property: every contiguous length-`2` factor `[y₁, y₂]` of
`iteratedPal (x :: u)` satisfies `y₁ = x ∨ y₂ = x`. -/
theorem iteratedPal_first_letter_separating {x : α} {u : List α} {y₁ y₂ : α}
    (h : [y₁, y₂] <:+: iteratedPal (x :: u)) : y₁ = x ∨ y₂ = x := by
  rw [iteratedPal_cons] at h
  exact justinLeft_separating h

private lemma justinLeft_eq_append_cons {x : α} {w A B : List α}
    (h : justinLeft x w = A ++ x :: B) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ A = justinLeft x w₁ ∧ x :: B = justinLeft x w₂ := by
  induction w generalizing A with
  | nil =>
    simp only [justinLeft_nil] at h
    exact absurd h (by simp)
  | cons z v ih =>
    cases A with
    | nil => exact ⟨[], z :: v, rfl, rfl, by simpa using h.symm⟩
    | cons a A' =>
      rw [justinLeft_cons] at h
      split_ifs at h with hzx
      · subst hzx
        simp only [cons_append, cons.injEq] at h
        rcases h with ⟨rfl, htail⟩
        rcases ih htail with ⟨w₁, w₂, rfl, rfl, h2⟩
        exact ⟨z :: w₁, w₂, rfl, by simp [justinLeft_cons], h2⟩
      · simp only [cons_append, cons.injEq] at h
        rcases h with ⟨rfl, htail⟩
        cases A' with
        | nil =>
          simp only [nil_append, cons.injEq] at htail
          exact absurd htail.1 hzx
        | cons b A'' =>
          simp only [cons_append, cons.injEq] at htail
          rcases htail with ⟨rfl, htail'⟩
          rcases ih htail' with ⟨w₁, w₂, rfl, rfl, h2⟩
          exact ⟨z :: w₁, w₂, rfl, by simp [justinLeft_cons, hzx], h2⟩

private lemma justinLeft_palindrome_drop_head {x : α} {w q : List α}
    (hw : justinLeft x w = x :: q) (hq : q.Palindrome) : w.Palindrome := by
  apply Palindrome.of_reverse_eq
  apply justinLeft_injective x
  have h : justinLeft x w.reverse ++ [x] = justinLeft x w ++ [x] := calc
    justinLeft x w.reverse ++ [x] = x :: justinRight x w.reverse :=
      justinLeft_append_singleton x w.reverse
    _ = x :: (justinLeft x w).reverse := by rw [justinLeft_reverse]
    _ = x :: (q.reverse ++ [x]) := by rw [hw, reverse_cons]
    _ = (x :: q) ++ [x] := by rw [hq.reverse_eq, cons_append]
    _ = justinLeft x w ++ [x] := by rw [hw]
  exact append_cancel_right h

private lemma justinLeft_head_of_ne_nil {x : α} {w : List α} (hw : w ≠ []) :
    ∃ t, justinLeft x w = x :: t := by
  cases w with
  | nil => exact absurd rfl hw
  | cons y v =>
    rw [justinLeft_cons]
    split_ifs
    · exact ⟨justinLeft x v, rfl⟩
    · exact ⟨y :: justinLeft x v, rfl⟩

private lemma palindrome_justinLeft_tail_of_palindrome {x : α} {p : List α}
    (hp : p.Palindrome) (hne : p ≠ []) :
    ∃ q, q.Palindrome ∧ justinLeft x p = x :: q := by
  have hpal : (justinLeft x p ++ [x]).Palindrome :=
    (palindrome_justinLeft_append_iff x p).mpr hp
  rcases justinLeft_head_of_ne_nil (x := x) hne with ⟨t, ht⟩
  rw [ht] at hpal
  exact ⟨t, palindrome_of_cons_append_singleton (by simpa [cons_append] using hpal), ht⟩

private lemma two_pal_of_justinLeft_palindrome {x : α} {w : List α}
    (hpal : (justinLeft x w).Palindrome) : w.IsTwoPalindrome := by
  cases w using reverseRecOn with
  | nil => exact isTwoPalindrome_nil
  | append_singleton u z =>
    have hne : u ++ [z] ≠ [] := append_ne_nil_of_right_ne_nil u (cons_ne_nil z [])
    have hzne : justinLeft x (u ++ [z]) ≠ [] := justinLeft_eq_nil_iff.not.mpr hne
    rcases justinLeft_head_of_ne_nil (x := x) hne with ⟨t, ht⟩
    have hzx : z = x := by
      by_contra hne_zx
      have hlast : (justinLeft x (u ++ [z])).getLast hzne = z := by
        simp [justinLeft_append, hne_zx]
      have hhead : (justinLeft x (u ++ [z])).head hzne = x := by simp [ht]
      exact hne_zx (hhead.symm.trans ((head_eq_getLast_of_palindrome hpal hzne).trans hlast)).symm
    subst hzx
    simp only [justinLeft_append, justinLeft_singleton, ↓reduceIte] at hpal
    exact ⟨u, [z], (palindrome_justinLeft_append_iff z u).mp hpal, Palindrome.singleton z, rfl⟩

/-- Preservation and reflection of two-palindrome products under `justinLeft`:
`(justinLeft x w).IsTwoPalindrome ↔ w.IsTwoPalindrome`. -/
@[simp, grind =]
theorem isTwoPalindrome_justinLeft_iff (x : α) (w : List α) :
    (justinLeft x w).IsTwoPalindrome ↔ w.IsTwoPalindrome := by
  constructor
  · rintro ⟨P₁, P₂, hP₁, hP₂, heq⟩
    cases hP₁ with
    | nil =>
      rw [nil_append] at heq
      exact two_pal_of_justinLeft_palindrome (heq ▸ hP₂)
    | singleton a =>
      have hwne : w ≠ [] := by rintro rfl; simp at heq
      rcases justinLeft_head_of_ne_nil (x := x) hwne with ⟨t, ht⟩
      rw [ht, singleton_append, cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact isTwoPalindrome_of_palindrome (justinLeft_palindrome_drop_head ht hP₂)
    | cons_concat a hQ =>
      rename_i Q
      cases P₂ with
      | nil =>
        rw [append_nil] at heq
        exact two_pal_of_justinLeft_palindrome (heq ▸ Palindrome.cons_concat a hQ)
      | cons b P₂' =>
        have hwne : w ≠ [] := by rintro rfl; simp at heq
        rcases justinLeft_head_of_ne_nil (x := x) hwne with ⟨t, ht⟩
        have hax : a = x := by
          have h1 := congrArg head? (ht.symm.trans heq)
          simpa using h1.symm
        subst hax
        have heq' : justinLeft a w = (a :: Q) ++ a :: (b :: P₂') := by
          simpa [append_assoc] using heq
        rcases justinLeft_eq_append_cons heq' with ⟨w₁, w₂, rfl, h1, h2⟩
        have hw₁ : w₁.Palindrome :=
          (palindrome_justinLeft_append_iff a w₁).mp
            (by rw [← h1]; exact Palindrome.cons_concat a hQ)
        have hw₂ : w₂.Palindrome := justinLeft_palindrome_drop_head h2.symm hP₂
        exact ⟨w₁, w₂, hw₁, hw₂, rfl⟩
  · rintro ⟨p₁, p₂, hp₁, hp₂, rfl⟩
    by_cases h1 : p₁ = []
    · subst h1
      by_cases h2 : p₂ = []
      · subst h2; simp
      · rcases palindrome_justinLeft_tail_of_palindrome (x := x) hp₂ h2 with ⟨q₂, hq₂, heq₂⟩
        rw [nil_append, heq₂]
        exact ⟨[x], q₂, Palindrome.singleton x, hq₂, rfl⟩
    · by_cases h2 : p₂ = []
      · subst h2
        rcases palindrome_justinLeft_tail_of_palindrome (x := x) hp₁ h1 with ⟨q₁, hq₁, heq₁⟩
        rw [append_nil, heq₁]
        exact ⟨[x], q₁, Palindrome.singleton x, hq₁, rfl⟩
      · rcases palindrome_justinLeft_tail_of_palindrome (x := x) hp₁ h1 with ⟨q₁, hq₁, heq₁⟩
        rcases palindrome_justinLeft_tail_of_palindrome (x := x) hp₂ h2 with ⟨q₂, hq₂, heq₂⟩
        rw [justinLeft_append, heq₁, heq₂]
        exact ⟨x :: (q₁ ++ [x]), q₂, Palindrome.cons_concat x hq₁, hq₂, by simp [append_assoc]⟩

/-- Preservation and reflection of two-palindrome products under `justinRight`:
`(justinRight x w).IsTwoPalindrome ↔ w.IsTwoPalindrome`. -/
@[simp, grind =]
theorem isTwoPalindrome_justinRight_iff (x : α) (w : List α) :
    (justinRight x w).IsTwoPalindrome ↔ w.IsTwoPalindrome := by
  calc
    (justinRight x w).IsTwoPalindrome
        ↔ (justinRight x w).reverse.IsTwoPalindrome := isTwoPalindrome_reverse_iff.symm
    _ ↔ (justinLeft x w.reverse).IsTwoPalindrome := by rw [justinRight_reverse]
    _ ↔ w.reverse.IsTwoPalindrome := isTwoPalindrome_justinLeft_iff x w.reverse
    _ ↔ w.IsTwoPalindrome := isTwoPalindrome_reverse_iff

end Justin

/-! ### Two-letter central theorem -/

section TwoLetterCentral

/-- Two-letter central primitivity theorem: if `a ≠ b` and `m` is a palindrome, then
`a :: m ++ [b]` is primitive. -/
theorem isPrimitive_cons_append_singleton {a b : α} {m : List α} (hab : a ≠ b)
    (hm : m.Palindrome) : (a :: m ++ [b]).IsPrimitive := by
  rw [isPrimitive_iff]
  refine ⟨cons_ne_nil a _, fun d hd_pos hd_lt hrot ↦ ?_⟩
  set w := a :: m ++ [b]
  have hw_len : w.length = m.length + 2 := by simp [w]
  set g := Nat.gcd d w.length
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left w.length hd_pos
  have hg_le_d : g ≤ d := Nat.gcd_le_left w.length hd_pos
  have hg_lt : g < m.length + 2 := by rw [← hw_len]; exact lt_of_le_of_lt hg_le_d hd_lt
  have hg_dvd : g ∣ m.length + 2 := by rw [← hw_len]; exact Nat.gcd_dvd_right d w.length
  have hrot_g : w.rotate g = w := rotate_gcd_eq_self_aux hrot (rotate_length w)
  have hper : ∀ i (hi : i < m.length + 2),
      w[(i + g) % (m.length + 2)]'(hw_len ▸ Nat.mod_lt _ (by omega)) =
        w[i]'(by omega) := by
    intro i hi
    have hiw : i < w.length := by omega
    have hget := congrArg (fun l : List α ↦ l[i]?) hrot_g
    rw [getElem?_eq_getElem (by simpa [length_rotate] using hiw), getElem?_eq_getElem hiw,
      getElem_rotate] at hget
    simpa [hw_len] using Option.some.inj hget
  have hwg1 : w[g - 1]'(by omega) = b := by
    have hlast := hper (m.length + 1) (by omega)
    have hidx : (m.length + 1 + g) % (m.length + 2) = g - 1 := by
      have : m.length + 1 + g = (m.length + 2) + (g - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hw_last : w[m.length + 1]'(by omega) = b := by simp [w]
    simpa [hidx, hw_last] using hlast
  have hg_ne_one : g ≠ 1 := by
    intro hg1
    have hw0 : w[0]'(by omega) = b := by simpa [hg1] using hwg1
    exact hab (by simpa [w] using hw0)
  have h2g : 2 * g ≤ m.length + 2 := by
    rcases hg_dvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | _
      · simp at hk
      · by_contra hk1
        have : k = 1 := by omega
        subst this; simp at hk; omega
    rw [hk]
    nlinarith
  have hw_m1 : w[g - 1]'(by omega) = m[g - 2]'(by omega) := by
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g - 1 ≠ 0)
    have hkm : k = g - 2 := by omega
    simp only [w, cons_append, hk_eq, getElem_cons_succ]
    rw [getElem_append_left (by omega)]
    subst hkm
    rfl
  have hw_wg : w[m.length + 2 - g]'(by omega) = a := by
    have h0 := hper (m.length + 2 - g) (by omega)
    have hidx : (m.length + 2 - g + g) % (m.length + 2) = 0 := by
      have : m.length + 2 - g + g = m.length + 2 := by omega
      rw [this, Nat.mod_self]
    have hw0 : w[0]'(by omega) = a := by simp [w]
    simpa [hidx, hw0] using h0.symm
  have hw_m2 : w[m.length + 2 - g]'(by omega) = m[m.length + 1 - g]'(by omega) := by
    have : m.length + 2 - g = (m.length + 1 - g) + 1 := by omega
    simp only [w, this, cons_append, getElem_cons_succ]
    rw [getElem_append_left (by omega)]
  have hm_rev : m[m.length + 1 - g]'(by omega) = m[g - 2]'(by omega) := by
    have h1 : g - 2 < m.length := by omega
    have hrev := congrArg (fun l : List α ↦ l[g - 2]?) hm.reverse_eq
    rw [getElem?_eq_getElem (by simpa [length_reverse] using h1),
      getElem?_eq_getElem h1, getElem_reverse] at hrev
    have hidx : m.length - 1 - (g - 2) = m.length + 1 - g := by omega
    simpa [hidx] using Option.some.inj hrev
  exact hab (hw_wg.symm.trans (hw_m2.trans (hm_rev.trans (hw_m1.symm.trans hwg1))))

private lemma two_pal_central_step {n : ℕ}
    (ih : ∀ m' : List α, m'.length < n → ∀ (a b : α), a ≠ b → m'.Palindrome →
      (a :: m' ++ [b]).IsTwoPalindrome → ∀ z ∈ m', z = a ∨ z = b)
    {d c : α} {r₁ m' m : List α} (hdc : d ≠ c) (hr₁ : r₁.Palindrome) (hm' : m'.Palindrome)
    (hm_len : m.length ≤ n) (hm_eq : m = r₁ ++ [d, c] ++ m')
    (hm_rev : r₁ ++ [d, c] ++ m' = m' ++ [c, d] ++ r₁) (hrm : r₁.length < m'.length) :
    ∀ z ∈ m, z = d ∨ z = c := by
  have hr₁_pref : r₁ <+: m' := by
    have h1 : r₁ <+: r₁ ++ ([d, c] ++ m') := prefix_append _ _
    have hrev' : r₁ ++ ([d, c] ++ m') = m' ++ ([c, d] ++ r₁) := by
      simpa [append_assoc] using hm_rev
    rw [hrev'] at h1
    exact (isPrefix_append_of_length (le_of_lt hrm)).mp h1
  rcases hr₁_pref with ⟨t, ht⟩
  have ht_len : 1 ≤ t.length := by
    have := congrArg List.length ht; rw [length_append] at this; omega
  rcases Nat.eq_or_lt_of_le ht_len with ht1 | ht2
  · rcases (by cases t with
      | nil => simp at ht1
      | cons e t' =>
        have : t' = [] := eq_nil_of_length_eq_zero (by simpa using ht1)
        subst this; exact ⟨e, rfl⟩ : ∃ e, t = [e]) with ⟨e, rfl⟩
    have hcancel : [d, c] ++ (r₁ ++ [e]) = [e, c, d] ++ r₁ := by
      have h := hm_rev; rw [← ht] at h; simp only [append_assoc] at h
      exact append_cancel_left h
    have hed : e = d := by
      have := congrArg head? hcancel; simpa using this.symm
    subst hed
    have hrot : r₁ ++ [e] = e :: r₁ := by
      simp only [cons_append, cons.injEq, true_and] at hcancel; exact hcancel
    have hr1_all := mem_eq_of_append_singleton_eq_cons hrot
    intro z hz
    rw [hm_eq, ← ht] at hz
    simp only [mem_append, mem_cons, mem_nil_iff, or_false] at hz
    rcases hz with (hzr | rfl | rfl) | (hzr | rfl)
    · exact Or.inl (hr1_all z hzr)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl (hr1_all z hzr)
    · exact Or.inl rfl
  · have hcancel : [d, c] ++ m' = t ++ ([c, d] ++ r₁) := by
      have h : r₁ ++ ([d, c] ++ m') = r₁ ++ (t ++ ([c, d] ++ r₁)) := by
        calc
          r₁ ++ ([d, c] ++ m') = m' ++ ([c, d] ++ r₁) := by
            simpa [append_assoc] using hm_rev
          _ = (r₁ ++ t) ++ ([c, d] ++ r₁) := by rw [← ht]
          _ = r₁ ++ (t ++ ([c, d] ++ r₁)) := by simp [append_assoc]
      exact append_cancel_left h
    rcases (by cases t with
      | nil => simp at ht2
      | cons t0 t' => cases t' with
        | nil => simp at ht2
        | cons t1 s =>
          simp only [cons_append, cons.injEq] at hcancel
          rcases hcancel with ⟨rfl, rfl, _⟩; exact ⟨s, rfl⟩ : ∃ s, t = [d, c] ++ s) with
      ⟨s, rfl⟩
    have hm'_eq : m' = s ++ [c, d] ++ r₁ := by
      simp only [cons_append, cons.injEq, true_and, append_assoc] at hcancel
      simpa [append_assoc] using hcancel
    have hs_pal : s.Palindrome := by
      have h1 : r₁ ++ [d, c] ++ s = m' := by rw [← ht, append_assoc]
      have h2 : m' = s.reverse ++ [c, d] ++ r₁ := by
        calc
          m' = m'.reverse := hm'.reverse_eq.symm
          _ = (r₁ ++ [d, c] ++ s).reverse := by rw [← h1]
          _ = s.reverse ++ [c, d] ++ r₁.reverse := by simp [reverse_append, append_assoc]
          _ = s.reverse ++ [c, d] ++ r₁ := by rw [hr₁.reverse_eq]
      rw [hm'_eq] at h2
      have h3 : s ++ ([c, d] ++ r₁) = s.reverse ++ ([c, d] ++ r₁) := by
        simpa [append_assoc] using h2
      exact Palindrome.of_reverse_eq (append_cancel_right h3).symm
    have hm'_2pal : (d :: m' ++ [c]).IsTwoPalindrome := by
      refine ⟨d :: (r₁ ++ [d]), c :: (s ++ [c]), Palindrome.cons_concat d hr₁,
        Palindrome.cons_concat c hs_pal, ?_⟩
      rw [← ht]; simp [append_assoc]
    have hm'_lt : m'.length < n := by
      have := congrArg List.length hm_eq
      simp only [length_append, length_cons, length_nil] at this; omega
    have hm'_all := ih m' hm'_lt d c hdc hm' hm'_2pal
    intro z hz
    rw [hm_eq] at hz
    simp only [mem_append, mem_cons, mem_nil_iff, or_false] at hz
    rcases hz with (hzr | rfl | rfl) | hzm
    · exact hm'_all z (by rw [← ht]; simp [hzr])
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact hm'_all z hzm

private lemma two_pal_central_aux :
    ∀ n : ℕ, ∀ (m : List α), m.length ≤ n → ∀ (a b : α), a ≠ b → m.Palindrome →
      (a :: m ++ [b]).IsTwoPalindrome → ∀ z ∈ m, z = a ∨ z = b := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ih' : ∀ m' : List α, m'.length < n → ∀ (a b : α), a ≠ b → m'.Palindrome →
        (a :: m' ++ [b]).IsTwoPalindrome → ∀ z ∈ m', z = a ∨ z = b :=
      fun m' hm' a b hab hpm htp ↦ ih m'.length hm' m' le_rfl a b hab hpm htp
    intro m hlen a b hab hm htp
    by_cases hm0 : m = []
    · subst hm0
      simp
    rcases htp with ⟨p₁, p₂, hp₁, hp₂, heq⟩
    have hnot_pal : ¬ (a :: (m ++ [b])).Palindrome := fun h ↦
      hab (eq_of_cons_append_singleton_palindrome h)
    have hp₁_ne : p₁ ≠ [] := by
      rintro rfl
      rw [nil_append, cons_append] at heq
      exact hnot_pal (heq ▸ hp₂)
    have hp₂_ne : p₂ ≠ [] := by
      rintro rfl
      rw [append_nil, cons_append] at heq
      exact hnot_pal (heq ▸ hp₁)
    have hlen_ne : p₁.length ≠ p₂.length := by
      intro hlen_eq
      have htot : m.length + 2 = p₁.length + p₂.length := by
        have := congrArg List.length heq; simpa [length_append] using this
      have hm_pos : 0 < m.length := length_pos_of_ne_nil hm0
      have hk2 : 1 < p₁.length := by omega
      have hp1_last : p₁[p₁.length - 1]'(by omega) = a := by
        have hfirst : p₁[0]'(by omega) = a := by
          have := congrArg (fun l : List α ↦ l[0]?) heq
          rw [getElem?_eq_getElem (by simp), getElem?_append_left (by omega),
            getElem?_eq_getElem (by omega)] at this
          exact (Option.some.inj this).symm
        have hrev := congrArg (fun l : List α ↦ l[p₁.length - 1]?) hp₁.reverse_eq
        rw [getElem?_eq_getElem (by simpa using (by omega : p₁.length - 1 < p₁.length)),
          getElem?_eq_getElem (by omega), getElem_reverse] at hrev
        have hidx : p₁.length - 1 - (p₁.length - 1) = 0 := by omega
        simpa [hidx, hfirst] using (Option.some.inj hrev).symm
      have hp2_first : p₂[0]'(by omega) = b := by
        have hlast : p₂[p₂.length - 1]'(by omega) = b := by
          have := congrArg (fun l : List α ↦ l[m.length + 1]?) heq
          rw [getElem?_eq_getElem (by simp),
            getElem?_append_right (by omega : p₁.length ≤ m.length + 1),
            getElem?_eq_getElem (by omega)] at this
          have hidx2 : m.length + 1 - p₁.length = p₂.length - 1 := by omega
          have hwlast : (a :: m ++ [b])[m.length + 1]'(by simp) = b := by simp
          simpa [hidx2, hwlast] using (Option.some.inj this).symm
        have hrev := congrArg (fun l : List α ↦ l[0]?) hp₂.reverse_eq
        rw [getElem?_eq_getElem (by simpa using (by omega : 0 < p₂.length)),
          getElem?_eq_getElem (by omega), getElem_reverse] at hrev
        simpa [hlast] using (Option.some.inj hrev).symm
      have hw1 : (a :: m ++ [b])[p₁.length - 1]'(by simp; omega) = a := by
        have hget := congrArg (fun l : List α ↦ l[p₁.length - 1]?) heq
        rw [getElem?_eq_getElem (by simp; omega), getElem?_append_left (by omega),
          getElem?_eq_getElem (by omega)] at hget
        simpa [hp1_last] using Option.some.inj hget
      have hw2 : (a :: m ++ [b])[p₁.length]'(by simp; omega) = b := by
        have hget := congrArg (fun l : List α ↦ l[p₁.length]?) heq
        rw [getElem?_eq_getElem (by simp; omega), getElem?_append_right (le_refl _),
          Nat.sub_self, getElem?_eq_getElem (by omega)] at hget
        simpa [hp2_first] using Option.some.inj hget
      have hwm1 : (a :: m ++ [b])[p₁.length - 1]'(by simp; omega) =
          m[p₁.length - 2]'(by omega) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p₁.length - 1 ≠ 0)
        have hkm : k = p₁.length - 2 := by omega
        simp only [cons_append, hk, getElem_cons_succ]
        rw [getElem_append_left (by omega)]
        subst hkm
        rfl
      have hwm2 : (a :: m ++ [b])[p₁.length]'(by simp; omega) =
          m[p₁.length - 1]'(by omega) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p₁.length ≠ 0)
        have hkm : k = p₁.length - 1 := by omega
        simp only [cons_append, hk, getElem_cons_succ]
        rw [getElem_append_left (by omega)]
        subst hkm
        rfl
      have hm_eq : m[p₁.length - 2]'(by omega) = m[p₁.length - 1]'(by omega) := by
        have hrev := congrArg (fun l : List α ↦ l[p₁.length - 1]?) hm.reverse_eq
        have hp1_lt : p₁.length - 1 < m.length := by omega
        rw [getElem?_eq_getElem (by simpa [length_reverse] using hp1_lt),
          getElem?_eq_getElem (by omega), getElem_reverse] at hrev
        have hidx : m.length - 1 - (p₁.length - 1) = p₁.length - 2 := by omega
        simpa [hidx] using Option.some.inj hrev
      exact hab (hw1.symm.trans (hwm1.trans (hm_eq.trans (hwm2.symm.trans hw2))))
    have case_lt : ∀ (x y : α) (q₁ q₂ : List α), x ≠ y →
        q₁.Palindrome → q₂.Palindrome → q₁ ≠ [] → q₂ ≠ [] →
        q₁.length < q₂.length → x :: m ++ [y] = q₁ ++ q₂ → ∀ z ∈ m, z = x ∨ z = y := by
      intro x y q₁ q₂ hxy hq₁ hq₂ hq₁_ne hq₂_ne hlt hsplit
      cases hq₂ with
      | nil => exact absurd rfl hq₂_ne
      | singleton _ =>
        simp only [length_singleton] at hlt
        exact absurd (length_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt)) hq₁_ne
      | cons_concat c hm' =>
        rename_i m'
        have hcy : c = y := by
          have hrev := congrArg List.reverse hsplit
          simp only [cons_append, reverse_append, reverse_cons, reverse_nil, nil_append,
            append_assoc] at hrev
          have hh := congrArg head? hrev
          simp only [head?_cons, Option.some.injEq] at hh
          exact hh.symm
        subst hcy
        have hmm_eq : x :: m = q₁ ++ c :: m' := by
          have h' : (x :: m) ++ [c] = (q₁ ++ c :: m') ++ [c] := by
            simpa [append_assoc] using hsplit
          exact append_cancel_right h'
        cases hq₁ with
        | nil => exact absurd rfl hq₁_ne
        | singleton _ =>
          simp only [singleton_append, cons.injEq] at hmm_eq
          rcases hmm_eq with ⟨rfl, rfl⟩
          have hrot1 : m' ++ [c] = c :: m' := by
            have hrev := hm.reverse_eq
            rwa [reverse_cons, hm'.reverse_eq] at hrev
          exact fun z hz ↦ by
            rcases mem_cons.mp hz with rfl | hzm
            · exact Or.inr rfl
            · exact Or.inr (mem_eq_of_append_singleton_eq_cons hrot1 z hzm)
        | cons_concat d hq₁_pal =>
          rename_i r₁
          have hdx : d = x := by
            have := congrArg head? hmm_eq
            simpa using this.symm
          subst hdx
          simp only [cons_append, cons.injEq] at hmm_eq
          have hm_decomp : m = r₁ ++ [d, c] ++ m' := by
            simpa [append_assoc] using hmm_eq.2
          have hm_rev : r₁ ++ [d, c] ++ m' = m' ++ [c, d] ++ r₁ := by
            calc
              r₁ ++ [d, c] ++ m' = m := hm_decomp.symm
              _ = m.reverse := hm.reverse_eq.symm
              _ = (r₁ ++ [d, c] ++ m').reverse := by rw [hm_decomp]
              _ = m'.reverse ++ [c, d] ++ r₁.reverse := by simp [reverse_append, append_assoc]
              _ = m' ++ [c, d] ++ r₁ := by rw [hm'.reverse_eq, hq₁_pal.reverse_eq]
          have hne_len : r₁.length ≠ m'.length := by
            intro heql
            have hrev' : r₁ ++ ([d, c] ++ m') = m' ++ ([c, d] ++ r₁) := by
              simpa [append_assoc] using hm_rev
            have hpref := append_inj hrev' heql
            have h2 := congrArg head? hpref.2
            simp only [cons_append, head?_cons, Option.some.injEq] at h2
            exact hxy h2
          rcases lt_or_gt_of_ne hne_len with hrm | hmr
          · exact two_pal_central_step ih' hxy hq₁_pal hm' hlen hm_decomp hm_rev hrm
          · have hm_eq2 : m = m' ++ [c, d] ++ r₁ := hm_decomp.trans hm_rev
            have hres := two_pal_central_step ih' hxy.symm hm' hq₁_pal hlen hm_eq2 hm_rev.symm hmr
            exact fun z hz ↦ (hres z hz).symm
    rcases lt_or_gt_of_ne hlen_ne with h12 | h21
    · exact case_lt a b p₁ p₂ hab hp₁ hp₂ hp₁_ne hp₂_ne h12 heq
    · have heq_rev : b :: m ++ [a] = p₂ ++ p₁ := by
        have h := congrArg List.reverse heq
        simpa [reverse_cons, reverse_append, hm.reverse_eq, hp₁.reverse_eq, hp₂.reverse_eq,
          append_assoc] using h
      have hres := case_lt b a p₂ p₁ hab.symm hp₂ hp₁ hp₂_ne hp₁_ne h21 heq_rev
      exact fun z hz ↦ (hres z hz).symm

/-- Two-letter central structure theorem: if `a ≠ b`, `m` is a palindrome, and `a :: m ++ [b]`
is a product of two palindromes, then every letter occurring in `m` is `a` or `b`. -/
theorem mem_eq_or_eq_of_palindrome_of_isTwoPalindrome {a b : α} {m : List α} (hab : a ≠ b)
    (hm : m.Palindrome) (htp : (a :: m ++ [b]).IsTwoPalindrome) :
    ∀ z ∈ m, z = a ∨ z = b :=
  two_pal_central_aux m.length m le_rfl a b hab hm htp

end TwoLetterCentral

/-! ### Concrete witnesses -/

section ConcreteWitnesses

/-- Concrete witnesses on binary (`Bool`) and ternary (`Fin 3`) words verifying
`rightPalClosure`, `iteratedPal`, `IsTwoPalindrome`, `IsPrimitive`, and the two-letter central
word constraints. -/
theorem palclosure_witnesses :
    rightPalClosure ([0, 1, 2] : List (Fin 3)) = [0, 1, 2, 1, 0] ∧
      iteratedPal [false, true, true, false] =
        [false, true, false, true, false, false, true, false, true, false] ∧
      ([0, 2, 1, 2, 1, 1, 2, 1, 2] : List (Fin 3)).IsTwoPalindrome ∧
      ¬ ([0, 1, 2] : List (Fin 3)).IsTwoPalindrome ∧
      ([0, 1, 0, 1, 1] : List (Fin 3)).IsPrimitive := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨[0], [2, 1, 2, 1, 1, 2, 1, 2], Palindrome.singleton 0,
      Palindrome.of_reverse_eq (by decide), by decide⟩
  · rintro ⟨p₁, p₂, hp₁, hp₂, heq⟩
    have hmem := mem_eq_or_eq_of_palindrome_of_isTwoPalindrome (a := (0 : Fin 3)) (b := 2)
      (m := [1]) (by decide) (Palindrome.singleton 1) ⟨p₁, p₂, hp₁, hp₂, heq⟩ 1 (by simp)
    revert hmem
    decide
  · exact isPrimitive_cons_append_singleton (a := (0 : Fin 3)) (b := 1) (m := [1, 0, 1])
      (by decide) (Palindrome.of_reverse_eq (by decide))

end ConcreteWitnesses

end List
