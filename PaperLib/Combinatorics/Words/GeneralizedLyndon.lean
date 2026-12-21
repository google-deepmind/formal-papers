module

public import PaperLib.Combinatorics.Words.BlockSubstitution
public import PaperLib.Combinatorics.Words.Lyndon
public import PaperLib.Combinatorics.Words.PrefixOrder

/-!
# Generalized Lexicographic Orders and Generalized Lyndon Words

This module develops position-dependent generalized lexicographic orders on finite words
`List α` and right-infinite words `ℕ → α` induced by a sequence of linear orders
`ord : ℕ → LinearOrder α`, together with finite and infinite generalized Lyndon words,
nonincreasing generalized Lyndon factorizations, and the Burcroff–Winsor extension conjecture.

## Main declarations

- `List.posLt`, `List.posLe`, `List.instDecidablePosLt`, `List.instDecidablePosLe`:
  position-indexed strict and weak letter comparisons induced by `ord : ℕ → LinearOrder α`.
- `List.GenLexLt`, `List.GenLexLe`, `List.genLexLtBool`, `List.instDecidableRelGenLexLt`,
  `List.instDecidableRelGenLexLe`: strict and weak generalized lexicographic orders on `List α`,
  index characterizations, strict and linear order laws, and computable decidability.
- `List.dualLinearOrder`, `List.dualGenOrder`, `List.stdLexOrder`, `List.antiLexOrder`,
  `List.altLexOrder`: pointwise dual order sequences, constant standard and opposite
  lexicographic order sequences, and the alternating (Galois) order sequence.
- `List.IsGenLyndon`, `List.isGenLyndon_iff_lt_rotate`, `List.instDecidablePredIsGenLyndon`,
  `List.IsGenLyndon.isPrimitive`, `List.isGenLyndon_stdLexOrder_iff`: finite generalized Lyndon
  words, cyclic rotation characterization, decidability, primitivity, and agreement with
  `List.IsLyndon` under `List.stdLexOrder`.
- `InfiniteWord.InfGenLexLt`, `InfiniteWord.InfGenLexLe`: strict and weak generalized
  lexicographic orders on right-infinite words `ℕ → α`.
- `InfiniteWord.IsInfGenLyndon`, `InfiniteWord.HasInfGenLyndonSuffix`,
  `List.IsFinGenLyndonFact`, `InfiniteWord.InfWordFactorization`,
  `InfiniteWord.IsNonincreasingGenLyndonFact`, `InfiniteWord.BurcroffWinsorConjecture`:
  infinite generalized Lyndon words and suffixes, finite and infinite nonincreasing generalized
  Lyndon factorizations, and the Burcroff–Winsor extension conjecture.

## References

* Amanda Burcroff, Eric Winsor, *Generalized Lyndon Factorizations of Infinite Words*,
  arXiv:1905.04746 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace List

section PositionalOrder

variable {α : Type*}

/-- Strict letter comparison at 0-based position `k` under `ord : ℕ → LinearOrder α`. -/
@[expose] def posLt (ord : ℕ → LinearOrder α) (k : ℕ) (a b : α) : Prop := (ord k).lt a b

theorem posLt_def (ord : ℕ → LinearOrder α) (k : ℕ) (a b : α) :
    posLt ord k a b = (ord k).lt a b := rfl

/-- Decidability of `List.posLt ord k a b` inherited from `ord k`. -/
instance instDecidablePosLt (ord : ℕ → LinearOrder α) (k : ℕ) (a b : α) :
    Decidable (posLt ord k a b) := (ord k).toDecidableLT a b

/-- Weak letter comparison at 0-based position `k` under `ord : ℕ → LinearOrder α`. -/
@[expose] def posLe (ord : ℕ → LinearOrder α) (k : ℕ) (a b : α) : Prop := (ord k).le a b

theorem posLe_def (ord : ℕ → LinearOrder α) (k : ℕ) (a b : α) :
    posLe ord k a b = (ord k).le a b := rfl

/-- Decidability of `List.posLe ord k a b` inherited from `ord k`. -/
instance instDecidablePosLe (ord : ℕ → LinearOrder α) (k : ℕ) (a b : α) :
    Decidable (posLe ord k a b) := (ord k).toDecidableLE a b

theorem posLt_irrefl (ord : ℕ → LinearOrder α) (k : ℕ) (a : α) : ¬ posLt ord k a a :=
  let _ := ord k; lt_irrefl a

theorem posLt_asymm {ord : ℕ → LinearOrder α} {k : ℕ} {a b : α}
    (h : posLt ord k a b) : ¬ posLt ord k b a := let _ := ord k; lt_asymm h

theorem posLt_ne {ord : ℕ → LinearOrder α} {k : ℕ} {a b : α} (h : posLt ord k a b) : a ≠ b :=
  let _ := ord k; ne_of_lt h

theorem posLt_trans {ord : ℕ → LinearOrder α} {k : ℕ} {a b c : α}
    (hab : posLt ord k a b) (hbc : posLt ord k b c) : posLt ord k a c :=
  let _ := ord k; lt_trans hab hbc

theorem posLt_trichotomy (ord : ℕ → LinearOrder α) (k : ℕ) (a b : α) :
    posLt ord k a b ∨ a = b ∨ posLt ord k b a := let _ := ord k; lt_trichotomy a b

theorem posLe_refl (ord : ℕ → LinearOrder α) (k : ℕ) (a : α) : posLe ord k a a :=
  let _ := ord k; le_refl a

theorem posLe_trans {ord : ℕ → LinearOrder α} {k : ℕ} {a b c : α}
    (hab : posLe ord k a b) (hbc : posLe ord k b c) : posLe ord k a c :=
  let _ := ord k; le_trans hab hbc

theorem posLe_antisymm {ord : ℕ → LinearOrder α} {k : ℕ} {a b : α}
    (hab : posLe ord k a b) (hba : posLe ord k b a) : a = b :=
  let _ := ord k; le_antisymm hab hba

theorem posLe_total (ord : ℕ → LinearOrder α) (k : ℕ) (a b : α) :
    posLe ord k a b ∨ posLe ord k b a := let _ := ord k; le_total a b

theorem posLe_iff_eq_or_posLt {ord : ℕ → LinearOrder α} {k : ℕ} {a b : α} :
    posLe ord k a b ↔ a = b ∨ posLt ord k a b := let _ := ord k; le_iff_eq_or_lt

theorem not_posLt_iff {ord : ℕ → LinearOrder α} {k : ℕ} {a b : α} :
    ¬ posLt ord k a b ↔ posLe ord k b a := let _ := ord k; not_lt

theorem not_posLe_iff {ord : ℕ → LinearOrder α} {k : ℕ} {a b : α} :
    ¬ posLe ord k a b ↔ posLt ord k b a := let _ := ord k; not_le

end PositionalOrder

section GenLexOrder

variable {α : Type*}

/-- Strict generalized lexicographic order on finite words `List α` induced by `ord`:
`StrictPrefix x y` or `x = p ++ a :: s` and `y = p ++ b :: s'` with `posLt ord p.length a b`. -/
def GenLexLt (ord : ℕ → LinearOrder α) (x y : List α) : Prop :=
  StrictPrefix x y ∨
    ∃ (p s s' : List α) (a b : α), x = p ++ a :: s ∧ y = p ++ b :: s' ∧ posLt ord p.length a b

theorem genLexLt_def (ord : ℕ → LinearOrder α) (x y : List α) :
    GenLexLt ord x y = (StrictPrefix x y ∨
      ∃ (p s s' : List α) (a b : α),
        x = p ++ a :: s ∧ y = p ++ b :: s' ∧ posLt ord p.length a b) := by rfl

/-- Index characterization of `GenLexLt`: `StrictPrefix x y` or first-difference `posLt`. -/
theorem genLexLt_iff_strictPrefix_or_exists_index {ord : ℕ → LinearOrder α} {x y : List α} :
    GenLexLt ord x y ↔
      StrictPrefix x y ∨
        ∃ (k : ℕ) (hx : k < x.length) (hy : k < y.length),
          x.take k = y.take k ∧ posLt ord k x[k] y[k] := by
  rw [genLexLt_def]; refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨p, s, s', a, b, rfl, rfl, hab⟩
    refine ⟨p.length, by simp, by simp, by simp, ?_⟩
    simpa only [getElem_append_right (le_refl p.length), Nat.sub_self, getElem_cons_zero] using hab
  · rintro ⟨k, hx, hy, htake, hab⟩
    refine ⟨x.take k, x.drop (k + 1), y.drop (k + 1), x[k], y[k], ?_, ?_, ?_⟩
    · exact (take_append_drop k x).symm.trans (by rw [drop_eq_getElem_cons hx])
    · rw [htake]; exact (take_append_drop k y).symm.trans (by rw [drop_eq_getElem_cons hy])
    · simpa only [length_take, Nat.min_eq_left hx.le] using hab

/-- Equal-length characterization of `GenLexLt` via first differing index `k`. -/
theorem genLexLt_iff_exists_index_of_length_eq {ord : ℕ → LinearOrder α} {x y : List α}
    (hlen : x.length = y.length) :
    GenLexLt ord x y ↔
      ∃ (k : ℕ) (hx : k < x.length) (hy : k < y.length),
        x.take k = y.take k ∧ posLt ord k x[k] y[k] := by
  rw [genLexLt_iff_strictPrefix_or_exists_index]
  exact ⟨fun h ↦ h.resolve_left fun hsp ↦ by have := hsp.length_lt; omega, Or.inr⟩

private lemma getElem_eq_of_take_eq {x y : List α} {j k : ℕ}
    (hj : j < k) (hx : k ≤ x.length) (hy : k ≤ y.length) (ht : x.take k = y.take k) :
    x[j]'(lt_of_lt_of_le hj hx) = y[j]'(lt_of_lt_of_le hj hy) := by
  have hg := congrArg (fun l ↦ l[j]?) ht
  have h₁ : j < (x.take k).length := by simp [hj, lt_of_lt_of_le hj hx]
  have h₂ : j < (y.take k).length := by simp [hj, lt_of_lt_of_le hj hy]
  rwa [getElem?_eq_getElem h₁, getElem?_eq_getElem h₂, Option.some.injEq,
    getElem_take, getElem_take] at hg

private lemma take_eq_index_unique {x y : List α} {k₁ k₂ : ℕ}
    (hx₁ : k₁ < x.length) (hy₁ : k₁ < y.length) (ht₁ : x.take k₁ = y.take k₁)
    (hne₁ : x[k₁] ≠ y[k₁]) (hx₂ : k₂ < x.length) (hy₂ : k₂ < y.length)
    (ht₂ : x.take k₂ = y.take k₂) (hne₂ : x[k₂] ≠ y[k₂]) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact absurd (getElem_eq_of_take_eq hlt hx₂.le hy₂.le ht₂) hne₁
  · exact heq
  · exact absurd (getElem_eq_of_take_eq hgt hx₁.le hy₁.le ht₁) hne₂

/-- Irreflexivity of `GenLexLt`. -/
theorem genLexLt_irrefl (ord : ℕ → LinearOrder α) (x : List α) : ¬ GenLexLt ord x x := by
  rw [genLexLt_iff_strictPrefix_or_exists_index]
  rintro (hsp | ⟨k, _, _, _, hlt⟩)
  · exact not_strictPrefix_self x hsp
  · exact posLt_irrefl ord k _ hlt

/-- Asymmetry of `GenLexLt`. -/
theorem genLexLt_asymm {ord : ℕ → LinearOrder α} {x y : List α}
    (hxy : GenLexLt ord x y) : ¬ GenLexLt ord y x := by
  rw [genLexLt_iff_strictPrefix_or_exists_index] at hxy ⊢
  rintro (hyx_sp | ⟨k₂, hy₂, hx₂, ht₂, hlt₂⟩)
  · rcases hxy with hxy_sp | ⟨_, _, hy₁, _, hlt₁⟩
    · exact hxy_sp.asymm hyx_sp
    · exact (posLt_ne hlt₁).symm (hyx_sp.isPrefix.getElem hy₁)
  · rcases hxy with hxy_sp | ⟨k₁, hx₁, hy₁, ht₁, hlt₁⟩
    · exact (posLt_ne hlt₂).symm (hxy_sp.isPrefix.getElem hx₂)
    · have hk :=
        take_eq_index_unique hx₁ hy₁ ht₁ (posLt_ne hlt₁) hx₂ hy₂ ht₂.symm (posLt_ne hlt₂).symm
      subst hk; exact posLt_asymm hlt₁ hlt₂

/-- Transitivity of `GenLexLt`. -/
theorem genLexLt_trans {ord : ℕ → LinearOrder α} {x y z : List α}
    (hxy : GenLexLt ord x y) (hyz : GenLexLt ord y z) : GenLexLt ord x z := by
  rw [genLexLt_iff_strictPrefix_or_exists_index] at hxy hyz ⊢
  rcases hxy with hxy_sp | ⟨k₁, hx₁, hy₁, ht₁, hlt₁⟩
  · rcases hyz with hyz_sp | ⟨k₂, _, hz₂, ht₂, hlt₂⟩
    · exact Or.inl (hxy_sp.trans hyz_sp)
    · by_cases hk : x.length ≤ k₂
      · refine Or.inl (strictPrefix_iff_isPrefix_and_length_lt.mpr ⟨?_, by omega⟩)
        have hxt : x <+: y.take k₂ := by
          rw [prefix_iff_eq_take, take_take, Nat.min_eq_left hk]
          exact prefix_iff_eq_take.mp hxy_sp.isPrefix
        exact (ht₂ ▸ hxt).trans (take_prefix k₂ z)
      · have hkx : k₂ < x.length := Nat.lt_of_not_ge hk
        have hx_take : x.take k₂ = y.take k₂ := by
          have := congrArg (take k₂) (prefix_iff_eq_take.mp hxy_sp.isPrefix)
          rwa [take_take, Nat.min_eq_left hkx.le] at this
        exact Or.inr ⟨k₂, hkx, hz₂, hx_take.trans ht₂, (hxy_sp.isPrefix.getElem hkx).symm ▸ hlt₂⟩
  · rcases hyz with hyz_sp | ⟨k₂, hy₂, hz₂, ht₂, hlt₂⟩
    · have hy_take : y.take k₁ = z.take k₁ := by
        have := congrArg (take k₁) (prefix_iff_eq_take.mp hyz_sp.isPrefix)
        rwa [take_take, Nat.min_eq_left hy₁.le] at this
      exact Or.inr ⟨k₁, hx₁, lt_trans hy₁ hyz_sp.length_lt, ht₁.trans hy_take,
        hyz_sp.isPrefix.getElem hy₁ ▸ hlt₁⟩
    · rcases lt_trichotomy k₁ k₂ with hklt | rfl | hkgt
      · have hyz_k₁ : y.take k₁ = z.take k₁ := by
          have := congrArg (take k₁) ht₂; rwa [take_take, take_take,
            Nat.min_eq_left hklt.le] at this
        exact Or.inr ⟨k₁, hx₁, lt_trans hklt hz₂, ht₁.trans hyz_k₁,
          getElem_eq_of_take_eq hklt hy₂.le hz₂.le ht₂ ▸ hlt₁⟩
      · exact Or.inr ⟨k₁, hx₁, hz₂, ht₁.trans ht₂, posLt_trans hlt₁ hlt₂⟩
      · have hxy_k₂ : x.take k₂ = y.take k₂ := by
          have := congrArg (take k₂) ht₁; rwa [take_take, take_take,
            Nat.min_eq_left hkgt.le] at this
        exact Or.inr ⟨k₂, lt_trans hkgt hx₁, hz₂, hxy_k₂.trans ht₂,
          (getElem_eq_of_take_eq hkgt hx₁.le hy₁.le ht₁).symm ▸ hlt₂⟩

private lemma exists_first_diff_list {x y : List α}
    (h : x.take (min x.length y.length) ≠ y.take (min x.length y.length)) :
    ∃ (k : ℕ) (hx : k < x.length) (hy : k < y.length),
      x.take k = y.take k ∧ x[k] ≠ y[k] := by
  classical
  have hex : ∃ (k : ℕ) (hk : k < min x.length y.length),
      x[k]'(lt_of_lt_of_le hk (Nat.min_le_left _ _)) ≠
        y[k]'(lt_of_lt_of_le hk (Nat.min_le_right _ _)) := by
    by_contra hno; push Not at hno; apply h
    refine ext_getElem (by simp) fun k hk₁ _ ↦ ?_
    simp only [length_take, Nat.min_eq_left (Nat.min_le_left _ _)] at hk₁
    rw [getElem_take, getElem_take]; exact hno k hk₁
  let k := Nat.find hex; obtain ⟨hk_min, hne⟩ := Nat.find_spec hex
  have hx : k < x.length := lt_of_lt_of_le hk_min (Nat.min_le_left _ _)
  have hy : k < y.length := lt_of_lt_of_le hk_min (Nat.min_le_right _ _)
  refine ⟨k, hx, hy, ext_getElem (by simp [hx.le, hy.le]) fun j hj₁ _ ↦ ?_, hne⟩
  simp only [length_take, Nat.min_eq_left hx.le] at hj₁
  rw [getElem_take, getElem_take]
  by_contra hnej; exact Nat.find_min hex hj₁ ⟨lt_trans hj₁ hk_min, hnej⟩

/-- Trichotomy of `GenLexLt`: `GenLexLt ord x y`, `x = y`, or `GenLexLt ord y x`. -/
theorem genLexLt_trichotomy (ord : ℕ → LinearOrder α) (x y : List α) :
    GenLexLt ord x y ∨ x = y ∨ GenLexLt ord y x := by
  classical
  by_cases htake : x.take (min x.length y.length) = y.take (min x.length y.length)
  · rcases lt_trichotomy x.length y.length with hlt | heq | hgt
    · refine Or.inl (Or.inl (strictPrefix_iff_isPrefix_and_length_lt.mpr ⟨?_, hlt⟩))
      rw [prefix_iff_eq_take]; simpa only [Nat.min_eq_left hlt.le, take_length] using htake
    · refine Or.inr (Or.inl ?_)
      have ht := htake; rwa [heq, Nat.min_self, take_length, ← heq, take_length] at ht
    · refine Or.inr (Or.inr (Or.inl (strictPrefix_iff_isPrefix_and_length_lt.mpr ⟨?_, hgt⟩)))
      rw [prefix_iff_eq_take]; simpa only [Nat.min_eq_right hgt.le, take_length] using htake.symm
  · obtain ⟨k, hx, hy, htk, hne⟩ := exists_first_diff_list htake
    rcases posLt_trichotomy ord k x[k] y[k] with hab | heq | hba
    · exact Or.inl (genLexLt_iff_strictPrefix_or_exists_index.mpr (Or.inr ⟨k, hx, hy, htk, hab⟩))
    · exact absurd heq hne
    · exact Or.inr (Or.inr (genLexLt_iff_strictPrefix_or_exists_index.mpr
        (Or.inr ⟨k, hy, hx, htk.symm, hba⟩)))

/-- Computable Boolean decision helper for `GenLexLt` starting at offset `k`. -/
@[expose] def genLexLtBool (ord : ℕ → LinearOrder α) : ℕ → List α → List α → Bool
  | _, [], [] => false
  | _, [], _ :: _ => true
  | _, _ :: _, [] => false
  | k, a :: x, b :: y =>
    if posLt ord k a b then true
    else if posLt ord k b a then false
    else genLexLtBool ord (k + 1) x y

theorem genLexLtBool_iff (ord : ℕ → LinearOrder α) :
    ∀ (k : ℕ) (x y : List α),
      genLexLtBool ord k x y = true ↔ GenLexLt (fun i ↦ ord (k + i)) x y
  | k, [], [] => by
    simp only [genLexLtBool, Bool.false_eq_true, false_iff]; exact genLexLt_irrefl _ []
  | k, [], b :: y => by
    simp only [genLexLtBool, true_iff]; exact Or.inl ⟨nil_prefix, (cons_ne_nil b y).symm⟩
  | k, a :: x, [] => by
    simp only [genLexLtBool, Bool.false_eq_true, false_iff]
    rw [genLexLt_iff_strictPrefix_or_exists_index]
    rintro (hsp | ⟨_, _, hy, _⟩) <;> [exact not_strictPrefix_nil_right _ hsp; simp at hy]
  | k, a :: x, b :: y => by
    dsimp only [genLexLtBool]
    by_cases hab : posLt ord k a b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h]; simp only [true_iff]
      exact Or.inr ⟨[], x, y, a, b, rfl, rfl, by simpa [posLt] using hab⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      by_cases hba : posLt ord k b a
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hba h]; simp only [Bool.false_eq_true, false_iff]
        exact genLexLt_asymm (Or.inr ⟨[], y, x, b, a, rfl, rfl, by simpa [posLt] using hba⟩)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hba]
        have heq : a = b := posLe_antisymm (not_posLt_iff.mp hba) (not_posLt_iff.mp hab)
        subst heq
        rw [genLexLtBool_iff ord (k + 1) x y,
          show (fun i ↦ ord (k + 1 + i)) = fun i ↦ ord (k + (i + 1)) from
            funext fun i ↦ congrArg ord (by omega)]
        refine ⟨?_, ?_⟩
        · rintro (hsp | ⟨p, s, s', c, d, rfl, rfl, hcd⟩)
          · exact Or.inl (hsp.cons a)
          · exact Or.inr ⟨a :: p, s, s', c, d, rfl, rfl, by simpa [posLt] using hcd⟩
        · rintro (hsp | ⟨p, s, s', c, d, hx, hy, hcd⟩)
          · exact Or.inl (strictPrefix_cons_iff.mp hsp)
          · cases p with
            | nil =>
              simp only [nil_append, cons.injEq] at hx hy
              rcases hx with ⟨rfl, _⟩; rcases hy with ⟨rfl, _⟩
              exact absurd hcd (posLt_irrefl _ _ _)
            | cons e p =>
              simp only [cons_append, cons.injEq] at hx hy
              exact Or.inr ⟨p, s, s', c, d, hx.2, hy.2, by simpa [posLt] using hcd⟩

/-- Computable decidability instance for `GenLexLt ord`. -/
instance instDecidableRelGenLexLt (ord : ℕ → LinearOrder α) :
    DecidableRel (GenLexLt ord) := fun x y ↦
  decidable_of_iff (genLexLtBool ord 0 x y = true) (by
    simpa only [Nat.zero_add] using genLexLtBool_iff ord 0 x y)

/-- Weak generalized lexicographic order on finite words `List α`: `x = y` or `GenLexLt ord x y`. -/
def GenLexLe (ord : ℕ → LinearOrder α) (x y : List α) : Prop := x = y ∨ GenLexLt ord x y

theorem genLexLe_def (ord : ℕ → LinearOrder α) (x y : List α) :
    GenLexLe ord x y = (x = y ∨ GenLexLt ord x y) := by rfl

@[simp, grind =] theorem genLexLe_iff {ord : ℕ → LinearOrder α} {x y : List α} :
    GenLexLe ord x y ↔ x = y ∨ GenLexLt ord x y := Iff.rfl

/-- Reflexivity of `GenLexLe`. -/
theorem genLexLe_refl (ord : ℕ → LinearOrder α) (x : List α) : GenLexLe ord x x := Or.inl rfl

/-- Transitivity of `GenLexLe`. -/
theorem genLexLe_trans {ord : ℕ → LinearOrder α} {x y z : List α}
    (hxy : GenLexLe ord x y) (hyz : GenLexLe ord y z) : GenLexLe ord x z := by
  rcases hxy with rfl | hxy'; · exact hyz
  rcases hyz with rfl | hyz'; · exact Or.inr hxy'
  exact Or.inr (genLexLt_trans hxy' hyz')

/-- Antisymmetry of `GenLexLe`. -/
theorem genLexLe_antisymm {ord : ℕ → LinearOrder α} {x y : List α}
    (hxy : GenLexLe ord x y) (hyx : GenLexLe ord y x) : x = y := by
  rcases hxy with rfl | hxy'; · rfl
  rcases hyx with rfl | hyx'; · rfl
  exact absurd hyx' (genLexLt_asymm hxy')

/-- Totality of `GenLexLe`. -/
theorem genLexLe_total (ord : ℕ → LinearOrder α) (x y : List α) :
    GenLexLe ord x y ∨ GenLexLe ord y x := by
  rcases genLexLt_trichotomy ord x y with hlt | rfl | hgt
  · exact Or.inl (Or.inr hlt)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr hgt)

@[simp, grind =] theorem not_genLexLt_iff {ord : ℕ → LinearOrder α} {x y : List α} :
    ¬ GenLexLt ord x y ↔ GenLexLe ord y x := by
  refine ⟨fun h ↦ ?_, fun h hlt ↦ ?_⟩
  · rcases genLexLt_trichotomy ord x y with hlt | rfl | hgt
    · exact absurd hlt h
    · exact Or.inl rfl
    · exact Or.inr hgt
  · rcases h with rfl | hgt <;> [exact genLexLt_irrefl ord y hlt; exact genLexLt_asymm hlt hgt]

@[grind =] theorem not_genLexLe_iff {ord : ℕ → LinearOrder α} {x y : List α} :
    ¬ GenLexLe ord x y ↔ GenLexLt ord y x := by
  rw [← not_genLexLt_iff]; exact Classical.not_not

/-- Computable decidability instance for `GenLexLe ord`. -/
instance instDecidableRelGenLexLe (ord : ℕ → LinearOrder α) :
    DecidableRel (GenLexLe ord) := fun x y ↦
  let _ : DecidableEq α := (ord 0).toDecidableEq
  inferInstanceAs (Decidable (x = y ∨ GenLexLt ord x y))

end GenLexOrder

section StandardOrders

variable {α : Type*}

/-- Reverse a `LinearOrder α` into its dual linear order via `OrderDual`. -/
@[expose, instance_reducible]
def dualLinearOrder (L : LinearOrder α) : LinearOrder α :=
  let _ : LinearOrder α := L; inferInstanceAs (LinearOrder (OrderDual α))

@[simp, grind =] theorem dualLinearOrder_lt_iff (L : LinearOrder α) (a b : α) :
    (dualLinearOrder L).lt a b ↔ L.lt b a := Iff.rfl

@[simp, grind =] theorem dualLinearOrder_le_iff (L : LinearOrder α) (a b : α) :
    (dualLinearOrder L).le a b ↔ L.le b a := Iff.rfl

/-- Pointwise dual generalized lexicographic order sequence, reversing `ord k` at every `k`. -/
@[expose, instance_reducible]
def dualGenOrder (ord : ℕ → LinearOrder α) : ℕ → LinearOrder α := fun k ↦ dualLinearOrder (ord k)

theorem dualGenOrder_def (ord : ℕ → LinearOrder α) :
    dualGenOrder ord = fun k ↦ dualLinearOrder (ord k) := rfl

@[simp, grind =] theorem posLt_dualGenOrder_iff {ord : ℕ → LinearOrder α} {k : ℕ} {a b : α} :
    posLt (dualGenOrder ord) k a b ↔ posLt ord k b a := Iff.rfl

@[simp, grind =] theorem posLe_dualGenOrder_iff {ord : ℕ → LinearOrder α} {k : ℕ} {a b : α} :
    posLe (dualGenOrder ord) k a b ↔ posLe ord k b a := Iff.rfl

/-- The constant standard lexicographic order sequence on `[LinearOrder α]`. -/
@[expose, instance_reducible]
def stdLexOrder [inst : LinearOrder α] : ℕ → LinearOrder α := fun _ ↦ inst

theorem stdLexOrder_def [inst : LinearOrder α] : stdLexOrder (α := α) = fun _ ↦ inst := rfl

@[simp, grind =] theorem posLt_stdLexOrder_iff [LinearOrder α] {k : ℕ} {a b : α} :
    posLt stdLexOrder k a b ↔ a < b := Iff.rfl

@[simp, grind =] theorem posLe_stdLexOrder_iff [LinearOrder α] {k : ℕ} {a b : α} :
    posLe stdLexOrder k a b ↔ a ≤ b := Iff.rfl

@[simp, grind =] theorem genLexLt_stdLexOrder_iff [LinearOrder α] {x y : List α} :
    GenLexLt stdLexOrder x y ↔ x < y := by
  refine Iff.trans ?_ (lt_iff_lex_lt x y).symm
  refine ⟨?_, ?_⟩
  · rintro (hsp | ⟨p, s, s', a, b, rfl, rfl, hab⟩)
    · rcases strictPrefix_iff_exists_cons_append.mp hsp with ⟨a, z, rfl⟩
      simpa only [append_nil] using Lex.append_left (· < ·) Lex.nil x
    · exact Lex.append_left (· < ·) (Lex.rel hab) p
  · intro hlex; induction hlex with
    | nil => exact Or.inl ⟨nil_prefix, (cons_ne_nil _ _).symm⟩
    | @rel a s b s' hab => exact Or.inr ⟨[], s, s', a, b, rfl, rfl, hab⟩
    | @cons a x y _ ih =>
      rcases ih with hsp | ⟨p, s, s', c, d, rfl, rfl, hcd⟩
      · exact Or.inl (hsp.cons a)
      · exact Or.inr ⟨a :: p, s, s', c, d, rfl, rfl, hcd⟩

@[grind =] theorem genLexLe_stdLexOrder_iff [LinearOrder α] {x y : List α} :
    GenLexLe stdLexOrder x y ↔ x ≤ y := by
  rw [genLexLe_iff, genLexLt_stdLexOrder_iff, le_iff_eq_or_lt]

/-- The opposite (anti-lexicographic) order sequence on `[LinearOrder α]`. -/
@[expose, instance_reducible]
def antiLexOrder [inst : LinearOrder α] : ℕ → LinearOrder α := fun _ ↦ dualLinearOrder inst

theorem antiLexOrder_def [inst : LinearOrder α] :
    antiLexOrder (α := α) = fun _ ↦ dualLinearOrder inst := rfl

theorem antiLexOrder_eq_dualGenOrder_stdLexOrder [LinearOrder α] :
    antiLexOrder (α := α) = dualGenOrder stdLexOrder := rfl

@[simp, grind =] theorem posLt_antiLexOrder_iff [LinearOrder α] {k : ℕ} {a b : α} :
    posLt antiLexOrder k a b ↔ b < a := Iff.rfl

@[simp, grind =] theorem posLe_antiLexOrder_iff [LinearOrder α] {k : ℕ} {a b : α} :
    posLe antiLexOrder k a b ↔ b ≤ a := Iff.rfl

/-- The alternating (Galois) generalized lexicographic order sequence on `[LinearOrder α]`:
standard at even 0-based indices (`k % 2 = 0`), opposite at odd 0-based indices (`k % 2 = 1`). -/
@[expose, instance_reducible]
def altLexOrder [inst : LinearOrder α] : ℕ → LinearOrder α :=
  fun k ↦ if k % 2 = 0 then inst else dualLinearOrder inst

theorem altLexOrder_def [inst : LinearOrder α] :
    altLexOrder (α := α) = fun k ↦ if k % 2 = 0 then inst else dualLinearOrder inst := rfl

@[simp, grind =] theorem posLt_altLexOrder_even [inst : LinearOrder α] {k : ℕ}
    (hk : k % 2 = 0) {a b : α} : posLt altLexOrder k a b ↔ a < b := by
  have hk0 : altLexOrder (α := α) k = inst := by
    dsimp only [altLexOrder]; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
  rw [posLt_def, hk0]

@[simp, grind =] theorem posLt_altLexOrder_odd [inst : LinearOrder α] {k : ℕ}
    (hk : k % 2 = 1) {a b : α} : posLt altLexOrder k a b ↔ b < a := by
  have hne : k % 2 ≠ 0 := by omega
  have hk1 : altLexOrder (α := α) k = dualLinearOrder inst := by
    dsimp only [altLexOrder]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  rw [posLt_def, hk1, dualLinearOrder_lt_iff]

end StandardOrders

section GenLyndon

variable {α : Type*}

/-- A finite word `w : List α` is generalized Lyndon with respect to `ord` if `w ≠ []` and
`GenLexLt ord (u ++ v) (v ++ u)` for every decomposition `w = u ++ v` with `u ≠ []` and `v ≠ []`. -/
def IsGenLyndon (ord : ℕ → LinearOrder α) (w : List α) : Prop :=
  w ≠ [] ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → w = u ++ v → GenLexLt ord (u ++ v) (v ++ u)

theorem isGenLyndon_def (ord : ℕ → LinearOrder α) (w : List α) :
    IsGenLyndon ord w =
      (w ≠ [] ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → w = u ++ v → GenLexLt ord (u ++ v) (v ++ u)) :=
  by rfl

@[simp, grind =] theorem isGenLyndon_iff {ord : ℕ → LinearOrder α} {w : List α} :
    IsGenLyndon ord w ↔
      w ≠ [] ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → w = u ++ v → GenLexLt ord (u ++ v) (v ++ u) :=
  Iff.rfl

/-- Every finite generalized Lyndon word is nonempty. -/
theorem IsGenLyndon.ne_nil {ord : ℕ → LinearOrder α} {w : List α} (hw : IsGenLyndon ord w) :
    w ≠ [] := hw.1

/-- The empty word is not generalized Lyndon. -/
theorem not_isGenLyndon_nil (ord : ℕ → LinearOrder α) : ¬ IsGenLyndon ord ([] : List α) :=
  fun h ↦ h.ne_nil rfl

/-- Every single-letter word `[a]` is generalized Lyndon. -/
theorem isGenLyndon_singleton (ord : ℕ → LinearOrder α) (a : α) : IsGenLyndon ord [a] := by
  refine ⟨cons_ne_nil a [], fun u v hu hv heq ↦ ?_⟩
  have hlen := congrArg length heq
  have := length_pos_of_ne_nil hu; have := length_pos_of_ne_nil hv
  simp only [length_singleton, length_append] at hlen; omega

/-- Rotation characterization of `IsGenLyndon ord w`. -/
theorem isGenLyndon_iff_lt_rotate {ord : ℕ → LinearOrder α} {w : List α} :
    IsGenLyndon ord w ↔
      w ≠ [] ∧ ∀ k, 0 < k → k < w.length → GenLexLt ord w (w.rotate k) := by
  rw [isGenLyndon_iff]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro h k hk0 hk
    have htake_ne : w.take k ≠ [] := fun h0 ↦ by
      have := congrArg length h0; simp only [length_take, length_nil] at this; omega
    have hdrop_ne : w.drop k ≠ [] := fun h0 ↦ by
      have := congrArg length h0; simp only [length_drop, length_nil] at this; omega
    have hrot := rotate_eq_drop_append_take (l := w) hk.le
    have hsplit : w = w.take k ++ w.drop k := (take_append_drop k w).symm
    have hlt := h (w.take k) (w.drop k) htake_ne hdrop_ne hsplit
    rwa [← hsplit, ← hrot] at hlt
  · rintro h u v hu hv rfl
    have hk0 : 0 < u.length := length_pos_of_ne_nil hu
    have hk : u.length < (u ++ v).length := by
      simp only [length_append]; exact Nat.lt_add_of_pos_right (length_pos_of_ne_nil hv)
    simpa only [rotate_append_length_eq u v] using h u.length hk0 hk

theorem IsGenLyndon.lt_rotate {ord : ℕ → LinearOrder α} {w : List α} (hw : IsGenLyndon ord w)
    {k : ℕ} (hk0 : 0 < k) (hk : k < w.length) : GenLexLt ord w (w.rotate k) :=
  (isGenLyndon_iff_lt_rotate.mp hw).2 k hk0 hk

/-- Computable decidability instance for `IsGenLyndon ord`. -/
instance instDecidablePredIsGenLyndon (ord : ℕ → LinearOrder α) :
    DecidablePred (IsGenLyndon ord) := fun w ↦
  let _ : DecidableEq α := (ord 0).toDecidableEq
  decidable_of_iff (w ≠ [] ∧ ∀ k < w.length, 0 < k → GenLexLt ord w (w.rotate k))
    (isGenLyndon_iff_lt_rotate.trans
      (and_congr_right fun _ ↦ ⟨fun h k hk h0 ↦ h k h0 hk, fun h k h0 hk ↦ h k hk h0⟩)).symm

/-- Every finite generalized Lyndon word is primitive (`List.IsPrimitive`). -/
theorem IsGenLyndon.isPrimitive {ord : ℕ → LinearOrder α} {w : List α}
    (hw : IsGenLyndon ord w) : IsPrimitive w := by
  rw [isPrimitive_iff]
  refine ⟨hw.ne_nil, fun d hd0 hd hrot ↦ ?_⟩
  have hlt := hw.lt_rotate hd0 hd; rw [hrot] at hlt; exact genLexLt_irrefl ord w hlt

/-- Under `stdLexOrder`, `IsGenLyndon stdLexOrder w` coincides with `List.IsLyndon w`. -/
@[grind =] theorem isGenLyndon_stdLexOrder_iff [LinearOrder α] {w : List α} :
    IsGenLyndon stdLexOrder w ↔ IsLyndon w := by
  rw [isGenLyndon_iff_lt_rotate, isLyndon_iff_lt_rotate]; simp only [genLexLt_stdLexOrder_iff]

end GenLyndon

end List

namespace InfiniteWord

section InfGenLexOrder

variable {α : Type*}

/-- Strict generalized lexicographic order on right-infinite words `ℕ → α`. -/
def InfGenLexLt (ord : ℕ → LinearOrder α) (x y : ℕ → α) : Prop :=
  ∃ k : ℕ, List.infPrefix x k = List.infPrefix y k ∧ List.posLt ord k (x k) (y k)

theorem infGenLexLt_def (ord : ℕ → LinearOrder α) (x y : ℕ → α) :
    InfGenLexLt ord x y =
      ∃ k : ℕ, List.infPrefix x k = List.infPrefix y k ∧ List.posLt ord k (x k) (y k) := by rfl

@[simp, grind =] theorem infGenLexLt_iff {ord : ℕ → LinearOrder α} {x y : ℕ → α} :
    InfGenLexLt ord x y ↔
      ∃ k : ℕ, List.infPrefix x k = List.infPrefix y k ∧ List.posLt ord k (x k) (y k) := Iff.rfl

private lemma infPrefix_eq_index_unique {x y : ℕ → α} {k₁ k₂ : ℕ}
    (hp₁ : List.infPrefix x k₁ = List.infPrefix y k₁) (hne₁ : x k₁ ≠ y k₁)
    (hp₂ : List.infPrefix x k₂ = List.infPrefix y k₂) (hne₂ : x k₂ ≠ y k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have hg := congrArg (fun l ↦ l[k₁]?) hp₂
    simp only [List.getElem?_infPrefix, hlt, ↓reduceIte, Option.some.injEq] at hg
    exact absurd hg hne₁
  · exact heq
  · have hg := congrArg (fun l ↦ l[k₂]?) hp₁
    simp only [List.getElem?_infPrefix, hgt, ↓reduceIte, Option.some.injEq] at hg
    exact absurd hg hne₂

/-- Irreflexivity of `InfGenLexLt`. -/
theorem infGenLexLt_irrefl (ord : ℕ → LinearOrder α) (x : ℕ → α) : ¬ InfGenLexLt ord x x :=
  fun ⟨k, _, hlt⟩ ↦ List.posLt_irrefl ord k (x k) hlt

/-- Asymmetry of `InfGenLexLt`. -/
theorem infGenLexLt_asymm {ord : ℕ → LinearOrder α} {x y : ℕ → α}
    (hxy : InfGenLexLt ord x y) : ¬ InfGenLexLt ord y x := by
  rcases hxy with ⟨k₁, hp₁, hlt₁⟩; rintro ⟨k₂, hp₂, hlt₂⟩
  have hk :=
    infPrefix_eq_index_unique hp₁ (List.posLt_ne hlt₁) hp₂.symm (List.posLt_ne hlt₂).symm
  subst hk; exact List.posLt_asymm hlt₁ hlt₂

/-- Transitivity of `InfGenLexLt`. -/
theorem infGenLexLt_trans {ord : ℕ → LinearOrder α} {x y z : ℕ → α}
    (hxy : InfGenLexLt ord x y) (hyz : InfGenLexLt ord y z) : InfGenLexLt ord x z := by
  rcases hxy with ⟨k₁, hp₁, hlt₁⟩; rcases hyz with ⟨k₂, hp₂, hlt₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hyz_k₁ : List.infPrefix y k₁ = List.infPrefix z k₁ := by
      have ht := congrArg (List.take k₁) hp₂
      rwa [List.infPrefix_take, List.infPrefix_take, Nat.min_eq_left hlt.le] at ht
    have hyz_elem : y k₁ = z k₁ := by
      simpa only [List.getElem?_infPrefix, hlt, ↓reduceIte, Option.some.injEq] using
        congrArg (fun l ↦ l[k₁]?) hp₂
    exact ⟨k₁, hp₁.trans hyz_k₁, hyz_elem ▸ hlt₁⟩
  · exact ⟨k₁, hp₁.trans hp₂, List.posLt_trans hlt₁ hlt₂⟩
  · have hxy_k₂ : List.infPrefix x k₂ = List.infPrefix y k₂ := by
      have ht := congrArg (List.take k₂) hp₁
      rwa [List.infPrefix_take, List.infPrefix_take, Nat.min_eq_left hgt.le] at ht
    have hxy_elem : x k₂ = y k₂ := by
      simpa only [List.getElem?_infPrefix, hgt, ↓reduceIte, Option.some.injEq] using
        congrArg (fun l ↦ l[k₂]?) hp₁
    exact ⟨k₂, hxy_k₂.trans hp₂, hxy_elem.symm ▸ hlt₂⟩

/-- Trichotomy of `InfGenLexLt` on right-infinite words. -/
theorem infGenLexLt_trichotomy (ord : ℕ → LinearOrder α) (x y : ℕ → α) :
    InfGenLexLt ord x y ∨ x = y ∨ InfGenLexLt ord y x := by
  classical
  by_cases heq : x = y; · exact Or.inr (Or.inl heq)
  have hex : ∃ k : ℕ, x k ≠ y k := by by_contra hno; push Not at hno; exact heq (funext hno)
  let k := Nat.find hex; have hne : x k ≠ y k := Nat.find_spec hex
  have hp : List.infPrefix x k = List.infPrefix y k := by
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    rw [List.getElem_infPrefix, List.getElem_infPrefix]
    have hjk : j < k := by simpa only [List.length_infPrefix] using hj₁
    by_contra hnej; exact Nat.find_min hex hjk hnej
  rcases List.posLt_trichotomy ord k (x k) (y k) with hab | hab_eq | hba
  · exact Or.inl ⟨k, hp, hab⟩
  · exact absurd hab_eq hne
  · exact Or.inr (Or.inr ⟨k, hp.symm, hba⟩)

/-- Weak generalized lexicographic order on right-infinite words `ℕ → α`. -/
def InfGenLexLe (ord : ℕ → LinearOrder α) (x y : ℕ → α) : Prop := x = y ∨ InfGenLexLt ord x y

theorem infGenLexLe_def (ord : ℕ → LinearOrder α) (x y : ℕ → α) :
    InfGenLexLe ord x y = (x = y ∨ InfGenLexLt ord x y) := by rfl

@[simp, grind =] theorem infGenLexLe_iff {ord : ℕ → LinearOrder α} {x y : ℕ → α} :
    InfGenLexLe ord x y ↔ x = y ∨ InfGenLexLt ord x y := Iff.rfl

/-- Reflexivity of `InfGenLexLe`. -/
theorem infGenLexLe_refl (ord : ℕ → LinearOrder α) (x : ℕ → α) : InfGenLexLe ord x x := Or.inl rfl

/-- Transitivity of `InfGenLexLe`. -/
theorem infGenLexLe_trans {ord : ℕ → LinearOrder α} {x y z : ℕ → α}
    (hxy : InfGenLexLe ord x y) (hyz : InfGenLexLe ord y z) : InfGenLexLe ord x z := by
  rcases hxy with rfl | hxy'; · exact hyz
  rcases hyz with rfl | hyz'; · exact Or.inr hxy'
  exact Or.inr (infGenLexLt_trans hxy' hyz')

/-- Antisymmetry of `InfGenLexLe`. -/
theorem infGenLexLe_antisymm {ord : ℕ → LinearOrder α} {x y : ℕ → α}
    (hxy : InfGenLexLe ord x y) (hyx : InfGenLexLe ord y x) : x = y := by
  rcases hxy with rfl | hxy'; · rfl
  rcases hyx with rfl | hyx'; · rfl
  exact absurd hyx' (infGenLexLt_asymm hxy')

/-- Totality of `InfGenLexLe`. -/
theorem infGenLexLe_total (ord : ℕ → LinearOrder α) (x y : ℕ → α) :
    InfGenLexLe ord x y ∨ InfGenLexLe ord y x := by
  rcases infGenLexLt_trichotomy ord x y with hlt | rfl | hgt
  · exact Or.inl (Or.inr hlt)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr hgt)

@[grind =] theorem not_infGenLexLt_iff {ord : ℕ → LinearOrder α} {x y : ℕ → α} :
    ¬ InfGenLexLt ord x y ↔ InfGenLexLe ord y x := by
  refine ⟨fun h ↦ ?_, fun h hlt ↦ ?_⟩
  · rcases infGenLexLt_trichotomy ord x y with hlt | rfl | hgt
    · exact absurd hlt h
    · exact Or.inl rfl
    · exact Or.inr hgt
  · rcases h with rfl | hgt
    · exact infGenLexLt_irrefl ord y hlt
    · exact infGenLexLt_asymm hlt hgt

@[grind =] theorem not_infGenLexLe_iff {ord : ℕ → LinearOrder α} {x y : ℕ → α} :
    ¬ InfGenLexLe ord x y ↔ InfGenLexLt ord y x := by
  rw [← not_infGenLexLt_iff]; exact Classical.not_not

end InfGenLexOrder

section InfGenLyndon

variable {α : Type*}

/-- A right-infinite word `w : ℕ → α` is infinite generalized Lyndon with respect to `ord` if
`InfGenLexLt ord w (fun i ↦ w (k + i))` for all `0 < k`. -/
def IsInfGenLyndon (ord : ℕ → LinearOrder α) (w : ℕ → α) : Prop :=
  ∀ k : ℕ, 0 < k → InfGenLexLt ord w (fun i ↦ w (k + i))

theorem isInfGenLyndon_def (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    IsInfGenLyndon ord w = ∀ k : ℕ, 0 < k → InfGenLexLt ord w (fun i ↦ w (k + i)) := by rfl

@[simp, grind =] theorem isInfGenLyndon_iff {ord : ℕ → LinearOrder α} {w : ℕ → α} :
    IsInfGenLyndon ord w ↔ ∀ k : ℕ, 0 < k → InfGenLexLt ord w (fun i ↦ w (k + i)) := Iff.rfl

/-- Predicate asserting that `w : ℕ → α` has at least one infinite generalized Lyndon suffix. -/
def HasInfGenLyndonSuffix (ord : ℕ → LinearOrder α) (w : ℕ → α) : Prop :=
  ∃ k : ℕ, IsInfGenLyndon ord (fun i ↦ w (k + i))

theorem hasInfGenLyndonSuffix_def (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    HasInfGenLyndonSuffix ord w = ∃ k : ℕ, IsInfGenLyndon ord (fun i ↦ w (k + i)) := by rfl

@[simp, grind =] theorem hasInfGenLyndonSuffix_iff {ord : ℕ → LinearOrder α} {w : ℕ → α} :
    HasInfGenLyndonSuffix ord w ↔ ∃ k : ℕ, IsInfGenLyndon ord (fun i ↦ w (k + i)) := Iff.rfl

/-- Every infinite generalized Lyndon word has an infinite generalized Lyndon suffix. -/
theorem IsInfGenLyndon.hasInfGenLyndonSuffix {ord : ℕ → LinearOrder α} {w : ℕ → α}
    (hw : IsInfGenLyndon ord w) : HasInfGenLyndonSuffix ord w :=
  ⟨0, by simpa only [Nat.zero_add] using hw⟩

end InfGenLyndon

end InfiniteWord

namespace List

section FinGenLyndonFact

variable {α : Type*}

/-- Finite nonincreasing generalized Lyndon factorization of `w : List α` into `ls`:
`ls.flatten = w`, each factor is generalized Lyndon, and `periodicWord ls[i + 1]` is at most
`periodicWord ls[i]` under `InfiniteWord.InfGenLexLe ord`. -/
def IsFinGenLyndonFact (ord : ℕ → LinearOrder α) (w : List α) (ls : List (List α)) : Prop :=
  ls.flatten = w ∧ (∀ l ∈ ls, IsGenLyndon ord l) ∧
    ∀ (i : ℕ) (hi : i + 1 < ls.length) (h0 : ls[i] ≠ []) (h1 : ls[i + 1] ≠ []),
      InfiniteWord.InfGenLexLe ord (periodicWord ls[i + 1] h1) (periodicWord ls[i] h0)

theorem isFinGenLyndonFact_def (ord : ℕ → LinearOrder α) (w : List α) (ls : List (List α)) :
    IsFinGenLyndonFact ord w ls =
      (ls.flatten = w ∧ (∀ l ∈ ls, IsGenLyndon ord l) ∧
        ∀ (i : ℕ) (hi : i + 1 < ls.length) (h0 : ls[i] ≠ []) (h1 : ls[i + 1] ≠ []),
          InfiniteWord.InfGenLexLe ord (periodicWord ls[i + 1] h1) (periodicWord ls[i] h0)) :=
  by rfl

@[simp] theorem isFinGenLyndonFact_nil (ord : ℕ → LinearOrder α) :
    IsFinGenLyndonFact ord ([] : List α) [] :=
  ⟨rfl, fun _ h ↦ False.elim (not_mem_nil h), fun _ hi ↦ False.elim (by simp at hi)⟩

@[simp, grind =] theorem isFinGenLyndonFact_singleton {ord : ℕ → LinearOrder α} {l : List α} :
    IsFinGenLyndonFact ord l [l] ↔ IsGenLyndon ord l := by
  refine ⟨fun ⟨_, hl, _⟩ ↦ hl l (by simp), fun hl ↦ ⟨by simp, fun x hx ↦ ?_, fun _ hi ↦ ?_⟩⟩
  · rcases mem_singleton.mp hx with rfl; exact hl
  · simp at hi

end FinGenLyndonFact

section Witnesses

/-- Positive alternating-order witness: `[0, 1, 0]` is generalized Lyndon under `altLexOrder`. -/
theorem isGenLyndon_altLexOrder_zero_one_zero :
    IsGenLyndon altLexOrder ([0, 1, 0] : List (Fin 2)) := by decide

/-- Negative alternating-order witness: `[1, 0]` is not generalized Lyndon under `altLexOrder`. -/
theorem not_isGenLyndon_altLexOrder_one_zero :
    ¬ IsGenLyndon altLexOrder ([1, 0] : List (Fin 2)) := by decide

end Witnesses

end List

namespace InfiniteWord

section FactorizationAndConjecture

variable {α : Type*}

/-- Factorization of a right-infinite word into either finitely many generalized Lyndon
terms (`init` finite words followed by a final infinite word `last`) or infinitely many
finite words (`factors : ℕ → List α`). -/
inductive InfWordFactorization (α : Type*)
  | finite (init : List (List α)) (last : ℕ → α)
  | infinite (factors : ℕ → List α)

/-- Nonincreasing generalized Lyndon factorization predicate on `w : ℕ → α`. -/
def IsNonincreasingGenLyndonFact (ord : ℕ → LinearOrder α) (w : ℕ → α) :
    InfWordFactorization α → Prop
  | .finite init last =>
      List.infPrefix w init.flatten.length = init.flatten ∧
        (fun i ↦ w (init.flatten.length + i)) = last ∧
        List.IsFinGenLyndonFact ord init.flatten init ∧
        IsInfGenLyndon ord last ∧
        ∀ (h : init ≠ []) (hl : init.getLast h ≠ []),
          InfGenLexLe ord last (List.periodicWord (init.getLast h) hl)
  | .infinite factors =>
      ConcatStreamsTo factors w ∧
        (∀ i : ℕ, List.IsGenLyndon ord (factors i)) ∧
        ∀ (i : ℕ) (h0 : factors i ≠ []) (h1 : factors (i + 1) ≠ []),
          InfGenLexLe ord (List.periodicWord (factors (i + 1)) h1)
            (List.periodicWord (factors i) h0)

@[simp, grind =] theorem isNonincreasingGenLyndonFact_finite_iff {ord : ℕ → LinearOrder α}
    {w : ℕ → α} {init : List (List α)} {last : ℕ → α} :
    IsNonincreasingGenLyndonFact ord w (.finite init last) ↔
      List.infPrefix w init.flatten.length = init.flatten ∧
        (fun i ↦ w (init.flatten.length + i)) = last ∧
        List.IsFinGenLyndonFact ord init.flatten init ∧
        IsInfGenLyndon ord last ∧
        ∀ (h : init ≠ []) (hl : init.getLast h ≠ []),
          InfGenLexLe ord last (List.periodicWord (init.getLast h) hl) := Iff.rfl

@[simp, grind =] theorem isNonincreasingGenLyndonFact_infinite_iff {ord : ℕ → LinearOrder α}
    {w : ℕ → α} {factors : ℕ → List α} :
    IsNonincreasingGenLyndonFact ord w (.infinite factors) ↔
      ConcatStreamsTo factors w ∧
        (∀ i : ℕ, List.IsGenLyndon ord (factors i)) ∧
        ∀ (i : ℕ) (h0 : factors i ≠ []) (h1 : factors (i + 1) ≠ []),
          InfGenLexLe ord (List.periodicWord (factors (i + 1)) h1)
            (List.periodicWord (factors i) h0) := Iff.rfl

/-- Any right-infinite word admitting `.finite init last` satisfies `HasInfGenLyndonSuffix`. -/
theorem IsNonincreasingGenLyndonFact.hasInfGenLyndonSuffix_of_finite
    {ord : ℕ → LinearOrder α} {w : ℕ → α} {init : List (List α)} {last : ℕ → α}
    (hf : IsNonincreasingGenLyndonFact ord w (.finite init last)) :
    HasInfGenLyndonSuffix ord w := by
  rcases hf with ⟨_, hshift, _, hlast, _⟩
  exact ⟨init.flatten.length, hshift.symm ▸ hlast⟩

/-- **Burcroff–Winsor Extension Conjecture**: every finite generalized Lyndon word of length at
least `2` over an alphabet `α : Type u` is a prefix of some infinite generalized Lyndon word.

Proved by Chunqing Liu and Chuyu Liu (Liu–Liu) in
*An Eventually Periodic Extension Theorem for Generalized Lyndon Words*
([Hexagon:2612.05310v1](https://hexagonmath.org/2612.05310v1)).

External Lean 4 verification:
`Papers.BurcroffWinsor.extension` proves this exact proposition.
<https://github.com/smilexiaoyu/LiuLiuMath-Research/tree/10a22bb>
See `works/burcroff-winsor-lyndon-extension/verification/README.md` at commit
`10a22bb62c673ce3c5a1f54615156c952d777ad2`. -/
def BurcroffWinsorConjecture.{u} : Prop :=
  ∀ {α : Type u} (ord : ℕ → LinearOrder α) (v : List α),
    List.IsGenLyndon ord v → 2 ≤ v.length →
      ∃ w : ℕ → α, IsInfGenLyndon ord w ∧ List.infPrefix w v.length = v

theorem burcroffWinsorConjecture_def.{u} :
    BurcroffWinsorConjecture.{u} =
      (∀ {α : Type u} (ord : ℕ → LinearOrder α) (v : List α),
        List.IsGenLyndon ord v → 2 ≤ v.length →
          ∃ w : ℕ → α, IsInfGenLyndon ord w ∧ List.infPrefix w v.length = v) := by rfl

@[simp, grind =] theorem burcroffWinsorConjecture_iff.{u} :
    BurcroffWinsorConjecture.{u} ↔
      ∀ {α : Type u} (ord : ℕ → LinearOrder α) (v : List α),
        List.IsGenLyndon ord v → 2 ≤ v.length →
          ∃ w : ℕ → α, IsInfGenLyndon ord w ∧ List.infPrefix w v.length = v := Iff.rfl

/-- Positive infinite witness: `0 1^ω` (`fun n : ℕ ↦ decide (0 < n)`) is infinite generalized
Lyndon under `List.stdLexOrder`. -/
theorem isInfGenLyndon_stdLexOrder_zero_ones :
    IsInfGenLyndon List.stdLexOrder (fun n : ℕ ↦ decide (0 < n)) := by
  intro k hk
  refine ⟨0, rfl, ?_⟩
  rw [List.posLt_stdLexOrder_iff]
  simp [hk]

end FactorizationAndConjecture

end InfiniteWord
