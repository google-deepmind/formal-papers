module

public import PaperLib.Combinatorics.Words.FractionalPower
public import PaperLib.Combinatorics.Words.SquareFree

import Mathlib.Combinatorics.Compactness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Square-Free Word Avoidance, Bi-Infinite Extensions, and the Separation Property

This module complements `PaperLib.Combinatorics.Words.SquareFree` and
`PaperLib.Combinatorics.Words.FractionalPower` with reusable word-combinatorial tools over
arbitrary alphabets `α`:

1. **Finite square-free utilities and small-alphabet structural bounds**:
   pair characterizations (`List.isSquareFree_pair_iff`), prefix/suffix/reversal closure, adjacent
   distinctness (`List.IsSquareFree.ne_getElem_succ`), slice characterization
   (`List.isSquareFree_iff_forall_slice`), length bounds over alphabets of size `≤ 1` and `≤ 2`,
   the `[a, b, a]` classification of ternary length-`3` words over `≤ 2` letters, and
   unavoidable `xyxz`/`zxyx` and `xyx` factors in square-free words of length `≥ 6` over alphabets
   of size `≤ 3`.
2. **One-sided and bi-infinite square-free words**:
   pointwise characterizations and adjacent distinctness for `InfiniteWord.IsSquareFree`,
   bi-infinite square-free words `InfiniteWord.IsSquareFreeBiInfinite`, invariance under shifts,
   reflection, restriction, and injective maps, and Rado selection lifting from one-sided to
   bi-infinite square-free words (`InfiniteWord.exists_isSquareFreeBiInfinite_of_isSquareFree`).
3. **Separation property (`List.HasSeparationProperty`)**:
   words in which any two occurrences of a nonempty factor `x` are separated by a strictly longer
   intervening factor `y` (`x ++ y ++ x <:+: w → |x| < |y|`), closure under infixes, reversal, and
   injective maps, square-freeness and palindrome avoidance, and the strict exponent-avoidance
   implication `List.IsStrictPowerFreeWord.hasSeparationProperty_of_lt` (`r < 3 / 2`).

## Main declarations

* `List.isSquareFree_pair_iff`, `List.IsSquareFree.of_prefix`, `List.IsSquareFree.of_suffix`,
  `List.isSquareFree_reverse_iff`, `List.isSquareFree_iff_forall_slice`,
  `List.IsSquareFree.ne_getElem_succ`.
* `List.IsSquareFree.length_le_one_of_subsingleton`,
  `List.IsSquareFree.length_le_one_of_enatCard_le_one`,
  `List.IsSquareFree.length_le_three_of_card_le_two`,
  `List.IsSquareFree.eq_aba_of_length_eq_three_of_card_le_two`,
  `List.exists_xyxz_or_zxyx_infix_of_isSquareFree`,
  `List.exists_palindromic_three_infix_of_isSquareFree`.
* `InfiniteWord.isSquareFree_iff_forall_ne`, `InfiniteWord.IsSquareFree.ne_succ`,
  `InfiniteWord.IsSquareFreeBiInfinite`,
  `InfiniteWord.exists_isSquareFreeBiInfinite_of_isSquareFree`.
* `List.HasSeparationProperty`, `List.hasSeparationProperty_def`, `List.hasSeparationProperty_iff`,
  `List.HasSeparationProperty.of_infix`, `List.HasSeparationProperty.map_of_injective`,
  `List.HasSeparationProperty.reverse`, `List.HasSeparationProperty.not_square_infix`,
  `List.HasSeparationProperty.ne_getElem_add_two`,
  `List.IsStrictPowerFreeWord.hasSeparationProperty_of_lt`.

## Formalization notes

None.

## References

* Michał Dębski, Jarosław Grytczuk, Bartłomiej Pawlik, *Extensions and reductions of squarefree
  words*, arXiv:2209.08507 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace List

section FiniteSquareFreeUtilities

variable {α β : Type*}

/-- A two-letter word `[a, b]` is square-free iff `a ≠ b`. -/
theorem isSquareFree_pair_iff {a b : α} : IsSquareFree [a, b] ↔ a ≠ b := by
  refine ⟨fun h hab ↦ h [a] (cons_ne_nil a []) ⟨[], [], by rw [hab]; rfl⟩,
    fun hne x hx ⟨l, r, h⟩ ↦ ?_⟩
  have hlen := congrArg length h
  simp only [length_append, length_cons, length_nil] at hlen
  have hpos : 0 < x.length := length_pos_of_ne_nil hx
  obtain rfl := eq_nil_of_length_eq_zero (by omega : l.length = 0)
  obtain rfl := eq_nil_of_length_eq_zero (by omega : r.length = 0)
  have hlenx : x.length = 1 := by omega
  obtain ⟨c, rfl⟩ := length_eq_one_iff.mp hlenx
  simp only [nil_append, append_nil, singleton_append, cons.injEq, and_true] at h
  exact hne (h.1.symm.trans h.2)

/-- Every prefix of a square-free word is square-free. -/
theorem IsSquareFree.of_prefix {v w : List α} (hvw : v <+: w) (hw : w.IsSquareFree) :
    v.IsSquareFree :=
  hw.of_infix hvw.isInfix

/-- Every suffix of a square-free word is square-free. -/
theorem IsSquareFree.of_suffix {v w : List α} (hvw : v <:+ w) (hw : w.IsSquareFree) :
    v.IsSquareFree :=
  hw.of_infix hvw.isInfix

/-- A word is square-free iff its reversal is square-free. -/
theorem isSquareFree_reverse_iff {w : List α} : w.reverse.IsSquareFree ↔ w.IsSquareFree :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, IsSquareFree.reverse⟩

/-- Unbounded-slice characterization of `List.IsSquareFree`: no two adjacent nonempty slices
of equal length are equal. -/
theorem isSquareFree_iff_forall_slice {w : List α} :
    w.IsSquareFree ↔
      ∀ i m : ℕ, 1 ≤ m → i + 2 * m ≤ w.length →
        (w.drop i).take m ≠ (w.drop (i + m)).take m := by
  rw [isSquareFree_iff_forall_indices]
  constructor
  · intro h i m hm him
    by_cases hi : i < w.length
    · exact h i hi m (by omega) hm him
    · omega
  · intro h i _ m _ hm him
    exact h i m hm him

/-- Adjacent letters in any square-free word are distinct. -/
theorem IsSquareFree.ne_getElem_succ {w : List α} (hw : w.IsSquareFree) (i : ℕ)
    (hi : i + 1 < w.length) : w[i] ≠ w[i + 1] := by
  have hslice := isSquareFree_iff_forall_slice.mp hw i 1 le_rfl (by omega)
  have h1 : (w.drop i).take 1 = [w[i]] := by
    rw [drop_eq_getElem_cons (by omega : i < w.length)]; rfl
  have h2 : (w.drop (i + 1)).take 1 = [w[i + 1]] := by
    rw [drop_eq_getElem_cons hi]; rfl
  rw [h1, h2] at hslice
  intro heq
  exact hslice (by rw [heq])

/-- Over any subsingleton alphabet, every square-free word has length at most `1`. -/
theorem IsSquareFree.length_le_one_of_subsingleton {α : Type*} [Subsingleton α]
    {w : List α} (hw : w.IsSquareFree) : w.length ≤ 1 := by
  by_contra hlt
  exact hw.ne_getElem_succ 0 (by omega) (Subsingleton.elim _ _)

/-- Over any alphabet with `ENat.card α ≤ 1`, every square-free word has length at most `1`. -/
theorem IsSquareFree.length_le_one_of_enatCard_le_one {α : Type*} (hα : ENat.card α ≤ 1)
    {w : List α} (hw : w.IsSquareFree) : w.length ≤ 1 := by
  have := (ENat.card_le_one_iff_subsingleton α).mp hα
  exact hw.length_le_one_of_subsingleton

/-- Over any finite alphabet with `Nat.card α ≤ 2`, every square-free word has length at most
`3`. -/
theorem IsSquareFree.length_le_three_of_card_le_two {α : Type*} [Finite α]
    (hα : Nat.card α ≤ 2) {w : List α} (hw : w.IsSquareFree) : w.length ≤ 3 := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at hα
  exact List.length_le_three_of_isSquareFree hα hw

/-- Any square-free word of length `3` over a finite alphabet of cardinality at most `2` has the
palindromic form `[a, b, a]` with `a ≠ b`. -/
theorem IsSquareFree.eq_aba_of_length_eq_three_of_card_le_two {α : Type*} [Finite α]
    (hα : Nat.card α ≤ 2) {w : List α} (hw : w.IsSquareFree) (hlen : w.length = 3) :
    ∃ a b : α, a ≠ b ∧ w = [a, b, a] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> try (simp at hlen; done)
  have hrest : rest = [] := by simpa using hlen
  subst hrest
  have hab : a ≠ b := hw.ne_getElem_succ 0 (by simp)
  have hbc : b ≠ c := hw.ne_getElem_succ 1 (by simp)
  let f : α → Fin 2 := Fin.castLE hα ∘ Finite.equivFin α
  have hf : Function.Injective f := (Fin.castLE_injective hα).comp (Finite.equivFin α).injective
  have hfab : f a ≠ f b := hf.ne hab
  have hfbc : f b ≠ f c := hf.ne hbc
  have hfac : f a = f c := by
    rw [Fin.ext_iff]; rw [ne_eq, Fin.ext_iff] at hfab hfbc; omega
  exact ⟨a, b, hab, by rw [hf hfac]⟩

private lemma fin3_mem_triple {u v w : Fin 3} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (t : Fin 3) : t = u ∨ t = v ∨ t = w := by
  rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  rw [ne_eq, Fin.ext_iff] at huv huw hvw
  omega

private lemma exists_map_eq_infix_of_infix_map {f : α → β} {w : List α} {u' : List β}
    (hu' : u' <:+: w.map f) : ∃ u : List α, u <:+: w ∧ u.map f = u' := by
  rcases hu' with ⟨l', r', hlr'⟩
  have hlen : l'.length + u'.length ≤ w.length := by
    have := congrArg length hlr'
    simp only [length_append, length_map] at this
    omega
  refine ⟨(w.drop l'.length).take u'.length,
    ⟨w.take l'.length, w.drop (l'.length + u'.length), ?_⟩, ?_⟩
  · rw [append_assoc]
    have hd : (w.drop l'.length).take u'.length ++ w.drop (l'.length + u'.length) =
        w.drop l'.length := by
      conv_rhs => rw [← take_append_drop u'.length (w.drop l'.length)]
      rw [drop_drop]
    rw [hd, take_append_drop]
  · rw [map_take, map_drop, ← hlr', append_assoc, drop_left, take_left]

/-- Every square-free word of length at least `6` over `Fin 3` contains a length-`4` factor of
the form `[x, y, x, z]` or `[z, x, y, x]` with `x, y, z` pairwise distinct. -/
theorem exists_xyxz_or_zxyx_infix_of_isSquareFree_fin3 {w : List (Fin 3)} (hw : w.IsSquareFree)
    (hlen : 6 ≤ w.length) :
    ∃ x y z : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ([x, y, x, z] <:+: w ∨ [z, x, y, x] <:+: w) := by
  have hu : (w.take 6).IsSquareFree := hw.of_prefix (take_prefix 6 w)
  have hulen : (w.take 6).length = 6 := length_take_of_le hlen
  rcases hu_eq : w.take 6 with
    _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, _ | ⟨a₅, rest⟩⟩⟩⟩⟩⟩ <;>
    try (rw [hu_eq] at hulen; simp at hulen; done)
  rw [hu_eq] at hu hulen
  have hrest : rest = [] := by simpa using hulen
  subst hrest
  have hlift : ∀ v : List (Fin 3), v <:+: [a₀, a₁, a₂, a₃, a₄, a₅] → v <:+: w :=
    fun v hv ↦ hv.trans (hu_eq ▸ (take_prefix 6 w).isInfix)
  have h01 : a₀ ≠ a₁ := hu.ne_getElem_succ 0 (by simp)
  have h12 : a₁ ≠ a₂ := hu.ne_getElem_succ 1 (by simp)
  have h23 : a₂ ≠ a₃ := hu.ne_getElem_succ 2 (by simp)
  have h34 : a₃ ≠ a₄ := hu.ne_getElem_succ 3 (by simp)
  have h45 : a₄ ≠ a₅ := hu.ne_getElem_succ 4 (by simp)
  by_cases h02 : a₀ = a₂
  · have h03 : a₀ ≠ a₃ := h02 ▸ h23
    have h13 : a₁ ≠ a₃ := by
      intro h
      apply hu [a₀, a₁] (cons_ne_nil _ _)
      refine ⟨[], [a₄, a₅], ?_⟩
      rw [← h02, ← h]; rfl
    exact ⟨a₀, a₁, a₃, h01, h03, h13,
      Or.inl (hlift _ ⟨[], [a₄, a₅], by rw [← h02]; rfl⟩)⟩
  · rcases fin3_mem_triple h01 h02 h12 a₃ with ha3 | ha3 | ha3
    · rcases fin3_mem_triple h01 h02 h12 a₄ with ha4 | ha4 | ha4
      · exact False.elim (h34 (ha3.trans ha4.symm))
      · rcases fin3_mem_triple h01 h02 h12 a₅ with ha5 | ha5 | ha5
        · exact ⟨a₀, a₁, a₂, h01, h02, h12,
            Or.inr (hlift _ ⟨[a₀, a₁], [], by rw [ha3, ha4, ha5]; rfl⟩)⟩
        · exact False.elim (h45 (ha4.trans ha5.symm))
        · exact False.elim (hu [a₀, a₁, a₂] (cons_ne_nil _ _)
            ⟨[], [], by rw [ha3, ha4, ha5]; rfl⟩)
      · exact ⟨a₂, a₀, a₁, Ne.symm h02, h12.symm, h01,
          Or.inr (hlift _ ⟨[a₀], [a₅], by rw [ha3, ha4]; rfl⟩)⟩
    · exact ⟨a₁, a₂, a₀, h12, h01.symm, Ne.symm h02,
        Or.inr (hlift _ ⟨[], [a₄, a₅], by rw [ha3]; rfl⟩)⟩
    · exact False.elim (h23 ha3.symm)

private lemma exists_infix_four_of_map {f : α → β} {w : List α} {a' b' c' d' : β}
    (h : [a', b', c', d'] <:+: w.map f) :
    ∃ a b c d : α, f a = a' ∧ f b = b' ∧ f c = c' ∧ f d = d' ∧ [a, b, c, d] <:+: w := by
  obtain ⟨u, hu, humap⟩ := exists_map_eq_infix_of_infix_map h
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (simp at humap; done)
  have hrest : rest = [] := by
    have := congrArg length humap
    simp only [length_map, length_cons, length_nil] at this
    exact eq_nil_of_length_eq_zero (by omega)
  subst hrest
  simp only [map_cons, map_nil, cons.injEq, and_true] at humap
  rcases humap with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨a, b, c, d, rfl, rfl, rfl, rfl, hu⟩

/-- Every square-free word of length at least `6` over a finite alphabet of cardinality at most `3`
contains a length-`4` factor `[x, y, x, z]` or `[z, x, y, x]` with `x, y, z` pairwise distinct. -/
theorem exists_xyxz_or_zxyx_infix_of_isSquareFree {α : Type*} [Finite α] (hα : Nat.card α ≤ 3)
    {w : List α} (hw : w.IsSquareFree) (hlen : 6 ≤ w.length) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ([x, y, x, z] <:+: w ∨ [z, x, y, x] <:+: w) := by
  let f : α → Fin 3 := Fin.castLE hα ∘ Finite.equivFin α
  have hf : Function.Injective f := (Fin.castLE_injective hα).comp (Finite.equivFin α).injective
  obtain ⟨x', y', z', hxy', hxz', hyz', hinf⟩ :=
    exists_xyxz_or_zxyx_infix_of_isSquareFree_fin3 (hw.map_of_injective hf)
      (by simpa only [length_map] using hlen)
  rcases hinf with hleft | hright
  · obtain ⟨x, y, x₂, z, rfl, rfl, hx2, rfl, hu⟩ := exists_infix_four_of_map hleft
    rw [hf hx2] at hu
    exact ⟨x, y, z, fun h ↦ hxy' (congrArg f h), fun h ↦ hxz' (congrArg f h),
      fun h ↦ hyz' (congrArg f h), Or.inl hu⟩
  · obtain ⟨z, x, y, x₂, rfl, rfl, rfl, hx2, hu⟩ := exists_infix_four_of_map hright
    rw [hf hx2] at hu
    exact ⟨x, y, z, fun h ↦ hxy' (congrArg f h), fun h ↦ hxz' (congrArg f h),
      fun h ↦ hyz' (congrArg f h), Or.inr hu⟩

/-- Every square-free word of length at least `6` over `Fin 3` contains a palindromic factor
`[x, y, x]` with `x ≠ y`. -/
theorem exists_palindromic_three_infix_of_isSquareFree_fin3 {w : List (Fin 3)}
    (hw : w.IsSquareFree) (hlen : 6 ≤ w.length) :
    ∃ x y : Fin 3, x ≠ y ∧ [x, y, x] <:+: w := by
  obtain ⟨x, y, z, hxy, _, _, hinf⟩ := exists_xyxz_or_zxyx_infix_of_isSquareFree_fin3 hw hlen
  rcases hinf with hleft | hright
  · exact ⟨x, y, hxy, List.IsInfix.trans ⟨[], [z], rfl⟩ hleft⟩
  · exact ⟨x, y, hxy, List.IsInfix.trans ⟨[z], [], rfl⟩ hright⟩

/-- Every square-free word of length at least `6` over a finite alphabet of cardinality at most `3`
contains a palindromic factor `[x, y, x]` with `x ≠ y`. -/
theorem exists_palindromic_three_infix_of_isSquareFree {α : Type*} [Finite α]
    (hα : Nat.card α ≤ 3) {w : List α} (hw : w.IsSquareFree) (hlen : 6 ≤ w.length) :
    ∃ x y : α, x ≠ y ∧ [x, y, x] <:+: w := by
  obtain ⟨x, y, z, hxy, _, _, hinf⟩ := exists_xyxz_or_zxyx_infix_of_isSquareFree hα hw hlen
  rcases hinf with hleft | hright
  · exact ⟨x, y, hxy, List.IsInfix.trans ⟨[], [z], rfl⟩ hleft⟩
  · exact ⟨x, y, hxy, List.IsInfix.trans ⟨[z], [], rfl⟩ hright⟩

end FiniteSquareFreeUtilities

section SeparationProperty

variable {α β : Type*}

/-- A finite word `w` has the separation property if any two occurrences of a nonempty factor `x`
are separated by a strictly longer intervening word `y`: `x ++ y ++ x <:+: w → |x| < |y|`. -/
def HasSeparationProperty (w : List α) : Prop :=
  ∀ x y : List α, x ≠ [] → (x ++ y ++ x) <:+: w → x.length < y.length

/-- Definitional unfolding of `List.HasSeparationProperty`. -/
theorem hasSeparationProperty_def (w : List α) :
    HasSeparationProperty w = ∀ x y : List α,
      x ≠ [] → (x ++ y ++ x) <:+: w → x.length < y.length := by
  rfl

/-- Characterization of `List.HasSeparationProperty`. -/
@[simp, grind =]
theorem hasSeparationProperty_iff {w : List α} :
    HasSeparationProperty w ↔ ∀ x y : List α,
      x ≠ [] → (x ++ y ++ x) <:+: w → x.length < y.length := by
  rfl

/-- Factor closure of `List.HasSeparationProperty`. -/
theorem HasSeparationProperty.of_infix {v w : List α} (hvw : v <:+: w)
    (hw : w.HasSeparationProperty) : v.HasSeparationProperty :=
  fun x y hx hxy ↦ hw x y hx (hxy.trans hvw)

private lemma exists_infix_of_infix_map {f : α → β} {u : List β} {w : List α}
    (h : u <:+: w.map f) : ∃ u₀ : List α, u₀ <:+: w ∧ u₀.map f = u := by
  rcases h with ⟨l, r, hlr⟩
  refine ⟨(w.drop l.length).take u.length,
    ⟨w.take l.length, w.drop (l.length + u.length), ?_⟩, ?_⟩
  · rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · have h1 := congrArg (fun z ↦ (z.drop l.length).take u.length) hlr.symm
    rw [← List.map_drop, ← List.map_take] at h1
    rw [h1, List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length,
      List.nil_append, List.take_left]

/-- Injective letter maps preserve `List.HasSeparationProperty`. -/
theorem HasSeparationProperty.map_of_injective {f : α → β} (hf : Function.Injective f)
    {w : List α} (hw : w.HasSeparationProperty) : (w.map f).HasSeparationProperty := by
  intro x y hx hxy
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := exists_infix_of_infix_map hxy
  let x₀ := u₀.take x.length
  let y₀ := (u₀.drop x.length).take y.length
  let x₁ := u₀.drop (x.length + y.length)
  have hx₀_map : x₀.map f = x := by
    simpa [x₀, List.map_take, List.append_assoc] using congrArg (List.take x.length) hu₀_eq
  have hy₀_map : y₀.map f = y := by
    simpa [y₀, List.map_drop, List.map_take, List.append_assoc] using
      congrArg (fun z ↦ (z.drop x.length).take y.length) hu₀_eq
  have hx₁_map : x₁.map f = x := by
    simpa [x₁, List.map_drop, List.append_assoc] using
      congrArg (List.drop (x.length + y.length)) hu₀_eq
  have hx_eq : x₀ = x₁ := (List.map_injective_iff.mpr hf) (hx₀_map.trans hx₁_map.symm)
  have hu₀_eq' : u₀ = x₀ ++ y₀ ++ x₀ := by
    rw [hx_eq, List.append_assoc]
    conv_lhs => rw [← List.take_append_drop x.length u₀]
    congr 1
    conv_lhs => rw [← List.take_append_drop y.length (u₀.drop x.length)]
    simp [y₀, x₁, List.drop_drop]
  have hlt := hw x₀ y₀ (by intro h; apply hx; rw [← hx₀_map, h]; rfl) (hu₀_eq' ▸ hu₀)
  have hlen_x : x₀.length = x.length := by simpa using congrArg List.length hx₀_map
  have hlen_y : y₀.length = y.length := by simpa using congrArg List.length hy₀_map
  omega

/-- Reversal preserves `List.HasSeparationProperty`. -/
theorem HasSeparationProperty.reverse {w : List α} (hw : w.HasSeparationProperty) :
    w.reverse.HasSeparationProperty := by
  intro x y hx hxy
  have hrev : (x.reverse ++ y.reverse ++ x.reverse) <:+: w := by
    have h1 := hxy.reverse
    simpa [List.append_assoc] using h1
  have hne : x.reverse ≠ [] := by simpa using hx
  simpa using hw x.reverse y.reverse hne hrev

/-- Every word with the separation property avoids all nonempty square factors `x ++ x`. -/
theorem HasSeparationProperty.not_square_infix {w : List α} (hw : w.HasSeparationProperty)
    {x : List α} (hx : x ≠ []) : ¬ (x ++ x) <:+: w := by
  intro hxx
  have hlt := hw x [] hx (by simpa using hxx)
  simp only [List.length_nil] at hlt
  omega

/-- Every word with the separation property avoids length-`3` palindromes (`w[i] ≠ w[i + 2]`). -/
theorem HasSeparationProperty.ne_getElem_add_two {w : List α} (hw : w.HasSeparationProperty)
    {i : ℕ} (hi : i + 2 < w.length) : w[i] ≠ w[i + 2] := by
  intro heq
  have hinf : ([w[i]] ++ [w[i + 1]] ++ [w[i]]) <:+: w := by
    refine ⟨w.take i, w.drop (i + 3), ?_⟩
    have h1 : w.drop i = w[i] :: w.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    have h2 : w.drop (i + 1) = w[i + 1] :: w.drop (i + 2) := List.drop_eq_getElem_cons (by omega)
    have h3 : w.drop (i + 2) = w[i + 2] :: w.drop (i + 3) := List.drop_eq_getElem_cons hi
    conv_rhs => rw [← List.take_append_drop i w, h1, h2, h3, ← heq]
    simp [List.append_assoc]
  have hlt := hw [w[i]] [w[i + 1]] (List.cons_ne_nil _ _) hinf
  simp at hlt

/-- Every finite word avoiding exponents strictly greater than `r` (`r < 3 / 2`) satisfies the
separation property. -/
theorem IsStrictPowerFreeWord.hasSeparationProperty_of_lt {r : ℝ} (hr : r < 3 / 2)
    {w : List α} (hw : w.IsStrictPowerFreeWord r) : w.HasSeparationProperty := by
  rw [List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at hw
  intro x y hx hxy
  by_contra! hyx
  let u := x ++ y ++ x
  let p := (x ++ y).length
  have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx
  have hp_pos : 0 < p := by simp [p, hx_pos]
  have hp_le : p ≤ u.length := by simp [u, p]
  have hu_per : HasBoundedPeriod u p := by
    rw [hasBoundedPeriod_iff_take_eq_drop]
    refine ⟨hp_pos, hp_le, ?_⟩
    have hsub : u.length - p = x.length := by simp [u, p]; omega
    rw [hsub]
    have htake : u.take x.length = x := by
      simp only [u, List.append_assoc]
      exact List.take_left
    have hdrop : u.drop p = x := by
      simp [u, p]
    exact htake.trans hdrop.symm
  have hnot := hw u hxy p hu_per
  apply hnot
  have hlen_u : (u.length : ℝ) = 2 * (x.length : ℝ) + (y.length : ℝ) := by
    simp only [u, List.length_append]
    push_cast
    ring
  have hlen_p : (p : ℝ) = (x.length : ℝ) + (y.length : ℝ) := by
    simp only [p, List.length_append]
    push_cast
    ring
  have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hyx_r : (y.length : ℝ) ≤ (x.length : ℝ) := by exact_mod_cast hyx
  have h32 : (3 / 2 : ℝ) ≤ (u.length : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp_rpos, hlen_u, hlen_p]
    linarith
  exact hr.trans_le h32

end SeparationProperty

end List

namespace InfiniteWord

section InfiniteSquareFreeExtensions

variable {α : Type*}

/-- Pointwise characterization of `InfiniteWord.IsSquareFree`: for every `i` and `m ≥ 1`, some
offset `j < m` satisfies `w (i + j) ≠ w (i + m + j)`. -/
theorem isSquareFree_iff_forall_ne {w : ℕ → α} :
    IsSquareFree w ↔ ∀ i m : ℕ, 1 ≤ m → ∃ j < m, w (i + j) ≠ w (i + m + j) := by
  rw [isSquareFree_iff]
  refine ⟨fun h i m hm ↦ ?_, fun h i m hm heq ↦ ?_⟩
  · by_contra! heq
    apply h i m hm
    exact List.ext_getElem (by simp) fun j hj _ ↦ by
      rw [getElem_infSlice, getElem_infSlice]
      exact heq j (by simpa using hj)
  · obtain ⟨j, hj, hne⟩ := h i m hm
    have hget := congrArg (·[j]?) heq
    rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem?_eq_getElem (by simp [hj]),
      getElem_infSlice, getElem_infSlice] at hget
    exact hne (Option.some.inj hget)

/-- Adjacent letters in a square-free one-sided infinite word are distinct. -/
theorem IsSquareFree.ne_succ {w : ℕ → α} (hw : IsSquareFree w) (k : ℕ) : w k ≠ w (k + 1) := by
  have h := (hw.isSquareFree_infSlice k 2).ne_getElem_succ 0 (by simp)
  simpa only [getElem_infSlice, Nat.add_zero] using h

/-- A bi-infinite word `w : ℤ → α` is square-free if every finite contiguous slice
`biSlice w i n` is square-free. -/
@[expose]
def IsSquareFreeBiInfinite (w : ℤ → α) : Prop := ∀ (i : ℤ) (n : ℕ), (biSlice w i n).IsSquareFree

/-- Definitional equation for `InfiniteWord.IsSquareFreeBiInfinite`. -/
theorem isSquareFreeBiInfinite_def (w : ℤ → α) :
    IsSquareFreeBiInfinite w = ∀ (i : ℤ) (n : ℕ), (biSlice w i n).IsSquareFree := rfl

/-- Characterization of `InfiniteWord.IsSquareFreeBiInfinite`. -/
@[simp, grind =]
theorem isSquareFreeBiInfinite_iff {w : ℤ → α} :
    IsSquareFreeBiInfinite w ↔ ∀ (i : ℤ) (n : ℕ), (biSlice w i n).IsSquareFree := Iff.rfl

/-- Every contiguous slice of a square-free bi-infinite word is square-free. -/
theorem IsSquareFreeBiInfinite.isSquareFree_biSlice {w : ℤ → α} (hw : IsSquareFreeBiInfinite w)
    (i : ℤ) (n : ℕ) : (biSlice w i n).IsSquareFree :=
  hw i n

/-- Shift invariance for square-free bi-infinite words. -/
theorem IsSquareFreeBiInfinite.shift {w : ℤ → α} (hw : IsSquareFreeBiInfinite w) (d : ℤ) :
    IsSquareFreeBiInfinite (fun k ↦ w (k + d)) := fun i n ↦ by
  rw [biSlice_shift]
  exact hw (i + d) n

/-- Reflection invariance (`k ↦ w (-k)`) for square-free bi-infinite words. -/
theorem IsSquareFreeBiInfinite.reflect {w : ℤ → α} (hw : IsSquareFreeBiInfinite w) :
    IsSquareFreeBiInfinite (fun k ↦ w (-k)) := fun i n ↦ by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hrev : biSlice (fun k ↦ w (-k)) i n = (biSlice w (-(i + (n : ℤ) - 1)) n).reverse := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      have hjn : j < n := by simpa using hj
      rw [getElem_biSlice, List.getElem_reverse (by simp [hjn]), getElem_biSlice]
      simp only [length_biSlice]
      exact congrArg w (by omega)
    rw [hrev, List.isSquareFree_reverse_iff]
    exact hw (-(i + (n : ℤ) - 1)) n

/-- Injective letterwise coding preserves bi-infinite square-freeness. -/
theorem IsSquareFreeBiInfinite.comp_of_injective {β : Type*} {f : α → β}
    (hf : Function.Injective f) {w : ℤ → α} (hw : IsSquareFreeBiInfinite w) :
    IsSquareFreeBiInfinite (f ∘ w) := fun i n ↦ by
  have hmap : biSlice (f ∘ w) i n = (biSlice w i n).map f :=
    List.ext_getElem (by simp) fun j hj _ ↦ by
      simp [getElem_biSlice]
  rw [hmap]
  exact (hw i n).map_of_injective hf

/-- Restricting a square-free bi-infinite word to `ℕ` yields a square-free one-sided word. -/
theorem IsSquareFreeBiInfinite.isSquareFree_natCast {w : ℤ → α} (hw : IsSquareFreeBiInfinite w) :
    IsSquareFree (fun n : ℕ ↦ w (n : ℤ)) := fun i l hl heq ↦ by
  have hslice : ∀ k : ℕ, infSlice (fun n : ℕ ↦ w (n : ℤ)) k l = biSlice w (k : ℤ) l := fun k ↦
    List.ext_getElem (by simp) fun j _ _ ↦ by
      simp only [getElem_infSlice, getElem_biSlice, Nat.cast_add]
  have hbi : biSlice w (i : ℤ) (2 * l) =
      biSlice w (i : ℤ) l ++ biSlice w ((i + l : ℕ) : ℤ) l := by
    refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
    have hj' : j < 2 * l := by simpa using hj
    rw [getElem_biSlice]
    by_cases hjl : j < l
    · rw [List.getElem_append_left (by simp [hjl]), getElem_biSlice]
    · rw [List.getElem_append_right (by simp; omega), getElem_biSlice]
      simp only [length_biSlice, Nat.cast_add]
      congr 1; omega
  have hsame : biSlice w (i : ℤ) l = biSlice w ((i + l : ℕ) : ℤ) l := by
    rw [← hslice i, ← hslice (i + l), heq]
  rw [← hsame] at hbi
  exact hw (i : ℤ) (2 * l) (biSlice w (i : ℤ) l)
    (List.ne_nil_of_length_pos (by simp [hl])) ⟨[], [], by simp [hbi]⟩

/-- Adjacent letters in a square-free bi-infinite word are distinct. -/
theorem IsSquareFreeBiInfinite.ne_succ {w : ℤ → α} (hw : IsSquareFreeBiInfinite w) (k : ℤ) :
    w k ≠ w (k + 1) := by
  have h := (hw k 2).ne_getElem_succ 0 (by simp)
  simpa only [getElem_biSlice, Nat.cast_zero, add_zero, Nat.zero_add, Nat.cast_one] using h

/-- **Bi-infinite lifting via Rado selection**: if a finite alphabet `α` admits a square-free
one-sided infinite word, then it admits a square-free bi-infinite word. -/
theorem exists_isSquareFreeBiInfinite_of_isSquareFree {α : Type*} [Finite α]
    {w : ℕ → α} (hw : IsSquareFree w) :
    ∃ w' : ℤ → α, IsSquareFreeBiInfinite w' := by
  classical
  let g (s : Finset ℤ) (k : ℤ) : α :=
    if hs : s.Nonempty then w (k - s.min' hs).toNat else w 0
  obtain ⟨w', hw'⟩ := Finset.rado_selection g
  refine ⟨w', fun i n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let s : Finset ℤ := (Finset.range n).image (fun j : ℕ ↦ i + (j : ℤ))
    have hi_mem : i ∈ s := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, by simp⟩
    obtain ⟨t, hst, ht_eq⟩ := hw' s
    have ht : t.Nonempty := ⟨i, hst hi_mem⟩
    have hm_le : t.min' ht ≤ i := Finset.min'_le t i (hst hi_mem)
    let d : ℕ := (i - t.min' ht).toNat
    have hslice : biSlice w' i n = infSlice w d n := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      have hjn : j < n := by simpa using hj
      have hj_mem : i + (j : ℤ) ∈ s := Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjn, rfl⟩
      rw [getElem_biSlice, getElem_infSlice, ht_eq _ hj_mem]
      simp only [g, ht, ↓reduceDIte]
      congr 1
      have hd_eq : (d : ℤ) = i - t.min' ht := Int.toNat_of_nonneg (by omega)
      rw [show i + (j : ℤ) - t.min' ht = ((d + j : ℕ) : ℤ) by rw [Nat.cast_add, hd_eq]; ring,
        Int.toNat_natCast]
    rw [hslice]
    exact hw.isSquareFree_infSlice d n

end InfiniteSquareFreeExtensions

end InfiniteWord
