module

public import PaperLib.Combinatorics.Words.PrefixOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Lexicographic Ranking and Unranking of Finite Word Collections by Prefix Counting

This module develops 1-based ranking and unranking on arbitrary finite subsets of linear orders,
componentwise lexicographic word comparisons and prefix-count interval decompositions, the recursive
prefix-counting unranking algorithm (`List.lexUnrankByCount`), the fast fixed-length letter-scanning
unranking algorithm (`List.lexUnrankFixedLen`), and the prefix-free sum ranking formula
(`List.lexRankByCount`).

## Main declarations

- `Finset.rankElem`, `Finset.rankElem_bounds`, `Finset.lt_iff_rankElem_lt`,
  `Finset.unrankElem`, `Finset.unrankElem_mem`, `Finset.unrankElem_strictMono`,
  `Finset.rankElem_unrankElem`, `Finset.unrankElem_rankElem`, `Finset.unrankElem_unique`:
  1-based ranking and unranking maps on any finite set `C : Finset α` with `[LinearOrder α]`,
  mutual inverse identities, order isomorphism properties, and unique characterization.
- `List.wordLexLe_iff_le`, `List.lt_iff_strictPrefix_or_exists`,
  `List.le_iff_isPrefix_or_exists`, `List.isPrefix_of_le_of_le_of_isPrefix`:
  componentwise characterization of word lexicographic comparison bridging `List.WordLexLe` and
  `<`, together with convexity of prefix sets in lexicographic intervals.
- `Finset.prefixCount`, `Finset.prefixCount_le_card`, `Finset.prefixCount_nil`,
  `Finset.filter_isPrefix_eq_filter_lex_interval`, `Finset.mem_filter_isPrefix_iff_rankElem`:
  finite-set prefix counts and the initial-interval property of prefix slices.
- `List.lexUnrankAux`, `List.lexUnrankByCount`, `List.lexUnrankByCount_eq_unrankElem`:
  recursive 4-case prefix-counting unranking algorithm on nonempty positive-entry `List ℕ`
  collections and proof that it equals `Finset.unrankElem`.
- `List.lexUnrankScan`, `List.lexUnrankFixedLenAux`, `List.lexUnrankFixedLen`,
  `List.lexUnrankFixedLen_eq_unrankElem`:
  fixed-length letter-scanning unranking algorithm over `{1, ..., n}^len` and exact correctness.
- `List.lexRankByCount`, `List.lexRankByCount_eq_rankElem`:
  prefix-counting ranking formula and correctness for prefix-free positive-entry word collections.

## References

* Peter Kagey, *Ranking and Unranking Restricted Permutations*, arXiv:2210.17021 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section FinsetRankUnrank

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- The 1-based lexicographic rank of `x : α` within a finite linearly ordered set
`C : Finset α`, defined as `1 + |{y ∈ C | y < x}|`. -/
def rankElem (C : Finset α) (x : α) : ℕ :=
  (C.filter (· < x)).card + 1

/-- Definitional unfolding of `Finset.rankElem`. -/
theorem rankElem_def (C : Finset α) (x : α) :
    C.rankElem x = (C.filter (· < x)).card + 1 :=
  rfl

/-- Every element has 1-based rank at least `1`. -/
@[simp]
theorem one_le_rankElem (C : Finset α) (x : α) : 1 ≤ C.rankElem x :=
  Nat.le_add_left 1 _

/-- Every element has strictly positive 1-based rank. -/
theorem rankElem_pos (C : Finset α) (x : α) : 0 < C.rankElem x :=
  one_le_rankElem C x

/-- Any member `x ∈ C` has rank at most `C.card`. -/
theorem rankElem_le_card {C : Finset α} {x : α} (hx : x ∈ C) : C.rankElem x ≤ C.card := by
  have hsub : insert x (C.filter (· < x)) ⊆ C := fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hyf
    · exact hx
    · exact (Finset.mem_filter.mp hyf).1
  rw [rankElem_def, ← Finset.card_insert_of_notMem (by simp : x ∉ C.filter (· < x))]
  exact Finset.card_le_card hsub

/-- Rank bounds for members of `C`: `1 ≤ C.rankElem x ∧ C.rankElem x ≤ C.card`. -/
theorem rankElem_bounds {C : Finset α} {x : α} (hx : x ∈ C) :
    1 ≤ C.rankElem x ∧ C.rankElem x ≤ C.card :=
  ⟨one_le_rankElem C x, rankElem_le_card hx⟩

private theorem rankElem_lt_of_lt {C : Finset α} {x y : α} (hx : x ∈ C) (hxy : x < y) :
    C.rankElem x < C.rankElem y := by
  have hss : C.filter (· < x) ⊂ C.filter (· < y) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
    · rcases Finset.mem_filter.mp hz with ⟨hzC, hzx⟩
      exact Finset.mem_filter.mpr ⟨hzC, hzx.trans hxy⟩
    · have hx_in : x ∈ C.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
      rw [← heq] at hx_in
      exact lt_irrefl x (Finset.mem_filter.mp hx_in).2
  simpa only [rankElem_def, Nat.add_lt_add_iff_right] using Finset.card_lt_card hss

/-- Strict monotonicity equivalence of `Finset.rankElem` on members of `C`. -/
theorem lt_iff_rankElem_lt {C : Finset α} {x y : α} (hx : x ∈ C) (hy : y ∈ C) :
    x < y ↔ C.rankElem x < C.rankElem y := by
  refine ⟨rankElem_lt_of_lt hx, fun hlt ↦ ?_⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hxy
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (hlt.trans (rankElem_lt_of_lt hy hyx)) (lt_irrefl _)

/-- Weak monotonicity equivalence of `Finset.rankElem` on members of `C`. -/
theorem le_iff_rankElem_le {C : Finset α} {x y : α} (hx : x ∈ C) (hy : y ∈ C) :
    x ≤ y ↔ C.rankElem x ≤ C.rankElem y := by
  rw [← not_lt, ← not_lt, lt_iff_rankElem_lt hy hx]

/-- Equality equivalence for `Finset.rankElem` on members of `C`. -/
theorem rankElem_eq_rankElem_iff {C : Finset α} {x y : α} (hx : x ∈ C) (hy : y ∈ C) :
    C.rankElem x = C.rankElem y ↔ x = y :=
  ⟨fun h ↦ le_antisymm ((le_iff_rankElem_le hx hy).mpr h.le)
    ((le_iff_rankElem_le hy hx).mpr h.ge), fun h ↦ by subst h; rfl⟩

/-- The 1-based unranking map on a finite linearly ordered set `C : Finset α`, sending an index
`i` with `1 ≤ i ≤ C.card` to the `i`-th smallest element of `C`. -/
def unrankElem (C : Finset α) (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ C.card) : α :=
  (C.orderIsoOfFin rfl ⟨i - 1, by omega⟩).val

/-- Definitional unfolding of `Finset.unrankElem`. -/
theorem unrankElem_def (C : Finset α) (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ C.card) :
    C.unrankElem i hi hle = (C.orderIsoOfFin rfl ⟨i - 1, by omega⟩).val :=
  rfl

/-- Every unranked element belongs to `C`. -/
@[simp]
theorem unrankElem_mem (C : Finset α) (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ C.card) :
    C.unrankElem i hi hle ∈ C :=
  (C.orderIsoOfFin rfl ⟨i - 1, by omega⟩).property

/-- Strict order-preservation equivalence of `Finset.unrankElem`. -/
theorem unrankElem_lt_unrankElem_iff (C : Finset α) {i j : ℕ}
    (hi : 1 ≤ i) (hli : i ≤ C.card) (hj : 1 ≤ j) (hlj : j ≤ C.card) :
    C.unrankElem i hi hli < C.unrankElem j hj hlj ↔ i < j := by
  rw [unrankElem_def, unrankElem_def, coe_orderIsoOfFin_apply, coe_orderIsoOfFin_apply,
    (C.orderEmbOfFin rfl).lt_iff_lt, Fin.mk_lt_mk]
  omega

/-- Strict monotonicity of `Finset.unrankElem` on valid 1-based indices. -/
theorem unrankElem_strictMono (C : Finset α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hle : j ≤ C.card) :
    C.unrankElem i hi (hij.le.trans hle) < C.unrankElem j (hi.trans hij.le) hle :=
  (unrankElem_lt_unrankElem_iff C hi (hij.le.trans hle) (hi.trans hij.le) hle).mpr hij

/-- Left-inverse identity: `C.rankElem (C.unrankElem i hi hle) = i`. -/
@[simp]
theorem rankElem_unrankElem (C : Finset α) (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ C.card) :
    C.rankElem (C.unrankElem i hi hle) = i := by
  let e : Fin C.card ↪o α := C.orderEmbOfFin rfl
  let idx : Fin C.card := ⟨i - 1, by omega⟩
  have hfilt : C.filter (· < e idx) = (Finset.univ.filter (· < idx)).map e.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hyC, hlt⟩
      have hy_range : y ∈ Set.range e := by
        simpa only [e, Finset.range_orderEmbOfFin, Finset.mem_coe] using hyC
      rcases hy_range with ⟨k, rfl⟩
      exact ⟨k, e.strictMono.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem C rfl k, e.strictMono hk⟩
  have hcard : (Finset.univ.filter (fun k : Fin C.card ↦ k < idx)).card = i - 1 := by
    have himg : Finset.univ.filter (fun k : Fin C.card ↦ k < idx) =
        (Finset.range (i - 1)).attach.map
          ⟨fun m ↦ ⟨m.val, by have := m.property; rw [Finset.mem_range] at this; omega⟩,
            fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hk ↦ ⟨k.val, hk, Fin.ext rfl⟩, fun ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ hm⟩
    rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
  rw [rankElem_def, unrankElem_def, coe_orderIsoOfFin_apply]
  change (C.filter (· < e idx)).card + 1 = i
  rw [hfilt, Finset.card_map, hcard]
  omega

/-- Right-inverse identity: `C.unrankElem (C.rankElem x) ... = x` for every `x ∈ C`. -/
@[simp]
theorem unrankElem_rankElem {C : Finset α} {x : α} (hx : x ∈ C) :
    C.unrankElem (C.rankElem x) (one_le_rankElem C x) (rankElem_le_card hx) = x := by
  have hmem := C.unrankElem_mem (C.rankElem x) (one_le_rankElem C x) (rankElem_le_card hx)
  exact (rankElem_eq_rankElem_iff hmem hx).mp
    (C.rankElem_unrankElem (C.rankElem x) (one_le_rankElem C x) (rankElem_le_card hx))

/-- Unique characterization of `Finset.unrankElem` as the unique 1-indexed strictly increasing
enumeration of `C`. -/
theorem unrankElem_unique {C : Finset α} {f : ℕ → α}
    (hf_mem : ∀ i, 1 ≤ i → i ≤ C.card → f i ∈ C)
    (hf_mono : ∀ i j, 1 ≤ i → i < j → j ≤ C.card → f i < f j) :
    ∀ i (hi : 1 ≤ i) (hle : i ≤ C.card), f i = C.unrankElem i hi hle := by
  let g : Fin C.card → α := fun k ↦ f (k.val + 1)
  have heq : g = C.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl
    (fun k ↦ hf_mem (k.val + 1) (by omega) k.isLt)
    (fun k₁ k₂ h ↦ hf_mono (k₁.val + 1) (k₂.val + 1) (by omega) (Nat.add_lt_add_right h 1) k₂.isLt)
  intro i hi hle
  have hval := congrFun heq ⟨i - 1, by omega⟩
  dsimp only [g] at hval
  rwa [Nat.sub_add_cancel hi] at hval

end Finset

end FinsetRankUnrank

section WordLexAndPrefixCount

namespace List

section WordLexBridge

variable {α : Type*} [LinearOrder α]

private lemma lt_iff_lex {u v : List α} : u < v ↔ List.Lex (· < ·) u v :=
  Iff.rfl

/-- Bridge between `List.WordLexLe` (from `PrefixOrder`) and `≤` on `List α`. -/
theorem wordLexLe_iff_le {u v : List α} : WordLexLe u v ↔ u ≤ v := by
  rw [wordLexLe_iff, le_iff_eq_or_lt]
  exact or_congr_right lt_iff_lex.symm

/-- Bridge between `List.WordLexLe` together with `u ≠ v` and `<` on `List α`. -/
theorem lt_iff_wordLexLe_and_ne {u v : List α} : u < v ↔ WordLexLe u v ∧ u ≠ v := by
  rw [wordLexLe_iff_le, lt_iff_le_and_ne]

private lemma append_lt_append_left_iff (z u v : List α) : z ++ u < z ++ v ↔ u < v := by
  simp only [lt_iff_lex]
  induction z with
  | nil => rfl
  | cons a z ih => simp only [cons_append, List.lex_cons_iff, ih]

private lemma append_le_append_left_iff (z u v : List α) : z ++ u ≤ z ++ v ↔ u ≤ v := by
  rw [← wordLexLe_iff_le, ← wordLexLe_iff_le, wordLexLe_append_left_iff]

/-- Componentwise characterization of strict lexicographic order `<` on `List α`: either
`u` is a strict prefix of `v`, or `u` and `v` agree on `< k` and `u[k] < v[k]` at their first
differing position `k < min u.length v.length`. -/
theorem lt_iff_strictPrefix_or_exists {u v : List α} :
    u < v ↔
      StrictPrefix u v ∨
        ∃ (k : ℕ) (_ : k < min u.length v.length),
          (∀ (j : ℕ) (_ : j < k), u[j]'(by omega) = v[j]'(by omega)) ∧
            u[k]'(by omega) < v[k]'(by omega) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons b v' =>
      exact ⟨fun _ ↦ Or.inl (strictPrefix_nil_left (cons_ne_nil b v')),
        fun _ ↦ lt_iff_lex.mpr List.Lex.nil⟩
  | cons a u' ih =>
    cases v with
    | nil =>
      refine ⟨fun h ↦ ?_, ?_⟩
      · cases lt_iff_lex.mp h
      · rintro (hsp | ⟨k, hk, _⟩)
        · exact absurd hsp (not_strictPrefix_nil_right (a :: u'))
        · simp only [length_cons, length_nil, Nat.min_zero] at hk
          omega
    | cons b v' =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact ⟨fun _ ↦ Or.inr ⟨0, by simp, fun j hj ↦ absurd hj (Nat.not_lt_zero j),
          by simpa using hab⟩, fun _ ↦ lt_iff_lex.mpr (List.Lex.rel hab)⟩
      · have hlt_iff : a :: u' < a :: v' ↔ u' < v' := by
          rw [lt_iff_lex, lt_iff_lex, List.lex_cons_iff]
        have hex_iff :
            (∃ (k : ℕ) (_ : k < min (a :: u').length (a :: v').length),
              (∀ (j : ℕ) (_ : j < k), (a :: u')[j]'(by omega) = (a :: v')[j]'(by omega)) ∧
                (a :: u')[k]'(by omega) < (a :: v')[k]'(by omega)) ↔
            (∃ (k : ℕ) (_ : k < min u'.length v'.length),
              (∀ (j : ℕ) (_ : j < k), u'[j]'(by omega) = v'[j]'(by omega)) ∧
                u'[k]'(by omega) < v'[k]'(by omega)) := by
          constructor
          · rintro ⟨k, hk, hagree, hdiff⟩
            cases k with
            | zero => exact absurd hdiff (lt_irrefl a)
            | succ k' =>
              refine ⟨k', by simp only [length_cons] at hk; omega,
                fun j hj ↦ by simpa using hagree (j + 1) (Nat.add_lt_add_right hj 1),
                by simpa using hdiff⟩
          · rintro ⟨k', hk', hagree, hdiff⟩
            refine ⟨k' + 1, by simp only [length_cons]; omega, fun j hj ↦ ?_, by simpa using hdiff⟩
            cases j with
            | zero => rfl
            | succ j' => simpa using hagree j' (Nat.lt_of_succ_lt_succ hj)
        rw [hlt_iff, ih, strictPrefix_cons_iff, hex_iff]
      · constructor
        · intro h
          exact absurd (h.trans (lt_iff_lex.mpr (List.Lex.rel hba))) (lt_irrefl _)
        · rintro (hsp | ⟨k, _, hagree, hdiff⟩)
          · have hp : a = b := (cons_prefix_cons.mp hsp.isPrefix).1
            exact absurd (hp ▸ hba) (lt_irrefl b)
          · cases k with
            | zero => exact absurd (lt_trans hdiff hba) (lt_irrefl a)
            | succ k' =>
              have h0 := hagree 0 (Nat.zero_lt_succ k')
              simp only [getElem_cons_zero] at h0
              exact absurd (h0 ▸ hba) (lt_irrefl b)

/-- Componentwise characterization of non-strict lexicographic order `≤` on `List α`: either
`u <+: v` or there is a first differing index `k` with `u[k] < v[k]`. -/
theorem le_iff_isPrefix_or_exists {u v : List α} :
    u ≤ v ↔
      u <+: v ∨
        ∃ (k : ℕ) (_ : k < min u.length v.length),
          (∀ (j : ℕ) (_ : j < k), u[j]'(by omega) = v[j]'(by omega)) ∧
            u[k]'(by omega) < v[k]'(by omega) := by
  rw [le_iff_eq_or_lt, lt_iff_strictPrefix_or_exists, isPrefix_iff_eq_or_strictPrefix]
  tauto

/-- Any prefix precedes its extensions lexicographically: `p <+: w → p ≤ w`. -/
theorem le_of_isPrefix {p w : List α} (h : p <+: w) : p ≤ w :=
  le_iff_isPrefix_or_exists.mpr (Or.inl h)

/-- Any strict prefix is strictly smaller lexicographically: `StrictPrefix p w → p < w`. -/
theorem lt_of_strictPrefix {p w : List α} (h : StrictPrefix p w) : p < w :=
  lt_iff_strictPrefix_or_exists.mpr (Or.inl h)

/-- Prefix-convexity in the lexicographic order: if `p ≤ u`, `u ≤ v`, and `p <+: v`, then
`p <+: u`. -/
theorem isPrefix_of_le_of_le_of_isPrefix {p u v : List α}
    (hpu : p ≤ u) (huv : u ≤ v) (hpv : p <+: v) : p <+: u := by
  by_contra hnpu
  have hlt : p < u := lt_of_le_of_ne hpu (fun heq ↦ hnpu (heq ▸ prefix_rfl))
  rcases lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨k, hk, hagree, hdiff⟩
  · exact hnpu hsp.isPrefix
  · rcases hpv with ⟨s, rfl⟩
    have hv_lt_u : p ++ s < u := lt_iff_strictPrefix_or_exists.mpr
      (Or.inr ⟨k, by simp; omega, fun j hj ↦ by
        rw [getElem_append_left (by omega), hagree j hj],
        by rw [getElem_append_left (by omega)]; exact hdiff⟩)
    exact absurd (lt_of_le_of_lt huv hv_lt_u) (lt_irrefl u)

end WordLexBridge

end List

namespace Finset

section PrefixCount

variable {α : Type*} [DecidableEq α]

/-- The number of words in `C : Finset (List α)` beginning with prefix `p : List α`. -/
def prefixCount (C : Finset (List α)) (p : List α) : ℕ :=
  (C.filter (p <+: ·)).card

/-- Definitional unfolding of `Finset.prefixCount`. -/
theorem prefixCount_def (C : Finset (List α)) (p : List α) :
    C.prefixCount p = (C.filter (p <+: ·)).card :=
  rfl

/-- The prefix count of `p` in `C` is at most `C.card`. -/
theorem prefixCount_le_card (C : Finset (List α)) (p : List α) : C.prefixCount p ≤ C.card :=
  Finset.card_filter_le C (p <+: ·)

/-- Every word begins with the empty prefix `[]`, so `C.prefixCount [] = C.card`. -/
@[simp]
theorem prefixCount_nil (C : Finset (List α)) : C.prefixCount [] = C.card := by
  simp only [prefixCount_def, List.nil_prefix, Finset.filter_true]

/-- Positivity of `C.prefixCount p` characterizes existence of a word in `C` prefixed by `p`. -/
theorem prefixCount_pos_iff (C : Finset (List α)) (p : List α) :
    0 < C.prefixCount p ↔ ∃ w ∈ C, p <+: w := by
  simp only [prefixCount_def, Finset.card_pos, Finset.Nonempty, Finset.mem_filter]

/-- `C.prefixCount p = 0` iff no word in `C` has prefix `p`. -/
theorem prefixCount_eq_zero_iff (C : Finset (List α)) (p : List α) :
    C.prefixCount p = 0 ↔ ∀ w ∈ C, ¬ p <+: w := by
  simp only [prefixCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Longer prefixes have smaller or equal prefix counts:
`p <+: q → C.prefixCount q ≤ C.prefixCount p`. -/
theorem prefixCount_le_of_isPrefix (C : Finset (List α)) {p q : List α} (hpq : p <+: q) :
    C.prefixCount q ≤ C.prefixCount p :=
  Finset.card_le_card (fun _ hw ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hw).1, hpq.trans (Finset.mem_filter.mp hw).2⟩)

end PrefixCount

section PrefixCountLinearOrder

variable {α : Type*} [LinearOrder α]

private lemma card_filter_lt_add_one {β : Type*} [LinearOrder β] (C : Finset β) (x : β)
    [DecidablePred (· < x)] :
    (C.filter (· < x)).card + 1 = C.rankElem x := by
  rw [Finset.rankElem_def]
  have hfilt : C.filter (· < x) =
      @Finset.filter β (· < x) (fun y ↦ LinearOrder.toDecidableLT y x) C := by
    ext y; simp
  rw [hfilt]

/-- Words in `C` with prefix `p` form an initial interval `{w ∈ C | p ≤ w ∧ w ≤ m}` of
`{w ∈ C | p ≤ w}` up to its maximum `m`, whenever `{w ∈ C | p <+: w}` is nonempty. -/
theorem filter_isPrefix_eq_filter_lex_interval (C : Finset (List α)) (p : List α)
    (hne : (C.filter (p <+: ·)).Nonempty) :
    C.filter (p <+: ·) =
      C.filter (fun w ↦ p ≤ w ∧ w ≤ (C.filter (p <+: ·)).max' hne) := by
  ext w
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hwC, hpw⟩ ↦ ⟨hwC, List.le_of_isPrefix hpw,
      Finset.le_max' _ w (Finset.mem_filter.mpr ⟨hwC, hpw⟩)⟩,
    fun ⟨hwC, hle, hmax⟩ ↦ ⟨hwC, ?_⟩⟩
  have hm := Finset.mem_filter.mp ((C.filter (p <+: ·)).max'_mem hne)
  exact List.isPrefix_of_le_of_le_of_isPrefix hle hmax hm.2

/-- Exact 1-based rank-interval characterization of prefix matching in `C`: a word `w ∈ C` has
prefix `p` if and only if its rank lies in `(j, j + C.prefixCount p]` where `j` counts words
in `C` strictly preceding `p`. -/
theorem mem_filter_isPrefix_iff_rankElem {C : Finset (List α)} (p : List α) {w : List α}
    (hw : w ∈ C) :
    p <+: w ↔
      (C.filter (· < p)).card < C.rankElem w ∧
        C.rankElem w ≤ (C.filter (· < p)).card + C.prefixCount p := by
  have hdisj : Disjoint (C.filter (· < p)) (C.filter (p <+: ·)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact absurd (Finset.mem_filter.mp hu1).2
      (not_lt_of_ge (List.le_of_isPrefix (Finset.mem_filter.mp hu2).2))
  constructor
  · intro hpw
    have hlt_sub : C.filter (· < p) ⊆ C.filter (· < w) := fun u hu ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
        lt_of_lt_of_le (Finset.mem_filter.mp hu).2 (List.le_of_isPrefix hpw)⟩
    have hunion : insert w (C.filter (· < w)) ⊆ C.filter (· < p) ∪ C.filter (p <+: ·) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu_lt
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hpw⟩)
      · rcases Finset.mem_filter.mp hu_lt with ⟨huC, huw⟩
        rcases lt_or_ge u p with hup | hpu
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huC, hup⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨huC, List.isPrefix_of_le_of_le_of_isPrefix hpu huw.le hpw⟩)
    refine ⟨?_, ?_⟩
    · have hc := Finset.card_le_card hlt_sub
      rw [← card_filter_lt_add_one C w]
      omega
    · have hc := Finset.card_le_card hunion
      rw [Finset.card_insert_of_notMem (by simp : w ∉ C.filter (· < w)),
        card_filter_lt_add_one C w, Finset.card_union_of_disjoint hdisj, ← prefixCount_def] at hc
      exact hc
  · rintro ⟨h1, h2⟩
    have hpu : p ≤ w := by
      by_contra hlt_wp
      rw [not_le] at hlt_wp
      have hss : insert w (C.filter (· < w)) ⊆ C.filter (· < p) := fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu_lt
        · exact Finset.mem_filter.mpr ⟨hw, hlt_wp⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu_lt).1,
            (Finset.mem_filter.mp hu_lt).2.trans hlt_wp⟩
      have hcard := Finset.card_le_card hss
      rw [Finset.card_insert_of_notMem (by simp : w ∉ C.filter (· < w)),
        card_filter_lt_add_one C w] at hcard
      omega
    by_contra hnpw
    have hunion : C.filter (· < p) ∪ C.filter (p <+: ·) ⊆ C.filter (· < w) := fun u hu ↦ by
      rcases Finset.mem_union.mp hu with hu_lt | hu_pref
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu_lt).1,
          lt_of_lt_of_le (Finset.mem_filter.mp hu_lt).2 hpu⟩
      · rcases Finset.mem_filter.mp hu_pref with ⟨huC, hpu'⟩
        refine Finset.mem_filter.mpr ⟨huC, ?_⟩
        by_contra hwu
        exact hnpw (List.isPrefix_of_le_of_le_of_isPrefix hpu (not_lt.mp hwu) hpu')
    have hcard := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, ← prefixCount_def] at hcard
    rw [← card_filter_lt_add_one C w] at h2
    omega

end PrefixCountLinearOrder

end Finset

end WordLexAndPrefixCount

section PrefixCountingUnranking

namespace List

private lemma lt_sum_snoc_succ (α : List ℕ) : α.sum < (α.dropLast ++ [α.getLastD 0 + 1]).sum := by
  cases α using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a => simp

/-- Recursive 4-case prefix-counting unranking worker on positive-entry `List ℕ` words,
terminating via `bound + 1 - α.sum`. -/
def lexUnrankAux (count : List ℕ → ℕ) (memC : List ℕ → Bool)
    (bound i : ℕ) (α : List ℕ) (j : ℕ) : List ℕ :=
  if bound < α.sum then α
  else if j + count α < i then
    lexUnrankAux count memC bound i (α.dropLast ++ [α.getLastD 0 + 1]) (j + count α)
  else if !memC α then
    lexUnrankAux count memC bound i (α ++ [1]) j
  else if i ≠ j + 1 then
    lexUnrankAux count memC bound i (α ++ [1]) (j + 1)
  else α
termination_by bound + 1 - α.sum
decreasing_by
  · have h := lt_sum_snoc_succ α; omega
  · simp only [sum_append, sum_cons, sum_nil, Nat.add_zero]; omega
  · simp only [sum_append, sum_cons, sum_nil, Nat.add_zero]; omega

/-- Unfolding equation for `List.lexUnrankAux` in the sibling-increment branch. -/
theorem lexUnrankAux_of_count_lt {count : List ℕ → ℕ} {memC : List ℕ → Bool}
    {bound i : ℕ} {α : List ℕ} {j : ℕ} (hbound : α.sum ≤ bound) (hlt : j + count α < i) :
    lexUnrankAux count memC bound i α j =
      lexUnrankAux count memC bound i (α.dropLast ++ [α.getLastD 0 + 1]) (j + count α) := by
  rw [lexUnrankAux]; simp [Nat.not_lt_of_ge hbound, hlt]

/-- Unfolding equation for `List.lexUnrankAux` in the non-member extension branch. -/
theorem lexUnrankAux_of_not_mem {count : List ℕ → ℕ} {memC : List ℕ → Bool}
    {bound i : ℕ} {α : List ℕ} {j : ℕ} (hbound : α.sum ≤ bound) (hle : i ≤ j + count α)
    (hmem : memC α = false) :
    lexUnrankAux count memC bound i α j = lexUnrankAux count memC bound i (α ++ [1]) j := by
  rw [lexUnrankAux]; simp [Nat.not_lt_of_ge hbound, Nat.not_lt_of_ge hle, hmem]

/-- Unfolding equation for `List.lexUnrankAux` in the member-extension branch (`i ≠ j + 1`). -/
theorem lexUnrankAux_of_mem_ne {count : List ℕ → ℕ} {memC : List ℕ → Bool}
    {bound i : ℕ} {α : List ℕ} {j : ℕ} (hbound : α.sum ≤ bound) (hle : i ≤ j + count α)
    (hmem : memC α = true) (hne : i ≠ j + 1) :
    lexUnrankAux count memC bound i α j =
      lexUnrankAux count memC bound i (α ++ [1]) (j + 1) := by
  rw [lexUnrankAux]; simp [Nat.not_lt_of_ge hbound, Nat.not_lt_of_ge hle, hmem, hne]

/-- Unfolding equation for `List.lexUnrankAux` in the terminal match branch (`i = j + 1`). -/
theorem lexUnrankAux_of_mem_eq {count : List ℕ → ℕ} {memC : List ℕ → Bool}
    {bound i : ℕ} {α : List ℕ} {j : ℕ} (hbound : α.sum ≤ bound) (hle : i ≤ j + count α)
    (hmem : memC α = true) (heq : i = j + 1) :
    lexUnrankAux count memC bound i α j = α := by
  subst heq
  rw [lexUnrankAux]
  simp [Nat.not_lt_of_ge hbound, Nat.not_lt_of_ge hle, hmem]

/-- Top-level recursive prefix-counting unranking algorithm starting at `([1], 0)`. -/
def lexUnrankByCount (count : List ℕ → ℕ) (memC : List ℕ → Bool) (bound i : ℕ) : List ℕ :=
  lexUnrankAux count memC bound i [1] 0

/-- Definitional unfolding of `List.lexUnrankByCount`. -/
theorem lexUnrankByCount_def (count : List ℕ → ℕ) (memC : List ℕ → Bool) (bound i : ℕ) :
    lexUnrankByCount count memC bound i = lexUnrankAux count memC bound i [1] 0 :=
  rfl

private lemma lt_iff_lex_nat {u v : List ℕ} : u < v ↔ List.Lex (· < ·) u v :=
  Iff.rfl

private lemma card_filter_lt_add_one_nat (C : Finset (List ℕ)) (x : List ℕ) :
    (C.filter (· < x)).card + 1 = C.rankElem x := by
  rw [Finset.rankElem_def]
  have hfilt : C.filter (· < x) =
      @Finset.filter (List ℕ) (· < x) (fun y ↦ LinearOrder.toDecidableLT y x) C := by
    ext y; simp
  rw [hfilt]

private lemma cons_of_singleton_le {a : ℕ} {t : List ℕ} (h : [a] ≤ t) :
    ∃ b t', t = b :: t' ∧ a ≤ b := by
  cases t with
  | nil =>
    rcases le_iff_eq_or_lt.mp h with heq | hlt
    · simp at heq
    · cases lt_iff_lex_nat.mp hlt
  | cons b t' =>
    refine ⟨b, t', rfl, ?_⟩
    rcases le_iff_eq_or_lt.mp h with heq | hlt
    · simp only [cons.injEq] at heq; exact heq.1.le
    · cases lt_iff_lex_nat.mp hlt with
      | rel hab => exact hab.le
      | cons _ => exact le_rfl

private lemma lt_singleton_of_cons {b c : ℕ} {t : List ℕ} (h : b :: t < [c]) : b < c := by
  cases lt_iff_lex_nat.mp h with
  | rel hbc => exact hbc
  | cons htail => cases htail

private lemma lt_snoc_succ_iff {p u : List ℕ} {a : ℕ} :
    u < p ++ [a + 1] ↔ u < p ++ [a] ∨ (p ++ [a]) <+: u := by
  have hstep : p ++ [a] < p ++ [a + 1] :=
    (append_lt_append_left_iff p [a] [a + 1]).mpr (lt_iff_lex_nat.mpr
      (List.Lex.rel (Nat.lt_succ_self a)))
  constructor
  · intro hlt
    rcases lt_or_ge u (p ++ [a]) with hu | hge
    · exact Or.inl hu
    · right
      rcases isPrefix_of_le_of_le_of_isPrefix
        ((le_of_isPrefix (prefix_append p [a])).trans hge) hlt.le
        (prefix_append p [a + 1]) with ⟨t, rfl⟩
      obtain ⟨b, t', rfl, hab⟩ := cons_of_singleton_le ((append_le_append_left_iff p [a] t).mp hge)
      have hbc := lt_singleton_of_cons ((append_lt_append_left_iff p (b :: t') [a + 1]).mp hlt)
      have heq : a = b := by omega
      subst heq
      exact ⟨t', by simp [append_assoc]⟩
  · rintro (hlt | ⟨t, rfl⟩)
    · exact hlt.trans hstep
    · rw [append_assoc]
      exact (append_lt_append_left_iff p (a :: t) [a + 1]).mpr
        (lt_iff_lex_nat.mpr (List.Lex.rel (Nat.lt_succ_self a)))

private lemma card_filter_lt_snoc_succ (C : Finset (List ℕ)) (p : List ℕ) (a : ℕ) :
    (C.filter (· < p ++ [a + 1])).card =
      (C.filter (· < p ++ [a])).card + C.prefixCount (p ++ [a]) := by
  have hunion : C.filter (· < p ++ [a + 1]) =
      C.filter (· < p ++ [a]) ∪ C.filter ((p ++ [a]) <+: ·) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_union, lt_snoc_succ_iff]; tauto
  have hdisj : _root_.Disjoint (C.filter (· < p ++ [a])) (C.filter ((p ++ [a]) <+: ·)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact absurd (Finset.mem_filter.mp h1).2
      (not_lt_of_ge (le_of_isPrefix (Finset.mem_filter.mp h2).2))
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.prefixCount_def]

private lemma lt_append_one_iff_of_pos {α u : List ℕ} (hu : ∀ b ∈ u, 1 ≤ b) :
    α ≤ u ∧ u < α ++ [1] ↔ u = α := by
  constructor
  · rintro ⟨hau, hult⟩
    rcases isPrefix_of_le_of_le_of_isPrefix hau hult.le (prefix_append α [1]) with ⟨t, rfl⟩
    cases t with
    | nil => simp
    | cons b t' =>
      have hb1 : 1 ≤ b := hu b (by simp)
      have hlt1 := lt_singleton_of_cons ((append_lt_append_left_iff α (b :: t') [1]).mp hult)
      omega
  · rintro rfl
    exact ⟨le_rfl, lt_of_strictPrefix (strictPrefix_iff_exists_cons_append.mpr ⟨1, [], rfl⟩)⟩

private lemma card_filter_lt_append_one (C : Finset (List ℕ))
    (hpos : ∀ u ∈ C, ∀ a ∈ u, 1 ≤ a) (α : List ℕ) :
    (C.filter (· < α ++ [1])).card =
      (C.filter (· < α)).card + if α ∈ C then 1 else 0 := by
  have hsp : α < α ++ [1] :=
    lt_of_strictPrefix (strictPrefix_iff_exists_cons_append.mpr ⟨1, [], rfl⟩)
  by_cases hα : α ∈ C
  · have hunion : C.filter (· < α ++ [1]) = insert α (C.filter (· < α)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨huC, hult⟩ ↦ ?_, ?_⟩
      · rcases lt_or_ge u α with hlt | hle
        · exact Or.inr ⟨huC, hlt⟩
        · exact Or.inl ((lt_append_one_iff_of_pos (hpos u huC)).mp ⟨hle, hult⟩)
      · rintro (rfl | ⟨huC, hlt⟩)
        · exact ⟨hα, hsp⟩
        · exact ⟨huC, hlt.trans hsp⟩
    rw [hunion, Finset.card_insert_of_notMem (by simp : α ∉ C.filter (· < α))]
    simp [hα]
  · have heq : C.filter (· < α ++ [1]) = C.filter (· < α) := by
      ext u; simp only [Finset.mem_filter]
      refine ⟨fun ⟨huC, hult⟩ ↦ ⟨huC, ?_⟩, fun ⟨huC, hlt⟩ ↦ ⟨huC, hlt.trans hsp⟩⟩
      by_contra hle
      exact hα ((lt_append_one_iff_of_pos (hpos u huC)).mp ⟨not_lt.mp hle, hult⟩ ▸ huC)
    rw [heq]
    simp [hα]

private lemma sum_le_of_dropLast_prefix_of_le {α w : List ℕ}
    (hα_ne : α ≠ []) (hdrop : α.dropLast <+: w) (hle : α ≤ w) :
    α.sum ≤ w.sum := by
  set p := α.dropLast
  set a := α.getLast hα_ne
  have hα_eq : p ++ [a] = α := dropLast_append_getLast hα_ne
  rcases hdrop with ⟨t, hwt⟩
  have hle' : p ++ [a] ≤ p ++ t := by rw [hα_eq, hwt]; exact hle
  obtain ⟨b, t', rfl, hab⟩ := cons_of_singleton_le ((append_le_append_left_iff p [a] t).mp hle')
  rw [← hα_eq, ← hwt]
  simp only [sum_append, sum_cons, sum_nil, Nat.add_zero]
  omega

private lemma extend_one_step {w α : List ℕ}
    (hw_pos : ∀ a ∈ w, 1 ≤ a) (hpref : α <+: w) (hne : α ≠ w)
    (hα_pos : ∀ a ∈ α, 1 ≤ a) :
    α ++ [1] ≠ [] ∧
      (∀ x ∈ α ++ [1], 1 ≤ x) ∧
      (α ++ [1]).dropLast <+: w ∧
      α ++ [1] ≤ w := by
  rcases hpref with ⟨t, hwt⟩
  cases t with
  | nil => exact absurd (by simpa using hwt) hne
  | cons b t' =>
    have hb_pos : 1 ≤ b := hw_pos b (by rw [← hwt]; simp)
    refine ⟨by simp, ?_, by rw [dropLast_concat]; exact ⟨b :: t', hwt⟩, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hα_pos x hx1
      · simp only [mem_singleton] at hx2; omega
    · rw [← hwt, append_le_append_left_iff]
      rcases eq_or_lt_of_le hb_pos with rfl | h1b
      · exact le_of_isPrefix (prefix_append [1] t')
      · exact (lt_iff_lex_nat.mpr (List.Lex.rel h1b)).le

private lemma lexUnrankAux_eq_unrankElem (C : Finset (List ℕ))
    (hC : ∀ w ∈ C, w ≠ [] ∧ ∀ a ∈ w, 1 ≤ a)
    {count : List ℕ → ℕ} {memC : List ℕ → Bool} {bound i : ℕ}
    (hi : 1 ≤ i) (hle : i ≤ C.card) (hbound : C.sup List.sum ≤ bound)
    (hcount : ∀ α : List ℕ, α ≠ [] → (∀ a ∈ α, 1 ≤ a) → α.sum ≤ bound →
      count α = C.prefixCount α)
    (hmem : ∀ α : List ℕ, α ≠ [] → (∀ a ∈ α, 1 ≤ a) → α.sum ≤ bound →
      memC α = decide (α ∈ C)) :
    ∀ n (α : List ℕ) (j : ℕ),
      n = bound + 1 - α.sum →
      α ≠ [] →
      (∀ a ∈ α, 1 ≤ a) →
      α.dropLast <+: C.unrankElem i hi hle →
      α ≤ C.unrankElem i hi hle →
      j = (C.filter (· < α)).card →
      lexUnrankAux count memC bound i α j = C.unrankElem i hi hle := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α j hn hα_ne hα_pos hdrop hα_le hj
    set w := C.unrankElem i hi hle
    have hw_mem : w ∈ C := C.unrankElem_mem i hi hle
    have hw_sum : w.sum ≤ bound := (Finset.le_sup (f := List.sum) hw_mem).trans hbound
    have hα_sum : α.sum ≤ bound :=
      (sum_le_of_dropLast_prefix_of_le hα_ne hdrop hα_le).trans hw_sum
    have hc_eq : count α = C.prefixCount α := hcount α hα_ne hα_pos hα_sum
    have hm_eq : memC α = decide (α ∈ C) := hmem α hα_ne hα_pos hα_sum
    have hw_rank : C.rankElem w = i := C.rankElem_unrankElem i hi hle
    have hw_card : (C.filter (· < w)).card = i - 1 := by
      have := card_filter_lt_add_one_nat C w; omega
    by_cases hlt : j + count α < i
    · rw [lexUnrankAux_of_count_lt hα_sum hlt]
      have hn_pref : ¬ α <+: w := fun hpw ↦ by
        have hm := (Finset.mem_filter_isPrefix_iff_rankElem α hw_mem).mp hpw
        rw [hw_rank, ← hj, ← hc_eq] at hm
        omega
      cases α using List.reverseRecOn with
      | nil => exact absurd rfl hα_ne
      | append_singleton p a =>
        have hdrop_eq : p ++ [a + 1] =
            (p ++ [a]).dropLast ++ [(p ++ [a]).getLastD 0 + 1] := by simp
        rcases hdrop with ⟨t, hwt⟩
        simp only [dropLast_concat] at hwt
        have hle' : p ++ [a] ≤ p ++ t := by rw [hwt]; exact hα_le
        obtain ⟨b, t', rfl, hab_le⟩ :=
          cons_of_singleton_le ((append_le_append_left_iff p [a] t).mp hle')
        have hab_ne : a ≠ b := by
          rintro rfl
          exact hn_pref ⟨t', by rw [← hwt, append_assoc, singleton_append]⟩
        have hab_lt : a + 1 ≤ b := Nat.lt_of_le_of_ne hab_le hab_ne
        have hα'_le : p ++ [a + 1] ≤ w := by
          rw [← hwt, append_le_append_left_iff]
          rcases eq_or_lt_of_le hab_lt with rfl | h_lt
          · exact le_of_isPrefix (prefix_append [a + 1] t')
          · exact (lt_iff_lex_nat.mpr (List.Lex.rel h_lt)).le
        have hα'_pos : ∀ x ∈ p ++ [a + 1], 1 ≤ x := fun x hx ↦ by
          rcases List.mem_append.mp hx with hx_p | hx_l
          · exact hα_pos x (mem_append_left [a] hx_p)
          · simp only [mem_singleton] at hx_l; omega
        have hα'_drop : (p ++ [a + 1]).dropLast <+: w := by
          rw [dropLast_concat]; exact ⟨b :: t', hwt⟩
        have hj' : j + count (p ++ [a]) = (C.filter (· < p ++ [a + 1])).card := by
          rw [card_filter_lt_snoc_succ, hj, hc_eq]
        have hdec : bound + 1 - (p ++ [a + 1]).sum < n := by
          simp only [sum_append, sum_cons, sum_nil, Nat.add_zero] at hn hα_sum ⊢
          omega
        rw [← hdrop_eq]
        exact ih _ hdec (p ++ [a + 1]) (j + count (p ++ [a])) rfl
          (by simp) hα'_pos hα'_drop hα'_le hj'
    · have hle_cnt : i ≤ j + count α := Nat.le_of_not_lt hlt
      have hα_pref_w : α <+: w := by
        refine (Finset.mem_filter_isPrefix_iff_rankElem α hw_mem).mpr ⟨?_, by
          rw [hw_rank, ← hj, ← hc_eq]; exact hle_cnt⟩
        have hsub : C.filter (· < α) ⊆ C.filter (· < w) := fun u hu ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
            lt_of_lt_of_le (Finset.mem_filter.mp hu).2 hα_le⟩
        have hcard_le := Finset.card_le_card hsub
        omega
      have hdec_one : bound + 1 - (α ++ [1]).sum < n := by
        simp only [sum_append, sum_cons, sum_nil, Nat.add_zero] at hn hα_sum ⊢
        omega
      by_cases hmem_α : α ∈ C
      · have hm_true : memC α = true := by rw [hm_eq, decide_eq_true hmem_α]
        by_cases heq_i : i = j + 1
        · rw [lexUnrankAux_of_mem_eq hα_sum hle_cnt hm_true heq_i]
          have hr_α : C.rankElem α = i := by
            rw [← card_filter_lt_add_one_nat C α, ← hj, heq_i]
          exact (Finset.rankElem_eq_rankElem_iff hmem_α hw_mem).mp (hr_α.trans hw_rank.symm)
        · rw [lexUnrankAux_of_mem_ne hα_sum hle_cnt hm_true heq_i]
          have hne_αw : α ≠ w := by rintro rfl; rw [← hj] at hw_card; omega
          obtain ⟨hne1, hpos1, hdrop1, hle1⟩ :=
            extend_one_step (hC w hw_mem).2 hα_pref_w hne_αw hα_pos
          have hj' : j + 1 = (C.filter (· < α ++ [1])).card := by
            rw [card_filter_lt_append_one C (fun u hu ↦ (hC u hu).2) α, hj]
            simp [hmem_α]
          exact ih _ hdec_one (α ++ [1]) (j + 1) rfl hne1 hpos1 hdrop1 hle1 hj'
      · have hm_false : memC α = false := by rw [hm_eq, decide_eq_false hmem_α]
        rw [lexUnrankAux_of_not_mem hα_sum hle_cnt hm_false]
        have hne_αw : α ≠ w := fun heq ↦ hmem_α (heq ▸ hw_mem)
        obtain ⟨hne1, hpos1, hdrop1, hle1⟩ :=
          extend_one_step (hC w hw_mem).2 hα_pref_w hne_αw hα_pos
        have hj' : j = (C.filter (· < α ++ [1])).card := by
          rw [card_filter_lt_append_one C (fun u hu ↦ (hC u hu).2) α, hj]
          simp [hmem_α]
        exact ih _ hdec_one (α ++ [1]) j rfl hne1 hpos1 hdrop1 hle1 hj'

/-- Correctness of `List.lexUnrankByCount`: for any finite collection `C : Finset (List ℕ)` of
nonempty positive-entry words with `C.sup List.sum ≤ bound`, and any `count` and `memC` matching
`C.prefixCount` and `fun w ↦ decide (w ∈ C)` on nonempty positive-entry words of sum at most
`bound`, `List.lexUnrankByCount count memC bound i = C.unrankElem i hi hle`. -/
theorem lexUnrankByCount_eq_unrankElem (C : Finset (List ℕ))
    (hC : ∀ w ∈ C, w ≠ [] ∧ ∀ a ∈ w, 1 ≤ a)
    {count : List ℕ → ℕ} {memC : List ℕ → Bool} {bound i : ℕ}
    (hi : 1 ≤ i) (hle : i ≤ C.card) (hbound : C.sup List.sum ≤ bound)
    (hcount : ∀ α : List ℕ, α ≠ [] → (∀ a ∈ α, 1 ≤ a) → α.sum ≤ bound →
      count α = C.prefixCount α)
    (hmem : ∀ α : List ℕ, α ≠ [] → (∀ a ∈ α, 1 ≤ a) → α.sum ≤ bound →
      memC α = decide (α ∈ C)) :
    lexUnrankByCount count memC bound i = C.unrankElem i hi hle := by
  rw [lexUnrankByCount_def]
  set w := C.unrankElem i hi hle
  obtain ⟨hw_ne, hw_pos⟩ := hC w (C.unrankElem_mem i hi hle)
  have h1_le_w : [1] ≤ w := by
    rcases List.exists_cons_of_ne_nil hw_ne with ⟨b, t, hwt⟩
    rw [hwt]
    have hb : 1 ≤ b := hw_pos b (by rw [hwt]; simp)
    rcases eq_or_lt_of_le hb with rfl | h1b
    · exact le_of_isPrefix (prefix_append [1] t)
    · exact (lt_iff_lex_nat.mpr (List.Lex.rel h1b)).le
  have h0_eq : 0 = (C.filter (· < [1])).card := by
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hult
    obtain ⟨hu_ne, hu_pos⟩ := hC u hu
    cases u with
    | nil => exact absurd rfl hu_ne
    | cons a t =>
      have ha : 1 ≤ a := hu_pos a (by simp)
      have hlt := lt_singleton_of_cons hult
      omega
  exact lexUnrankAux_eq_unrankElem C hC hi hle hbound hcount hmem
    (bound + 1 - ([1] : List ℕ).sum) [1] 0 rfl (by simp) (by simp) (by simp) h1_le_w h0_eq

/-- Single-position letter scan for fixed-length unranking: starting from letter `x` with `rem`
remaining steps, picks the first letter `y` such that `j + count (pref ++ [y]) ≥ i` and returns
`(pref ++ [y], j')`, where `j'` is the accumulated strict-predecessor count before `pref ++ [y]`. -/
def lexUnrankScan (count : List ℕ → ℕ) (i : ℕ) (pref : List ℕ) :
    ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, x, j => (pref ++ [x], j)
  | rem + 1, x, j =>
    let c := count (pref ++ [x])
    if i ≤ j + c then (pref ++ [x], j)
    else lexUnrankScan count i pref rem (x + 1) (j + c)

/-- Position-by-position recursion for fixed-length unranking on words of length `len` over
alphabet `{1, ..., n}`. -/
def lexUnrankFixedLenAux (count : List ℕ → ℕ) (n i : ℕ) :
    ℕ → List ℕ → ℕ → List ℕ
  | 0, pref, _ => pref
  | rem + 1, pref, j =>
    let res := lexUnrankScan count i pref (n - 1) 1 j
    lexUnrankFixedLenAux count n i rem res.1 res.2

/-- Fast computable fixed-length unranking function for collections of length-`len` words over
`{1, ..., n}`, iterating position `pos = 0 .. len - 1` and scanning letters `x = 1 .. n` to pick
the first `x` with `j + count (pref ++ [x]) ≥ i`. -/
def lexUnrankFixedLen (count : List ℕ → ℕ) (n len i : ℕ) : List ℕ :=
  lexUnrankFixedLenAux count n i len [] 0

/-- Definitional unfolding of `List.lexUnrankFixedLen`. -/
theorem lexUnrankFixedLen_def (count : List ℕ → ℕ) (n len i : ℕ) :
    lexUnrankFixedLen count n len i = lexUnrankFixedLenAux count n i len [] 0 :=
  rfl

private lemma lexUnrankScan_spec (C : Finset (List ℕ)) {n len i : ℕ}
    (hC : ∀ w ∈ C, w.length = len ∧ ∀ a ∈ w, 1 ≤ a ∧ a ≤ n)
    (hi : 1 ≤ i) (hle : i ≤ C.card) {count : List ℕ → ℕ}
    (hcount : ∀ p : List ℕ, p ≠ [] → p.length ≤ len → (∀ a ∈ p, 1 ≤ a ∧ a ≤ n) →
      count p = C.prefixCount p)
    (pref : List ℕ) (hpref_len : pref.length < len)
    (hpref_pos : ∀ a ∈ pref, 1 ≤ a ∧ a ≤ n)
    (hpref_w : pref <+: C.unrankElem i hi hle) :
    ∀ rem x j,
      let b := (C.unrankElem i hi hle)[pref.length]'(by
        have := (hC _ (C.unrankElem_mem i hi hle)).1; omega)
      1 ≤ x → x ≤ b → b ≤ x + rem →
      j = (C.filter (· < pref ++ [x])).card →
      lexUnrankScan count i pref rem x j =
        (pref ++ [b], (C.filter (· < pref ++ [b])).card) := by
  set w := C.unrankElem i hi hle
  have hw_mem : w ∈ C := C.unrankElem_mem i hi hle
  have hw_len : w.length = len := (hC w hw_mem).1
  have hw_card : (C.filter (· < w)).card = i - 1 := by
    have hr : C.rankElem w = i := C.rankElem_unrankElem i hi hle
    have hc := card_filter_lt_add_one_nat C w
    omega
  intro rem
  induction rem with
  | zero =>
    intro x j b _ hxb hbx hj
    have heq : x = b := by omega
    subst heq; simp [lexUnrankScan, hj]
  | succ rem ih =>
    intro x j b hx1 hxb hbx hj
    have hb_bounds : 1 ≤ b ∧ b ≤ n := (hC w hw_mem).2 b (getElem_mem (by omega))
    have hpx_pos : ∀ a ∈ pref ++ [x], 1 ≤ a ∧ a ≤ n := fun a ha ↦ by
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact hpref_pos a ha1
      · simp only [mem_singleton] at ha2; omega
    have hc_eq := hcount (pref ++ [x]) (by simp) (by simp; omega) hpx_pos
    have hnext_card : j + count (pref ++ [x]) = (C.filter (· < pref ++ [x + 1])).card := by
      rw [card_filter_lt_snoc_succ, hj, hc_eq]
    have hpref_b : pref ++ [b] <+: w := by
      have htake : pref = w.take pref.length := by
        simpa [Nat.min_eq_left hpref_w.length_le] using prefix_iff_eq_take.mp hpref_w
      rw [htake, show b = w[pref.length]'(by omega) from rfl,
        ← List.take_succ_eq_append_getElem (by omega : pref.length < w.length)]
      exact take_prefix _ _
    rcases eq_or_lt_of_le hxb with hxb_eq | hlt_xb
    · subst x
      have hw_in : w ∈ C.filter (· < pref ++ [b + 1]) := by
        refine Finset.mem_filter.mpr ⟨hw_mem, ?_⟩
        rcases hpref_b with ⟨t, ht⟩
        rw [← ht, append_assoc, append_lt_append_left_iff]
        exact lt_iff_lex_nat.mpr (List.Lex.rel (Nat.lt_succ_self b))
      have hss : insert w (C.filter (· < w)) ⊆ C.filter (· < pref ++ [b + 1]) := fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu_lt
        · exact hw_in
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu_lt).1,
            (Finset.mem_filter.mp hu_lt).2.trans (Finset.mem_filter.mp hw_in).2⟩
      have hcard_lt : i ≤ j + count (pref ++ [b]) := by
        have hle' := Finset.card_le_card hss
        rw [Finset.card_insert_of_notMem (by simp : w ∉ C.filter (· < w)),
          hw_card, ← hnext_card] at hle'
        omega
      rw [hj] at hcard_lt
      rw [lexUnrankScan]
      simp [hcard_lt, hj]
    · have hsub : C.filter (· < pref ++ [x + 1]) ⊆ C.filter (· < w) := fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨huC, hult⟩
        have hx1_le_b : pref ++ [x + 1] ≤ pref ++ [b] := by
          rw [append_le_append_left_iff]
          have hxb1 : x + 1 ≤ b := hlt_xb
          rcases eq_or_lt_of_le hxb1 with h_eq | h_lt
          · rw [h_eq]
          · exact (lt_iff_lex_nat.mpr (List.Lex.rel h_lt)).le
        exact Finset.mem_filter.mpr
          ⟨huC, lt_of_lt_of_le hult (hx1_le_b.trans (le_of_isPrefix hpref_b))⟩
      have hcard_lt : j + count (pref ++ [x]) < i := by
        have hle' := Finset.card_le_card hsub
        rw [hw_card, ← hnext_card] at hle'
        omega
      rw [lexUnrankScan]
      simp only [Nat.not_le_of_gt hcard_lt, ↓reduceIte]
      exact ih (x + 1) (j + count (pref ++ [x])) (by omega) hlt_xb (by omega) hnext_card

private lemma lexUnrankFixedLenAux_eq_unrankElem (C : Finset (List ℕ)) {n len i : ℕ}
    (hC : ∀ w ∈ C, w.length = len ∧ ∀ a ∈ w, 1 ≤ a ∧ a ≤ n)
    (hi : 1 ≤ i) (hle : i ≤ C.card) {count : List ℕ → ℕ}
    (hcount : ∀ p : List ℕ, p ≠ [] → p.length ≤ len → (∀ a ∈ p, 1 ≤ a ∧ a ≤ n) →
      count p = C.prefixCount p) :
    ∀ rem pos j,
      pos + rem = len →
      j = (C.filter (· < (C.unrankElem i hi hle).take pos)).card →
      lexUnrankFixedLenAux count n i rem ((C.unrankElem i hi hle).take pos) j =
        C.unrankElem i hi hle := by
  set w := C.unrankElem i hi hle
  have hw_mem : w ∈ C := C.unrankElem_mem i hi hle
  have hw_len : w.length = len := (hC w hw_mem).1
  intro rem
  induction rem with
  | zero =>
    intro pos j hsum _
    have hpos : pos = w.length := by omega
    rw [lexUnrankFixedLenAux, hpos, List.take_length]
  | succ rem ih =>
    intro pos j hsum hj
    have hpos_lt : pos < w.length := by omega
    have htake_len : (w.take pos).length = pos := List.length_take_of_le hpos_lt.le
    have htake_pos : ∀ a ∈ w.take pos, 1 ≤ a ∧ a ≤ n :=
      fun a ha ↦ (hC w hw_mem).2 a (List.mem_of_mem_take ha)
    have hb_bounds : 1 ≤ w[pos] ∧ w[pos] ≤ n := (hC w hw_mem).2 w[pos] (getElem_mem hpos_lt)
    have hj_one : j = (C.filter (· < w.take pos ++ [1])).card := by
      rw [card_filter_lt_append_one C (fun u hu a ha ↦ ((hC u hu).2 a ha).1)]
      have hnot : w.take pos ∉ C := fun hmem ↦ by
        have := (hC _ hmem).1; rw [htake_len] at this; omega
      simp [hnot, hj]
    have hscan := lexUnrankScan_spec C hC hi hle hcount (w.take pos) (by omega) htake_pos
      (take_prefix pos w) (n - 1) 1 j (le_refl 1)
      (by change 1 ≤ w[(w.take pos).length]; simp only [htake_len]; exact hb_bounds.1)
      (by change w[(w.take pos).length] ≤ 1 + (n - 1); simp only [htake_len]; omega)
      hj_one
    have htake_succ : w.take pos ++ [w[pos]] = w.take (pos + 1) :=
      (List.take_succ_eq_append_getElem hpos_lt).symm
    have htake_idx : (w.take pos ++ [w[(w.take pos).length]'(by omega)]) = w.take (pos + 1) := by
      simp only [htake_len, htake_succ]
    rw [lexUnrankFixedLenAux, hscan]
    dsimp only
    rw [htake_idx]
    exact ih (pos + 1) (C.filter (· < w.take (pos + 1))).card (by omega) rfl

/-- Correctness of `List.lexUnrankFixedLen`: for any finite collection `C : Finset (List ℕ)` of
words of fixed length `len` over `{1, ..., n}`, if `count` agrees with `C.prefixCount` on
nonempty words of length at most `len` with entries in `{1, ..., n}`, then
`List.lexUnrankFixedLen count n len i = C.unrankElem i hi hle`. -/
theorem lexUnrankFixedLen_eq_unrankElem (C : Finset (List ℕ)) {n len i : ℕ}
    (hC : ∀ w ∈ C, w.length = len ∧ ∀ a ∈ w, 1 ≤ a ∧ a ≤ n)
    (hi : 1 ≤ i) (hle : i ≤ C.card) {count : List ℕ → ℕ}
    (hcount : ∀ p : List ℕ, p ≠ [] → p.length ≤ len → (∀ a ∈ p, 1 ≤ a ∧ a ≤ n) →
      count p = C.prefixCount p) :
    lexUnrankFixedLen count n len i = C.unrankElem i hi hle := by
  rw [lexUnrankFixedLen_def]
  have h0 : 0 = (C.filter (· < (C.unrankElem i hi hle).take 0)).card := by
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, List.take_zero]
    intro u _ hult
    cases lt_iff_lex_nat.mp hult
  simpa using lexUnrankFixedLenAux_eq_unrankElem C hC hi hle hcount len 0 0 (Nat.zero_add len) h0

end List

end PrefixCountingUnranking

section PrefixFreeRanking

namespace List

/-- Prefix-counting ranking formula on `List ℕ`:
`1 + ∑ k ∈ Finset.range w.length, ∑ x ∈ Finset.Ico 1 (w.getD k 0), count (w.take k ++ [x])`. -/
def lexRankByCount (count : List ℕ → ℕ) (w : List ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range w.length, ∑ x ∈ Finset.Ico 1 (w.getD k 0), count (w.take k ++ [x])

/-- Definitional unfolding of `List.lexRankByCount`. -/
theorem lexRankByCount_def (count : List ℕ → ℕ) (w : List ℕ) :
    lexRankByCount count w =
      1 + ∑ k ∈ Finset.range w.length,
        ∑ x ∈ Finset.Ico 1 (w.getD k 0), count (w.take k ++ [x]) :=
  rfl

private lemma get_of_take_snoc_prefix {w u : List ℕ} {k x : ℕ}
    (hk : k < w.length) (hp : w.take k ++ [x] <+: u) :
    ∃ (hku : k < u.length),
      u[k]'hku = x ∧ ∀ (j : ℕ) (hj : j < k), u[j]'(by omega) = w[j]'(by omega) := by
  rcases hp with ⟨t, rfl⟩
  have htk : (w.take k).length = k := List.length_take_of_le hk.le
  refine ⟨by simp [htk], ?_, fun j hj ↦ ?_⟩
  · rw [getElem_append_left (by simp [htk]), getElem_append_right (by omega)]
    simp [htk]
  · rw [getElem_append_left (by simp [htk]; omega), getElem_append_left (by omega), getElem_take]

private lemma getD_of_lt {w : List ℕ} {k : ℕ} (hk : k < w.length) :
    w.getD k 0 = w[k] := by
  rw [getD_eq_getElem?_getD, getElem?_eq_getElem hk, Option.getD_some]

private lemma pairwiseDisjoint_prefix_slices (C : Finset (List ℕ)) (w : List ℕ) :
    Set.PairwiseDisjoint
      (((Finset.range w.length).sigma (fun k ↦ Finset.Ico 1 (w.getD k 0)) :
        Finset (Σ _ : ℕ, ℕ)) : Set (Σ _ : ℕ, ℕ))
      (fun p ↦ C.filter (fun u ↦ (w.take p.1 ++ [p.2]) <+: u)) := by
  intro ⟨k₁, x₁⟩ h1 ⟨k₂, x₂⟩ h2 hne
  simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range,
    Finset.mem_Ico] at h1 h2
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨_, huk₁, hagree₁⟩ := get_of_take_snoc_prefix h1.1 (Finset.mem_filter.mp hu₁).2
  obtain ⟨_, huk₂, hagree₂⟩ := get_of_take_snoc_prefix h2.1 (Finset.mem_filter.mp hu₂).2
  have hx₁_lt : x₁ < w[k₁] := by rw [← getD_of_lt h1.1]; exact h1.2.2
  have hx₂_lt : x₂ < w[k₂] := by rw [← getD_of_lt h2.1]; exact h2.2.2
  rcases lt_trichotomy k₁ k₂ with hk | rfl | hk
  · exact absurd (huk₁.symm.trans (hagree₂ k₁ hk)) hx₁_lt.ne
  · have hx_eq : x₁ = x₂ := huk₁.symm.trans huk₂
    exact hne (by subst hx_eq; rfl)
  · exact absurd (huk₂.symm.trans (hagree₁ k₂ hk)) hx₂_lt.ne

/-- Correctness of `List.lexRankByCount` for prefix-free positive-entry collections: if `C` is
prefix-free (`∀ u ∈ C, ∀ v ∈ C, u <+: v → u = v`), every word in `C` has positive entries, `w ∈ C`,
and `count` matches `C.prefixCount` on nonempty positive-entry words of length at most `w.length`,
then `List.lexRankByCount count w = C.rankElem w`. -/
theorem lexRankByCount_eq_rankElem (C : Finset (List ℕ))
    (hpf : ∀ u ∈ C, ∀ v ∈ C, u <+: v → u = v)
    (hpos : ∀ u ∈ C, ∀ a ∈ u, 1 ≤ a)
    {count : List ℕ → ℕ} {w : List ℕ} (hw : w ∈ C)
    (hcount : ∀ p : List ℕ, p ≠ [] → p.length ≤ w.length → (∀ a ∈ p, 1 ≤ a) →
      count p = C.prefixCount p) :
    lexRankByCount count w = C.rankElem w := by
  let idxSet : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range w.length).sigma (fun k ↦ Finset.Ico 1 (w.getD k 0))
  have hbiUnion : C.filter (· < w) =
      idxSet.biUnion (fun p ↦ C.filter (fun u ↦ (w.take p.1 ++ [p.2]) <+: u)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, idxSet, Finset.mem_sigma,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨huC, hlt⟩
      have hnp : ¬ StrictPrefix u w := fun hsp ↦ hsp.ne (hpf u huC w hw hsp.isPrefix)
      rcases (List.lt_iff_strictPrefix_or_exists.mp hlt).resolve_left hnp with
        ⟨k, hk, hagree, hdiff⟩
      have hk_w : k < w.length := lt_of_lt_of_le hk (min_le_right _ _)
      have hk_u : k < u.length := lt_of_lt_of_le hk (min_le_left _ _)
      have htk : (w.take k).length = k := List.length_take_of_le hk_w.le
      refine ⟨⟨k, u[k]⟩, ⟨hk_w, hpos u huC u[k] (getElem_mem hk_u),
        by rw [getD_of_lt hk_w]; exact hdiff⟩, huC, prefix_iff_eq_take.mpr ?_⟩
      dsimp only
      refine List.ext_getElem (by simp [htk]; omega) fun j hj1 hj2 ↦ ?_
      simp only [length_append, htk, length_singleton] at hj1
      rw [getElem_take]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj1) with hjk | rfl
      · rw [getElem_append_left (by omega), getElem_take]
        exact (hagree j hjk).symm
      · rw [getElem_append_right (by omega)]
        simp [htk]
    · rintro ⟨⟨k, x⟩, ⟨hk, _, hx_lt⟩, huC, hpref⟩
      obtain ⟨hk_u, huk, hagree⟩ := get_of_take_snoc_prefix hk hpref
      rw [getD_of_lt hk] at hx_lt
      exact ⟨huC, List.lt_iff_strictPrefix_or_exists.mpr
        (Or.inr ⟨k, Nat.lt_min.mpr ⟨hk_u, hk⟩, fun j hj ↦ hagree j hj,
          by rw [huk]; exact hx_lt⟩)⟩
  have hcard : (C.filter (· < w)).card =
      ∑ k ∈ Finset.range w.length,
        ∑ x ∈ Finset.Ico 1 (w.getD k 0), C.prefixCount (w.take k ++ [x]) := by
    rw [hbiUnion, Finset.card_biUnion (pairwiseDisjoint_prefix_slices C w), Finset.sum_sigma']
    rfl
  have hsum_eq :
      ∑ k ∈ Finset.range w.length,
        ∑ x ∈ Finset.Ico 1 (w.getD k 0), count (w.take k ++ [x]) =
      ∑ k ∈ Finset.range w.length,
        ∑ x ∈ Finset.Ico 1 (w.getD k 0), C.prefixCount (w.take k ++ [x]) := by
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hx
    refine hcount (w.take k ++ [x]) (by simp) (by simp [Nat.min_eq_left hk.le]; omega) ?_
    intro a ha
    rcases List.mem_append.mp ha with ha1 | ha2
    · exact hpos w hw a (List.mem_of_mem_take ha1)
    · simp only [mem_singleton] at ha2; omega
  rw [lexRankByCount_def, hsum_eq, ← hcard, Nat.add_comm 1, card_filter_lt_add_one_nat C w]

end List

end PrefixFreeRanking

section UnrankingWitnesses

namespace List

/-- Positive prefix-free rank witness: on `C = {[1, 2], [2, 1], [2, 2]}`, the ranks of the three
elements are `1`, `2`, and `3`. -/
theorem rankElem_witness_pos :
    let C : Finset (List ℕ) := {[1, 2], [2, 1], [2, 2]}
    C.rankElem [1, 2] = 1 ∧ C.rankElem [2, 1] = 2 ∧ C.rankElem [2, 2] = 3 := by
  decide

/-- Positive unranking witness: `C.unrankElem 2 _ _ = [2, 1]` on `C = {[1, 2], [2, 1], [2, 2]}`. -/
theorem unrankElem_witness_pos :
    let C : Finset (List ℕ) := {[1, 2], [2, 1], [2, 2]}
    C.unrankElem 2 (by decide) (by decide) = [2, 1] := by
  intro C
  have hr : C.rankElem [2, 1] = 2 := by decide
  have hu := C.unrankElem_rankElem (by decide : [2, 1] ∈ C)
  simpa only [hr] using hu

/-- Positive recursive prefix-counting unranking witness on `C = {[1, 2], [2, 1], [2, 2]}`:
`lexUnrankByCount C.prefixCount (fun w ↦ decide (w ∈ C)) 4 2 = [2, 1]`. -/
theorem lexUnrankByCount_witness_pos :
    let C : Finset (List ℕ) := {[1, 2], [2, 1], [2, 2]}
    lexUnrankByCount C.prefixCount (fun w ↦ decide (w ∈ C)) 4 2 = [2, 1] := by
  intro C
  rw [lexUnrankByCount_def, lexUnrankAux_of_count_lt (by decide) (by decide)]
  change lexUnrankAux C.prefixCount (fun w ↦ decide (w ∈ C)) 4 2 [2] 1 = [2, 1]
  rw [lexUnrankAux_of_not_mem (by decide) (by decide) (by decide)]
  change lexUnrankAux C.prefixCount (fun w ↦ decide (w ∈ C)) 4 2 [2, 1] 1 = [2, 1]
  rw [lexUnrankAux_of_mem_eq (by decide) (by decide) (by decide) rfl]

/-- Positive fixed-length scanning unranking witness on `C = {[1, 2], [2, 1], [2, 2]}`:
`lexUnrankFixedLen C.prefixCount 2 2 2 = [2, 1]`. -/
theorem lexUnrankFixedLen_witness_pos :
    let C : Finset (List ℕ) := {[1, 2], [2, 1], [2, 2]}
    lexUnrankFixedLen C.prefixCount 2 2 2 = [2, 1] := by
  decide

/-- Positive prefix-free ranking witness on `C = {[1, 2], [2, 1], [2, 2]}`:
`lexRankByCount C.prefixCount [2, 2] = C.rankElem [2, 2] ∧ C.rankElem [2, 2] = 3`. -/
theorem lexRankByCount_witness_pos :
    let C : Finset (List ℕ) := {[1, 2], [2, 1], [2, 2]}
    lexRankByCount C.prefixCount [2, 2] = C.rankElem [2, 2] ∧ C.rankElem [2, 2] = 3 := by
  decide

/-- Sharpness counterexample showing prefix-freeness is essential for `List.lexRankByCount`:
on `C = {[1], [1, 1]}` (where `[1] <+: [1, 1]`), `lexRankByCount C.prefixCount [1, 1] = 1`
whereas `C.rankElem [1, 1] = 2`. -/
theorem lexRankByCount_ne_rankElem_non_prefix_free :
    let C : Finset (List ℕ) := {[1], [1, 1]}
    lexRankByCount C.prefixCount [1, 1] = 1 ∧
      C.rankElem [1, 1] = 2 ∧
      lexRankByCount C.prefixCount [1, 1] ≠ C.rankElem [1, 1] := by
  decide

/-- General recursive unranking (`List.lexUnrankByCount`) remains exact even when `C` is not
prefix-free: on `C = {[1], [1, 1]}`,
`lexUnrankByCount C.prefixCount (fun w ↦ decide (w ∈ C)) 2 2 = [1, 1]`. -/
theorem lexUnrankByCount_non_prefix_free_witness :
    let C : Finset (List ℕ) := {[1], [1, 1]}
    lexUnrankByCount C.prefixCount (fun w ↦ decide (w ∈ C)) 2 2 = [1, 1] := by
  intro C
  rw [lexUnrankByCount_def, lexUnrankAux_of_mem_ne (by decide) (by decide) (by decide) (by decide)]
  change lexUnrankAux C.prefixCount (fun w ↦ decide (w ∈ C)) 2 2 [1, 1] 1 = [1, 1]
  rw [lexUnrankAux_of_mem_eq (by decide) (by decide) (by decide) rfl]

end List

end UnrankingWitnesses

