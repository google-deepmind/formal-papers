module

public import PaperLib.Combinatorics.Words.Lyndon
public import Mathlib.Data.List.Chain

/-!
# Chen–Fox–Lyndon Factorization and Standard Factorization of Lyndon Words

This module develops the recursive concatenation characterization and standard factorization of
Lyndon words together with the Chen–Fox–Lyndon unique factorization theorem for finite words over
a linearly ordered alphabet (`List α`, `[LinearOrder α]`):

1. **Prefix-non-comparison and suffix ordering (`List.IsLyndon.lt_suffix`)**:
   - Every nonempty proper suffix `v` of a Lyndon word `w` satisfies `w < v`, and appending
     arbitrary tails preserves strict lexicographic order once prefix inclusion fails
     (`List.append_lt_append_of_not_isPrefix`).
2. **Standard factorization (`List.isLyndon_append_of_lt`,
   `List.isLyndon_iff_singleton_or_exists_append_lt`, `List.isLyndon_split_longest_suffix`)**:
   - Concatenation closure `IsLyndon r → IsLyndon s → r < s → IsLyndon (r ++ s)`, together with
     `r < r ++ s < s`;
   - Recursive decomposition: `w` is a Lyndon word iff `w.length = 1` or `w = r ++ s` with
     `r, s` Lyndon and `r < s`;
   - Standard factorization: if `w = r ++ s` is Lyndon of length at least `2` and `s` is a longest
     proper Lyndon suffix of `w`, then `r` is Lyndon and `r < w ∧ w < s`.
3. **Chen–Fox–Lyndon factorization (`List.IsLyndonFactorization`,
   `List.exists_isLyndonFactorization`, `List.isLyndonFactorization_unique`,
   `List.lyndonFactorization`)**:
   - Existence and uniqueness of the non-increasing Lyndon factorization `w = l₁ ++ ⋯ ++ l_h`
     (`l₁ ≥ l₂ ≥ ⋯ ≥ l_h`), characterized by `l₁` being the longest Lyndon prefix of `w`.
4. **Concrete witnesses (`List.lyndonFactorization_witness_011001`,
   `List.not_isLyndonFactorization_increasing_witness`)**:
   - Positive and negative factorization witnesses on binary words.

## Main declarations

- `List.IsLyndon.lt_suffix`, `List.isLyndon_append_of_lt`, `List.IsLyndon.append_lt_right_of_lt`
- `List.IsLyndonFactorization`, `List.isLyndonFactorization_def`, `List.isLyndonFactorization_iff`
- `List.exists_isLyndonFactorization`, `List.isLyndonFactorization_unique`,
  `List.existsUnique_isLyndonFactorization`, `List.lyndonFactorization`,
  `List.isLyndonFactorization_lyndonFactorization`
- `List.isLyndon_iff_singleton_or_exists_append_lt`, `List.isLyndon_split_longest_suffix`

## References

* Hossein Teimoori Faal, *On Lyndon-Word Representable Graphs*, arXiv:2205.13752 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace List

section LexAndSuffixHelpers

variable {α : Type*} [LinearOrder α]

private lemma list_lt_iff_lex_lt {l₁ l₂ : List α} : l₁ < l₂ ↔ List.Lex (· < ·) l₁ l₂ :=
  lt_iff_lex_lt l₁ l₂

private lemma le_of_isPrefix_aux {u w : List α} (h : u <+: w) : u ≤ w := by
  rcases h with ⟨t, rfl⟩
  cases t with
  | nil => simp
  | cons a t =>
    exact le_of_lt (list_lt_iff_lex_lt.mpr (by
      simpa using Lex.append_left (· < ·) (Lex.nil : List.Lex (· < ·) [] (a :: t)) u))

/-- Strict lexicographic order `r < s` is preserved by appending arbitrary suffixes `t` and `u`
whenever `r` is not a prefix of `s`. -/
theorem append_lt_append_of_not_isPrefix {r s : List α} (hrs : r < s) (hnp : ¬ r <+: s)
    (t u : List α) : r ++ t < s ++ u := by
  rw [list_lt_iff_lex_lt] at hrs ⊢
  induction r generalizing s with
  | nil => exact absurd nil_prefix hnp
  | cons a r' ih =>
    cases s with
    | nil => cases hrs
    | cons b s' =>
      rw [cons_append, cons_append]
      cases hrs with
      | rel hab => exact Lex.rel hab
      | cons hrs' =>
        have hnp' : ¬ r' <+: s' := fun hp ↦ hnp (cons_prefix_cons.mpr ⟨rfl, hp⟩)
        exact Lex.cons (ih hrs' hnp')

/-- If `w = u ++ v` is a Lyndon word with `u ≠ []` and `v ≠ []`, then `w < v`. -/
theorem IsLyndon.lt_suffix {w u v : List α} (hw : IsLyndon w) (hu : u ≠ []) (hv : v ≠ [])
    (huv : w = u ++ v) : w < v := by
  have hrot : w < v ++ u := (isLyndon_iff_lt_suffix_append.mp hw).2 u v hu hv huv
  have hv_len : v.length < w.length := by
    have := congrArg length huv
    simp only [length_append] at this
    have := length_pos_of_ne_nil hu
    omega
  have hnot_pref : ¬ v <+: w := fun hp ↦
    (isBifixFree_iff.mp hw.isBifixFree) v ⟨hv, hv_len, hp, huv ▸ suffix_append u v⟩
  rw [list_lt_iff_lex_lt] at hrot ⊢
  suffices key : ∀ (x y : List α) (z : List α), y.length < x.length → ¬ y <+: x →
      Lex (· < ·) x (y ++ z) → Lex (· < ·) x y from key w v u hv_len hnot_pref hrot
  intro x y z hlen hnp hlex
  induction x generalizing y with
  | nil => simp at hlen
  | cons a x' ih =>
    cases y with
    | nil => exact absurd nil_prefix hnp
    | cons b y' =>
      rw [cons_append] at hlex
      cases hlex with
      | rel hab => exact Lex.rel hab
      | cons htail =>
        have hlen' : y'.length < x'.length := by simp only [length_cons] at hlen; omega
        have hnp' : ¬ y' <+: x' := fun hp ↦ hnp (cons_prefix_cons.mpr ⟨rfl, hp⟩)
        exact Lex.cons (ih y' hlen' hnp' htail)

/-- Every nontrivial suffix `w.drop k` (`0 < k < w.length`) of a Lyndon word `w` satisfies
`w < w.drop k`. -/
theorem IsLyndon.lt_drop {w : List α} (hw : IsLyndon w) {k : ℕ} (hk0 : 0 < k)
    (hk : k < w.length) : w < w.drop k := by
  have htake : w.take k ≠ [] := fun h ↦ by
    have := congrArg length h
    simp only [length_take, length_nil] at this
    omega
  have hdrop : w.drop k ≠ [] := fun h ↦ by
    have := congrArg length h
    simp only [length_drop, length_nil] at this
    omega
  exact hw.lt_suffix htake hdrop (take_append_drop k w).symm

/-- If `w = r ++ s` is Lyndon with `r ≠ []` and `s ≠ []`, then `r < w` and `w < s`. -/
theorem IsLyndon.append_lt_right_of_lt {r s : List α} (hrs : IsLyndon (r ++ s))
    (hr : r ≠ []) (hs : s ≠ []) : r < r ++ s ∧ r ++ s < s := by
  refine ⟨?_, hrs.lt_suffix hr hs rfl⟩
  rw [list_lt_iff_lex_lt]
  rcases exists_cons_of_ne_nil hs with ⟨a, s', rfl⟩
  simpa using Lex.append_left (· < ·) (Lex.nil : List.Lex (· < ·) [] (a :: s')) r

end LexAndSuffixHelpers

section Concatenation

variable {α : Type*} [LinearOrder α]

/-- Concatenation closure of Lyndon words: if `r` and `s` are Lyndon words with `r < s`, then
`r ++ s` is a Lyndon word. -/
theorem isLyndon_append_of_lt {r s : List α} (hr : IsLyndon r) (hs : IsLyndon s) (hrs : r < s) :
    IsLyndon (r ++ s) := by
  have hws : r ++ s < s := by
    by_cases hpref : r <+: s
    · rcases hpref with ⟨t, rfl⟩
      have ht : t ≠ [] := fun h0 ↦ by simp [h0] at hrs
      have hst : r ++ t < t := hs.lt_suffix hr.ne_nil ht rfl
      rw [list_lt_iff_lex_lt] at hst ⊢
      exact Lex.append_left (· < ·) hst r
    · simpa only [append_nil] using append_lt_append_of_not_isPrefix hrs hpref s []
  have hne : r ++ s ≠ [] := fun h ↦ hr.ne_nil (append_eq_nil_iff.mp h).1
  refine isLyndon_iff_lt_suffix_append.mpr ⟨hne, fun u v hu hv huv ↦ ?_⟩
  have hlt_v : r ++ s < v := by
    by_cases hle : v.length ≤ s.length
    · have hlen_uv : u.length + v.length = r.length + s.length := by
        simpa [length_append] using (congrArg length huv).symm
      have hru : r.length ≤ u.length := by omega
      have hv_suf_s : v <:+ s := by
        have hdrop : (r ++ s).drop u.length = v := by
          rw [huv, drop_left]
        rw [drop_append, drop_eq_nil_of_le hru, nil_append] at hdrop
        exact hdrop ▸ drop_suffix _ _
      by_cases hvs : v = s
      · exact hvs ▸ hws
      · rcases hv_suf_s with ⟨s₁, hs₁⟩
        have hs₁_ne : s₁ ≠ [] := fun h0 ↦ hvs (by simpa [h0] using hs₁)
        exact lt_trans hws (hs.lt_suffix hs₁_ne hv hs₁.symm)
    · have hv_split : ∃ r₂, r₂ ≠ [] ∧ r₂ <:+ r ∧ v = r₂ ++ s := by
        have hv_suf : v <:+ r ++ s := huv ▸ suffix_append u v
        rcases hv_suf with ⟨u', hu'⟩
        have hu'_len : u'.length < r.length := by
          have := congrArg length hu'
          simp only [length_append] at this
          omega
        have hu'_pref : u' <+: r := by
          rcases append_eq_append_iff.mp hu' with ⟨t, ht₁, _⟩ | ⟨t, ht₁, _⟩
          · exact ⟨t, ht₁.symm⟩
          · have hlen := congrArg length ht₁
            simp only [length_append] at hlen
            omega
        rcases hu'_pref with ⟨r₂, hr₂⟩
        refine ⟨r₂, fun h0 ↦ ?_, ⟨u', hr₂⟩, ?_⟩
        · have := congrArg length hr₂
          simp only [h0, append_nil] at this
          omega
        · rw [← hr₂, append_assoc] at hu'
          exact append_cancel_left hu'
      rcases hv_split with ⟨r₂, hr₂_ne, ⟨r₁, hr₁⟩, rfl⟩
      have hr₁_ne : r₁ ≠ [] := fun h0 ↦ by
        rw [h0, nil_append] at hr₁
        have hlen := congrArg length huv
        rw [hr₁.symm] at hlen
        simp only [length_append] at hlen
        have := length_pos_of_ne_nil hu
        omega
      have hrr₂ : r < r₂ := hr.lt_suffix hr₁_ne hr₂_ne hr₁.symm
      have hnot_pref : ¬ r <+: r₂ := fun hp ↦
        Nat.not_le_of_lt (lt_of_le_of_lt hp.length_le (by
          have := congrArg length hr₁
          simp only [length_append] at this
          have := length_pos_of_ne_nil hr₁_ne
          omega)) le_rfl
      exact append_lt_append_of_not_isPrefix hrr₂ hnot_pref s s
  have hnot_pref_v : ¬ (r ++ s) <+: v := fun hp ↦ by
    have h1 := hp.length_le
    have h2 := congrArg length huv
    simp only [length_append] at h1 h2
    have := length_pos_of_ne_nil hu
    omega
  simpa only [append_nil] using append_lt_append_of_not_isPrefix hlt_v hnot_pref_v [] u

end Concatenation

section FactorizationPredicate

variable {α : Type*} [LinearOrder α]

/-- A list `L : List (List α)` is a **Chen–Fox–Lyndon factorization** of `w : List α` if every
member of `L` is a Lyndon word, adjacent factors in `L` are non-increasing (`(· ≥ ·)`), and
`L.flatten = w`. -/
def IsLyndonFactorization (w : List α) (L : List (List α)) : Prop :=
  (∀ l ∈ L, IsLyndon l) ∧ L.IsChain (· ≥ ·) ∧ L.flatten = w

/-- Definitional expansion of `List.IsLyndonFactorization`. -/
theorem isLyndonFactorization_def (w : List α) (L : List (List α)) :
    IsLyndonFactorization w L =
      ((∀ l ∈ L, IsLyndon l) ∧ L.IsChain (· ≥ ·) ∧ L.flatten = w) := by rfl

/-- Logical characterization of `List.IsLyndonFactorization`. -/
@[grind =]
theorem isLyndonFactorization_iff {w : List α} {L : List (List α)} :
    IsLyndonFactorization w L ↔
      (∀ l ∈ L, IsLyndon l) ∧ L.IsChain (· ≥ ·) ∧ L.flatten = w := by exact Iff.rfl

/-- Every factor in a Chen–Fox–Lyndon factorization is a Lyndon word. -/
theorem IsLyndonFactorization.isLyndon {w : List α} {L : List (List α)}
    (h : IsLyndonFactorization w L) {l : List α} (hl : l ∈ L) : IsLyndon l :=
  (isLyndonFactorization_iff.mp h).1 l hl

/-- The factor list of a Chen–Fox–Lyndon factorization is non-increasing. -/
theorem IsLyndonFactorization.isChain {w : List α} {L : List (List α)}
    (h : IsLyndonFactorization w L) : L.IsChain (· ≥ ·) :=
  (isLyndonFactorization_iff.mp h).2.1

/-- Flattening a Chen–Fox–Lyndon factorization recovers `w`. -/
theorem IsLyndonFactorization.flatten_eq {w : List α} {L : List (List α)}
    (h : IsLyndonFactorization w L) : L.flatten = w :=
  (isLyndonFactorization_iff.mp h).2.2

/-- Every factor in a Chen–Fox–Lyndon factorization is nonempty. -/
theorem IsLyndonFactorization.ne_nil {w : List α} {L : List (List α)}
    (h : IsLyndonFactorization w L) {l : List α} (hl : l ∈ L) : l ≠ [] :=
  (h.isLyndon hl).ne_nil

/-- The empty list `[]` is the Chen–Fox–Lyndon factorization of the empty word `[]`. -/
@[simp]
theorem isLyndonFactorization_nil : IsLyndonFactorization ([] : List α) [] :=
  isLyndonFactorization_iff.mpr ⟨fun _ h ↦ by simp at h, IsChain.nil, rfl⟩

/-- A singleton `[l]` is a Chen–Fox–Lyndon factorization of `l` iff `IsLyndon l`. -/
@[simp]
theorem isLyndonFactorization_singleton {l : List α} :
    IsLyndonFactorization l [l] ↔ IsLyndon l := by
  simp [isLyndonFactorization_iff]

/-- Any Lyndon word `w` has `[w]` as a Chen–Fox–Lyndon factorization. -/
theorem isLyndonFactorization_of_isLyndon {w : List α} (hw : IsLyndon w) :
    IsLyndonFactorization w [w] :=
  isLyndonFactorization_singleton.mpr hw

end FactorizationPredicate

section ExistenceAndUniqueness

variable {α : Type*} [LinearOrder α]

private lemma exists_merge_lt :
    ∀ L : List (List α), ¬ IsChain (· ≥ ·) L →
      ∃ L₁ a b L₂, L = L₁ ++ [a, b] ++ L₂ ∧ a < b
  | [], h => absurd IsChain.nil h
  | [_], h => absurd (IsChain.singleton _) h
  | a :: b :: t, h => by
    rw [isChain_cons_cons, not_and] at h
    by_cases hab : a ≥ b
    · obtain ⟨L₁, x, y, L₂, hEq, hxy⟩ := exists_merge_lt (b :: t) (h hab)
      refine ⟨a :: L₁, x, y, L₂, ?_, hxy⟩
      simp only [cons_append, hEq]
    · exact ⟨[], a, b, t, by simp, lt_of_not_ge hab⟩

private lemma exists_lyndonFactorization_of_all_lyndon :
    ∀ (n : ℕ) (L : List (List α)), L.length = n → (∀ l ∈ L, IsLyndon l) →
      ∃ L' : List (List α),
        (∀ l ∈ L', IsLyndon l) ∧ IsChain (· ≥ ·) L' ∧ L'.flatten = L.flatten := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen hly
    by_cases hch : IsChain (· ≥ ·) L
    · exact ⟨L, hly, hch, rfl⟩
    · obtain ⟨L₁, a, b, L₂, hEq, hab⟩ := exists_merge_lt L hch
      have ha : IsLyndon a := hly a (hEq ▸ by simp)
      have hb : IsLyndon b := hly b (hEq ▸ by simp)
      let L_next := L₁ ++ (a ++ b) :: L₂
      have hlen_next : L_next.length < n := by
        rw [← hlen, hEq]
        simp only [L_next, length_append, length_cons, length_nil]
        omega
      have hly_next : ∀ l ∈ L_next, IsLyndon l := by
        intro l hl
        simp only [L_next, mem_append, mem_cons] at hl
        rcases hl with hl | rfl | hl
        · exact hly l (hEq ▸ by simp [hl])
        · exact isLyndon_append_of_lt ha hb hab
        · exact hly l (hEq ▸ by simp [hl])
      obtain ⟨L', hL'1, hL'2, hL'3⟩ := ih L_next.length hlen_next L_next rfl hly_next
      refine ⟨L', hL'1, hL'2, ?_⟩
      rw [hL'3, hEq]
      simp [L_next, flatten_append, append_assoc]

/-- **Chen–Fox–Lyndon Factorization (Existence)**: every finite word `w : List α` over a linearly
ordered alphabet admits a non-increasing factorization into Lyndon words. -/
theorem exists_isLyndonFactorization (w : List α) :
    ∃ L : List (List α), IsLyndonFactorization w L := by
  let L₀ : List (List α) := w.map (fun a ↦ [a])
  have hly : ∀ l ∈ L₀, IsLyndon l := by
    intro l hl
    rcases mem_map.mp hl with ⟨a, _, rfl⟩
    exact isLyndon_singleton a
  obtain ⟨L', hL'1, hL'2, hL'3⟩ :=
    exists_lyndonFactorization_of_all_lyndon L₀.length L₀ rfl hly
  refine ⟨L', isLyndonFactorization_iff.mpr ⟨hL'1, hL'2, ?_⟩⟩
  rw [hL'3]
  clear hL'1 hL'2 hL'3 L' hly
  induction w with
  | nil => rfl
  | cons a t ih => simp [L₀, ih]

private lemma head_ge_of_isChain_ge :
    ∀ {x : List α} {L : List (List α)}, IsChain (· ≥ ·) (x :: L) → ∀ l ∈ L, l ≤ x
  | _, [], _, _, hl => by simp at hl
  | x, y :: t, hch, l, hl => by
    rw [isChain_cons_cons] at hch
    rcases mem_cons.mp hl with rfl | hlt
    · exact hch.1
    · exact le_trans (head_ge_of_isChain_ge hch.2 l hlt) hch.1

omit [LinearOrder α] in
private lemma nonempty_prefix_flatten_suffix {t : List α} (ht : t ≠ []) :
    ∀ {L : List (List α)}, (∀ l ∈ L, l ≠ []) → t <+: L.flatten →
      ∃ (pref q : List α) (l : List α), l ∈ L ∧ q ≠ [] ∧ q <+: l ∧ t = pref ++ q
  | [], _, hpref => by
    rw [flatten_nil, prefix_nil] at hpref
    exact absurd hpref ht
  | l :: L', hne, hpref => by
    rw [flatten_cons] at hpref
    rcases hpref with ⟨s, hs⟩
    by_cases hlt : t.length ≤ l.length
    · have ht_pref : t <+: l := by
        rcases append_eq_append_iff.mp hs with ⟨u, hu, _⟩ | ⟨u, hu, _⟩
        · exact ⟨u, hu.symm⟩
        · have hlen := congrArg length hu
          simp only [length_append] at hlen
          have hu0 : u = [] := length_eq_zero_iff.mp (by omega)
          rw [hu0, append_nil] at hu
          exact hu ▸ prefix_refl t
      exact ⟨[], t, l, mem_cons_self, ht, ht_pref, by simp⟩
    · have hlt' : l.length < t.length := Nat.lt_of_not_ge hlt
      rcases append_eq_append_iff.mp hs with ⟨u, hu, _⟩ | ⟨u, hu, hu'⟩
      · have hlen := congrArg length hu
        simp only [length_append] at hlen
        omega
      · have hu_ne : u ≠ [] := fun h0 ↦ by
          rw [h0, append_nil] at hu
          have := congrArg length hu
          omega
        have hu_pref : u <+: L'.flatten := ⟨s, hu'.symm⟩
        obtain ⟨pref, q, l₀, hl₀, hq_ne, hq_pref, hu_eq⟩ :=
          nonempty_prefix_flatten_suffix hu_ne (fun x hx ↦ hne x (mem_cons_of_mem l hx)) hu_pref
        refine ⟨l ++ pref, q, l₀, mem_cons_of_mem l hl₀, hq_ne, hq_pref, ?_⟩
        rw [hu, hu_eq, append_assoc]

/-- The first factor `l₁` of any Chen–Fox–Lyndon factorization `l₁ :: L'` of `w` is the longest
Lyndon prefix of `w`. -/
theorem IsLyndonFactorization.head_isLongestLyndonPrefix {w l₁ : List α} {L' : List (List α)}
    (h : IsLyndonFactorization w (l₁ :: L')) {p : List α} (hp_ly : IsLyndon p) (hp_pref : p <+: w) :
    p.length ≤ l₁.length := by
  by_contra hlt
  have hlt' : l₁.length < p.length := Nat.lt_of_not_ge hlt
  have hw : w = l₁ ++ L'.flatten := by rw [← h.flatten_eq, flatten_cons]
  have hp_split : ∃ t, t ≠ [] ∧ t <+: L'.flatten ∧ p = l₁ ++ t := by
    rcases hp_pref with ⟨s, hs⟩
    rw [hw] at hs
    rcases append_eq_append_iff.mp hs with ⟨u, hu, _⟩ | ⟨u, hu, hu'⟩
    · have := congrArg length hu; simp only [length_append] at this; omega
    · refine ⟨u, fun h0 ↦ ?_, ⟨s, hu'.symm⟩, hu⟩
      rw [h0, append_nil] at hu
      have := congrArg length hu
      omega
  rcases hp_split with ⟨t, ht_ne, ht_pref, rfl⟩
  obtain ⟨pref, q, l₀, hl₀, hq_ne, hq_pref, rfl⟩ :=
    nonempty_prefix_flatten_suffix ht_ne (fun l hl ↦ h.ne_nil (mem_cons_of_mem l₁ hl)) ht_pref
  have hp_lt_q : l₁ ++ (pref ++ q) < q :=
    hp_ly.lt_suffix (fun h0 ↦ (h.ne_nil mem_cons_self) (append_eq_nil_iff.mp h0).1) hq_ne
      (append_assoc l₁ pref q).symm
  have hq_le_l₀ : q ≤ l₀ := le_of_isPrefix_aux hq_pref
  have hl₀_le_l₁ : l₀ ≤ l₁ := head_ge_of_isChain_ge h.isChain l₀ hl₀
  have hl₁_lt_p : l₁ < l₁ ++ (pref ++ q) := by
    rw [list_lt_iff_lex_lt]
    have hne : pref ++ q ≠ [] := fun h0 ↦ hq_ne (append_eq_nil_iff.mp h0).2
    rcases exists_cons_of_ne_nil hne with ⟨a, z, haz⟩
    rw [haz]
    simpa using Lex.append_left (· < ·) (Lex.nil : List.Lex (· < ·) [] (a :: z)) l₁
  exact lt_irrefl _ (lt_trans (lt_of_lt_of_le hp_lt_q (le_trans hq_le_l₀ hl₀_le_l₁)) hl₁_lt_p)

private lemma isLyndonFactorization_unique_aux :
    ∀ (n : ℕ) {w : List α} {L₁ L₂ : List (List α)}, w.length = n →
      IsLyndonFactorization w L₁ → IsLyndonFactorization w L₂ → L₁ = L₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w L₁ L₂ hlen h₁ h₂
    rcases L₁ with _ | ⟨a, T₁⟩ <;> rcases L₂ with _ | ⟨b, T₂⟩
    · rfl
    · have hflat₁ := h₁.flatten_eq
      have hflat₂ := h₂.flatten_eq
      simp only [flatten_nil] at hflat₁
      rw [← hflat₁, flatten_cons] at hflat₂
      exact absurd (append_eq_nil_iff.mp hflat₂).1 (h₂.ne_nil mem_cons_self)
    · have hflat₁ := h₁.flatten_eq
      have hflat₂ := h₂.flatten_eq
      simp only [flatten_nil] at hflat₂
      rw [← hflat₂, flatten_cons] at hflat₁
      exact absurd (append_eq_nil_iff.mp hflat₁).1 (h₁.ne_nil mem_cons_self)
    · have ha_pref : a <+: w := ⟨T₁.flatten, by rw [← h₁.flatten_eq, flatten_cons]⟩
      have hb_pref : b <+: w := ⟨T₂.flatten, by rw [← h₂.flatten_eq, flatten_cons]⟩
      have hle1 : a.length ≤ b.length :=
        h₂.head_isLongestLyndonPrefix (h₁.isLyndon mem_cons_self) ha_pref
      have hle2 : b.length ≤ a.length :=
        h₁.head_isLongestLyndonPrefix (h₂.isLyndon mem_cons_self) hb_pref
      have hlen_eq : a.length = b.length := Nat.le_antisymm hle1 hle2
      have hflat : a ++ T₁.flatten = b ++ T₂.flatten := by
        simpa [flatten_cons] using h₁.flatten_eq.trans h₂.flatten_eq.symm
      have ha_eq_b : a = b := by
        have htake1 := congrArg (List.take a.length) hflat
        rw [take_left, hlen_eq, take_left] at htake1
        exact htake1
      subst ha_eq_b
      have hT_eq : T₁.flatten = T₂.flatten := append_cancel_left hflat
      have hT_len : T₁.flatten.length < n := by
        have hlenw := congrArg length h₁.flatten_eq
        rw [flatten_cons, length_append] at hlenw
        have := length_pos_of_ne_nil (h₁.ne_nil mem_cons_self)
        omega
      have hT₁ : IsLyndonFactorization T₁.flatten T₁ :=
        isLyndonFactorization_iff.mpr
          ⟨fun l hl ↦ h₁.isLyndon (mem_cons_of_mem _ hl),
            (isChain_cons.mp h₁.isChain).2, rfl⟩
      have hT₂ : IsLyndonFactorization T₁.flatten T₂ :=
        isLyndonFactorization_iff.mpr
          ⟨fun l hl ↦ h₂.isLyndon (mem_cons_of_mem _ hl),
            (isChain_cons.mp h₂.isChain).2, hT_eq.symm⟩
      exact congrArg (a :: ·) (ih T₁.flatten.length hT_len rfl hT₁ hT₂)

/-- **Chen–Fox–Lyndon Factorization (Uniqueness)**: any two non-increasing Lyndon factorizations of
the same word `w : List α` are identical. -/
theorem isLyndonFactorization_unique {w : List α} {L₁ L₂ : List (List α)}
    (h₁ : IsLyndonFactorization w L₁) (h₂ : IsLyndonFactorization w L₂) : L₁ = L₂ :=
  isLyndonFactorization_unique_aux w.length rfl h₁ h₂

/-- **Chen–Fox–Lyndon Factorization (Existence and Uniqueness)**: every finite word `w : List α`
over a linearly ordered alphabet admits a unique Chen–Fox–Lyndon factorization. -/
theorem existsUnique_isLyndonFactorization (w : List α) :
    ∃! L : List (List α), IsLyndonFactorization w L :=
  let ⟨L, hL⟩ := exists_isLyndonFactorization w
  ⟨L, hL, fun _ h' ↦ isLyndonFactorization_unique h' hL⟩

/-- The canonical Chen–Fox–Lyndon factorization of a word `w : List α` over a linearly ordered
alphabet. -/
noncomputable def lyndonFactorization (w : List α) : List (List α) :=
  (exists_isLyndonFactorization w).choose

/-- `List.lyndonFactorization w` is a valid Chen–Fox–Lyndon factorization of `w`. -/
theorem isLyndonFactorization_lyndonFactorization (w : List α) :
    IsLyndonFactorization w (lyndonFactorization w) :=
  (exists_isLyndonFactorization w).choose_spec

/-- Uniqueness characterization of `List.lyndonFactorization`: `L = lyndonFactorization w` iff
`IsLyndonFactorization w L`. -/
theorem lyndonFactorization_eq_iff {w : List α} {L : List (List α)} :
    L = lyndonFactorization w ↔ IsLyndonFactorization w L :=
  ⟨fun h ↦ h ▸ isLyndonFactorization_lyndonFactorization w,
    fun h ↦ isLyndonFactorization_unique h (isLyndonFactorization_lyndonFactorization w)⟩

/-- The Chen–Fox–Lyndon factorization of the empty word is `[]`. -/
@[simp]
theorem lyndonFactorization_nil : lyndonFactorization ([] : List α) = [] :=
  (lyndonFactorization_eq_iff.mpr isLyndonFactorization_nil).symm

/-- The Chen–Fox–Lyndon factorization of a Lyndon word `w` is `[w]`. -/
theorem lyndonFactorization_of_isLyndon {w : List α} (hw : IsLyndon w) :
    lyndonFactorization w = [w] :=
  (lyndonFactorization_eq_iff.mpr (isLyndonFactorization_of_isLyndon hw)).symm

end ExistenceAndUniqueness

section StandardFactorization

variable {α : Type*} [LinearOrder α]

/-- **Longest proper Lyndon suffix splitting**: if `w = r ++ s` is a Lyndon word with `r ≠ []`,
`s` Lyndon, and `s` of maximal length among proper Lyndon suffixes of `w`, then `r` is Lyndon and
`r < w ∧ w < s` (in particular `r < s`). -/
theorem isLyndon_split_longest_suffix {w r s : List α} (hw : IsLyndon w) (hr : r ≠ [])
    (hs : IsLyndon s) (hrs : w = r ++ s)
    (hmax : ∀ r' s' : List α, r' ≠ [] → IsLyndon s' → w = r' ++ s' → s'.length ≤ s.length) :
    IsLyndon r ∧ r < w ∧ w < s := by
  have hlt : r < w ∧ w < s := by
    simpa [hrs] using (hrs ▸ hw).append_lt_right_of_lt hr hs.ne_nil
  refine ⟨?_, hlt.1, hlt.2⟩
  obtain ⟨L, hL⟩ := exists_isLyndonFactorization r
  have hL_ne : L ≠ [] := fun h0 ↦ hr (by simpa [h0] using hL.flatten_eq.symm)
  rcases exists_cons_of_ne_nil hL_ne with ⟨l₁, L_tail, hL_cons⟩
  by_cases hlen : L.length = 1
  · obtain ⟨r₀, hL_sing⟩ := length_eq_one_iff.mp hlen
    have hr₀ : r₀ = r := by simpa [hL_sing] using hL.flatten_eq
    exact hr₀ ▸ hL.isLyndon (hL_sing ▸ mem_cons_self)
  · exfalso
    have hL_ge2 : 2 ≤ L.length := by have := length_pos_of_ne_nil hL_ne; omega
    obtain ⟨L_init, l_last, hL_eq⟩ : ∃ L_init l_last, L = L_init ++ [l_last] :=
      ⟨L.dropLast, L.getLast hL_ne, (dropLast_append_getLast hL_ne).symm⟩
    have hl_last_ly : IsLyndon l_last := hL.isLyndon (hL_eq ▸ by simp)
    have hL_init_ne : L_init ≠ [] := fun h0 ↦ by
      have := congrArg length hL_eq
      simp [h0] at this
      omega
    have hr_eq : r = L_init.flatten ++ l_last := by
      rw [← hL.flatten_eq, hL_eq, flatten_append, flatten_singleton]
    by_cases hl_lt : l_last < s
    · have hls_ly : IsLyndon (l_last ++ s) := isLyndon_append_of_lt hl_last_ly hs hl_lt
      have hinit_ne : L_init.flatten ≠ [] := by
        rcases exists_cons_of_ne_nil hL_init_ne with ⟨x, xs, hx⟩
        have hx_in_L : x ∈ L := hL_eq ▸ mem_append_left _ (hx ▸ mem_cons_self)
        rw [hx, flatten_cons]
        exact fun h0 ↦ hL.ne_nil hx_in_L (append_eq_nil_iff.mp h0).1
      have hle := hmax L_init.flatten (l_last ++ s) hinit_ne hls_ly
        (by rw [hrs, hr_eq, append_assoc])
      simp only [length_append] at hle
      have := length_pos_of_ne_nil hl_last_ly.ne_nil
      omega
    · have hsl : s ≤ l_last := le_of_not_gt hl_lt
      have hl₁_ly : IsLyndon l₁ := hL.isLyndon (hL_cons ▸ mem_cons_self)
      have hl_last_le_l₁ : l_last ≤ l₁ := by
        by_cases heq : l_last = l₁
        · exact heq ▸ le_rfl
        · have hmem : l_last ∈ L_tail := by
            have hmemL : l_last ∈ L := hL_eq ▸ by simp
            rw [hL_cons, mem_cons] at hmemL
            exact hmemL.resolve_left heq
          exact head_ge_of_isChain_ge (hL_cons ▸ hL.isChain) l_last hmem
      have hs_le_l₁ : s ≤ l₁ := le_trans hsl hl_last_le_l₁
      have hw_eq : w = l₁ ++ (L_tail.flatten ++ s) := by
        rw [hrs, ← hL.flatten_eq, hL_cons, flatten_cons, append_assoc]
      have ht_ne : L_tail.flatten ++ s ≠ [] := fun h0 ↦ hs.ne_nil (append_eq_nil_iff.mp h0).2
      rcases eq_or_lt_of_le hs_le_l₁ with rfl | hs_lt_l₁
      · exact (isBifixFree_iff.mp hw.isBifixFree) s
          ⟨hs.ne_nil, by
            have := congrArg length hw_eq
            have := length_pos_of_ne_nil ht_ne
            simp only [length_append] at *; omega,
          ⟨L_tail.flatten ++ s, hw_eq.symm⟩, ⟨r, hrs.symm⟩⟩
      · have hnot_pref : ¬ s <+: l₁ := fun hp ↦
          (isBifixFree_iff.mp hw.isBifixFree) s
            ⟨hs.ne_nil, by
              have := congrArg length hw_eq
              have := length_pos_of_ne_nil ht_ne
              have := hp.length_le
              simp only [length_append] at *; omega,
            hp.trans ⟨L_tail.flatten ++ s, hw_eq.symm⟩, ⟨r, hrs.symm⟩⟩
        have hs_lt_w : s < w := by
          rw [hw_eq]
          simpa only [append_nil] using
            append_lt_append_of_not_isPrefix hs_lt_l₁ hnot_pref [] (L_tail.flatten ++ s)
        exact lt_asymm hlt.2 hs_lt_w

/-- **Standard factorization characterization**: a word `w : List α` is a Lyndon word if and only
if it has length `1` or splits as `w = r ++ s` for two Lyndon words `r, s` with `r < s`. -/
theorem isLyndon_iff_singleton_or_exists_append_lt {w : List α} :
    IsLyndon w ↔ w.length = 1 ∨ ∃ r s : List α, IsLyndon r ∧ IsLyndon s ∧ r < s ∧ w = r ++ s := by
  constructor
  · intro hw
    rcases Nat.lt_trichotomy w.length 1 with h0 | h1 | h2
    · exact absurd (length_eq_zero_iff.mp (by omega)) hw.ne_nil
    · exact Or.inl h1
    · right
      let S : Finset (List α) :=
        w.tails.toFinset.filter (fun s ↦ s ≠ w ∧ IsLyndon s)
      have hlast_mem : [w.getLast hw.ne_nil] ∈ S := by
        rw [Finset.mem_filter, mem_toFinset, mem_tails]
        refine ⟨⟨w.dropLast, by simpa using dropLast_append_getLast hw.ne_nil⟩, ?_,
          isLyndon_singleton _⟩
        intro h
        have := congrArg length h
        simp only [length_singleton] at this
        omega
      obtain ⟨s, hsS, hs_max⟩ := S.exists_max_image length ⟨_, hlast_mem⟩
      rw [Finset.mem_filter, mem_toFinset, mem_tails] at hsS
      rcases hsS with ⟨⟨r, hr⟩, hs_ne, hs_ly⟩
      have hr_ne : r ≠ [] := fun h0 ↦ hs_ne (by simpa [h0] using hr)
      have hmax : ∀ r' s' : List α,
          r' ≠ [] → IsLyndon s' → w = r' ++ s' → s'.length ≤ s.length := by
        intro r' s' hr' hs' hw'
        apply hs_max s'
        rw [Finset.mem_filter, mem_toFinset, mem_tails]
        refine ⟨⟨r', hw'.symm⟩, fun h0 ↦ hr' ?_, hs'⟩
        have hlen := congrArg length hw'
        rw [h0, length_append] at hlen
        exact length_eq_zero_iff.mp (by omega)
      obtain ⟨hr_ly, hr_lt_w, hw_lt_s⟩ :=
        isLyndon_split_longest_suffix hw hr_ne hs_ly hr.symm hmax
      exact ⟨r, s, hr_ly, hs_ly, lt_trans hr_lt_w hw_lt_s, hr.symm⟩
  · rintro (h1 | ⟨r, s, hr, hs, hrs, rfl⟩)
    · obtain ⟨a, rfl⟩ := length_eq_one_iff.mp h1
      exact isLyndon_singleton a
    · exact isLyndon_append_of_lt hr hs hrs

end StandardFactorization

section Witnesses

/-- Concrete Chen–Fox–Lyndon factorization witness: the binary word `011001` factors into
`[011, 001]` with `011 ≥ 001`. -/
theorem lyndonFactorization_witness_011001 :
    lyndonFactorization [false, true, true, false, false, true] =
      [[false, true, true], [false, false, true]] := by
  symm
  rw [lyndonFactorization_eq_iff, isLyndonFactorization_iff]
  refine ⟨?_, ?_, rfl⟩
  · intro l hl
    simp only [mem_cons, not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> decide
  · decide

/-- Negative factorization witness: `[001, 011]` is not a Chen–Fox–Lyndon factorization of
`001011` because `001 < 011` violates the non-increasing chain condition. -/
theorem not_isLyndonFactorization_increasing_witness :
    ¬ IsLyndonFactorization [false, false, true, false, true, true]
        [[false, false, true], [false, true, true]] := by
  rw [isLyndonFactorization_iff]
  rintro ⟨_, hch, _⟩
  exact absurd hch (by decide)

end Witnesses

end List
