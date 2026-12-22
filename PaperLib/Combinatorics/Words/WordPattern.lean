module

public import PaperLib.Combinatorics.PermutationPattern.Defs
public import PaperLib.Combinatorics.Words.Standardization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Order-Isomorphic Words, Cayley Standardization, Pattern Containment, Repeats, and Block Sums

This module develops foundational word-pattern combinatorics on finite words (`List α`), reusing
`IsOrderIsomorphic` from `PaperLib.Combinatorics.PermutationPattern.Defs` and
`List.letterPositions` / `List.extractSubword` from Standardization:

1. **Order-isomorphism on lists and Cayley standardization**:
   - `List.IsWordOrderIso u v` states that `u : List α` and `v : List β` have equal lengths and
     order-isomorphic letter sequences (`IsOrderIsomorphic`), with equivalence properties,
     equality/non-strict-order characterizations, reversal invariance, and invariance under
     strictly monotone alphabet maps.
   - `List.cayleyStandardize w` replaces each letter `x` of `w` by the number of strictly smaller
     distinct letters occurring in `w`, giving a canonical Cayley permutation (packed word)
     characterizing order-isomorphism (`cayleyStandardize_eq_iff_isWordOrderIso`), satisfying
     idempotence, reversal and strictly monotone invariance, and exact alphabet image
     `Finset.range w.toFinset.card`.
   - `List.IsCayleyPerm π` characterizes words in `List ℕ` fixed by `cayleyStandardize`, equivalent
     to `π.toFinset = Finset.range π.toFinset.card`.
2. **Scattered word-pattern containment and avoidance**:
   - `List.ContainsPattern w π` asserts the existence of a strictly increasing index embedding
     `e : Fin π.length ↪o Fin w.length` with `IsOrderIsomorphic (fun i ↦ w.get (e i)) π.get`,
     and `List.AvoidsPattern w π` is its negation.
   - Equivalent sublist and Cayley-standardization characterizations, sublist monotonicity,
     transitivity, invariance under order-isomorphism, reversal, and strictly monotone maps,
     plus exact characterizations for constant (`List.replicate m a`), strictly increasing
     (`List.range m`), and strictly decreasing (`(List.range m).reverse`) patterns.
3. **Word repeats and pigeonhole bounds**:
   - `List.repeatPositions w` and `List.repeatCount w` count positions whose letter already
     occurred strictly earlier, satisfying `w.repeatCount + w.toFinset.card = w.length`,
     `w.repeatCount = ∑ x ∈ w.toFinset, (w.count x - 1)`, disjoint-concatenation additivity,
     injective-map invariance, and pigeonhole lower bounds on the number of repeated letters.
4. **Word maxima, direct sums, skew sums, and iterated powers on `List ℕ`**:
   - `List.wordMax`, `List.wordDirectSum`, `List.wordSkewSum`, `List.wordDirectSumPow`, and
     `List.wordSkewSumPow`, establishing associativity, additive maxima, strict block separation
     for positive words, repeat-count additivity, exact letter-multiplicity formulas, explicit
     Euclidean block-indexing formulas, and concrete benchmark computations.

## Main declarations

- `List.IsWordOrderIso`, `List.IsWordOrderIso.refl`, `List.IsWordOrderIso.symm`,
  `List.IsWordOrderIso.trans`, `List.IsWordOrderIso.reverse`,
  `List.IsWordOrderIso.map_strictMono`: order-isomorphism on finite words.
- `List.cayleyStandardize`, `List.isWordOrderIso_cayleyStandardize`,
  `List.cayleyStandardize_eq_iff_isWordOrderIso`, `List.cayleyStandardize_idempotent`,
  `List.toFinset_cayleyStandardize`, `List.IsCayleyPerm`,
  `List.isCayleyPerm_iff_toFinset_eq_range`: Cayley standardization and Cayley permutations.
- `List.ContainsPattern`, `List.AvoidsPattern`,
  `List.containsPattern_iff_exists_sublist_isWordOrderIso`,
  `List.containsPattern_iff_exists_sublist_cayleyStandardize`, `List.ContainsPattern.trans`,
  `List.containsPattern_reverse_iff`, `List.containsPattern_map_strictMono_iff`,
  `List.containsPattern_replicate_iff`, `List.containsPattern_range_iff`,
  `List.containsPattern_range_reverse_iff`: scattered word-pattern containment and avoidance.
- `List.repeatPositions`, `List.repeatCount`, `List.repeatCount_add_card_toFinset`,
  `List.repeatCount_eq_sum_count_sub_one`, `List.repeatCount_append_of_disjoint`,
  `List.repeatCount_le_mul_card_repeatedValues`,
  `List.card_repeatedValues_ge_of_repeatCount_ge`: word repeat counts and pigeonhole bounds.
- `List.wordMax`, `List.wordDirectSum`, `List.wordSkewSum`, `List.wordDirectSumPow`,
  `List.wordSkewSumPow`, `List.wordDirectSum_assoc`, `List.wordSkewSum_assoc`,
  `List.repeatCount_wordDirectSumPow_of_pos`, `List.repeatCount_wordSkewSumPow_of_pos`,
  `List.get_wordDirectSumPow`, `List.get_wordSkewSumPow`: block sums, iterated powers, and
  block-indexing formulas.

## References

* Kyle Celano, Abigail Ollson, Niraj Velankar, Jun Yan, *An Erdős--Szekeres type result for
  words with repeats*, arXiv:2510.23573 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### 1. Order-Isomorphism on Lists and Cayley Standardization -/

section WordOrderIso

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- Two finite words `u : List α` and `v : List β` are order-isomorphic when they have equal
lengths and identical pairwise strict-order comparisons. -/
def IsWordOrderIso (u : List α) (v : List β) : Prop :=
  ∃ h : u.length = v.length, IsOrderIsomorphic u.get (fun i ↦ v.get (i.cast h))

theorem isWordOrderIso_def (u : List α) (v : List β) :
    IsWordOrderIso u v ↔
      ∃ h : u.length = v.length, IsOrderIsomorphic u.get (fun i ↦ v.get (i.cast h)) := Iff.rfl

theorem isWordOrderIso_iff {u : List α} {v : List β} :
    IsWordOrderIso u v ↔
      ∃ h : u.length = v.length, ∀ i j : Fin u.length,
        u.get i < u.get j ↔ v.get (i.cast h) < v.get (j.cast h) := Iff.rfl

namespace IsWordOrderIso

/-- Order-isomorphism of finite words is reflexive. -/
@[refl] theorem refl (u : List α) : IsWordOrderIso u u :=
  ⟨rfl, IsOrderIsomorphic.refl u.get⟩

/-- Order-isomorphism of finite words is symmetric. -/
@[symm] theorem symm {u : List α} {v : List β} (h : IsWordOrderIso u v) :
    IsWordOrderIso v u := by
  rcases h with ⟨hlen, hiso⟩
  refine ⟨hlen.symm, fun i j ↦ ?_⟩
  simpa using (hiso (i.cast hlen.symm) (j.cast hlen.symm)).symm

/-- Order-isomorphism of finite words is transitive. -/
@[trans] theorem trans {u : List α} {v : List β} {w : List γ}
    (huv : IsWordOrderIso u v) (hvw : IsWordOrderIso v w) : IsWordOrderIso u w := by
  rcases huv with ⟨h1, hiso1⟩
  rcases hvw with ⟨h2, hiso2⟩
  refine ⟨h1.trans h2, fun i j ↦ (hiso1 i j).trans (by simpa using hiso2 (i.cast h1) (j.cast h1))⟩

/-- Order-isomorphic words have equal length. -/
theorem length_eq {u : List α} {v : List β} (h : IsWordOrderIso u v) : u.length = v.length := h.1

/-- Strict-order comparison equivalence for order-isomorphic words. -/
theorem lt_iff {u : List α} {v : List β} (h : IsWordOrderIso u v) (i j : Fin u.length) :
    u.get i < u.get j ↔ v.get (i.cast h.length_eq) < v.get (j.cast h.length_eq) := h.2 i j

/-- Equality comparison equivalence for order-isomorphic words. -/
theorem eq_iff {u : List α} {v : List β} (h : IsWordOrderIso u v) (i j : Fin u.length) :
    u.get i = u.get j ↔ v.get (i.cast h.length_eq) = v.get (j.cast h.length_eq) := by
  have h1 := h.lt_iff i j
  have h2 := h.lt_iff j i
  constructor <;> intro heq
  · rcases lt_trichotomy (v.get (i.cast h.length_eq)) (v.get (j.cast h.length_eq)) with hl | he | hg
    · exact absurd (h1.mpr hl) (heq ▸ lt_irrefl _)
    · exact he
    · exact absurd (h2.mpr hg) (heq ▸ lt_irrefl _)
  · rcases lt_trichotomy (u.get i) (u.get j) with hl | he | hg
    · exact absurd (h1.mp hl) (heq ▸ lt_irrefl _)
    · exact he
    · exact absurd (h2.mp hg) (heq ▸ lt_irrefl _)

/-- Non-strict order comparison equivalence for order-isomorphic words. -/
theorem le_iff {u : List α} {v : List β} (h : IsWordOrderIso u v) (i j : Fin u.length) :
    u.get i ≤ u.get j ↔ v.get (i.cast h.length_eq) ≤ v.get (j.cast h.length_eq) := by
  rw [← not_lt, ← not_lt, h.lt_iff j i]

/-- Reversal preserves word order-isomorphism. -/
theorem reverse {u : List α} {v : List β} (h : IsWordOrderIso u v) :
    IsWordOrderIso u.reverse v.reverse := by
  have hlen : u.reverse.length = v.reverse.length := by simp [h.length_eq]
  refine ⟨hlen, fun i j ↦ ?_⟩
  have hu_get : ∀ k : Fin u.reverse.length,
      u.reverse.get k = u.get ((k.cast u.length_reverse).rev) := fun k ↦ by
    simp only [get_eq_getElem, getElem_reverse, Fin.val_rev, Fin.val_cast]
    congr 1; omega
  have hv_get : ∀ k : Fin v.reverse.length,
      v.reverse.get k = v.get ((k.cast v.length_reverse).rev) := fun k ↦ by
    simp only [get_eq_getElem, getElem_reverse, Fin.val_rev, Fin.val_cast]
    congr 1; omega
  change u.reverse.get i < u.reverse.get j ↔
    v.reverse.get (i.cast hlen) < v.reverse.get (j.cast hlen)
  rw [hu_get i, hu_get j, hv_get (i.cast hlen), hv_get (j.cast hlen)]
  have hcast : ∀ k : Fin u.reverse.length,
      ((k.cast hlen).cast v.length_reverse).rev = (k.cast u.length_reverse).rev.cast h.length_eq :=
    fun k ↦ Fin.ext (by simp [Fin.val_rev, h.length_eq])
  rw [hcast i, hcast j]
  exact h.lt_iff _ _

/-- Applying a strictly monotone map yields an order-isomorphic word. -/
theorem map_strictMono {f : α → β} (hf : StrictMono f) (u : List α) :
    IsWordOrderIso u (u.map f) := by
  refine ⟨(u.length_map f).symm, fun i j ↦ ?_⟩
  simp [hf.lt_iff_lt]

/-- Constructor for `IsWordOrderIso` from a length equality and strict-order equivalence. -/
theorem of_length_eq {u : List α} {v : List β} (h : u.length = v.length)
    (hiso : ∀ i j : Fin u.length, u.get i < u.get j ↔ v.get (i.cast h) < v.get (j.cast h)) :
    IsWordOrderIso u v := ⟨h, hiso⟩

end IsWordOrderIso

@[simp, grind =]
theorem isWordOrderIso_nil_iff {u : List α} : IsWordOrderIso u ([] : List β) ↔ u = [] := by
  constructor
  · intro h; exact List.eq_nil_of_length_eq_zero h.length_eq
  · rintro rfl; exact ⟨rfl, fun i ↦ Fin.elim0 i⟩

/-- Cayley standardization (packed word) of `w : List α`, replacing each letter `x` by the number
of strictly smaller distinct letters occurring in `w`. -/
def cayleyStandardize (w : List α) : List ℕ :=
  w.map fun x ↦ (w.toFinset.filter (· < x)).card

theorem cayleyStandardize_def (w : List α) :
    w.cayleyStandardize = w.map fun x ↦ (w.toFinset.filter (· < x)).card := rfl

@[simp, grind =]
theorem length_cayleyStandardize (w : List α) : w.cayleyStandardize.length = w.length := by
  simp [cayleyStandardize]

@[simp, grind =]
theorem getElem_cayleyStandardize (w : List α) (i : ℕ) (hi : i < w.cayleyStandardize.length) :
    w.cayleyStandardize[i] =
      (w.toFinset.filter (· < w[i]'(w.length_cayleyStandardize ▸ hi))).card := by
  simp only [cayleyStandardize, List.getElem_map]

/-- Indexing `w.cayleyStandardize` via `List.get`. -/
@[grind =]
theorem get_cayleyStandardize (w : List α) (i : Fin w.cayleyStandardize.length) :
    w.cayleyStandardize.get i =
      (w.toFinset.filter (· < w.get (i.cast w.length_cayleyStandardize))).card := by
  simp only [get_eq_getElem, getElem_cayleyStandardize, Fin.val_cast]

private theorem card_filter_lt_lt_iff {w : List α} {x y : α} (hx : x ∈ w) (hy : y ∈ w) :
    (w.toFinset.filter (· < x)).card < (w.toFinset.filter (· < y)).card ↔ x < y := by
  have himp : ∀ a b : α, a ∈ w → a < b →
      (w.toFinset.filter (· < a)).card < (w.toFinset.filter (· < b)).card := fun a b ha hab ↦ by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hab⟩
    · have hmem : a ∈ w.toFinset.filter (· < a) :=
        heq ▸ Finset.mem_filter.mpr ⟨mem_toFinset.mpr ha, hab⟩
      exact lt_irrefl a (Finset.mem_filter.mp hmem).2
  refine ⟨fun hlt ↦ ?_, himp x y hx⟩
  rcases lt_trichotomy x y with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (himp y x hy h) (asymm hlt)

/-- Every word `w : List α` is order-isomorphic to its Cayley standardization. -/
theorem isWordOrderIso_cayleyStandardize (w : List α) :
    IsWordOrderIso w w.cayleyStandardize := by
  refine ⟨w.length_cayleyStandardize.symm, fun i j ↦ ?_⟩
  simp only [get_cayleyStandardize]
  exact (card_filter_lt_lt_iff (w.get_mem i) (w.get_mem j)).symm

/-- Two finite words have equal Cayley standardizations if and only if they are order-isomorphic. -/
theorem cayleyStandardize_eq_iff_isWordOrderIso {u : List α} {v : List β} :
    u.cayleyStandardize = v.cayleyStandardize ↔ IsWordOrderIso u v := by
  constructor
  · intro heq
    have h1 := u.isWordOrderIso_cayleyStandardize
    have h2 := v.isWordOrderIso_cayleyStandardize
    rw [heq] at h1
    exact h1.trans h2.symm
  · intro hiso
    refine List.ext_get (by simp [hiso.length_eq]) fun i h1 h2 ↦ ?_
    have hi : i < u.length := by simpa using h1
    let idx : Fin u.length := ⟨i, hi⟩
    have hlhs : u.cayleyStandardize.get ⟨i, h1⟩ = (u.toFinset.filter (· < u.get idx)).card := by
      rw [get_cayleyStandardize]
      rfl
    have hrhs : v.cayleyStandardize.get ⟨i, h2⟩ =
        (v.toFinset.filter (· < v.get (idx.cast hiso.length_eq))).card := by
      rw [get_cayleyStandardize]
      rfl
    change u.cayleyStandardize.get ⟨i, h1⟩ = v.cayleyStandardize.get ⟨i, h2⟩
    rw [hlhs, hrhs]
    refine Finset.card_bij (fun x hx ↦
      v.get ((List.mem_iff_get.mp (mem_toFinset.mp (Finset.mem_filter.mp hx).1)).choose.cast
        hiso.length_eq))
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun y hy ↦ ?_)
    · have hxmem := mem_toFinset.mp (Finset.mem_filter.mp hx).1
      have hxlt := (Finset.mem_filter.mp hx).2
      let k := (List.mem_iff_get.mp hxmem).choose
      have hk : u.get k = x := (List.mem_iff_get.mp hxmem).choose_spec
      refine Finset.mem_filter.mpr ⟨mem_toFinset.mpr (v.get_mem _), ?_⟩
      exact (hiso.lt_iff k idx).mp (hk.symm ▸ hxlt)
    · have hx₁mem := mem_toFinset.mp (Finset.mem_filter.mp hx₁).1
      have hx₂mem := mem_toFinset.mp (Finset.mem_filter.mp hx₂).1
      let k₁ := (List.mem_iff_get.mp hx₁mem).choose
      let k₂ := (List.mem_iff_get.mp hx₂mem).choose
      have hk₁ : u.get k₁ = x₁ := (List.mem_iff_get.mp hx₁mem).choose_spec
      have hk₂ : u.get k₂ = x₂ := (List.mem_iff_get.mp hx₂mem).choose_spec
      rw [← hk₁, ← hk₂]
      exact (hiso.eq_iff k₁ k₂).mpr heq
    · have hymem := mem_toFinset.mp (Finset.mem_filter.mp hy).1
      have hylt := (Finset.mem_filter.mp hy).2
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hymem
      let j' : Fin u.length := j.cast hiso.length_eq.symm
      have hj' : v.get (j'.cast hiso.length_eq) = y := by simpa [j'] using hj
      have hj'_filt : u.get j' ∈ u.toFinset.filter (· < u.get idx) :=
        Finset.mem_filter.mpr ⟨mem_toFinset.mpr (u.get_mem j'),
          (hiso.lt_iff j' idx).mpr (hj'.symm ▸ hylt)⟩
      refine ⟨u.get j', hj'_filt, ?_⟩
      have hmem := mem_toFinset.mp (Finset.mem_filter.mp hj'_filt).1
      let k := (List.mem_iff_get.mp hmem).choose
      have hk : u.get k = u.get j' := (List.mem_iff_get.mp hmem).choose_spec
      exact ((hiso.eq_iff k j').mp hk).trans hj'

/-- Cayley standardization is idempotent. -/
@[simp, grind =]
theorem cayleyStandardize_idempotent (w : List α) :
    w.cayleyStandardize.cayleyStandardize = w.cayleyStandardize :=
  cayleyStandardize_eq_iff_isWordOrderIso.mpr w.isWordOrderIso_cayleyStandardize.symm

/-- Cayley standardization commutes with list reversal. -/
@[simp, grind =]
theorem cayleyStandardize_reverse (w : List α) :
    w.reverse.cayleyStandardize = w.cayleyStandardize.reverse := by
  simp only [cayleyStandardize, toFinset_reverse, map_reverse]

/-- Cayley standardization is invariant under strictly monotone alphabet maps. -/
@[simp, grind =]
theorem cayleyStandardize_map_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    (w.map f).cayleyStandardize = w.cayleyStandardize :=
  cayleyStandardize_eq_iff_isWordOrderIso.mpr (IsWordOrderIso.map_strictMono hf w).symm

/-- Every letter of `w.cayleyStandardize` is strictly smaller than `w.toFinset.card`. -/
theorem mem_cayleyStandardize_lt_card_toFinset {w : List α} {k : ℕ}
    (hk : k ∈ w.cayleyStandardize) : k < w.toFinset.card := by
  simp only [cayleyStandardize, mem_map] at hk
  rcases hk with ⟨x, hx, rfl⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
  have hx_mem : x ∈ w.toFinset := mem_toFinset.mpr hx
  have hmem : x ∈ w.toFinset.filter (· < x) := heq.symm ▸ hx_mem
  exact lt_irrefl x (Finset.mem_filter.mp hmem).2

/-- The alphabet of `w.cayleyStandardize` is `Finset.range w.toFinset.card`. -/
@[simp, grind =]
theorem toFinset_cayleyStandardize (w : List α) :
    w.cayleyStandardize.toFinset = Finset.range w.toFinset.card := by
  let r : α → ℕ := fun x ↦ (w.toFinset.filter (· < x)).card
  have himg : w.cayleyStandardize.toFinset = w.toFinset.image r := by
    ext k; simp [cayleyStandardize, r]
  have hsub : w.toFinset.image r ⊆ Finset.range w.toFinset.card := by
    intro k hk
    rw [← himg, mem_toFinset] at hk
    exact Finset.mem_range.mpr (mem_cayleyStandardize_lt_card_toFinset hk)
  have hinj : Set.InjOn r w.toFinset := fun x hx y hy hxy ↦ by
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy ((card_filter_lt_lt_iff (mem_toFinset.mp hx) (mem_toFinset.mp hy)).mpr h).ne
    · exact h
    · exact absurd hxy.symm
        ((card_filter_lt_lt_iff (mem_toFinset.mp hy) (mem_toFinset.mp hx)).mpr h).ne
  rw [himg]
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injOn hinj, Finset.card_range])

@[simp, grind =]
theorem cayleyStandardize_nil : ([] : List α).cayleyStandardize = [] := rfl

@[simp, grind =]
theorem cayleyStandardize_replicate (m : ℕ) (a : α) :
    (List.replicate m a).cayleyStandardize = List.replicate m 0 := by
  cases m with
  | zero => rfl
  | succ n =>
    have hfin : (List.replicate (n + 1) a).toFinset = {a} := by
      ext x; simp [mem_replicate]
    simp [cayleyStandardize, hfin]

/-- A word `π : List ℕ` is a Cayley permutation (packed word) if it equals its own Cayley
standardization. -/
def IsCayleyPerm (π : List ℕ) : Prop := π.cayleyStandardize = π

theorem isCayleyPerm_def (π : List ℕ) : IsCayleyPerm π ↔ π.cayleyStandardize = π := Iff.rfl

/-- The Cayley standardization of any word is a Cayley permutation. -/
theorem isCayleyPerm_cayleyStandardize (w : List α) : IsCayleyPerm w.cayleyStandardize :=
  w.cayleyStandardize_idempotent

/-- A word `π : List ℕ` is a Cayley permutation if and only if its alphabet is an initial segment
`Finset.range π.toFinset.card`. -/
theorem isCayleyPerm_iff_toFinset_eq_range {π : List ℕ} :
    IsCayleyPerm π ↔ π.toFinset = Finset.range π.toFinset.card := by
  constructor
  · intro h
    conv_lhs => rw [← h]
    exact π.toFinset_cayleyStandardize
  · intro h
    rw [isCayleyPerm_def, cayleyStandardize]
    conv_rhs => rw [← List.map_id π]
    refine List.map_congr_left fun x hx ↦ ?_
    have hfilt : π.toFinset.filter (· < x) = Finset.range x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range]
      have hxlt : x < π.toFinset.card := by
        have := h ▸ mem_toFinset.mpr hx
        exact Finset.mem_range.mp this
      exact ⟨fun ⟨_, hyx⟩ ↦ hyx, fun hyx ↦ ⟨h ▸ Finset.mem_range.mpr (hyx.trans hxlt), hyx⟩⟩
    rw [hfilt, Finset.card_range, id_eq]

end WordOrderIso

/-! ### 2. Scattered Pattern Containment and Avoidance -/

section PatternContainment

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- A word `w : List α` contains a scattered pattern `π : List β` if there exists a strictly
increasing position embedding `e : Fin π.length ↪o Fin w.length` such that `i ↦ w.get (e i)` is
order-isomorphic to `π.get`. -/
def ContainsPattern (w : List α) (π : List β) : Prop :=
  ∃ e : Fin π.length ↪o Fin w.length, IsOrderIsomorphic (fun i ↦ w.get (e i)) π.get

theorem containsPattern_def (w : List α) (π : List β) :
    w.ContainsPattern π ↔
      ∃ e : Fin π.length ↪o Fin w.length, IsOrderIsomorphic (fun i ↦ w.get (e i)) π.get := Iff.rfl

/-- Scattered pattern containment is equivalent to having a sublist order-isomorphic to `π`. -/
theorem containsPattern_iff_exists_sublist_isWordOrderIso {w : List α} {π : List β} :
    w.ContainsPattern π ↔ ∃ u : List α, u <+ w ∧ IsWordOrderIso u π := by
  constructor
  · rintro ⟨e, hiso⟩
    let S : Finset (Fin w.length) := Finset.univ.map e.toEmbedding
    have hcard : S.card = π.length := by simp [S]
    have hord : S.orderEmbOfFin rfl = (Fin.castOrderIso hcard).toOrderEmbedding.trans e := by
      symm
      refine Finset.orderEmbOfFin_unique' rfl fun k ↦ Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
    refine ⟨w.extractSubword S, w.extractSubword_sublist S, (w.length_extractSubword S).trans hcard,
      fun i j ↦ ?_⟩
    have hget : ∀ k : Fin (w.extractSubword S).length,
        (w.extractSubword S).get k =
          w.get (e ((k.cast ((w.length_extractSubword S).trans hcard)))) := fun k ↦ by
      rw [get_extractSubword, hord]
      rfl
    rw [hget i, hget j]
    exact hiso _ _
  · rintro ⟨u, hsub, hlen, hiso⟩
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
    refine ⟨(Fin.castOrderIso hlen.symm).toOrderEmbedding.trans f, fun i j ↦ ?_⟩
    have hget : ∀ k : Fin π.length,
        w.get (f (k.cast hlen.symm)) = u.get (k.cast hlen.symm) := fun k ↦ by
      simpa using (hf (k.cast hlen.symm)).symm
    change w.get (f (i.cast hlen.symm)) < w.get (f (j.cast hlen.symm)) ↔ π.get i < π.get j
    rw [hget i, hget j]
    simpa using hiso (i.cast hlen.symm) (j.cast hlen.symm)

/-- When `π : List ℕ` is a Cayley permutation, `w` contains `π` if and only if some sublist of `w`
has Cayley standardization equal to `π`. -/
theorem containsPattern_iff_exists_sublist_cayleyStandardize {w : List α} {π : List ℕ}
    (hπ : π.IsCayleyPerm) :
    w.ContainsPattern π ↔ ∃ u : List α, u <+ w ∧ u.cayleyStandardize = π := by
  rw [containsPattern_iff_exists_sublist_isWordOrderIso]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [← cayleyStandardize_eq_iff_isWordOrderIso, (isCayleyPerm_def π).mp hπ]

/-- If `u <+ w` and `u` contains `π`, then `w` contains `π`. -/
theorem ContainsPattern.of_sublist {u w : List α} {π : List β}
    (huw : u <+ w) (h : u.ContainsPattern π) : w.ContainsPattern π := by
  rw [containsPattern_iff_exists_sublist_isWordOrderIso] at h ⊢
  rcases h with ⟨s, hsu, hiso⟩
  exact ⟨s, hsu.trans huw, hiso⟩

/-- Scattered pattern containment is transitive. -/
theorem ContainsPattern.trans {w : List α} {π : List β} {σ : List γ}
    (h₁ : w.ContainsPattern π) (h₂ : π.ContainsPattern σ) : w.ContainsPattern σ := by
  rcases h₁ with ⟨e₁, hiso₁⟩
  rcases h₂ with ⟨e₂, hiso₂⟩
  exact ⟨e₂.trans e₁, fun i j ↦ (hiso₁ (e₂ i) (e₂ j)).trans (hiso₂ i j)⟩

/-- Replacing the pattern by an order-isomorphic word preserves containment. -/
theorem ContainsPattern.of_isWordOrderIso_right {w : List α} {π : List β} {σ : List γ}
    (h : w.ContainsPattern π) (hiso : IsWordOrderIso π σ) : w.ContainsPattern σ := by
  rw [containsPattern_iff_exists_sublist_isWordOrderIso] at h ⊢
  rcases h with ⟨u, hu, huπ⟩
  exact ⟨u, hu, huπ.trans hiso⟩

/-- Replacing the host word by an order-isomorphic word preserves containment. -/
theorem ContainsPattern.of_isWordOrderIso_left {w : List α} {w' : List γ} {π : List β}
    (h : w.ContainsPattern π) (hiso : IsWordOrderIso w w') : w'.ContainsPattern π := by
  rcases h with ⟨e, he⟩
  refine ⟨e.trans (Fin.castOrderIso hiso.length_eq).toOrderEmbedding, fun i j ↦ ?_⟩
  change w'.get ((e i).cast hiso.length_eq) < w'.get ((e j).cast hiso.length_eq) ↔
    π.get i < π.get j
  rw [← hiso.lt_iff (e i) (e j)]
  exact he i j

private theorem containsPattern_reverse_of_containsPattern {δ ε : Type*}
    [LinearOrder δ] [LinearOrder ε] {a : List δ} {b : List ε} (hab : a.ContainsPattern b) :
    a.reverse.ContainsPattern b.reverse := by
  rw [containsPattern_iff_exists_sublist_isWordOrderIso] at hab ⊢
  rcases hab with ⟨u, hu, hiso⟩
  exact ⟨u.reverse, hu.reverse, hiso.reverse⟩

/-- Reversing both host and pattern preserves pattern containment. -/
theorem containsPattern_reverse_iff {w : List α} {π : List β} :
    w.reverse.ContainsPattern π.reverse ↔ w.ContainsPattern π :=
  ⟨fun h ↦ by simpa using containsPattern_reverse_of_containsPattern h,
    containsPattern_reverse_of_containsPattern⟩

/-- Applying a strictly monotone alphabet map preserves pattern containment. -/
theorem containsPattern_map_strictMono_iff {f : α → γ} (hf : StrictMono f)
    (w : List α) (π : List β) :
    (w.map f).ContainsPattern π ↔ w.ContainsPattern π :=
  ⟨fun h ↦ h.of_isWordOrderIso_left (IsWordOrderIso.map_strictMono hf w).symm,
    fun h ↦ h.of_isWordOrderIso_left (IsWordOrderIso.map_strictMono hf w)⟩

/-- A word `w` contains the constant pattern `List.replicate m a` if and only if `m = 0` or some
letter occurs at least `m` times in `w`. -/
theorem containsPattern_replicate_iff {w : List α} {m : ℕ} {a : β} :
    w.ContainsPattern (List.replicate m a) ↔ m = 0 ∨ ∃ x ∈ w, m ≤ w.count x := by
  constructor
  · rintro ⟨e, hiso⟩
    rcases eq_or_ne m 0 with rfl | hm
    · exact Or.inl rfl
    · right
      have hlen : (List.replicate m a).length = m := List.length_replicate
      have h0 : 0 < (List.replicate m a).length := hlen.symm ▸ Nat.pos_of_ne_zero hm
      let i0 : Fin (List.replicate m a).length := ⟨0, h0⟩
      refine ⟨w.get (e i0), w.get_mem (e i0), ?_⟩
      have hconst : ∀ i : Fin (List.replicate m a).length, w.get (e i) = w.get (e i0) := fun i ↦ by
        rcases lt_trichotomy (w.get (e i)) (w.get (e i0)) with hlt | heq | hgt
        · have := (hiso i i0).mp hlt
          simp at this
        · exact heq
        · have := (hiso i0 i).mp hgt
          simp at this
      have hsub : Finset.univ.map e.toEmbedding ⊆ w.letterPositions (w.get (e i0)) := by
        intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
        exact mem_letterPositions.mpr (hconst i)
      have hcard := Finset.card_le_card hsub
      simpa [card_letterPositions, hlen] using hcard
  · rintro (rfl | ⟨x, _, hcnt⟩)
    · refine ⟨OrderEmbedding.ofStrictMono (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i),
        fun i ↦ Fin.elim0 i⟩
    · have hlen : (List.replicate m a).length = m := List.length_replicate
      have hcard : m ≤ (w.letterPositions x).card := by simpa [card_letterPositions] using hcnt
      let emb : Fin (List.replicate m a).length ↪o Fin w.length :=
        ((Fin.castOrderIso hlen).toOrderEmbedding.trans
          (Fin.castLEOrderEmb hcard)).trans ((w.letterPositions x).orderEmbOfFin rfl)
      refine ⟨emb, fun i j ↦ ?_⟩
      have hmem : ∀ k : Fin (List.replicate m a).length, w.get (emb k) = x := fun k ↦
        mem_letterPositions.mp (Finset.orderEmbOfFin_mem _ rfl _)
      change w.get (emb i) < w.get (emb j) ↔
        (List.replicate m a).get i < (List.replicate m a).get j
      rw [hmem i, hmem j]
      simp

/-- A word `w` contains the strictly increasing pattern `List.range m` if and only if `w` has a
strictly increasing subsequence of length `m`. -/
theorem containsPattern_range_iff {w : List α} {m : ℕ} :
    w.ContainsPattern (List.range m) ↔
      ∃ e : Fin m ↪o Fin w.length, StrictMono (fun i ↦ w.get (e i)) := by
  have hlen : (List.range m).length = m := List.length_range
  constructor
  · rintro ⟨e, hiso⟩
    refine ⟨(Fin.castOrderIso hlen.symm).toOrderEmbedding.trans e, fun i j hij ↦ ?_⟩
    have hlt : (List.range m).get (i.cast hlen.symm) < (List.range m).get (j.cast hlen.symm) := by
      simpa using hij
    exact (hiso (i.cast hlen.symm) (j.cast hlen.symm)).mpr hlt
  · rintro ⟨e, hsm⟩
    refine ⟨(Fin.castOrderIso hlen).toOrderEmbedding.trans e, fun i j ↦ ?_⟩
    change w.get (e (i.cast hlen)) < w.get (e (j.cast hlen)) ↔
      (List.range m).get i < (List.range m).get j
    rw [hsm.lt_iff_lt]
    change i.val < j.val ↔ (List.range m)[i.val] < (List.range m)[j.val]
    simp

/-- A word `w` contains the strictly decreasing pattern `(List.range m).reverse` if and only if `w`
has a strictly decreasing subsequence of length `m`. -/
theorem containsPattern_range_reverse_iff {w : List α} {m : ℕ} :
    w.ContainsPattern (List.range m).reverse ↔
      ∃ e : Fin m ↪o Fin w.length, StrictAnti (fun i ↦ w.get (e i)) := by
  have hlen : (List.range m).reverse.length = m := by simp
  have hget : ∀ k : Fin (List.range m).reverse.length,
      (List.range m).reverse.get k = m - 1 - k.val := fun k ↦ by
    have hk : k.val < m := by simpa [hlen] using k.isLt
    simp only [get_eq_getElem, getElem_reverse, length_range, getElem_range]
  constructor
  · rintro ⟨e, hiso⟩
    refine ⟨(Fin.castOrderIso hlen.symm).toOrderEmbedding.trans e, fun i j hij ↦ ?_⟩
    have hlt : (List.range m).reverse.get (j.cast hlen.symm) <
        (List.range m).reverse.get (i.cast hlen.symm) := by
      rw [hget, hget]
      simp only [Fin.val_cast]
      have : i.val < j.val := hij
      omega
    exact (hiso (j.cast hlen.symm) (i.cast hlen.symm)).mpr hlt
  · rintro ⟨e, hsa⟩
    refine ⟨(Fin.castOrderIso hlen).toOrderEmbedding.trans e, fun i j ↦ ?_⟩
    change w.get (e (i.cast hlen)) < w.get (e (j.cast hlen)) ↔
      (List.range m).reverse.get i < (List.range m).reverse.get j
    rw [hsa.lt_iff_gt, hget i, hget j]
    have hi : i.val < m := by simpa [hlen] using i.isLt
    have hj : j.val < m := by simpa [hlen] using j.isLt
    change j.val < i.val ↔ m - 1 - i.val < m - 1 - j.val
    omega

/-- A word `w : List α` avoids a pattern `π : List β` if `w` does not contain `π`. -/
def AvoidsPattern (w : List α) (π : List β) : Prop := ¬ w.ContainsPattern π

theorem avoidsPattern_def (w : List α) (π : List β) :
    w.AvoidsPattern π ↔ ¬ w.ContainsPattern π := Iff.rfl

@[simp, grind =]
theorem avoidsPattern_iff {w : List α} {π : List β} :
    w.AvoidsPattern π ↔ ¬ w.ContainsPattern π := Iff.rfl

end PatternContainment

/-! ### 3. Word Repeats -/

section WordRepeats

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The finite set of repeat positions of `w : List α`: indices `i` whose letter already occurred
strictly earlier in `w`. -/
def repeatPositions (w : List α) : Finset (Fin w.length) :=
  Finset.univ.filter fun i ↦ ∃ j : Fin w.length, j < i ∧ w.get j = w.get i

theorem repeatPositions_def (w : List α) :
    w.repeatPositions =
      Finset.univ.filter fun i ↦ ∃ j : Fin w.length, j < i ∧ w.get j = w.get i := rfl

/-- The repeat count of `w : List α`, i.e., the number of repeat positions in `w`. -/
def repeatCount (w : List α) : ℕ := w.repeatPositions.card

theorem repeatCount_def (w : List α) : w.repeatCount = w.repeatPositions.card := rfl

@[simp, grind =]
theorem mem_repeatPositions {w : List α} {i : Fin w.length} :
    i ∈ w.repeatPositions ↔ ∃ j : Fin w.length, j < i ∧ w.get j = w.get i := by
  simp [repeatPositions]

/-- The repeat count plus the number of distinct letters equals the length of `w`. -/
theorem repeatCount_add_card_toFinset (w : List α) :
    w.repeatCount + w.toFinset.card = w.length := by
  let firstPos : Finset (Fin w.length) :=
    Finset.univ.filter fun i ↦ ∀ j : Fin w.length, j < i → w.get j ≠ w.get i
  have hdisj : _root_.Disjoint w.repeatPositions firstPos := by
    rw [Finset.disjoint_left]
    intro i hr hf
    rcases mem_repeatPositions.mp hr with ⟨j, hji, hjeq⟩
    exact (Finset.mem_filter.mp hf).2 j hji hjeq
  have hunion : w.repeatPositions ∪ firstPos = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_repeatPositions, firstPos, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases h : ∃ j : Fin w.length, j < i ∧ w.get j = w.get i
    · exact Or.inl h
    · exact Or.inr fun j hji hjeq ↦ h ⟨j, hji, hjeq⟩
  have hfirst : firstPos.card = w.toFinset.card := by
    refine Finset.card_bij (fun i _ ↦ w.get i)
      (fun i _ ↦ mem_toFinset.mpr (w.get_mem i))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun x hx ↦ ?_)
    · have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      rcases lt_trichotomy i₁ i₂ with h | h | h
      · exact absurd heq (h2 i₁ h)
      · exact h
      · exact absurd heq.symm (h1 i₂ h)
    · have hne : (w.letterPositions x).Nonempty :=
        letterPositions_nonempty_iff.mpr (mem_toFinset.mp hx)
      let i := (w.letterPositions x).min' hne
      have hi_eq : w.get i = x := mem_letterPositions.mp (Finset.min'_mem _ hne)
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hji hjeq ↦ ?_⟩, hi_eq⟩
      have hj_mem : j ∈ w.letterPositions x := mem_letterPositions.mpr (hjeq.trans hi_eq)
      exact not_le_of_gt hji (Finset.min'_le _ _ hj_mem)
  rw [repeatCount_def, ← hfirst, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
    Fintype.card_fin]

/-- The repeat count equals the sum of `w.count x - 1` over all distinct letters `x` of `w`. -/
theorem repeatCount_eq_sum_count_sub_one (w : List α) :
    w.repeatCount = ∑ x ∈ w.toFinset, (w.count x - 1) := by
  have hsum : (∑ x ∈ w.toFinset, (w.count x - 1)) + w.toFinset.card = w.length := by
    have hcard : w.toFinset.card = ∑ _x ∈ w.toFinset, 1 := by simp
    rw [hcard, ← Finset.sum_add_distrib]
    have hadd : ∑ x ∈ w.toFinset, (w.count x - 1 + 1) = ∑ x ∈ w.toFinset, w.count x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hpos : 0 < w.count x := List.count_pos_iff.mpr (mem_toFinset.mp hx)
      omega
    rw [hadd]
    have hpart := congrArg Finset.card w.biUnion_letterPositions_toFinset
    rw [Finset.card_biUnion (fun x _ y _ hne ↦ disjoint_letterPositions hne), Finset.card_univ,
      Fintype.card_fin] at hpart
    simpa only [card_letterPositions] using hpart
  have hrep := w.repeatCount_add_card_toFinset
  omega

/-- The repeat count equals `w.length - w.toFinset.card`. -/
theorem repeatCount_eq_length_sub_card_toFinset (w : List α) :
    w.repeatCount = w.length - w.toFinset.card := by
  have := w.repeatCount_add_card_toFinset; omega

@[simp, grind =]
theorem repeatCount_nil : ([] : List α).repeatCount = 0 := by
  simp [repeatCount_eq_length_sub_card_toFinset]

@[simp, grind =]
theorem repeatCount_singleton (a : α) : ([a] : List α).repeatCount = 0 := by
  simp [repeatCount_eq_length_sub_card_toFinset]

/-- Repeat count is additive under concatenation of words with disjoint alphabets. -/
theorem repeatCount_append_of_disjoint {u v : List α}
    (h : _root_.Disjoint u.toFinset v.toFinset) :
    (u ++ v).repeatCount = u.repeatCount + v.repeatCount := by
  have hu := u.repeatCount_add_card_toFinset
  have hv := v.repeatCount_add_card_toFinset
  have huv := (u ++ v).repeatCount_add_card_toFinset
  rw [toFinset_append, Finset.card_union_of_disjoint h, length_append] at huv
  omega

/-- Applying an injective map to the letters of a word preserves its repeat count. -/
theorem repeatCount_map_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    (w.map f).repeatCount = w.repeatCount := by
  have hto : (w.map f).toFinset = w.toFinset.image f := by
    ext y; simp
  rw [repeatCount_eq_length_sub_card_toFinset, repeatCount_eq_length_sub_card_toFinset, length_map,
    hto, Finset.card_image_of_injective _ hf]

/-- If every letter occurs at most `k + 1` times in `w`, then `w.repeatCount` is at most `k` times
the number of distinct letters occurring at least twice. -/
theorem repeatCount_le_mul_card_repeatedValues {w : List α} {k : ℕ}
    (hmax : ∀ x ∈ w, w.count x ≤ k + 1) :
    w.repeatCount ≤ k * (w.toFinset.filter fun x ↦ 2 ≤ w.count x).card := by
  rw [repeatCount_eq_sum_count_sub_one]
  have hfilt : ∑ x ∈ w.toFinset, (w.count x - 1) =
      ∑ x ∈ w.toFinset.filter (fun x ↦ 2 ≤ w.count x), (w.count x - 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
    have hlt : w.count x < 2 := by
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      exact hnot hx
    omega
  rw [hfilt]
  calc
    ∑ x ∈ w.toFinset.filter (fun x ↦ 2 ≤ w.count x), (w.count x - 1)
      ≤ ∑ _x ∈ w.toFinset.filter (fun x ↦ 2 ≤ w.count x), k := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have := hmax x (mem_toFinset.mp (Finset.mem_filter.mp hx).1)
        omega
    _ = k * (w.toFinset.filter fun x ↦ 2 ≤ w.count x).card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Pigeonhole lower bound: if `k * m + 1 ≤ w.repeatCount` and every letter occurs at most `k + 1`
times in `w`, then at least `m + 1` distinct letters occur at least twice in `w`. -/
theorem card_repeatedValues_ge_of_repeatCount_ge {w : List α} {k m : ℕ}
    (hrep : k * m + 1 ≤ w.repeatCount) (hmax : ∀ x ∈ w, w.count x ≤ k + 1) :
    m + 1 ≤ (w.toFinset.filter fun x ↦ 2 ≤ w.count x).card := by
  have hle := repeatCount_le_mul_card_repeatedValues hmax
  by_contra hlt
  have hcard : (w.toFinset.filter fun x ↦ 2 ≤ w.count x).card ≤ m := by omega
  have hmul : k * (w.toFinset.filter fun x ↦ 2 ≤ w.count x).card ≤ k * m :=
    Nat.mul_le_mul_left k hcard
  omega

end WordRepeats

/-! ### 4. Direct Sum, Skew Sum, and Iterated Powers on `List ℕ` -/

section WordSums

/-- Maximum letter of a word `w : List ℕ` (with `0` for the empty list). -/
def wordMax (w : List ℕ) : ℕ := w.foldr max 0

theorem wordMax_def (w : List ℕ) : w.wordMax = w.foldr max 0 := rfl

@[simp, grind =]
theorem wordMax_nil : ([] : List ℕ).wordMax = 0 := rfl

@[simp, grind =]
theorem wordMax_cons (a : ℕ) (w : List ℕ) : (a :: w).wordMax = max a w.wordMax := rfl

/-- Every letter of `w : List ℕ` is at most `w.wordMax`. -/
theorem le_wordMax {w : List ℕ} {x : ℕ} (hx : x ∈ w) : x ≤ w.wordMax := by
  induction w with
  | nil => cases hx
  | cons a w ih =>
    rw [wordMax_cons]
    rcases mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-- `w.wordMax ≤ c` if and only if every letter of `w` is at most `c`. -/
theorem wordMax_le_iff {w : List ℕ} {c : ℕ} : w.wordMax ≤ c ↔ ∀ x ∈ w, x ≤ c := by
  refine ⟨fun h x hx ↦ (le_wordMax hx).trans h, fun h ↦ ?_⟩
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wordMax_cons]
    exact max_le (h a (mem_cons_self ..)) (ih fun x hx ↦ h x (mem_cons_of_mem a hx))

/-- For any nonempty word `w : List ℕ`, `w.wordMax` belongs to `w`. -/
theorem wordMax_mem_of_ne_nil {w : List ℕ} (hne : w ≠ []) : w.wordMax ∈ w := by
  induction w with
  | nil => exact absurd rfl hne
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b t =>
      rw [wordMax_cons]
      rcases le_total a (b :: t).wordMax with h | h
      · rw [max_eq_right h]
        exact mem_cons_of_mem a (ih (cons_ne_nil b t))
      · rw [max_eq_left h]
        exact mem_cons_self ..

@[simp, grind =]
theorem wordMax_append (u v : List ℕ) : (u ++ v).wordMax = max u.wordMax v.wordMax := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [cons_append, wordMax_cons, wordMax_cons, ih, max_assoc]

/-- Shifting every letter of a nonempty word `w : List ℕ` by `c` shifts `wordMax` by `c`. -/
theorem wordMax_map_add_of_ne_nil {w : List ℕ} (hne : w ≠ []) (c : ℕ) :
    (w.map (· + c)).wordMax = w.wordMax + c := by
  refine le_antisymm ?_ ?_
  · rw [wordMax_le_iff]
    intro y hy
    rcases mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Nat.add_le_add_right (le_wordMax hx) c
  · exact le_wordMax (mem_map.mpr ⟨w.wordMax, wordMax_mem_of_ne_nil hne, rfl⟩)

/-- Direct sum `u ⊕ v` of words over `ℕ`: concatenates `u` with `v` shifted up by `u.wordMax`. -/
def wordDirectSum (u v : List ℕ) : List ℕ := u ++ v.map (· + u.wordMax)

theorem wordDirectSum_def (u v : List ℕ) :
    u.wordDirectSum v = u ++ v.map (· + u.wordMax) := rfl

/-- Skew sum `u ⊖ v` of words over `ℕ`: concatenates `u` shifted up by `v.wordMax` with `v`. -/
def wordSkewSum (u v : List ℕ) : List ℕ := u.map (· + v.wordMax) ++ v

theorem wordSkewSum_def (u v : List ℕ) :
    u.wordSkewSum v = u.map (· + v.wordMax) ++ v := rfl

/-- `m`-fold iterated direct sum of `w : List ℕ`. -/
def wordDirectSumPow (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => (wordDirectSumPow w m).wordDirectSum w

/-- `m`-fold iterated skew sum of `w : List ℕ`. -/
def wordSkewSumPow (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => (wordSkewSumPow w m).wordSkewSum w

@[simp, grind =]
theorem wordDirectSumPow_zero (w : List ℕ) : w.wordDirectSumPow 0 = [] := rfl

@[simp, grind =]
theorem wordDirectSumPow_succ (w : List ℕ) (m : ℕ) :
    w.wordDirectSumPow (m + 1) = (w.wordDirectSumPow m).wordDirectSum w := rfl

@[simp, grind =]
theorem wordSkewSumPow_zero (w : List ℕ) : w.wordSkewSumPow 0 = [] := rfl

@[simp, grind =]
theorem wordSkewSumPow_succ (w : List ℕ) (m : ℕ) :
    w.wordSkewSumPow (m + 1) = (w.wordSkewSumPow m).wordSkewSum w := rfl

@[simp, grind =]
theorem length_wordDirectSum (u v : List ℕ) :
    (u.wordDirectSum v).length = u.length + v.length := by
  simp [wordDirectSum]

@[simp, grind =]
theorem length_wordSkewSum (u v : List ℕ) :
    (u.wordSkewSum v).length = u.length + v.length := by
  simp [wordSkewSum]

@[simp, grind =]
theorem wordDirectSum_nil_left (v : List ℕ) : ([] : List ℕ).wordDirectSum v = v := by
  simp [wordDirectSum]

@[simp, grind =]
theorem wordDirectSum_nil_right (u : List ℕ) : u.wordDirectSum [] = u := by
  simp [wordDirectSum]

@[simp, grind =]
theorem wordSkewSum_nil_left (v : List ℕ) : ([] : List ℕ).wordSkewSum v = v := by
  simp [wordSkewSum]

@[simp, grind =]
theorem wordSkewSum_nil_right (u : List ℕ) : u.wordSkewSum [] = u := by
  simp [wordSkewSum]

/-- The maximum letter of `u.wordDirectSum v` is `u.wordMax + v.wordMax`. -/
@[simp, grind =]
theorem wordMax_wordDirectSum (u v : List ℕ) :
    (u.wordDirectSum v).wordMax = u.wordMax + v.wordMax := by
  by_cases hv : v = []
  · subst hv; simp
  · rw [wordDirectSum_def, wordMax_append, wordMax_map_add_of_ne_nil hv]
    omega

/-- The maximum letter of `u.wordSkewSum v` is `u.wordMax + v.wordMax`. -/
@[simp, grind =]
theorem wordMax_wordSkewSum (u v : List ℕ) :
    (u.wordSkewSum v).wordMax = u.wordMax + v.wordMax := by
  by_cases hu : u = []
  · subst hu; simp
  · rw [wordSkewSum_def, wordMax_append, wordMax_map_add_of_ne_nil hu]
    omega

/-- Direct sum on `List ℕ` is associative. -/
theorem wordDirectSum_assoc (u v w : List ℕ) :
    (u.wordDirectSum v).wordDirectSum w = u.wordDirectSum (v.wordDirectSum w) := by
  change (u.wordDirectSum v) ++ w.map (· + (u.wordDirectSum v).wordMax) =
    u ++ (v ++ w.map (· + v.wordMax)).map (· + u.wordMax)
  rw [wordMax_wordDirectSum, wordDirectSum_def, map_append, map_map, append_assoc]
  congr 2
  refine List.map_congr_left fun x _ ↦ ?_
  dsimp only [Function.comp_apply]
  omega

/-- Skew sum on `List ℕ` is associative. -/
theorem wordSkewSum_assoc (u v w : List ℕ) :
    (u.wordSkewSum v).wordSkewSum w = u.wordSkewSum (v.wordSkewSum w) := by
  change (u.wordSkewSum v).map (· + w.wordMax) ++ w =
    u.map (· + (v.wordSkewSum w).wordMax) ++ (v.map (· + w.wordMax) ++ w)
  rw [wordMax_wordSkewSum, wordSkewSum_def, map_append, map_map, append_assoc]
  congr 1
  refine List.map_congr_left fun x _ ↦ ?_
  dsimp only [Function.comp_apply]
  omega

/-- Direct sum preserves strict positivity of all letters. -/
theorem pos_of_mem_wordDirectSum {u v : List ℕ} (hu : ∀ x ∈ u, 0 < x) (hv : ∀ y ∈ v, 0 < y)
    {z : ℕ} (hz : z ∈ u.wordDirectSum v) : 0 < z := by
  rw [wordDirectSum_def, mem_append] at hz
  rcases hz with hzu | hzv
  · exact hu z hzu
  · rcases mem_map.mp hzv with ⟨y, hy, rfl⟩
    exact Nat.add_pos_left (hv y hy) _

/-- Skew sum preserves strict positivity of all letters. -/
theorem pos_of_mem_wordSkewSum {u v : List ℕ} (hu : ∀ x ∈ u, 0 < x) (hv : ∀ y ∈ v, 0 < y)
    {z : ℕ} (hz : z ∈ u.wordSkewSum v) : 0 < z := by
  rw [wordSkewSum_def, mem_append] at hz
  rcases hz with hzu | hzv
  · rcases mem_map.mp hzu with ⟨x, hx, rfl⟩
    exact Nat.add_pos_left (hu x hx) _
  · exact hv z hzv

/-- Every letter of `u` is strictly smaller than every letter of `v.map (· + u.wordMax)` when all
letters of `v` are positive. -/
theorem lt_of_mem_wordDirectSum {u v : List ℕ} (hv : ∀ y ∈ v, 0 < y)
    {x y : ℕ} (hx : x ∈ u) (hy : y ∈ v.map (· + u.wordMax)) : x < y := by
  rcases mem_map.mp hy with ⟨b, hb, rfl⟩
  have hle := le_wordMax hx
  have hpos := hv b hb
  omega

/-- Every letter of `v` is strictly smaller than every letter of `u.map (· + v.wordMax)` when all
letters of `u` are positive. -/
theorem lt_of_mem_wordSkewSum {u v : List ℕ} (hu : ∀ x ∈ u, 0 < x)
    {x y : ℕ} (hx : x ∈ u.map (· + v.wordMax)) (hy : y ∈ v) : y < x := by
  rcases mem_map.mp hx with ⟨a, ha, rfl⟩
  have hle := le_wordMax hy
  have hpos := hu a ha
  omega

@[simp, grind =]
theorem length_wordDirectSumPow (w : List ℕ) (m : ℕ) :
    (w.wordDirectSumPow m).length = m * w.length := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih, Nat.add_mul]

@[simp, grind =]
theorem length_wordSkewSumPow (w : List ℕ) (m : ℕ) :
    (w.wordSkewSumPow m).length = m * w.length := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih, Nat.add_mul]

@[simp, grind =]
theorem wordMax_wordDirectSumPow (w : List ℕ) (m : ℕ) :
    (w.wordDirectSumPow m).wordMax = m * w.wordMax := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih, Nat.add_mul]

@[simp, grind =]
theorem wordMax_wordSkewSumPow (w : List ℕ) (m : ℕ) :
    (w.wordSkewSumPow m).wordMax = m * w.wordMax := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih, Nat.add_mul]

/-- Iterated direct sum preserves strict positivity of all letters. -/
theorem pos_of_mem_wordDirectSumPow {w : List ℕ} (hw : ∀ x ∈ w, 0 < x) (m : ℕ)
    {z : ℕ} (hz : z ∈ w.wordDirectSumPow m) : 0 < z := by
  induction m generalizing z with
  | zero => cases hz
  | succ m ih => exact pos_of_mem_wordDirectSum (fun _ h ↦ ih h) hw hz

/-- Iterated skew sum preserves strict positivity of all letters. -/
theorem pos_of_mem_wordSkewSumPow {w : List ℕ} (hw : ∀ x ∈ w, 0 < x) (m : ℕ)
    {z : ℕ} (hz : z ∈ w.wordSkewSumPow m) : 0 < z := by
  induction m generalizing z with
  | zero => cases hz
  | succ m ih => exact pos_of_mem_wordSkewSum (fun _ h ↦ ih h) hw hz

/-- Repeat count is additive under direct sum when `v` has strictly positive letters. -/
theorem repeatCount_wordDirectSum_of_pos {u v : List ℕ} (hv : ∀ y ∈ v, 0 < y) :
    (u.wordDirectSum v).repeatCount = u.repeatCount + v.repeatCount := by
  have hdisj : _root_.Disjoint u.toFinset (v.map (· + u.wordMax)).toFinset := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact lt_irrefl x (lt_of_mem_wordDirectSum hv (mem_toFinset.mp hxu) (mem_toFinset.mp hxv))
  rw [wordDirectSum_def, repeatCount_append_of_disjoint hdisj,
    repeatCount_map_injective (add_left_injective u.wordMax)]

/-- Repeat count is additive under skew sum when `u` has strictly positive letters. -/
theorem repeatCount_wordSkewSum_of_pos {u v : List ℕ} (hu : ∀ x ∈ u, 0 < x) :
    (u.wordSkewSum v).repeatCount = u.repeatCount + v.repeatCount := by
  have hdisj : _root_.Disjoint (u.map (· + v.wordMax)).toFinset v.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact lt_irrefl x (lt_of_mem_wordSkewSum hu (mem_toFinset.mp hxu) (mem_toFinset.mp hxv))
  rw [wordSkewSum_def, repeatCount_append_of_disjoint hdisj,
    repeatCount_map_injective (add_left_injective v.wordMax)]

/-- Repeat count scales linearly under iterated direct sum when `w` has strictly positive
letters. -/
theorem repeatCount_wordDirectSumPow_of_pos {w : List ℕ} (hw : ∀ x ∈ w, 0 < x) (m : ℕ) :
    (w.wordDirectSumPow m).repeatCount = m * w.repeatCount := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordDirectSumPow_succ, repeatCount_wordDirectSum_of_pos hw, ih, Nat.add_mul, Nat.one_mul]

/-- Repeat count scales linearly under iterated skew sum when `w` has strictly positive
letters. -/
theorem repeatCount_wordSkewSumPow_of_pos {w : List ℕ} (hw : ∀ x ∈ w, 0 < x) (m : ℕ) :
    (w.wordSkewSumPow m).repeatCount = m * w.repeatCount := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordSkewSumPow_succ, repeatCount_wordSkewSum_of_pos
      (fun _ hz ↦ pos_of_mem_wordSkewSumPow hw m hz), ih, Nat.add_mul, Nat.one_mul]

private theorem count_map_add_eq (w : List ℕ) (c x : ℕ) (hx : c ≤ x) :
    (w.map (· + c)).count x = w.count (x - c) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [map_cons, count_cons, ih]
    by_cases h : a + c = x
    · have ha : a = x - c := by omega
      simp [ha, show x - c + c = x by omega]
    · have ha : a ≠ x - c := by omega
      simp [h, ha]

/-- Exact letter multiplicity in `u.wordDirectSum v` when `v` has strictly positive letters. -/
theorem count_wordDirectSum_of_pos {u v : List ℕ} (hv : ∀ y ∈ v, 0 < y) (x : ℕ) :
    (u.wordDirectSum v).count x =
      if x ≤ u.wordMax then u.count x else v.count (x - u.wordMax) := by
  rw [wordDirectSum_def, count_append]
  split_ifs with hle
  · have hnot : x ∉ v.map (· + u.wordMax) := by
      intro hmem
      rcases mem_map.mp hmem with ⟨y, hy, rfl⟩
      have := hv y hy; omega
    rw [count_eq_zero.mpr hnot, add_zero]
  · have hnot : x ∉ u := fun hmem ↦ hle (le_wordMax hmem)
    rw [count_eq_zero.mpr hnot, zero_add, count_map_add_eq v u.wordMax x (by omega)]

/-- Exact letter multiplicity in `u.wordSkewSum v` when `u` has strictly positive letters. -/
theorem count_wordSkewSum_of_pos {u v : List ℕ} (hu : ∀ x ∈ u, 0 < x) (x : ℕ) :
    (u.wordSkewSum v).count x =
      if x ≤ v.wordMax then v.count x else u.count (x - v.wordMax) := by
  rw [wordSkewSum_def, count_append]
  split_ifs with hle
  · have hnot : x ∉ u.map (· + v.wordMax) := by
      intro hmem
      rcases mem_map.mp hmem with ⟨y, hy, rfl⟩
      have := hu y hy; omega
    rw [count_eq_zero.mpr hnot, zero_add]
  · have hnot : x ∉ v := fun hmem ↦ hle (le_wordMax hmem)
    rw [count_eq_zero.mpr hnot, add_zero, count_map_add_eq u v.wordMax x (by omega)]

/-- Every letter occurring in `w.wordDirectSumPow m` has the exact same multiplicity as some letter
occurring in `w`, provided `w` has strictly positive letters. -/
theorem count_wordDirectSumPow_of_pos {w : List ℕ} (hw : ∀ y ∈ w, 0 < y) (m : ℕ) {x : ℕ}
    (hx : x ∈ w.wordDirectSumPow m) :
    ∃ y ∈ w, (w.wordDirectSumPow m).count x = w.count y := by
  induction m with
  | zero => cases hx
  | succ m ih =>
    rw [wordDirectSumPow_succ] at hx ⊢
    rw [count_wordDirectSum_of_pos hw]
    split_ifs with hle
    · have hxm : x ∈ w.wordDirectSumPow m := by
        rw [wordDirectSum_def, mem_append] at hx
        rcases hx with h1 | h2
        · exact h1
        · rcases mem_map.mp h2 with ⟨y, hy, rfl⟩
          have := hw y hy; omega
      exact ih hxm
    · have hmem : x - (w.wordDirectSumPow m).wordMax ∈ w := by
        rw [wordDirectSum_def, mem_append] at hx
        rcases hx with h1 | h2
        · exact absurd (le_wordMax h1) hle
        · rcases mem_map.mp h2 with ⟨y, hy, rfl⟩
          simpa using hy
      exact ⟨x - (w.wordDirectSumPow m).wordMax, hmem, rfl⟩

/-- Every letter occurring in `w.wordSkewSumPow m` has the exact same multiplicity as some letter
occurring in `w`, provided `w` has strictly positive letters. -/
theorem count_wordSkewSumPow_of_pos {w : List ℕ} (hw : ∀ y ∈ w, 0 < y) (m : ℕ) {x : ℕ}
    (hx : x ∈ w.wordSkewSumPow m) :
    ∃ y ∈ w, (w.wordSkewSumPow m).count x = w.count y := by
  induction m generalizing x with
  | zero => cases hx
  | succ m ih =>
    rw [wordSkewSumPow_succ] at hx ⊢
    have hpos_m : ∀ z ∈ w.wordSkewSumPow m, 0 < z := fun _ hz ↦ pos_of_mem_wordSkewSumPow hw m hz
    rw [count_wordSkewSum_of_pos hpos_m]
    split_ifs with hle
    · have hxw : x ∈ w := by
        rw [wordSkewSum_def, mem_append] at hx
        rcases hx with h1 | h2
        · rcases mem_map.mp h1 with ⟨z, hz, rfl⟩
          have := hpos_m z hz; omega
        · exact h2
      exact ⟨x, hxw, rfl⟩
    · have hmem : x - w.wordMax ∈ w.wordSkewSumPow m := by
        rw [wordSkewSum_def, mem_append] at hx
        rcases hx with h1 | h2
        · rcases mem_map.mp h1 with ⟨z, hz, rfl⟩
          simpa using hz
        · exact absurd (le_wordMax h2) hle
      exact ih hmem

/-- Upper bounds on letter multiplicities in a positive word `w` transfer to `w.wordDirectSumPow`.
-/
theorem count_wordDirectSumPow_le_of_pos {w : List ℕ} (hw : ∀ y ∈ w, 0 < y) {B : ℕ}
    (hB : ∀ y ∈ w, w.count y ≤ B) (m x : ℕ) :
    (w.wordDirectSumPow m).count x ≤ B := by
  by_cases hx : x ∈ w.wordDirectSumPow m
  · rcases count_wordDirectSumPow_of_pos hw m hx with ⟨y, hy, heq⟩
    exact heq ▸ hB y hy
  · rw [count_eq_zero.mpr hx]; exact Nat.zero_le B

/-- Upper bounds on letter multiplicities in a positive word `w` transfer to `w.wordSkewSumPow`. -/
theorem count_wordSkewSumPow_le_of_pos {w : List ℕ} (hw : ∀ y ∈ w, 0 < y) {B : ℕ}
    (hB : ∀ y ∈ w, w.count y ≤ B) (m x : ℕ) :
    (w.wordSkewSumPow m).count x ≤ B := by
  by_cases hx : x ∈ w.wordSkewSumPow m
  · rcases count_wordSkewSumPow_of_pos hw m hx with ⟨y, hy, heq⟩
    exact heq ▸ hB y hy
  · rw [count_eq_zero.mpr hx]; exact Nat.zero_le B

/-- Block-indexing formula for `w.wordDirectSumPow m`: entry `i` lies in block `q = i / |w|` at
offset `r = i % |w|`, with value `w.get r + q * w.wordMax`. -/
theorem get_wordDirectSumPow {w : List ℕ} (hw : 0 < w.length) (m : ℕ)
    (i : Fin (w.wordDirectSumPow m).length) :
    (w.wordDirectSumPow m).get i =
      w.get ⟨i.val % w.length, Nat.mod_lt i.val hw⟩ + (i.val / w.length) * w.wordMax := by
  induction m with
  | zero => exact Fin.elim0 (i.cast (by simp))
  | succ m ih =>
    have hi_lt : i.val < (m + 1) * w.length := by
      simpa only [length_wordDirectSumPow] using i.isLt
    by_cases hlt : i.val < m * w.length
    · have hlen_m : (w.wordDirectSumPow m).length = m * w.length := length_wordDirectSumPow w m
      have hi_m : i.val < (w.wordDirectSumPow m).length := hlen_m.symm ▸ hlt
      have hget : (w.wordDirectSumPow (m + 1)).get i =
          (w.wordDirectSumPow m).get ⟨i.val, hi_m⟩ := by
        rw [get_eq_getElem, get_eq_getElem]
        change (w.wordDirectSumPow m ++ w.map (· + (w.wordDirectSumPow m).wordMax))[i.val] =
          (w.wordDirectSumPow m)[i.val]
        exact List.getElem_append_left hi_m
      rw [hget]
      exact ih ⟨i.val, hi_m⟩
    · have hge : m * w.length ≤ i.val := Nat.le_of_not_lt hlt
      have hlen_m : (w.wordDirectSumPow m).length = m * w.length := length_wordDirectSumPow w m
      have hq : i.val / w.length = m := by
        have h1 : m * w.length ≤ i.val := hge
        have h2 : i.val < m * w.length + w.length := by
          simpa [Nat.add_mul, Nat.one_mul] using hi_lt
        have hdiv : (i.val - m * w.length) / w.length = 0 := Nat.div_eq_of_lt (by omega)
        have hsum : i.val = (i.val - m * w.length) + m * w.length := (Nat.sub_add_cancel h1).symm
        rw [hsum, Nat.add_mul_div_right _ _ hw, hdiv, Nat.zero_add]
      have hr : i.val % w.length = i.val - m * w.length := by
        have hdiv_mod := Nat.div_add_mod i.val w.length
        rw [hq] at hdiv_mod
        have hcomm : w.length * m = m * w.length := Nat.mul_comm _ _
        omega
      have hge' : (w.wordDirectSumPow m).length ≤ i.val := hlen_m.symm ▸ hge
      have hlt_r : i.val - (w.wordDirectSumPow m).length < w.length := by
        rw [hlen_m]
        have : i.val < m * w.length + w.length := by
          simpa [Nat.add_mul, Nat.one_mul] using hi_lt
        omega
      have hget : (w.wordDirectSumPow (m + 1)).get i =
          w[i.val - (w.wordDirectSumPow m).length]'hlt_r + (w.wordDirectSumPow m).wordMax := by
        rw [get_eq_getElem]
        change (w.wordDirectSumPow m ++ w.map (· + (w.wordDirectSumPow m).wordMax))[i.val] = _
        rw [List.getElem_append_right hge', List.getElem_map]
      rw [hget, wordMax_wordDirectSumPow, hq]
      have hidx : i.val - (w.wordDirectSumPow m).length = i.val % w.length := by
        rw [hlen_m, hr]
      rw [get_eq_getElem]
      congr 2

/-- Block-indexing formula for `w.wordSkewSumPow m`: entry `i` lies in block `q = i / |w|` at
offset `r = i % |w|`, with value `w.get r + (m - 1 - q) * w.wordMax`. -/
theorem get_wordSkewSumPow {w : List ℕ} (hw : 0 < w.length) (m : ℕ)
    (i : Fin (w.wordSkewSumPow m).length) :
    (w.wordSkewSumPow m).get i =
      w.get ⟨i.val % w.length, Nat.mod_lt i.val hw⟩ +
        (m - 1 - i.val / w.length) * w.wordMax := by
  induction m with
  | zero => exact Fin.elim0 (i.cast (by simp))
  | succ m ih =>
    have hi_lt : i.val < (m + 1) * w.length := by
      simpa only [length_wordSkewSumPow] using i.isLt
    by_cases hlt : i.val < m * w.length
    · have hlen_m : (w.wordSkewSumPow m).length = m * w.length := length_wordSkewSumPow w m
      have hi_m : i.val < (w.wordSkewSumPow m).length := hlen_m.symm ▸ hlt
      have hi_map : i.val < ((w.wordSkewSumPow m).map (· + w.wordMax)).length := by
        simpa [hlen_m] using hlt
      have hget : (w.wordSkewSumPow (m + 1)).get i =
          (w.wordSkewSumPow m).get ⟨i.val, hi_m⟩ + w.wordMax := by
        rw [get_eq_getElem, get_eq_getElem]
        change ((w.wordSkewSumPow m).map (· + w.wordMax) ++ w)[i.val] =
          (w.wordSkewSumPow m)[i.val] + w.wordMax
        rw [List.getElem_append_left hi_map, List.getElem_map]
      rw [hget, ih ⟨i.val, hi_m⟩]
      have hq_lt : i.val / w.length < m := (Nat.div_lt_iff_lt_mul hw).mpr hlt
      have hcoeff : (m - 1 - i.val / w.length) * w.wordMax + w.wordMax =
          (m + 1 - 1 - i.val / w.length) * w.wordMax := by
        have h1 : m - 1 - i.val / w.length + 1 = m - i.val / w.length := by omega
        calc
          (m - 1 - i.val / w.length) * w.wordMax + w.wordMax
            = (m - 1 - i.val / w.length + 1) * w.wordMax := by rw [Nat.add_mul, Nat.one_mul]
          _ = (m + 1 - 1 - i.val / w.length) * w.wordMax := by rw [h1, Nat.add_sub_cancel]
      rw [Nat.add_assoc, hcoeff]
    · have hge : m * w.length ≤ i.val := Nat.le_of_not_lt hlt
      have hlen_m : (w.wordSkewSumPow m).length = m * w.length := length_wordSkewSumPow w m
      have hq : i.val / w.length = m := by
        have h2 : i.val < m * w.length + w.length := by
          simpa [Nat.add_mul, Nat.one_mul] using hi_lt
        have hdiv : (i.val - m * w.length) / w.length = 0 := Nat.div_eq_of_lt (by omega)
        have hsum : i.val = (i.val - m * w.length) + m * w.length := (Nat.sub_add_cancel hge).symm
        rw [hsum, Nat.add_mul_div_right _ _ hw, hdiv, Nat.zero_add]
      have hr : i.val % w.length = i.val - m * w.length := by
        have hdiv_mod := Nat.div_add_mod i.val w.length
        rw [hq] at hdiv_mod
        have hcomm : w.length * m = m * w.length := Nat.mul_comm _ _
        omega
      have hge_map : ((w.wordSkewSumPow m).map (· + w.wordMax)).length ≤ i.val := by
        simpa [hlen_m] using hge
      have hlt_r : i.val - ((w.wordSkewSumPow m).map (· + w.wordMax)).length < w.length := by
        rw [length_map, hlen_m]
        have : i.val < m * w.length + w.length := by
          simpa [Nat.add_mul, Nat.one_mul] using hi_lt
        omega
      have hget : (w.wordSkewSumPow (m + 1)).get i =
          w[i.val - ((w.wordSkewSumPow m).map (· + w.wordMax)).length]'hlt_r := by
        rw [get_eq_getElem]
        change ((w.wordSkewSumPow m).map (· + w.wordMax) ++ w)[i.val] = _
        rw [List.getElem_append_right hge_map]
      have hidx : i.val - ((w.wordSkewSumPow m).map (· + w.wordMax)).length = i.val % w.length := by
        rw [length_map, hlen_m, hr]
      have hcoeff : (m + 1 - 1 - i.val / w.length) * w.wordMax = 0 := by
        rw [hq, Nat.add_sub_cancel, Nat.sub_self, Nat.zero_mul]
      calc
        (w.wordSkewSumPow (m + 1)).get i
          = w[i.val - ((w.wordSkewSumPow m).map (· + w.wordMax)).length]'hlt_r := hget
        _ = w[i.val % w.length]'(Nat.mod_lt i.val hw) := by congr 1
        _ = w.get ⟨i.val % w.length, Nat.mod_lt i.val hw⟩ +
              (m + 1 - 1 - i.val / w.length) * w.wordMax := by
            rw [get_eq_getElem]
            exact (Nat.add_zero _).symm.trans (congrArg (w[i.val % w.length] + ·) hcoeff.symm)

end WordSums

/-! ### 5. Concrete Benchmarks -/

section Benchmarks

/-- Benchmark: Cayley standardization of `[2, 9, 6, 8, 9, 3]` is `[0, 4, 2, 3, 4, 1]`. -/
theorem cayleyStandardize_benchmark :
    ([2, 9, 6, 8, 9, 3] : List ℕ).cayleyStandardize = [0, 4, 2, 3, 4, 1] := by decide

/-- Benchmark: repeat count of `[0, 0, 1, 1, 0]` is `3`. -/
theorem repeatCount_benchmark :
    ([0, 0, 1, 1, 0] : List ℕ).repeatCount = 3 := by decide

/-- Benchmark: direct sum of `[3, 1, 4, 2, 2]` and `[4, 1, 3, 2]` is
`[3, 1, 4, 2, 2, 8, 5, 7, 6]`. -/
theorem wordDirectSum_benchmark :
    ([3, 1, 4, 2, 2] : List ℕ).wordDirectSum [4, 1, 3, 2] = [3, 1, 4, 2, 2, 8, 5, 7, 6] := by
  decide

/-- Benchmark: skew sum of `[2, 4, 1, 3]` and `[1, 2, 1]` is `[4, 6, 3, 5, 1, 2, 1]`. -/
theorem wordSkewSum_benchmark :
    ([2, 4, 1, 3] : List ℕ).wordSkewSum [1, 2, 1] = [4, 6, 3, 5, 1, 2, 1] := by decide

end Benchmarks

end List
