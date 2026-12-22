module

public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import Mathlib.Computability.RE

/-!
# Dyadic Prefix-Tree Block Allocation and the Kraft–Chaitin Machine Construction Theorem

This module formalizes Chaitin's online dyadic prefix-tree free-block allocator over binary words
`List Bool` and proves the **Kraft–Chaitin Machine Construction Theorem** for total computable
request sequences, partial recursive request enumerations, and computably enumerable request sets,
with Kraft bounds in both `ℝ≥0∞` and `ℝ`:

- Online dyadic block subdivision (`Computability.kcSiblings`, `Computability.kcSelectBlock`,
  `Computability.kcAllocStep`, `Computability.kcAllocList`), invariants, and **Kraft Completeness**.
- The **Kraft–Chaitin Theorem** for partial recursive streams (`Computability.partKraftWeight`),
  total computable sequences in `ℝ≥0∞` and `ℝ`, and c.e. request sets (`REPred`).

## Main declarations

- `Computability.kcSiblings`, `Computability.isPrefixFree_cons_kcSiblings`,
  `Computability.sum_kcSiblings_two_inv_pow_length`: dyadic sibling subdivision and mass balance.
- `Computability.kcSelectBlock`, `Computability.kcAllocStep`, `Computability.kcAllocList`,
  `Computability.sum_free_two_inv_pow_length_lt`, `Computability.isSome_kcAllocList_of_sum_le_one`,
  `Computability.isSome_kcAllocList_iff`, `Computability.prefix_of_kcAllocList_append`:
  maximal-length dyadic allocator, invariants, Kraft completeness, and prefix stability.
- `Computability.partKraftWeight`, `Computability.exists_isPrefixFreeMachine_of_computable_kraft`,
  `Computability.exists_prefixComplexity_le_of_computable_kraft`,
  `Computability.exists_isPrefixFreeMachine_of_computable_kraft_real`,
  `Computability.exists_prefixComplexity_le_of_computable_kraft_real`,
  `Computability.exists_isPrefixFreeMachine_of_partrec_kraft`,
  `Computability.exists_prefixComplexity_le_of_partrec_kraft`,
  `Computability.exists_prefixComplexity_le_of_rePred_kraft`: Kraft–Chaitin theorems and $K$-bounds.
-/

@[expose] public section

namespace Computability

open Encodable Denumerable Computable InformationTheory
open scoped ENNReal

section DyadicSiblings
/-- Right-branching dyadic sibling blocks $w 0^t 1$ (`0 ≤ t < k`) when allocating $w 0^k$. -/
def kcSiblings (w : List Bool) (k : ℕ) : List (List Bool) :=
  (List.range k).map (fun t ↦ w ++ natAsString t ++ [true])

/-- Definitional characterization of `Computability.kcSiblings`. -/
lemma kcSiblings_def (w : List Bool) (k : ℕ) :
    kcSiblings w k = (List.range k).map (fun t ↦ w ++ natAsString t ++ [true]) := rfl

/-- Splitting `w` by `0` bits produces no sibling free blocks. -/
@[simp, grind =] lemma kcSiblings_zero (w : List Bool) : kcSiblings w 0 = [] := rfl

/-- Appending the `(k + 1)`-st right-branching sibling block to `kcSiblings w k`. -/
lemma kcSiblings_succ (w : List Bool) (k : ℕ) :
    kcSiblings w (k + 1) = kcSiblings w k ++ [w ++ natAsString k ++ [true]] := by
  simp [kcSiblings, List.range_succ]

/-- `Computability.kcSiblings w k` contains `k` free blocks. -/
@[simp, grind =] lemma length_kcSiblings (w : List Bool) (k : ℕ) :
    (kcSiblings w k).length = k := by simp [kcSiblings]

/-- Membership characterization for `Computability.kcSiblings w k`. -/
@[simp, grind =] lemma mem_kcSiblings_iff {w u : List Bool} {k : ℕ} :
    u ∈ kcSiblings w k ↔ ∃ t < k, w ++ natAsString t ++ [true] = u := by simp [kcSiblings]

/-- Every block `u ∈ kcSiblings w k` satisfies `w.length < u.length ≤ w.length + k`. -/
lemma length_of_mem_kcSiblings {w u : List Bool} {k : ℕ} (hu : u ∈ kcSiblings w k) :
    w.length < u.length ∧ u.length ≤ w.length + k := by
  rcases mem_kcSiblings_iff.mp hu with ⟨t, ht, rfl⟩
  simp only [List.length_append, length_natAsString, List.length_singleton]; omega

/-- Every sibling block `u ∈ kcSiblings w k` has `w` as a prefix. -/
lemma prefix_of_mem_kcSiblings {w u : List Bool} {k : ℕ} (hu : u ∈ kcSiblings w k) : w <+: u := by
  rcases mem_kcSiblings_iff.mp hu with ⟨t, -, rfl⟩
  rw [List.append_assoc]; exact List.prefix_append w _

/-- Every word `u` in `{w ++ natAsString k} ∪ kcSiblings w k` extends `w`. -/
lemma prefix_of_eq_or_mem_kcSiblings {w u : List Bool} {k : ℕ}
    (hu : u = w ++ natAsString k ∨ u ∈ kcSiblings w k) : w <+: u :=
  hu.elim (fun h ↦ h ▸ List.prefix_append w (natAsString k)) prefix_of_mem_kcSiblings

/-- The lengths of the sibling blocks in `Computability.kcSiblings w k` are pairwise distinct. -/
lemma nodup_map_length_kcSiblings (w : List Bool) (k : ℕ) :
    ((kcSiblings w k).map List.length).Nodup := by
  have heq : (kcSiblings w k).map List.length = (List.range k).map (fun t ↦ w.length + t + 1) := by
    rw [kcSiblings_def, List.map_map]
    exact List.map_congr_left fun t _ ↦ by
      simp only [Function.comp_apply, List.length_append, length_natAsString, List.length_singleton]
  rw [heq]
  exact List.nodup_range.map fun _ _ (h : w.length + _ + 1 = w.length + _ + 1) ↦ by omega

/-- The sibling block list `Computability.kcSiblings w k` has no duplicate words. -/
lemma nodup_kcSiblings (w : List Bool) (k : ℕ) : (kcSiblings w k).Nodup :=
  (nodup_map_length_kcSiblings w k).of_map List.length

/-- The dyadic sibling generator `Computability.kcSiblings` is primitive recursive. -/
lemma primrec_kcSiblings : Primrec₂ kcSiblings :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
      (primrec_natAsString.comp Primrec.snd)) (Primrec.const [true])).to₂).to₂

private lemma not_natAsString_append_true_prefix {t k : ℕ} (ht : t < k) :
    ¬ (natAsString t ++ [true] <+: natAsString k) ∧
      ¬ (natAsString k <+: natAsString t ++ [true]) := by
  induction t generalizing k with
  | zero => rcases k with _ | k' <;> [omega; simp [natAsString_succ]]
  | succ t ih => rcases k with _ | k' <;> [omega; simpa [natAsString_succ] using ih (by omega)]

/-- Prepending `w ++ natAsString k` to `Computability.kcSiblings w k` preserves `List.Nodup`. -/
lemma nodup_cons_kcSiblings (w : List Bool) (k : ℕ) :
    ((w ++ natAsString k) :: kcSiblings w k).Nodup := by
  rw [List.nodup_cons]; refine ⟨fun hmem ↦ ?_, nodup_kcSiblings w k⟩
  rcases mem_kcSiblings_iff.mp hmem with ⟨t, ht, heq⟩; rw [List.append_assoc] at heq
  exact (not_natAsString_append_true_prefix ht).1 ⟨[], by simpa using List.append_cancel_left heq⟩

/-- The dyadic subdivision `{u | u = w ++ natAsString k ∨ u ∈ kcSiblings w k}` is prefix-free. -/
theorem isPrefixFree_cons_kcSiblings (w : List Bool) (k : ℕ) :
    IsPrefixFree {u : List Bool | u = w ++ natAsString k ∨ u ∈ kcSiblings w k} := by
  intro u₁ hu₁ u₂ hu₂ hpref
  rcases hu₁ with rfl | hm₁ <;> rcases hu₂ with rfl | hm₂
  · rfl
  · rcases mem_kcSiblings_iff.mp hm₂ with ⟨t, ht, rfl⟩
    rw [List.append_assoc, List.prefix_append_right_inj] at hpref
    exact ((not_natAsString_append_true_prefix ht).2 hpref).elim
  · rcases mem_kcSiblings_iff.mp hm₁ with ⟨t, ht, rfl⟩
    rw [List.append_assoc, List.prefix_append_right_inj] at hpref
    exact ((not_natAsString_append_true_prefix ht).1 hpref).elim
  · rcases mem_kcSiblings_iff.mp hm₁ with ⟨t₁, -, rfl⟩
    rcases mem_kcSiblings_iff.mp hm₂ with ⟨t₂, -, rfl⟩
    rw [List.append_assoc, List.append_assoc, List.prefix_append_right_inj] at hpref
    have henc : encodeWithIndex t₁ [] <+: encodeWithIndex t₂ [] := by
      simpa [encodeWithIndex_def] using hpref
    rw [(encodeWithIndex_isPrefix_iff.mp henc).1]

private lemma two_inv_pow_succ_add (m : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ (m + 1) + (2 : ℝ≥0∞)⁻¹ ^ (m + 1) = (2 : ℝ≥0∞)⁻¹ ^ m := by
  rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- Exact dyadic mass conservation for `Computability.kcSiblings` in `ℝ≥0∞`. -/
theorem sum_kcSiblings_two_inv_pow_length (w : List Bool) (k : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ (w.length + k) +
      ((kcSiblings w k).map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum = (2 : ℝ≥0∞)⁻¹ ^ w.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [kcSiblings_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton, List.length_append, length_natAsString,
      List.length_singleton]
    rw [show w.length + (k + 1) = w.length + k + 1 by omega, ← add_assoc,
      add_right_comm ((2 : ℝ≥0∞)⁻¹ ^ (w.length + k + 1)), two_inv_pow_succ_add, ih]
end DyadicSiblings

section DyadicSelectionAndStep
/-- Selects a free block `w ∈ free` of maximal length satisfying `w.length ≤ d` (`none` if none). -/
def kcSelectBlock (free : List (List Bool)) (d : ℕ) : Option (List Bool) :=
  free.foldr (fun u acc ↦ if u.length ≤ d then
    match acc with | none => some u | some w => if u.length < w.length then some w else some u
  else acc) none

/-- Definitional characterization of `Computability.kcSelectBlock`. -/
lemma kcSelectBlock_def (free : List (List Bool)) (d : ℕ) :
    kcSelectBlock free d = free.foldr (fun u acc ↦ if u.length ≤ d then
      match acc with | none => some u | some w => if u.length < w.length then some w else some u
    else acc) none := rfl

/-- Selecting a block from `[]` returns `none`. -/
@[simp, grind =] lemma kcSelectBlock_nil (d : ℕ) : kcSelectBlock [] d = none := rfl

private lemma kcSelectBlock_cons (u : List Bool) (us : List (List Bool)) (d : ℕ) :
    kcSelectBlock (u :: us) d = if u.length ≤ d then
      match kcSelectBlock us d with
      | none => some u | some w => if u.length < w.length then some w else some u
    else kcSelectBlock us d := rfl

/-- Maximal-length free-block selection `Computability.kcSelectBlock` is primitive recursive. -/
lemma primrec_kcSelectBlock : Primrec₂ kcSelectBlock := by
  have hu : Primrec (fun p : (List (List Bool) × ℕ) × (List Bool × Option (List Bool)) ↦ p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hacc : Primrec (fun p : (List (List Bool) × ℕ) × (List Bool × Option (List Bool)) ↦ p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hmatch := Primrec.option_casesOn hacc (Primrec.option_some.comp hu)
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.list_length.comp (hu.comp Primrec.fst))
        (Primrec.list_length.comp Primrec.snd))
      (Primrec.option_some.comp Primrec.snd)
      (Primrec.option_some.comp (hu.comp Primrec.fst))).to₂
  have hinner := Primrec.ite
    (Primrec.nat_le.comp (Primrec.list_length.comp hu) (Primrec.snd.comp Primrec.fst)) hmatch hacc
  exact (Primrec.list_foldr Primrec.fst (Primrec.const none) hinner.to₂).to₂.of_eq fun free d ↦ by
    rw [kcSelectBlock_def]; congr 1; ext u acc; rcases acc <;> rfl

section KCSelectBlockLemmas
variable {free : List (List Bool)} {d : ℕ} {w u : List Bool}
/-- `Computability.kcSelectBlock free d = none` holds iff every `w ∈ free` has `d < w.length`. -/
@[simp, grind =] lemma kcSelectBlock_eq_none_iff :
    kcSelectBlock free d = none ↔ ∀ w ∈ free, d < w.length := by
  induction free with
  | nil => simp
  | cons v vs ih =>
    rw [kcSelectBlock_cons, List.forall_mem_cons]
    by_cases hle : v.length ≤ d
    · simp only [hle, ↓reduceIte]; rcases kcSelectBlock vs d with _ | w'
      · simp [Nat.not_lt.mpr hle]
      · dsimp only; split_ifs <;> simp [Nat.not_lt.mpr hle]
    · simp only [hle, ↓reduceIte, ih]; exact ⟨fun h ↦ ⟨Nat.lt_of_not_ge hle, h⟩, fun h ↦ h.2⟩

private lemma kcSelectBlock_spec_some (h : kcSelectBlock free d = some w) :
    w ∈ free ∧ w.length ≤ d ∧ ∀ u ∈ free, u.length ≤ d → u.length ≤ w.length := by
  induction free generalizing w with
  | nil => simp at h
  | cons v vs ih =>
    rw [kcSelectBlock_cons] at h
    by_cases hvle : v.length ≤ d
    · simp only [hvle, ↓reduceIte] at h
      rcases hvs : kcSelectBlock vs d with _ | w' <;> rw [hvs] at h
      · obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_self, hvle, fun x hx hxle ↦ (List.mem_cons.mp hx).elim
          (fun h ↦ h ▸ le_rfl) fun hxvs ↦ ?_⟩
        exact ((kcSelectBlock_eq_none_iff.mp hvs x hxvs).not_ge hxle).elim
      · dsimp only at h; rcases ih hvs with ⟨hw'_mem, hw'_le, hw'_max⟩
        split_ifs at h with hlt <;> obtain rfl := Option.some.inj h
        · exact ⟨List.mem_cons_of_mem v hw'_mem, hw'_le, fun x hx hxle ↦
            (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hlt.le) (hw'_max x · hxle)⟩
        · exact ⟨List.mem_cons_self, hvle, fun x hx hxle ↦ (List.mem_cons.mp hx).elim
            (fun h ↦ h ▸ le_rfl) fun hxvs ↦ (hw'_max x hxvs hxle).trans (Nat.le_of_not_lt hlt)⟩
    · simp only [hvle, ↓reduceIte] at h; rcases ih h with ⟨hw_mem, hw_le, hw_max⟩
      exact ⟨List.mem_cons_of_mem v hw_mem, hw_le, fun x hx hxle ↦
        (List.mem_cons.mp hx).elim (fun h ↦ (hvle (h ▸ hxle)).elim) (hw_max x · hxle)⟩

/-- Any block returned by `Computability.kcSelectBlock free d` belongs to `free`. -/
lemma mem_of_kcSelectBlock_eq_some (h : kcSelectBlock free d = some w) : w ∈ free :=
  (kcSelectBlock_spec_some h).1

/-- Any block returned by `Computability.kcSelectBlock free d` has length at most `d`. -/
lemma length_le_of_kcSelectBlock_eq_some (h : kcSelectBlock free d = some w) : w.length ≤ d :=
  (kcSelectBlock_spec_some h).2.1

/-- Maximality of `Computability.kcSelectBlock` under `(free.map List.length).Nodup`. -/
theorem length_lt_or_lt_length_of_kcSelectBlock_eq_some (h : kcSelectBlock free d = some w)
    (hnodup : (free.map List.length).Nodup) (hu : u ∈ free) (hne : u ≠ w) :
    u.length < w.length ∨ d < u.length := by
  rcases le_or_gt u.length d with hle | hgt
  · have hle_w := (kcSelectBlock_spec_some h).2.2 u hu hle
    have hlen_ne : u.length ≠ w.length := fun heq ↦ hne
      ((List.nodup_map_iff_inj_on (hnodup.of_map List.length)).mp hnodup u hu w
        (mem_of_kcSelectBlock_eq_some h) heq)
    exact Or.inl (by omega)
  · exact Or.inr hgt
end KCSelectBlockLemmas

/-- Single-step Kraft–Chaitin dyadic block allocator at target codeword length `d`. -/
def kcAllocStep (free : List (List Bool)) (d : ℕ) : Option (List Bool × List (List Bool)) :=
  (kcSelectBlock free d).map fun w ↦
    (w ++ natAsString (d - w.length), free.erase w ++ kcSiblings w (d - w.length))

/-- Definitional characterization of `Computability.kcAllocStep`. -/
lemma kcAllocStep_def (free : List (List Bool)) (d : ℕ) :
    kcAllocStep free d = (kcSelectBlock free d).map fun w ↦
      (w ++ natAsString (d - w.length), free.erase w ++ kcSiblings w (d - w.length)) := rfl

/-- Allocating from `[]` returns `none`. -/
@[simp, grind =] lemma kcAllocStep_nil (d : ℕ) : kcAllocStep [] d = none := rfl

/-- `Computability.kcAllocStep free d = none` holds iff every `w ∈ free` has `d < w.length`. -/
@[simp, grind =] lemma kcAllocStep_eq_none_iff {free : List (List Bool)} {d : ℕ} :
    kcAllocStep free d = none ↔ ∀ w ∈ free, d < w.length := by simp [kcAllocStep]

private lemma primrec_list_erase_bool :
    Primrec₂ (List.erase : List (List Bool) → List Bool → List (List Bool)) := by
  have hbeq : Primrec₂ ((· == ·) : List Bool → List Bool → Bool) :=
    Primrec.eq.decide.of_eq fun a b ↦ by by_cases h : a = b <;> simp [h]
  have hidx : Primrec (fun p : List (List Bool) × List Bool ↦ p.1.findIdx (· == p.2)) :=
    Primrec.list_findIdx Primrec.fst (hbeq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  refine (Primrec.list_append.comp (Primrec.list_take.comp hidx Primrec.fst)
    (Primrec.list_drop.comp (Primrec.succ.comp hidx) Primrec.fst)).to₂.of_eq fun L a ↦ ?_
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.erase_cons, List.findIdx_cons]; cases x == a <;> simp [ih]

/-- The single-request dyadic block allocator `Computability.kcAllocStep` is primitive recursive. -/
lemma primrec_kcAllocStep : Primrec₂ kcAllocStep := by
  have hdiff : Primrec (fun p : (List (List Bool) × ℕ) × List Bool ↦ p.1.2 - p.2.length) :=
    Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  exact (Primrec.option_map primrec_kcSelectBlock
    ((Primrec.list_append.comp Primrec.snd (primrec_natAsString.comp hdiff)).pair
      (Primrec.list_append.comp
        (primrec_list_erase_bool.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (primrec_kcSiblings.comp Primrec.snd hdiff))).to₂).to₂
end DyadicSelectionAndStep

section DyadicListAllocator
/-- Sequential Kraft–Chaitin allocator starting at `some ([], [[]])` via `kcAllocStep`. -/
def kcAllocList (ds : List ℕ) : Option (List (List Bool) × List (List Bool)) :=
  ds.foldl (fun state d ↦
    state.bind fun af ↦ (kcAllocStep af.2 d).map fun cf ↦ (af.1 ++ [cf.1], cf.2)) (some ([], [[]]))

/-- Definitional characterization of `Computability.kcAllocList`. -/
lemma kcAllocList_def (ds : List ℕ) : kcAllocList ds = ds.foldl (fun state d ↦
      state.bind fun af ↦ (kcAllocStep af.2 d).map fun cf ↦ (af.1 ++ [cf.1], cf.2))
      (some ([], [[]])) := rfl

/-- On `[]`, `Computability.kcAllocList` returns `some ([], [[]])`. -/
@[simp, grind =] lemma kcAllocList_nil : kcAllocList [] = some ([], [[]]) := rfl

/-- Appending `d` to `ds` steps `Computability.kcAllocList ds` via `kcAllocStep`. -/
lemma kcAllocList_append_singleton (ds : List ℕ) (d : ℕ) : kcAllocList (ds ++ [d]) =
      (kcAllocList ds).bind fun af ↦ (kcAllocStep af.2 d).map fun cf ↦ (af.1 ++ [cf.1], cf.2) := by
  simp [kcAllocList_def]

/-- Sequential dyadic block allocation `Computability.kcAllocList` is primitive recursive. -/
lemma primrec_kcAllocList : Primrec kcAllocList := by
  have hbind : Primrec (fun p : (Option (List (List Bool) × List (List Bool)) × ℕ) ↦
      p.1.bind fun af ↦ (kcAllocStep af.2 p.2).map fun cf ↦ (af.1 ++ [cf.1], cf.2)) :=
    Primrec.option_bind Primrec.fst (Primrec.option_map
      (primrec_kcAllocStep.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.pair
        (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])))
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  exact Primrec.list_foldl Primrec.id (Primrec.const (some ([], [[]]))) (hbind.comp Primrec.snd).to₂

private structure KCInvariants (ds : List ℕ) (alloc free : List (List Bool)) : Prop where
  map_length : alloc.map List.length = ds
  nodup_append : (alloc ++ free).Nodup
  prefixFree_append : IsPrefixFree {u : List Bool | u ∈ alloc ++ free}
  nodup_free_length : (free.map List.length).Nodup
  mass_eq_one :
    (alloc.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum +
      (free.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum = 1

private lemma kcInvariants_step {ds : List ℕ} {alloc free : List (List Bool)} {d : ℕ}
    {c : List Bool} {free' : List (List Bool)}
    (hinv : KCInvariants ds alloc free) (hstep : kcAllocStep free d = some (c, free')) :
    KCInvariants (ds ++ [d]) (alloc ++ [c]) free' := by
  rcases Option.map_eq_some_iff.mp hstep with ⟨w, hsel, heq⟩
  rcases Prod.mk.inj heq.symm with ⟨rfl, rfl⟩
  have hw_mem := mem_of_kcSelectBlock_eq_some hsel
  have hw_le := length_le_of_kcSelectBlock_eq_some hsel
  set k := d - w.length; have hwk : w.length + k = d := by omega
  have hperm_free : free.Perm (w :: free.erase w) := List.perm_cons_erase hw_mem
  have hperm_all : (alloc ++ free).Perm (w :: (alloc ++ free.erase w)) :=
    (hperm_free.append_left alloc).trans List.perm_middle
  rcases List.nodup_cons.mp (hperm_all.nodup_iff.mp hinv.nodup_append) with ⟨hw_not_mem, hnd_rest⟩
  have hincomp : ∀ x ∈ alloc ++ free.erase w, ¬ x <+: w ∧ ¬ w <+: x := fun x hx ↦ by
    have hx_mem := hperm_all.symm.subset (List.mem_cons_of_mem w hx)
    have hw_all := List.mem_append_right alloc hw_mem
    have hne : x ≠ w := fun h ↦ hw_not_mem (h ▸ hx)
    exact ⟨fun h1 ↦ hne (hinv.prefixFree_append x hx_mem w hw_all h1),
      fun h2 ↦ hne (hinv.prefixFree_append w hw_all x hx_mem h2).symm⟩
  have hperm_new :
      ((alloc ++ [w ++ natAsString k]) ++ (free.erase w ++ kcSiblings w k)).Perm
        ((alloc ++ free.erase w) ++ ((w ++ natAsString k) :: kcSiblings w k)) := by
    simpa only [List.append_assoc, List.singleton_append] using List.Perm.append_left alloc
      (List.perm_middle (l₁ := free.erase w) (a := w ++ natAsString k) (l₂ := kcSiblings w k)).symm
  refine ⟨by simp [hinv.map_length, hwk],
    hperm_new.nodup_iff.mpr (List.nodup_append.mpr ⟨hnd_rest, nodup_cons_kcSiblings w k,
      fun x hx _ hy hxy ↦ (hincomp x hx).2
        (hxy ▸ prefix_of_eq_or_mem_kcSiblings (List.mem_cons.mp hy))⟩), ?_, ?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ hpref
    rcases List.mem_append.mp (hperm_new.subset hu₁) with hA₁ | hB₁ <;>
      rcases List.mem_append.mp (hperm_new.subset hu₂) with hA₂ | hB₂
    · exact hinv.prefixFree_append u₁ (hperm_all.symm.subset (List.mem_cons_of_mem w hA₁))
        u₂ (hperm_all.symm.subset (List.mem_cons_of_mem w hA₂)) hpref
    · exact (List.prefix_or_prefix_of_prefix hpref
        (prefix_of_eq_or_mem_kcSiblings (List.mem_cons.mp hB₂))).elim
        ((hincomp u₁ hA₁).1 · |>.elim) ((hincomp u₁ hA₁).2 · |>.elim)
    · exact ((hincomp u₂ hA₂).2
        ((prefix_of_eq_or_mem_kcSiblings (List.mem_cons.mp hB₁)).trans hpref)).elim
    · exact isPrefixFree_cons_kcSiblings w k u₁ (List.mem_cons.mp hB₁)
        u₂ (List.mem_cons.mp hB₂) hpref
  · rw [List.map_append, List.nodup_append]
    refine ⟨(List.erase_sublist.map List.length).nodup hinv.nodup_free_length,
      nodup_map_length_kcSiblings w k, fun _ hm₁ _ hm₂ hm ↦ ?_⟩
    rcases List.mem_map.mp hm₁ with ⟨u, hu_er, rfl⟩
    rcases List.mem_map.mp hm₂ with ⟨v, hv_sib, rfl⟩
    have hu_ne : u ≠ w := fun h ↦
      List.Nodup.not_mem_erase (hinv.nodup_free_length.of_map List.length) (h ▸ hu_er)
    have hv_len := length_of_mem_kcSiblings hv_sib
    rcases length_lt_or_lt_length_of_kcSelectBlock_eq_some hsel hinv.nodup_free_length
      (List.mem_of_mem_erase hu_er) hu_ne with hlt | hgt <;> omega
  · let wt : List Bool → ℝ≥0∞ := fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length
    have hfree_sum : (free.map wt).sum = wt w + ((free.erase w).map wt).sum := by
      simpa using (hperm_free.map wt).sum_eq
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.length_append, length_natAsString]
    calc (alloc.map wt).sum + (2 : ℝ≥0∞)⁻¹ ^ (w.length + k) +
          (((free.erase w).map wt).sum + ((kcSiblings w k).map wt).sum)
        = (alloc.map wt).sum + (((2 : ℝ≥0∞)⁻¹ ^ (w.length + k) +
            ((kcSiblings w k).map wt).sum) + ((free.erase w).map wt).sum) := by ac_rfl
      _ = (alloc.map wt).sum + (free.map wt).sum := by
            rw [sum_kcSiblings_two_inv_pow_length, ← hfree_sum]
      _ = 1 := hinv.mass_eq_one

section KCAllocListInvariants
variable {ds : List ℕ} {alloc free : List (List Bool)}
private lemma kcInvariants_of_kcAllocList_eq_some
    (h : kcAllocList ds = some (alloc, free)) : KCInvariants ds alloc free := by
  induction ds using List.reverseRecOn generalizing alloc free with
  | nil =>
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
    exact ⟨rfl, List.nodup_singleton [], by simp, List.nodup_singleton 0, by simp⟩
  | append_singleton ds d ih =>
    rw [kcAllocList_append_singleton, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨alloc₀, free₀⟩, hds, hmap⟩
    rcases Option.map_eq_some_iff.mp hmap with ⟨⟨c, free'⟩, hstep, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact kcInvariants_step (ih hds) hstep

/-- When `kcAllocList ds = some (alloc, free)`, `alloc.map List.length = ds`. -/
lemma map_length_fst_of_kcAllocList_eq_some (h : kcAllocList ds = some (alloc, free)) :
    alloc.map List.length = ds := (kcInvariants_of_kcAllocList_eq_some h).map_length

/-- When `kcAllocList ds = some (alloc, free)`, `alloc.length = ds.length`. -/
lemma length_fst_of_kcAllocList_eq_some (h : kcAllocList ds = some (alloc, free)) :
    alloc.length = ds.length := by
  simpa using congr_arg List.length (map_length_fst_of_kcAllocList_eq_some h)

/-- When `kcAllocList ds = some (alloc, free)`, the `i`-th codeword has length `ds[i]`. -/
lemma getElem_length_of_kcAllocList_eq_some
    (h : kcAllocList ds = some (alloc, free)) (i : ℕ) (hi : i < ds.length) :
    (alloc[i]'((length_fst_of_kcAllocList_eq_some h).symm ▸ hi)).length = ds[i] := by
  have hmap := map_length_fst_of_kcAllocList_eq_some h
  have hget : (alloc.map List.length)[i]'(by simp [hmap, hi]) = ds[i] := by simp [hmap]
  simpa only [List.getElem_map] using hget

/-- When `kcAllocList ds = some (alloc, free)`, `alloc ++ free` has no duplicates. -/
lemma nodup_append_of_kcAllocList_eq_some (h : kcAllocList ds = some (alloc, free)) :
    (alloc ++ free).Nodup := (kcInvariants_of_kcAllocList_eq_some h).nodup_append

/-- When `kcAllocList ds = some (alloc, free)`, `alloc` has no duplicates. -/
lemma nodup_fst_of_kcAllocList_eq_some (h : kcAllocList ds = some (alloc, free)) :
    alloc.Nodup := (List.nodup_append.mp (nodup_append_of_kcAllocList_eq_some h)).1

/-- When `kcAllocList ds = some (alloc, free)`, `{u | u ∈ alloc ++ free}` is prefix-free. -/
theorem isPrefixFree_append_of_kcAllocList_eq_some (h : kcAllocList ds = some (alloc, free)) :
    IsPrefixFree {u : List Bool | u ∈ alloc ++ free} :=
  (kcInvariants_of_kcAllocList_eq_some h).prefixFree_append

/-- When `kcAllocList ds = some (alloc, free)`, `{u | u ∈ alloc}` is prefix-free. -/
theorem isPrefixFree_fst_of_kcAllocList_eq_some (h : kcAllocList ds = some (alloc, free)) :
    IsPrefixFree {u : List Bool | u ∈ alloc} :=
  (isPrefixFree_append_of_kcAllocList_eq_some h).anti fun _ hu ↦ List.mem_append_left free hu

/-- Distinct indices in `alloc` yield distinct prefix-incomparable codewords. -/
lemma getElem_ne_and_not_prefix_of_kcAllocList_eq_some (h : kcAllocList ds = some (alloc, free))
    {i j : ℕ} (hi : i < alloc.length) (hj : j < alloc.length) (hij : i ≠ j) :
    alloc[i] ≠ alloc[j] ∧ ¬ alloc[i] <+: alloc[j] := by
  have hne : alloc[i] ≠ alloc[j] :=
    fun heq ↦ hij ((nodup_fst_of_kcAllocList_eq_some h).getElem_inj_iff.mp heq)
  exact ⟨hne, fun hp ↦ hne (isPrefixFree_fst_of_kcAllocList_eq_some h
    alloc[i] (List.getElem_mem hi) alloc[j] (List.getElem_mem hj) hp)⟩

/-- When `kcAllocList ds = some (alloc, free)`, `(free.map List.length).Nodup` holds. -/
lemma nodup_map_length_snd_of_kcAllocList_eq_some (h : kcAllocList ds = some (alloc, free)) :
    (free.map List.length).Nodup := (kcInvariants_of_kcAllocList_eq_some h).nodup_free_length

/-- Exact dyadic mass conservation for `Computability.kcAllocList` in `ℝ≥0∞`. -/
theorem sum_two_inv_pow_length_of_kcAllocList_eq_some (h : kcAllocList ds = some (alloc, free)) :
    (alloc.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum +
      (free.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum = 1 :=
  (kcInvariants_of_kcAllocList_eq_some h).mass_eq_one
end KCAllocListInvariants
private lemma sum_Ico_two_inv_pow_add (d K : ℕ) :
    (∑ m ∈ Finset.Ico (d + 1) (d + K + 1), (2 : ℝ≥0∞)⁻¹ ^ m) +
      (2 : ℝ≥0∞)⁻¹ ^ (d + K) = (2 : ℝ≥0∞)⁻¹ ^ d := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show d + (K + 1) = d + K + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      add_assoc, two_inv_pow_succ_add, ih]

/-- **Kraft Completeness Free-Block Bound**: if `(free.map List.length).Nodup` and every `w ∈ free`
has `d < w.length`, then the Kraft mass of `free` is strictly less than $2^{-d}$ in `ℝ≥0∞`. -/
theorem sum_free_two_inv_pow_length_lt {free : List (List Bool)} {d : ℕ}
    (hnodup : (free.map List.length).Nodup) (hgt : ∀ w ∈ free, d < w.length) :
    (free.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum < (2 : ℝ≥0∞)⁻¹ ^ d := by
  let K := maxLenList free
  have hsub : (free.map List.length).toFinset ⊆ Finset.Ico (d + 1) (d + K + 1) := fun m hm ↦ by
    rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨w, hw, rfl⟩
    have h1 := hgt w hw; have h2 : w.length ≤ K := length_le_maxLenList hw
    rw [Finset.mem_Ico]; omega
  have hsum_eq : (free.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum =
      ∑ m ∈ (free.map List.length).toFinset, (2 : ℝ≥0∞)⁻¹ ^ m := by
    rw [List.sum_toFinset _ hnodup, List.map_map]; rfl
  have hident := sum_Ico_two_inv_pow_add d K
  have hd_ne_top : (2 : ℝ≥0∞)⁻¹ ^ d ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
  have hIco_ne_top : (∑ m ∈ Finset.Ico (d + 1) (d + K + 1), (2 : ℝ≥0∞)⁻¹ ^ m) ≠ ⊤ :=
    ne_top_of_le_ne_top hd_ne_top (le_self_add.trans_eq hident)
  have htail_ne_zero : (2 : ℝ≥0∞)⁻¹ ^ (d + K) ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  exact (hsum_eq ▸ Finset.sum_le_sum_of_subset hsub).trans_lt
    ((ENNReal.lt_add_right hIco_ne_top htail_ne_zero).trans_eq hident)

/-- **Kraft Completeness Theorem**: whenever `(ds.map (fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d)).sum ≤ 1`,
sequential allocation `Computability.kcAllocList ds` succeeds (`isSome = true`). -/
theorem isSome_kcAllocList_of_sum_le_one {ds : List ℕ}
    (hkraft : (ds.map (fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d)).sum ≤ 1) : (kcAllocList ds).isSome = true := by
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds d ih =>
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hkraft
    have hds_le : (ds.map (fun m ↦ (2 : ℝ≥0∞)⁻¹ ^ m)).sum ≤ 1 := le_self_add.trans hkraft
    rcases Option.isSome_iff_exists.mp (ih hds_le) with ⟨⟨alloc, free⟩, hds⟩
    rw [kcAllocList_append_singleton, hds, Option.bind_some]; by_contra hnone
    have hstep_none : kcAllocStep free d = none := by
      rcases hst : kcAllocStep free d with _ | cf <;> [rfl; simp [hst] at hnone]
    have hfree_lt := sum_free_two_inv_pow_length_lt
      (nodup_map_length_snd_of_kcAllocList_eq_some hds) (kcAllocStep_eq_none_iff.mp hstep_none)
    have halloc_eq : (alloc.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum =
        (ds.map (fun m ↦ (2 : ℝ≥0∞)⁻¹ ^ m)).sum := by
      rw [← map_length_fst_of_kcAllocList_eq_some hds, List.map_map]; rfl
    have halloc_ne_top : (alloc.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≠ ⊤ :=
      halloc_eq ▸ ne_top_of_le_ne_top ENNReal.one_ne_top hds_le
    exact lt_irrefl (1 : ℝ≥0∞) <|
      ((sum_two_inv_pow_length_of_kcAllocList_eq_some hds).symm.trans_lt
        (ENNReal.add_lt_add_left halloc_ne_top hfree_lt)).trans_le (halloc_eq.symm ▸ hkraft)

/-- Exact Kraft characterization of `Computability.kcAllocList`. -/
@[simp, grind =] theorem isSome_kcAllocList_iff {ds : List ℕ} :
    (kcAllocList ds).isSome = true ↔ (ds.map (fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d)).sum ≤ 1 := by
  refine ⟨fun h ↦ ?_, isSome_kcAllocList_of_sum_le_one⟩
  rcases Option.isSome_iff_exists.mp h with ⟨⟨alloc, free⟩, hds⟩
  have halloc_eq : (ds.map (fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d)).sum =
      (alloc.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum := by
    rw [← map_length_fst_of_kcAllocList_eq_some hds, List.map_map]; rfl
  exact halloc_eq ▸ le_self_add.trans (sum_two_inv_pow_length_of_kcAllocList_eq_some hds).le

/-- Online prefix stability of `Computability.kcAllocList` under request-list extension. -/
theorem prefix_of_kcAllocList_append {ds₁ ds₂ : List ℕ}
    {alloc₁ free₁ alloc₁₂ free₁₂ : List (List Bool)}
    (h₁₂ : kcAllocList (ds₁ ++ ds₂) = some (alloc₁₂, free₁₂))
    (h₁ : kcAllocList ds₁ = some (alloc₁, free₁)) : alloc₁ <+: alloc₁₂ := by
  induction ds₂ using List.reverseRecOn generalizing alloc₁₂ free₁₂ with
  | nil =>
    rw [List.append_nil, h₁] at h₁₂; exact (Prod.mk.inj (Option.some.inj h₁₂)).1 ▸ List.prefix_rfl
  | append_singleton ds₂ d ih =>
    rw [← List.append_assoc, kcAllocList_append_singleton, Option.bind_eq_some_iff] at h₁₂
    rcases h₁₂ with ⟨⟨alloc', free'⟩, hmid, hmap⟩
    rcases Option.map_eq_some_iff.mp hmap with ⟨⟨c, _⟩, -, heq⟩
    exact (Prod.mk.inj heq).1 ▸ (ih hmid).trans (List.prefix_append alloc' [c])

/-- Non-vacuity witness: `Computability.kcAllocList` succeeds on `[1, 2, 2]`. -/
theorem exists_isSome_kcAllocList_nontrivial :
    ∃ ds : List ℕ, ds ≠ [] ∧ (kcAllocList ds).isSome = true := ⟨[1, 2, 2], by decide, rfl⟩

/-- Non-tautology witness: `Computability.kcAllocList` returns `none` on `[0, 0]`. -/
theorem exists_kcAllocList_eq_none : ∃ ds : List ℕ, kcAllocList ds = none := ⟨[0, 0], rfl⟩
end DyadicListAllocator

section KraftChaitinMachine
/-- Kraft weight at index `k : ℕ` of a partial request sequence `req : ℕ →. ℕ × List Bool`. -/
noncomputable def partKraftWeight (req : ℕ →. ℕ × List Bool) (k : ℕ) : ℝ≥0∞ :=
  ⨆ p ∈ req k, (2 : ℝ≥0∞)⁻¹ ^ p.1

/-- Definitional characterization of `Computability.partKraftWeight`. -/
lemma partKraftWeight_def (req : ℕ →. ℕ × List Bool) (k : ℕ) :
    partKraftWeight req k = ⨆ p ∈ req k, (2 : ℝ≥0∞)⁻¹ ^ p.1 := rfl

/-- When `p ∈ req k`, `Computability.partKraftWeight req k` equals `(2 : ℝ≥0∞)⁻¹ ^ p.1`. -/
lemma partKraftWeight_of_mem {req : ℕ →. ℕ × List Bool} {k : ℕ}
    {p : ℕ × List Bool} (hp : p ∈ req k) : partKraftWeight req k = (2 : ℝ≥0∞)⁻¹ ^ p.1 :=
  le_antisymm (iSup₂_le fun q hq ↦ by rw [Part.mem_unique hq hp]) (le_iSup₂_of_le p hp le_rfl)
grind_pattern partKraftWeight_of_mem => p ∈ req k, partKraftWeight req k

/-- When `req k` diverges, `Computability.partKraftWeight req k` equals `0`. -/
@[simp, grind =] lemma partKraftWeight_of_not_dom {req : ℕ →. ℕ × List Bool} {k : ℕ}
    (hk : ¬ (req k).Dom) : partKraftWeight req k = 0 := by
  rw [partKraftWeight_def]; exact iSup₂_eq_bot.mpr fun p hp ↦ (hk hp.fst).elim

private def kcStageStep (c : Nat.Partrec.Code)
    (s : ℕ) (acc : List (ℕ × (ℕ × List Bool))) : List (ℕ × (ℕ × List Bool)) :=
  if s.unpair.2 ∈ acc.map Prod.fst then acc
  else ((c.evaln s.unpair.1 s.unpair.2).map fun n ↦
    acc ++ [(s.unpair.2, (decode (α := ℕ × List Bool) n).getD (0, []))]).getD acc

private def kcStageReqs (c : Nat.Partrec.Code) : ℕ → List (ℕ × (ℕ × List Bool))
  | 0 => []
  | s + 1 => kcStageStep c s (kcStageReqs c s)

private lemma primrec_kcStageReqs (c : Nat.Partrec.Code) : Primrec (kcStageReqs c) := by
  have hk : Primrec (fun p : ℕ × List (ℕ × (ℕ × List Bool)) ↦ p.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have ht : Primrec (fun p : ℕ × List (ℕ × (ℕ × List Bool)) ↦ p.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hmem : PrimrecPred (fun p : ℕ × List (ℕ × (ℕ × List Bool)) ↦
      p.1.unpair.2 ∈ p.2.map Prod.fst) :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp
      (Primrec.list_map Primrec.snd (Primrec.fst.comp Primrec.snd).to₂) hk).of_eq fun _ ↦ by simp
  have hevaln := Nat.Partrec.Code.primrec_evaln.comp ((ht.pair (Primrec.const c)).pair hk)
  have hdec : Primrec (fun n : ℕ ↦ (decode (α := ℕ × List Bool) n).getD (0, [])) :=
    Primrec.option_getD_default.comp Primrec.decode
  have happ := Primrec.option_getD.comp
    (Primrec.option_map hevaln (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp ((hk.comp Primrec.fst).pair (hdec.comp Primrec.snd))
        (Primrec.const []))).to₂) Primrec.snd
  have hstep : Primrec₂ (kcStageStep c) := (Primrec.ite hmem Primrec.snd happ).to₂
  exact (Primrec.nat_rec₁ [] hstep).of_eq fun s ↦ by
    induction s with | zero => rfl | succ s ih => dsimp only [kcStageReqs] at ih ⊢; rw [ih]

private lemma kcStageReqs_prefix {c : Nat.Partrec.Code} {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    kcStageReqs c s₁ <+: kcStageReqs c s₂ := by
  induction s₂, hle using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ s _ ih =>
    refine ih.trans ?_; dsimp only [kcStageReqs, kcStageStep]; split_ifs; · exact List.prefix_rfl
    rcases c.evaln s.unpair.1 s.unpair.2 <;> simp [List.prefix_append]

private lemma kcStageReqs_nodup_fst (c : Nat.Partrec.Code) (s : ℕ) :
    ((kcStageReqs c s).map Prod.fst).Nodup := by
  induction s with
  | zero => exact List.nodup_nil
  | succ s ih =>
    dsimp only [kcStageReqs, kcStageStep]; split_ifs with hm; · exact ih
    rcases c.evaln s.unpair.1 s.unpair.2 with _ | n; · exact ih
    simp only [Option.map_some, Option.getD_some, List.map_append, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun _ hk₁ _ hk₂ heq ↦ ?_⟩
    rw [List.map_singleton, List.mem_singleton] at hk₂
    exact hm (by simpa [heq, hk₂] using hk₁)

private def kcStageAlloc (c : Nat.Partrec.Code) (s : ℕ) : List (List Bool) :=
  ((kcAllocList ((kcStageReqs c s).map fun e ↦ e.2.1)).getD ([], [])).1

private lemma primrec_kcStageAlloc (c : Nat.Partrec.Code) : Primrec (kcStageAlloc c) :=
  Primrec.fst.comp (Primrec.option_getD.comp (primrec_kcAllocList.comp
    (Primrec.list_map (primrec_kcStageReqs c)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).to₂)) (Primrec.const ([], [])))

private def kcStageEntry (c : Nat.Partrec.Code) (u : ℕ) :
    Option ((ℕ × (ℕ × List Bool)) × List Bool) :=
  ((kcStageReqs c u.unpair.1)[u.unpair.2]?).bind fun e ↦
    ((kcStageAlloc c u.unpair.1)[u.unpair.2]?).map fun p ↦ (e, p)

private lemma primrec_kcStageEntry (c : Nat.Partrec.Code) : Primrec (kcStageEntry c) := by
  have hs : Primrec (fun u : ℕ ↦ u.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hi : Primrec (fun u : ℕ ↦ u.unpair.2) := Primrec.snd.comp Primrec.unpair
  exact Primrec.option_bind (Primrec.list_getElem?.comp ((primrec_kcStageReqs c).comp hs) hi)
    (Primrec.option_map (Primrec.list_getElem?.comp
      ((primrec_kcStageAlloc c).comp (hs.comp Primrec.fst)) (hi.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

section KCStageProperties
variable {req : ℕ →. ℕ × List Bool} {c : Nat.Partrec.Code}
private lemma kcStageReqs_sound (hc : ∀ k : ℕ, c.eval k = (req k).map encode) (s : ℕ) :
    ∀ e ∈ kcStageReqs c s, e.2 ∈ req e.1 := by
  induction s with
  | zero => intro _ h; simp [kcStageReqs] at h
  | succ s ih =>
    intro e he; dsimp only [kcStageReqs, kcStageStep] at he
    split_ifs at he with hm; · exact ih e he
    rcases hev : c.evaln s.unpair.1 s.unpair.2 with _ | n <;> simp only [hev] at he; · exact ih e he
    rcases List.mem_append.mp he with hold | hnew; · exact ih e hold
    rw [List.mem_singleton] at hnew; subst hnew
    rcases (Part.mem_map_iff _).mp (hc _ ▸ Nat.Partrec.Code.evaln_sound hev) with ⟨v, hv, rfl⟩
    simpa [encodek] using hv

private lemma kcStageReqs_complete (hc : ∀ k : ℕ, c.eval k = (req k).map encode)
    {k : ℕ} {v : ℕ × List Bool} (hv : v ∈ req k) : ∃ s : ℕ, (k, v) ∈ kcStageReqs c s := by
  rcases Nat.Partrec.Code.evaln_complete.mp (hc k ▸ Part.mem_map encode hv) with ⟨t, ht⟩
  refine ⟨Nat.pair t k + 1, ?_⟩; dsimp only [kcStageReqs, kcStageStep]; rw [Nat.unpair_pair]
  split_ifs with hm
  · rcases List.mem_map.mp hm with ⟨⟨k', v'⟩, hmem, hk'⟩; dsimp only at hk'; rw [hk'] at hmem
    exact Part.mem_unique (kcStageReqs_sound hc (Nat.pair t k) (k, v') hmem) hv ▸ hmem
  · rw [Option.mem_def.mp ht, Option.map_some, Option.getD_some, encodek, Option.getD_some]
    exact List.mem_append_right _ (List.mem_singleton_self (k, v))

private lemma kcStageAlloc_spec (hc : ∀ k : ℕ, c.eval k = (req k).map encode)
    (hkraft : (∑' k : ℕ, partKraftWeight req k) ≤ 1) (s : ℕ) :
    ∃ free : List (List Bool),
      kcAllocList ((kcStageReqs c s).map fun e ↦ e.2.1) = some (kcStageAlloc c s, free) := by
  have hisSome : (kcAllocList ((kcStageReqs c s).map fun e ↦ e.2.1)).isSome = true := by
    refine isSome_kcAllocList_of_sum_le_one ?_
    have hmap_eq : (((kcStageReqs c s).map fun e ↦ e.2.1).map fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d) =
        ((kcStageReqs c s).map Prod.fst).map (partKraftWeight req) := by
      simp only [List.map_map]
      exact List.map_congr_left fun e he ↦
        (partKraftWeight_of_mem (kcStageReqs_sound hc s e he)).symm
    rw [hmap_eq, ← List.sum_toFinset _ (kcStageReqs_nodup_fst c s)]
    exact (sum_le_tsum _).trans hkraft
  rcases Option.isSome_iff_exists.mp hisSome with ⟨⟨alloc, free⟩, hs⟩
  exact ⟨free, by simp [kcStageAlloc, hs]⟩

private lemma kcStageEntry_at (hc : ∀ k : ℕ, c.eval k = (req k).map encode)
    (hkraft : (∑' k : ℕ, partKraftWeight req k) ≤ 1)
    {u : ℕ} {e : ℕ × (ℕ × List Bool)} {p : List Bool} {S : ℕ}
    (hu : kcStageEntry c u = some (e, p)) (hle : u.unpair.1 ≤ S) :
    ∃ hi : u.unpair.2 < (kcStageReqs c S).length, ∃ ha : u.unpair.2 < (kcStageAlloc c S).length,
      (kcStageReqs c S)[u.unpair.2]'hi = e ∧ (kcStageAlloc c S)[u.unpair.2]'ha = p := by
  simp only [kcStageEntry, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    List.getElem?_eq_some_iff] at hu
  rcases hu with ⟨_, ⟨hi₀, rfl⟩, _, ⟨ha₀, rfl⟩, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  rcases kcStageReqs_prefix (c := c) hle with ⟨rtail, hrtail⟩
  rcases kcStageAlloc_spec hc hkraft u.unpair.1 with ⟨free₀, hs₀⟩
  rcases kcStageAlloc_spec hc hkraft S with ⟨freeS, hsS⟩
  have hsS' : kcAllocList (((kcStageReqs c u.unpair.1).map fun x ↦ x.2.1) ++
      rtail.map fun x ↦ x.2.1) = some (kcStageAlloc c S, freeS) := by simpa [← hrtail] using hsS
  rcases prefix_of_kcAllocList_append hsS' hs₀ with ⟨atail, hatail⟩
  have hiS : u.unpair.2 < (kcStageReqs c S).length := by rw [← hrtail, List.length_append]; omega
  have haS : u.unpair.2 < (kcStageAlloc c S).length := by rw [← hatail, List.length_append]; omega
  exact ⟨hiS, haS, by simpa [← hrtail] using List.getElem_append_left (bs := rtail) hi₀,
    by simpa [← hatail] using List.getElem_append_left (bs := atail) ha₀⟩

private lemma kcStageEntry_unique (hc : ∀ k : ℕ, c.eval k = (req k).map encode)
    (hkraft : (∑' k : ℕ, partKraftWeight req k) ≤ 1)
    {u₁ u₂ : ℕ} {e₁ e₂ : ℕ × (ℕ × List Bool)} {p₁ p₂ : List Bool}
    (h₁ : kcStageEntry c u₁ = some (e₁, p₁)) (h₂ : kcStageEntry c u₂ = some (e₂, p₂)) :
    (e₁.1 = e₂.1 ↔ p₁ = p₂) ∧ (e₁.1 = e₂.1 → e₁ = e₂ ∧ p₁ = p₂) ∧ (p₁ <+: p₂ → p₁ = p₂) := by
  let S := max u₁.unpair.1 u₂.unpair.1
  rcases kcStageEntry_at hc hkraft (S := S) h₁ (le_max_left _ _) with ⟨hi₁, ha₁, he₁, hp₁⟩
  rcases kcStageEntry_at hc hkraft (S := S) h₂ (le_max_right _ _) with ⟨hi₂, ha₂, he₂, hp₂⟩
  rcases kcStageAlloc_spec hc hkraft S with ⟨freeS, hsS⟩
  have hk_iff : e₁.1 = e₂.1 ↔ u₁.unpair.2 = u₂.unpair.2 := by
    have hm₁ : u₁.unpair.2 < ((kcStageReqs c S).map Prod.fst).length := by simp [hi₁]
    have hm₂ : u₂.unpair.2 < ((kcStageReqs c S).map Prod.fst).length := by simp [hi₂]
    simpa only [List.getElem_map, he₁, he₂] using
      (kcStageReqs_nodup_fst c S).getElem_inj_iff (hi := hm₁) (hj := hm₂)
  have hp_iff : p₁ = p₂ ↔ u₁.unpair.2 = u₂.unpair.2 := by
    simpa only [hp₁, hp₂] using
      (nodup_fst_of_kcAllocList_eq_some hsS).getElem_inj_iff (hi := ha₁) (hj := ha₂)
  exact ⟨hk_iff.trans hp_iff.symm,
    fun hk ↦ ⟨by rw [← he₁, ← he₂]; simp [hk_iff.mp hk], hp_iff.mpr (hk_iff.mp hk)⟩,
    fun hpref ↦ isPrefixFree_fst_of_kcAllocList_eq_some hsS
      p₁ (hp₁ ▸ List.getElem_mem ha₁) p₂ (hp₂ ▸ List.getElem_mem ha₂) hpref⟩
end KCStageProperties
private lemma mem_rfindOpt_kcStageEntry {α : Type*} {req : ℕ →. ℕ × List Bool}
    {c : Nat.Partrec.Code} (hc : ∀ k : ℕ, c.eval k = (req k).map encode)
    (hkraft : (∑' k : ℕ, partKraftWeight req k) ≤ 1)
    {P : ((ℕ × (ℕ × List Bool)) × List Bool) → Prop} [DecidablePred P]
    (val : ((ℕ × (ℕ × List Bool)) × List Bool) → α)
    (hP : ∀ {ep₁ ep₂}, P ep₁ → P ep₂ → ep₁.1.1 = ep₂.1.1 ∨ ep₁.2 = ep₂.2) {x : α} :
    x ∈ Nat.rfindOpt (fun u ↦ (kcStageEntry c u).bind fun ep ↦
        if P ep then some (val ep) else none) ↔
      ∃ u ep, kcStageEntry c u = some ep ∧ P ep ∧ val ep = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨u, ep, hu, hp, hval⟩ ↦ ?_⟩
  · rcases Nat.rfindOpt_spec hx with ⟨u, hu⟩
    simp only [Option.mem_def, Option.bind_eq_some_iff] at hu
    rcases hu with ⟨ep, hent, hif⟩; split_ifs at hif with hp
    exact ⟨u, ep, hent, hp, Option.some.inj hif⟩
  · have hdom : (Nat.rfindOpt fun u ↦ (kcStageEntry c u).bind fun ep ↦
        if P ep then some (val ep) else none).Dom :=
      Nat.rfindOpt_dom.mpr ⟨u, x, by simp [hu, hp, hval]⟩
    rcases Nat.rfindOpt_spec (Part.get_mem hdom) with ⟨u', hu'⟩
    simp only [Option.mem_def, Option.bind_eq_some_iff] at hu'
    rcases hu' with ⟨ep', hent', hif'⟩; split_ifs at hif' with hp'
    have hunq := kcStageEntry_unique hc hkraft hu hent'
    have hk : ep.1.1 = ep'.1.1 := (hP hp hp').elim id hunq.1.mpr
    have hep : ep = ep' := Prod.ext (hunq.2.1 hk).1 (hunq.2.1 hk).2
    exact (hval.symm.trans ((congr_arg val hep).trans (Option.some.inj hif'))) ▸ Part.get_mem hdom

/-- **Kraft–Chaitin Theorem for Partial Recursive Request Streams**: for every partial recursive
`req : ℕ →. ℕ × List Bool` with `∑' k : ℕ, partKraftWeight req k ≤ 1`, there exist a prefix-free
machine `M` and a partial recursive `π : ℕ →. List Bool` with prefix-free injective range such that
`(d, σ) ∈ req k` implies `∃ p ∈ π k, p.length = d ∧ σ ∈ M p []`. -/
theorem exists_isPrefixFreeMachine_of_partrec_kraft {req : ℕ →. ℕ × List Bool}
    (hreq : Partrec req) (hkraft : (∑' k : ℕ, partKraftWeight req k) ≤ 1) :
    ∃ (M : List Bool → List Bool →. List Bool) (π : ℕ →. List Bool),
      IsPrefixFreeMachine M ∧ Partrec π ∧ IsPrefixFree {p : List Bool | ∃ k, p ∈ π k} ∧
        (∀ k₁ k₂ p, p ∈ π k₁ → p ∈ π k₂ → k₁ = k₂) ∧
        ∀ k d σ, (d, σ) ∈ req k → ∃ p ∈ π k, p.length = d ∧ σ ∈ M p [] := by
  obtain ⟨c, hc_fun⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (hreq.map (Primrec.encode.comp Primrec.snd).to_comp.to₂))
  have hc : ∀ k : ℕ, c.eval k = (req k).map encode := congr_fun hc_fun
  let πStage (k u : ℕ) : Option (List Bool) :=
    (kcStageEntry c u).bind fun ep ↦ if ep.1.1 = k then some ep.2 else none
  have hπ_prim : Primrec₂ πStage :=
    (Primrec.option_bind ((primrec_kcStageEntry c).comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst))
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const none)).to₂).to₂
  let π (k : ℕ) : Part (List Bool) := Nat.rfindOpt (πStage k)
  let mStage (py : List Bool × List Bool) (u : ℕ) : Option (List Bool) :=
    (kcStageEntry c u).bind fun ep ↦ if ep.2 = py.1 then some ep.1.2.2 else none
  have hm_prim : Primrec₂ mStage :=
    (Primrec.option_bind ((primrec_kcStageEntry c).comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.option_some.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.const none)).to₂).to₂
  let M (p y : List Bool) : Part (List Bool) := Nat.rfindOpt (mStage (p, y))
  have hmem_π {k : ℕ} {p : List Bool} :
      p ∈ π k ↔ ∃ u d σ, kcStageEntry c u = some ((k, (d, σ)), p) := by
    rw [mem_rfindOpt_kcStageEntry hc hkraft Prod.snd (fun h₁ h₂ ↦ Or.inl (h₁.trans h₂.symm))]
    exact ⟨fun ⟨u, ⟨⟨_, d, σ⟩, _⟩, hu, rfl, rfl⟩ ↦ ⟨u, d, σ, hu⟩,
      fun ⟨u, d, σ, hu⟩ ↦ ⟨u, _, hu, rfl, rfl⟩⟩
  have hmem_M {p y σ : List Bool} :
      σ ∈ M p y ↔ ∃ u k d, kcStageEntry c u = some ((k, (d, σ)), p) := by
    rw [mem_rfindOpt_kcStageEntry hc hkraft (fun ep ↦ ep.1.2.2)
      (fun h₁ h₂ ↦ Or.inr (h₁.trans h₂.symm))]
    exact ⟨fun ⟨u, ⟨⟨k, d, _⟩, _⟩, hu, rfl, rfl⟩ ↦ ⟨u, k, d, hu⟩,
      fun ⟨u, k, d, hu⟩ ↦ ⟨u, _, hu, rfl, rfl⟩⟩
  have hM_pf : IsPrefixFreeMachine M := by
    refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr (Partrec.rfindOpt hm_prim.to_comp),
      fun y p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
    rcases Part.dom_iff_mem.mp hp₁ with ⟨_, hm₁⟩; rcases hmem_M.mp hm₁ with ⟨u₁, _, _, hu₁⟩
    rcases Part.dom_iff_mem.mp hp₂ with ⟨_, hm₂⟩; rcases hmem_M.mp hm₂ with ⟨u₂, _, _, hu₂⟩
    exact (kcStageEntry_unique hc hkraft hu₁ hu₂).2.2 hpref
  have hπ_pf : IsPrefixFree {p : List Bool | ∃ k, p ∈ π k} := by
    rintro p₁ ⟨_, hp₁⟩ p₂ ⟨_, hp₂⟩ hpref
    rcases hmem_π.mp hp₁ with ⟨u₁, _, _, hu₁⟩; rcases hmem_π.mp hp₂ with ⟨u₂, _, _, hu₂⟩
    exact (kcStageEntry_unique hc hkraft hu₁ hu₂).2.2 hpref
  have hπ_inj : ∀ k₁ k₂ p, p ∈ π k₁ → p ∈ π k₂ → k₁ = k₂ := fun k₁ k₂ p hp₁ hp₂ ↦ by
    rcases hmem_π.mp hp₁ with ⟨u₁, _, _, hu₁⟩; rcases hmem_π.mp hp₂ with ⟨u₂, _, _, hu₂⟩
    exact (kcStageEntry_unique hc hkraft hu₁ hu₂).1.mpr rfl
  refine ⟨M, π, hM_pf, Partrec.rfindOpt hπ_prim.to_comp, hπ_pf, hπ_inj, fun k d σ hdσ ↦ ?_⟩
  rcases kcStageReqs_complete hc hdσ with ⟨s, hs_mem⟩
  rcases List.getElem_of_mem hs_mem with ⟨i, hi, hget_e⟩
  rcases kcStageAlloc_spec hc hkraft s with ⟨free, hs_alloc⟩
  have ha : i < (kcStageAlloc c s).length := by
    rw [length_fst_of_kcAllocList_eq_some hs_alloc, List.length_map]; exact hi
  let p := (kcStageAlloc c s)[i]'ha
  have hu_entry : kcStageEntry c (Nat.pair s i) = some ((k, (d, σ)), p) := by
    simp [kcStageEntry, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem ha, hget_e, p]
  have hp_len : p.length = d := by
    have hds_i : i < ((kcStageReqs c s).map fun e ↦ e.2.1).length := by simp [hi]
    simpa [hget_e, p] using getElem_length_of_kcAllocList_eq_some hs_alloc i hds_i
  exact ⟨p, hmem_π.mpr ⟨Nat.pair s i, d, σ, hu_entry⟩, hp_len,
    hmem_M.mpr ⟨Nat.pair s i, k, d, hu_entry⟩⟩

/-- **Kraft–Chaitin Prefix-Complexity Bound (Partial Recursive Stream)**. -/
theorem exists_prefixComplexity_le_of_partrec_kraft {req : ℕ →. ℕ × List Bool}
    (hreq : Partrec req) (hkraft : (∑' k : ℕ, partKraftWeight req k) ≤ 1) :
    ∃ c : ℕ, ∀ k d σ, (d, σ) ∈ req k → prefixComplexity σ ≤ d + c := by
  obtain ⟨M, π, hM, _, _, _, hspec⟩ := exists_isPrefixFreeMachine_of_partrec_kraft hreq hkraft
  obtain ⟨c, hc⟩ := prefixComplexity_le_of_isPrefixFreeMachine hM
  exact ⟨c, fun k d σ hm ↦ let ⟨p, _, hl, hp⟩ := hspec k d σ hm; (hc p σ hp).trans (by omega)⟩

/-- **Kraft–Chaitin Theorem for Total Computable Request Sequences (`ℝ≥0∞`)**. -/
theorem exists_isPrefixFreeMachine_of_computable_kraft {req : ℕ → ℕ × List Bool}
    (hreq : Computable req) (hkraft : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (req k).1) ≤ 1) :
    ∃ (M : List Bool → List Bool →. List Bool) (π : ℕ → List Bool),
      IsPrefixFreeMachine M ∧ Computable π ∧ Function.Injective π ∧
        IsPrefixFree (Set.range π) ∧
        ∀ k : ℕ, (π k).length = (req k).1 ∧ (req k).2 ∈ M (π k) [] := by
  let reqPart : ℕ →. ℕ × List Bool := fun k ↦ Part.some (req k)
  have hkraftPart : (∑' k : ℕ, partKraftWeight reqPart k) ≤ 1 :=
    (tsum_congr fun k ↦ partKraftWeight_of_mem (Part.mem_some (req k))).trans_le hkraft
  obtain ⟨M, πPart, hM, hπPart, hpf, hinj, hspec⟩ :=
    exists_isPrefixFreeMachine_of_partrec_kraft hreq.partrec hkraftPart
  have hdom : ∀ k : ℕ, (πPart k).Dom := fun k ↦
    let ⟨_, hp, _⟩ := hspec k (req k).1 (req k).2 (Part.mem_some _); hp.fst
  let π : ℕ → List Bool := fun k ↦ (πPart k).get (hdom k)
  have hπ_mem : ∀ k : ℕ, π k ∈ πPart k := fun k ↦ Part.get_mem (hdom k)
  refine ⟨M, π, hM, hπPart.of_eq fun k ↦ Part.eq_some_iff.mpr (hπ_mem k),
    fun k₁ k₂ h ↦ hinj k₁ k₂ (π k₁) (hπ_mem k₁) (h ▸ hπ_mem k₂),
    hpf.anti fun _ ⟨k, hk⟩ ↦ ⟨k, hk ▸ hπ_mem k⟩, fun k ↦ ?_⟩
  obtain ⟨p, hp, hlen, hmem⟩ := hspec k (req k).1 (req k).2 (Part.mem_some _)
  obtain rfl : p = π k := Part.mem_unique hp (hπ_mem k); exact ⟨hlen, hmem⟩

/-- **Kraft–Chaitin Prefix-Complexity Bound (`ℝ≥0∞`, Total Computable Sequence)**. -/
theorem exists_prefixComplexity_le_of_computable_kraft {req : ℕ → ℕ × List Bool}
    (hreq : Computable req) (hkraft : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (req k).1) ≤ 1) :
    ∃ c : ℕ, ∀ k : ℕ, prefixComplexity (req k).2 ≤ (req k).1 + c := by
  obtain ⟨M, π, hM, _, _, _, hspec⟩ := exists_isPrefixFreeMachine_of_computable_kraft hreq hkraft
  obtain ⟨c, hc⟩ := prefixComplexity_le_of_isPrefixFreeMachine hM
  exact ⟨c, fun k ↦ (hspec k).1 ▸ hc (π k) (req k).2 (hspec k).2⟩

private lemma tsum_ennreal_two_inv_pow_le_one_of_real {f : ℕ → ℕ}
    (hsum : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ f k))
    (hkraft : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ f k) ≤ 1) : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ f k) ≤ 1 := by
  have hterm : ∀ k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ f k = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ f k) := fun k ↦ by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum,
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hkraft

/-- **Kraft–Chaitin Theorem for Total Computable Request Sequences (`ℝ`)** (`Summable`-guarded). -/
theorem exists_isPrefixFreeMachine_of_computable_kraft_real {req : ℕ → ℕ × List Bool}
    (hreq : Computable req) (hsum : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (req k).1))
    (hkraft : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (req k).1) ≤ 1) :
    ∃ (M : List Bool → List Bool →. List Bool) (π : ℕ → List Bool),
      IsPrefixFreeMachine M ∧ Computable π ∧ Function.Injective π ∧
        IsPrefixFree (Set.range π) ∧
        ∀ k : ℕ, (π k).length = (req k).1 ∧ (req k).2 ∈ M (π k) [] :=
  exists_isPrefixFreeMachine_of_computable_kraft hreq
    (tsum_ennreal_two_inv_pow_le_one_of_real hsum hkraft)

/-- **Kraft–Chaitin Prefix-Complexity Bound (`ℝ`, Total Sequence)** (`Summable`-guarded). -/
theorem exists_prefixComplexity_le_of_computable_kraft_real {req : ℕ → ℕ × List Bool}
    (hreq : Computable req) (hsum : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (req k).1))
    (hkraft : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (req k).1) ≤ 1) :
    ∃ c : ℕ, ∀ k : ℕ, prefixComplexity (req k).2 ≤ (req k).1 + c :=
  exists_prefixComplexity_le_of_computable_kraft hreq
    (tsum_ennreal_two_inv_pow_le_one_of_real hsum hkraft)

private def decodeExactReq (k : ℕ) : Option (ℕ × List Bool) :=
  (decode (α := ℕ × List Bool) k).bind fun p ↦ if encode p = k then some p else none

private lemma primrec_decodeExactReq : Primrec decodeExactReq :=
  Primrec.option_bind Primrec.decode
    (Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂

private lemma decodeExactReq_eq_some_iff {k : ℕ} {p : ℕ × List Bool} :
    decodeExactReq k = some p ↔ k = encode p := by
  simp only [decodeExactReq, Option.bind_eq_some_iff]
  refine ⟨fun ⟨q, _, h⟩ ↦ ?_, fun h ↦ ⟨p, by simp [h], by simp [h]⟩⟩
  split_ifs at h with heq; exact heq.symm.trans (congr_arg encode (Option.some.inj h))

/-- **Kraft–Chaitin Prefix-Complexity Bound (C.E. Request Set)** for `REPred (· ∈ S)`. -/
theorem exists_prefixComplexity_le_of_rePred_kraft {S : Set (ℕ × List Bool)}
    (hS : REPred (· ∈ S)) (hkraft : (∑' p : S, (2 : ℝ≥0∞)⁻¹ ^ p.val.1) ≤ 1) :
    ∃ c : ℕ, ∀ d σ, (d, σ) ∈ S → prefixComplexity σ ≤ d + c := by
  let req : ℕ →. ℕ × List Bool := fun k ↦ (Part.ofOption (decodeExactReq k)).bind fun p ↦
    (Part.assert (p ∈ S) fun _ ↦ Part.some ()).map fun _ ↦ p
  have hreq : Partrec req := Partrec.bind primrec_decodeExactReq.to_comp.ofOption
    ((hS.comp Computable.snd).map (Computable.snd.comp Computable.fst).to₂).to₂
  have hmem_req : ∀ {k : ℕ} {p : ℕ × List Bool}, p ∈ req k ↔ k = encode p ∧ p ∈ S := by
    intro k p
    simp only [req, Part.mem_bind_iff, Part.mem_ofOption, Option.mem_def,
      decodeExactReq_eq_some_iff, Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff]
    exact ⟨fun ⟨_, hkq, _, ⟨hqS, _⟩, hqp⟩ ↦ ⟨hqp ▸ hkq, hqp ▸ hqS⟩,
      fun ⟨hk, hpS⟩ ↦ ⟨p, hk, (), ⟨hpS, trivial⟩, rfl⟩⟩
  let g : S → ℕ := fun p ↦ encode p.val
  have hg_inj : Function.Injective g := fun _ _ h ↦ Subtype.ext (encode_injective h)
  have hsupp : Function.support (partKraftWeight req) ⊆ Set.range g := fun k hk ↦ by
    rw [Function.mem_support] at hk
    have hdom : (req k).Dom := by by_contra hnd; exact hk (partKraftWeight_of_not_dom hnd)
    rcases Part.dom_iff_mem.mp hdom with ⟨p, hp⟩
    rcases hmem_req.mp hp with ⟨rfl, hpS⟩; exact ⟨⟨p, hpS⟩, rfl⟩
  have htsum_eq : (∑' k : ℕ, partKraftWeight req k) = ∑' p : S, (2 : ℝ≥0∞)⁻¹ ^ p.val.1 :=
    (hg_inj.tsum_eq hsupp).symm.trans <|
      tsum_congr fun p ↦ partKraftWeight_of_mem (hmem_req.mpr ⟨rfl, p.property⟩)
  obtain ⟨c, hc⟩ := exists_prefixComplexity_le_of_partrec_kraft hreq (htsum_eq.trans_le hkraft)
  exact ⟨c, fun d σ hmem ↦ hc (encode (d, σ)) d σ (hmem_req.mpr ⟨rfl, hmem⟩)⟩
end KraftChaitinMachine
end Computability

end
