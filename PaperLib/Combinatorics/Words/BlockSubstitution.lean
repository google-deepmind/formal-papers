module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.Morphic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Word Morphisms, Block Substitutions, and Conjugated Fixed Points

Formal-language symmetry predicates, infinite block-concatenation streams on `ℕ → α`,
divisible-length and even-length submonoids of `FreeMonoid α`, prolongable word morphisms and
their unique pure morphic fixed points, two-block and `k`-block substitutions, morphism
conjugation, the conjugated fixed-point theorem, and binary separation witnesses.

## Main declarations
- `List.IsReversalInvariant`, `List.IsMapInvariant`: language symmetry predicates.
- `InfiniteWord.ConcatStreamsTo`: infinite block concatenation to `ℕ → α`, uniqueness, non-empty
  block simplification, and uniform block-length slice characterization.
- `FreeMonoid.multLengthSubmonoid`, `FreeMonoid.evenLengthSubmonoid`,
  `FreeMonoid.mapsTo_evenLengthSubmonoid_iff`, `FreeMonoid.mapsTo_multLengthSubmonoid_of_mod_eq`,
  `FreeMonoid.IsInfiniteFixedPoint`, `FreeMonoid.IsProlongableAt`, `FreeMonoid.morphicFixedPoint`.
- `FreeMonoid.BlockSubst`, `FreeMonoid.TwoBlockSubst`, `FreeMonoid.BlockSubst.twoBlockEquiv`:
  `eval`, `IsStable` / `IsTwoBlockStable`, `restrictStable`, `compStable`, `ofMorphism`,
  `IsConjugatedTo`, `IsInfiniteFixedPoint`, and `IsConjugatedTo.isInfiniteFixedPoint`.
- `FreeMonoid.TwoBlockSubst.cantorTwoBlockSubst`,
  `FreeMonoid.TwoBlockSubst.boundedSeedTwoBlockSubst`: non-stable conjugated fixed-point witness
  and bounded-seed sharpness counterexample on `Fin 2`.

## References

* Michel Dekking, Mike Keane, *Two-block substitutions and morphic words*, arXiv:2202.13548
  (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Language Symmetry Predicates -/
namespace List
variable {α : Type*}
/-- A language `L : Set (List α)` is reversal-invariant if `w.reverse ∈ L` whenever `w ∈ L`. -/
@[expose] def IsReversalInvariant (L : Set (List α)) : Prop := ∀ w ∈ L, w.reverse ∈ L

theorem isReversalInvariant_def (L : Set (List α)) :
    IsReversalInvariant L = ∀ w ∈ L, w.reverse ∈ L := rfl

@[simp, grind =] theorem isReversalInvariant_iff {L : Set (List α)} :
    IsReversalInvariant L ↔ ∀ w ∈ L, w.reverse ∈ L := Iff.rfl

/-- Under reversal invariance, `w.reverse ∈ L` holds if and only if `w ∈ L`. -/
theorem IsReversalInvariant.mem_reverse_iff {L : Set (List α)} (hL : IsReversalInvariant L)
    {w : List α} : w.reverse ∈ L ↔ w ∈ L :=
  ⟨fun hw ↦ by simpa only [reverse_reverse] using hL w.reverse hw, fun hw ↦ hL w hw⟩

/-- A language `L : Set (List α)` is invariant under `f : α → α` if `w ∈ L → w.map f ∈ L`. -/
@[expose] def IsMapInvariant (f : α → α) (L : Set (List α)) : Prop := ∀ w ∈ L, w.map f ∈ L

theorem isMapInvariant_def (f : α → α) (L : Set (List α)) :
    IsMapInvariant f L = ∀ w ∈ L, w.map f ∈ L := rfl

@[simp, grind =] theorem isMapInvariant_iff {f : α → α} {L : Set (List α)} :
    IsMapInvariant f L ↔ ∀ w ∈ L, w.map f ∈ L := Iff.rfl

/-- For an involutive letter map `f`, invariance of `L` under `f` implies `w.map f ∈ L ↔ w ∈ L`. -/
theorem IsMapInvariant.mem_map_iff {f : α → α} {L : Set (List α)} (hL : IsMapInvariant f L)
    (hf : Function.Involutive f) {w : List α} : w.map f ∈ L ↔ w ∈ L := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ hL w hw⟩
  have hff : (w.map f).map f = w := by rw [List.map_map, hf.comp_self, List.map_id]
  exact hff ▸ hL (w.map f) hw

end List
/-! ### 2. Infinite Word Concatenation Streams -/
namespace InfiniteWord
variable {α : Type*}

/-- A block sequence `u : ℕ → List α` concatenates to `y : ℕ → α` if every partial concatenation
`(List.range M).flatMap u` matches a prefix of `y` and these lengths grow without bound. -/
@[expose] def ConcatStreamsTo (u : ℕ → List α) (y : ℕ → α) : Prop :=
  (∀ M : ℕ, List.infPrefix y ((List.range M).flatMap u).length = (List.range M).flatMap u) ∧
    ∀ N : ℕ, ∃ M : ℕ, N ≤ ((List.range M).flatMap u).length

theorem concatStreamsTo_def (u : ℕ → List α) (y : ℕ → α) : ConcatStreamsTo u y =
    ((∀ M : ℕ, List.infPrefix y ((List.range M).flatMap u).length = (List.range M).flatMap u) ∧
      ∀ N : ℕ, ∃ M : ℕ, N ≤ ((List.range M).flatMap u).length) := rfl

@[simp, grind =] theorem concatStreamsTo_iff {u : ℕ → List α} {y : ℕ → α} : ConcatStreamsTo u y ↔
    (∀ M : ℕ, List.infPrefix y ((List.range M).flatMap u).length = (List.range M).flatMap u) ∧
      ∀ N : ℕ, ∃ M : ℕ, N ≤ ((List.range M).flatMap u).length := Iff.rfl

/-- At most one right-infinite word `y` can be the infinite concatenation of `u : ℕ → List α`. -/
theorem ConcatStreamsTo.eq {u : ℕ → List α} {y₁ y₂ : ℕ → α}
    (h₁ : ConcatStreamsTo u y₁) (h₂ : ConcatStreamsTo u y₂) : y₁ = y₂ := by
  funext n; obtain ⟨M, hM⟩ := h₁.2 (n + 1)
  have hn : n < ((List.range M).flatMap u).length := by omega
  have hget := congrArg (fun l ↦ l[n]?) ((h₁.1 M).trans (h₂.1 M).symm)
  simpa only [List.getElem?_infPrefix, hn, ↓reduceIte, Option.some.injEq] using hget

private lemma le_length_flatMap_range_of_ne_nil {u : ℕ → List α} (hu : ∀ m : ℕ, u m ≠ []) :
    ∀ M : ℕ, M ≤ ((List.range M).flatMap u).length
  | 0 => Nat.zero_le _
  | M + 1 => by
    have hpos := List.length_pos_iff.mpr (hu M); have ih := le_length_flatMap_range_of_ne_nil hu M
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]; omega

/-- When every block `u m` is non-empty, `ConcatStreamsTo u y` reduces to prefix agreement. -/
theorem concatStreamsTo_iff_of_ne_nil {u : ℕ → List α} {y : ℕ → α} (hu : ∀ m : ℕ, u m ≠ []) :
    ConcatStreamsTo u y ↔
      ∀ M : ℕ, List.infPrefix y ((List.range M).flatMap u).length = (List.range M).flatMap u :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun N ↦ ⟨N, le_length_flatMap_range_of_ne_nil hu N⟩⟩⟩

private lemma length_flatMap_range_of_length_eq {u : ℕ → List α} {L : ℕ}
    (hu : ∀ m : ℕ, (u m).length = L) : ∀ M : ℕ, ((List.range M).flatMap u).length = L * M
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, length_flatMap_range_of_length_eq hu M, hu M, Nat.mul_succ]

/-- For uniform positive block length `L`, `ConcatStreamsTo u y` holds iff every `m`-th slice of
length `L` in `y` equals `u m`. -/
theorem concatStreamsTo_iff_of_length_eq {u : ℕ → List α} {y : ℕ → α} {L : ℕ}
    (hL : 0 < L) (hu : ∀ m : ℕ, (u m).length = L) :
    ConcatStreamsTo u y ↔ ∀ m : ℕ, List.infSlice y (L * m) L = u m := by
  refine ⟨fun h m ↦ ?_, fun hy ↦ ⟨fun M ↦ ?_, fun N ↦ ⟨N, ?_⟩⟩⟩
  · have h1 := h.1 (m + 1)
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.infPrefix_add, h.1 m, length_flatMap_range_of_length_eq hu m,
      hu m] at h1
    exact List.append_cancel_left h1
  · rw [length_flatMap_range_of_length_eq hu M]; induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ, List.infPrefix_add, ih, hy M, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · rw [length_flatMap_range_of_length_eq hu N]; exact Nat.le_mul_of_pos_left N hL

end InfiniteWord

/-! ### 3. Divisible-Length Submonoids and Morphism Fixed Points -/
namespace FreeMonoid
section Morphisms
variable {α : Type*}
/-- The submonoid of `FreeMonoid α` consisting of words whose length is divisible by `k`. -/
@[expose] def multLengthSubmonoid (k : ℕ) (α : Type*) : Submonoid (FreeMonoid α) where
  carrier := {w : FreeMonoid α | k ∣ w.toList.length}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    simpa only [Set.mem_ofPred_eq, toList_mul, List.length_append] using Nat.dvd_add hx hy

@[simp, grind =] theorem mem_multLengthSubmonoid_iff {k : ℕ} {w : FreeMonoid α} :
    w ∈ multLengthSubmonoid k α ↔ k ∣ w.toList.length := Iff.rfl

/-- The submonoid of `FreeMonoid α` consisting of words of even length. -/
@[expose] def evenLengthSubmonoid (α : Type*) : Submonoid (FreeMonoid α) where
  carrier := {w : FreeMonoid α | Even w.toList.length}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    simpa only [Set.mem_ofPred_eq, toList_mul, List.length_append] using hx.add hy

@[simp, grind =] theorem mem_evenLengthSubmonoid_iff {w : FreeMonoid α} :
    w ∈ evenLengthSubmonoid α ↔ Even w.toList.length := Iff.rfl

/-- The even-length submonoid coincides with `multLengthSubmonoid 2 α`. -/
theorem evenLengthSubmonoid_eq_multLengthSubmonoid_two (α : Type*) :
    evenLengthSubmonoid α = multLengthSubmonoid 2 α := by
  ext w; simp only [mem_evenLengthSubmonoid_iff, mem_multLengthSubmonoid_iff, even_iff_two_dvd]

private lemma length_apply_ofList_mod_eq {σ : Monoid.End (FreeMonoid α)} {k r : ℕ}
    (h : ∀ a : α, (σ (.of a)).toList.length % k = r) :
    ∀ l : List α, (σ (ofList l)).toList.length % k = (l.length * r) % k
  | [] => by simp
  | a :: t => by
    have hr : r % k = r := by rw [← h a, Nat.mod_mod]
    rw [ofList_cons, map_mul, toList_mul, List.length_append, Nat.add_mod, h a,
      length_apply_ofList_mod_eq h t, List.length_cons, Nat.succ_mul, add_comm (t.length * r) r,
      Nat.add_mod r (t.length * r) k, hr]

/-- If every letter image `σ (.of a)` has length congruent to `r` modulo `k`, then `σ` preserves
`multLengthSubmonoid k α`. -/
theorem mapsTo_multLengthSubmonoid_of_mod_eq {σ : Monoid.End (FreeMonoid α)} {k r : ℕ}
    (h : ∀ a : α, (σ (.of a)).toList.length % k = r) :
    (multLengthSubmonoid k α).map σ ≤ multLengthSubmonoid k α := by
  intro x hx; rcases Submonoid.mem_map.mp hx with ⟨w, hw, rfl⟩
  rw [mem_multLengthSubmonoid_iff] at hw ⊢; rcases hw with ⟨q, hq⟩; apply Nat.dvd_of_mod_eq_zero
  have hmod := length_apply_ofList_mod_eq h w.toList
  rw [ofList_toList, hq, mul_assoc] at hmod; rw [hmod, Nat.mul_mod_right]

/-- A word morphism `σ` preserves `evenLengthSubmonoid α` iff all letter images `σ (.of a)` share
the same length parity modulo `2`. -/
theorem mapsTo_evenLengthSubmonoid_iff {σ : Monoid.End (FreeMonoid α)} :
    (evenLengthSubmonoid α).map σ ≤ evenLengthSubmonoid α ↔
      ∀ a b : α, (σ (.of a)).toList.length % 2 = (σ (.of b)).toList.length % 2 := by
  refine ⟨fun h a b ↦ ?_, fun h ↦ ?_⟩
  · have hσab := h (Submonoid.mem_map_of_mem σ (by simp : .of a * .of b ∈ evenLengthSubmonoid α))
    rw [mem_evenLengthSubmonoid_iff, map_mul, toList_mul, List.length_append, Nat.even_iff] at hσab
    omega
  · rw [evenLengthSubmonoid_eq_multLengthSubmonoid_two]
    by_cases hne : Nonempty α
    · obtain ⟨a₀⟩ := hne; exact mapsTo_multLengthSubmonoid_of_mod_eq fun a ↦ h a a₀
    · intro x hx; rcases Submonoid.mem_map.mp hx with ⟨w, _, rfl⟩
      have : IsEmpty α := not_nonempty_iff.mp hne
      rw [Subsingleton.elim w 1, map_one]; exact one_mem _

private lemma end_pow_succ_apply {M : Type*} [Monoid M] (σ : Monoid.End M) (n : ℕ) (x : M) :
    σ ((σ ^ n) x) = (σ ^ (n + 1)) x := by rw [pow_succ']; rfl

private lemma toList_hom_infPrefix (σ : Monoid.End (FreeMonoid α)) (x : ℕ → α) (M : ℕ) :
    (σ (ofList (List.infPrefix x M))).toList =
      (List.range M).flatMap (fun m ↦ (σ (.of (x m))).toList) := by
  rw [← WordMorphism.expand_ofEnd, WordMorphism.expand_def, List.infPrefix_def,
    List.flatMap_map]; rfl

private lemma prefix_toList_hom_of_prefix (σ : Monoid.End (FreeMonoid α)) {u v : List α}
    (huv : u <+: v) : (σ (ofList u)).toList <+: (σ (ofList v)).toList := by
  rw [← WordMorphism.expand_ofEnd, ← WordMorphism.expand_ofEnd]
  exact (WordMorphism.ofEnd σ).expand_prefix_of_prefix huv

private lemma infPrefix_eq_of_prefix_infPrefix {x : ℕ → α} {u : List α} {K : ℕ}
    (h : u <+: List.infPrefix x K) : List.infPrefix x u.length = u := by
  have hle : u.length ≤ K := by have := h.length_le; rwa [List.length_infPrefix] at this
  rcases h with ⟨t, ht⟩
  simpa only [List.infPrefix_take, Nat.min_eq_left hle, List.take_left] using
    congrArg (List.take u.length) ht.symm

/-- A right-infinite word `x : ℕ → α` is an infinite fixed point of `σ : Monoid.End (FreeMonoid α)`
if concatenating `(σ (.of (x m))).toList` for `m = 0, 1, 2, ...` streams to `x`. -/
@[expose] def IsInfiniteFixedPoint (σ : Monoid.End (FreeMonoid α)) (x : ℕ → α) : Prop :=
  InfiniteWord.ConcatStreamsTo (fun m ↦ (WordMorphism.ofEnd σ).mapLetter (x m)) x

theorem isInfiniteFixedPoint_def (σ : Monoid.End (FreeMonoid α)) (x : ℕ → α) :
    IsInfiniteFixedPoint σ x =
      InfiniteWord.ConcatStreamsTo (fun m ↦ (σ (.of (x m))).toList) x := rfl

@[simp, grind =] theorem isInfiniteFixedPoint_iff {σ : Monoid.End (FreeMonoid α)} {x : ℕ → α} :
    IsInfiniteFixedPoint σ x ↔
      InfiniteWord.ConcatStreamsTo (fun m ↦ (σ (.of (x m))).toList) x := Iff.rfl

/-- Applying `σ ^ n` to any finite prefix `w` of an infinite fixed point `x` yields a prefix
of `x`. -/
theorem IsInfiniteFixedPoint.infPrefix_pow_ofList {σ : Monoid.End (FreeMonoid α)} {x : ℕ → α}
    (hx : IsInfiniteFixedPoint σ x) {m : ℕ} {w : List α} (hw : List.infPrefix x m = w) (n : ℕ) :
    List.infPrefix x (((σ ^ n) (ofList w)).toList.length) = ((σ ^ n) (ofList w)).toList := by
  have hstep : ∀ {k : ℕ} {u : List α}, List.infPrefix x k = u →
      List.infPrefix x (σ (ofList u)).toList.length = (σ (ofList u)).toList := by
    intro k u hu; rw [← hu, toList_hom_infPrefix]; exact hx.1 k
  induction n with
  | zero =>
    have hlen : w.length = m := by rw [← hw, List.length_infPrefix]
    simpa only [pow_zero, Monoid.End.coe_one, id_eq, toList_ofList, hlen] using hw
  | succ n ih => rw [← end_pow_succ_apply, ← ofList_toList ((σ ^ n) (ofList w))]; exact hstep ih

/-- A word morphism `σ` is prolongable at `a : α` if `(σ (.of a)).toList` starts with `a` and the
iterate lengths `((σ ^ n) (.of a)).toList.length` are unbounded. -/
@[expose] def IsProlongableAt (σ : Monoid.End (FreeMonoid α)) (a : α) : Prop :=
  (WordMorphism.ofEnd σ).IsProlongable a

@[grind =] theorem isProlongableAt_iff {σ : Monoid.End (FreeMonoid α)} {a : α} :
    IsProlongableAt σ a ↔
      [a] <+: (σ (.of a)).toList ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ ((σ ^ n) (.of a)).toList.length := by
  rw [IsProlongableAt, WordMorphism.isProlongable_iff, WordMorphism.ofEnd_mapLetter]
  refine and_congr Iff.rfl ⟨fun h N ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h N; exact ⟨k, by simpa only [WordMorphism.iterWord_ofEnd] using hk.le⟩
  · obtain ⟨k, hk⟩ := h (n + 1)
    exact ⟨k, by simpa only [WordMorphism.iterWord_ofEnd] using Nat.lt_of_succ_le hk⟩

theorem isProlongableAt_def (σ : Monoid.End (FreeMonoid α)) (a : α) : IsProlongableAt σ a =
    ([a] <+: (σ (.of a)).toList ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ ((σ ^ n) (.of a)).toList.length) :=
  propext isProlongableAt_iff

private lemma length_le_length_pow_apply_of_nonErasing {σ : Monoid.End (FreeMonoid α)}
    (hne : ∀ b : α, (σ (.of b)).toList ≠ []) :
    ∀ (n : ℕ) (u : FreeMonoid α), u.toList.length ≤ ((σ ^ n) u).toList.length
  | 0, _ => by simp
  | n + 1, u => by
    have h1 : ∀ v : FreeMonoid α, v.toList.length ≤ (σ v).toList.length := fun v ↦ by
      induction v using FreeMonoid.inductionOn' with
      | one => simp
      | of_mul b w ih =>
        have hb := List.length_pos_iff.mpr (hne b)
        rw [toList_of_mul, List.length_cons, map_mul, toList_mul, List.length_append]; omega
    rw [← end_pow_succ_apply]; exact (length_le_length_pow_apply_of_nonErasing hne n u).trans (h1 _)

/-- Any non-erasing morphism `σ` with `[a] <+: (σ (.of a)).toList` and
`2 ≤ (σ (.of a)).toList.length` is prolongable at `a`. -/
theorem IsProlongableAt.of_nonErasing {σ : Monoid.End (FreeMonoid α)} {a : α}
    (hne : ∀ b : α, (σ (.of b)).toList ≠ []) (hpref : [a] <+: (σ (.of a)).toList)
    (hlen : 2 ≤ (σ (.of a)).toList.length) : IsProlongableAt σ a := by
  refine ⟨hpref, fun N ↦ ⟨N, ?_⟩⟩; rcases hpref with ⟨t, ht⟩
  have htlen : 1 ≤ t.length := by rw [← ht, List.singleton_append, List.length_cons] at hlen; omega
  have hσa : σ (.of a) = .of a * ofList t := by
    rw [← ofList_toList (σ (.of a)), ← ht, List.singleton_append, ofList_cons]
  suffices ∀ n : ℕ, n + 1 ≤ ((σ ^ n) (.of a)).toList.length by
    rw [WordMorphism.iterWord_ofEnd]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (this N)
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Monoid.End.coe_mul, Function.comp_apply, hσa, map_mul, toList_mul,
      List.length_append]
    have ht_grow := length_le_length_pow_apply_of_nonErasing hne n (ofList t)
    rw [toList_ofList] at ht_grow; omega

/-- The unique right-infinite morphic word `σ^ω(a)` generated by iterating `σ` from `a`. -/
@[expose] noncomputable def morphicFixedPoint (σ : Monoid.End (FreeMonoid α)) (a : α)
    (h : IsProlongableAt σ a) : ℕ → α :=
  (WordMorphism.ofEnd σ).fixedPoint h

/-- Every iterate `((σ ^ n) (.of a)).toList` equals the matching prefix of `morphicFixedPoint`. -/
theorem infPrefix_morphicFixedPoint (σ : Monoid.End (FreeMonoid α)) (a : α)
    (h : IsProlongableAt σ a) (n : ℕ) :
    List.infPrefix (morphicFixedPoint σ a h) ((σ ^ n) (.of a)).toList.length =
      ((σ ^ n) (.of a)).toList := by
  simpa only [morphicFixedPoint, WordMorphism.iterWord_ofEnd] using
    WordMorphism.infPrefix_fixedPoint_iterWord h n

/-- The initial letter of `morphicFixedPoint σ a h` is `a`. -/
@[simp, grind =] theorem morphicFixedPoint_zero (σ : Monoid.End (FreeMonoid α)) (a : α)
    (h : IsProlongableAt σ a) : morphicFixedPoint σ a h 0 = a :=
  WordMorphism.fixedPoint_zero h

/-- `morphicFixedPoint σ a h` is an infinite fixed point of `σ`. -/
theorem isInfiniteFixedPoint_morphicFixedPoint (σ : Monoid.End (FreeMonoid α)) (a : α)
    (h : IsProlongableAt σ a) : IsInfiniteFixedPoint σ (morphicFixedPoint σ a h) := by
  set x := morphicFixedPoint σ a h
  refine isInfiniteFixedPoint_iff.2 ⟨fun M ↦ ?_, fun N ↦ ?_⟩
  · rw [← toList_hom_infPrefix]; obtain ⟨k, hk⟩ := h.2 M
    have hpref : List.infPrefix x M <+: ((σ ^ k) (.of a)).toList := by
      rw [← infPrefix_morphicFixedPoint σ a h k]
      exact List.infPrefix_prefix_of_le (by simpa only [WordMorphism.iterWord_ofEnd] using hk.le)
    have hσpref := prefix_toList_hom_of_prefix σ hpref
    rw [ofList_toList, end_pow_succ_apply, ← infPrefix_morphicFixedPoint σ a h (k + 1)] at hσpref
    exact infPrefix_eq_of_prefix_infPrefix hσpref
  · obtain ⟨k, hk⟩ := h.2 N; refine ⟨((σ ^ k) (.of a)).toList.length, ?_⟩
    rw [← toList_hom_infPrefix, infPrefix_morphicFixedPoint, ofList_toList, end_pow_succ_apply]
    have hsucc : ((σ ^ k) (.of a)).toList <+: ((σ ^ (k + 1)) (.of a)).toList := by
      simpa only [WordMorphism.iterWord_ofEnd] using h.iterWord_isPrefix_succ k
    exact (by simpa only [WordMorphism.iterWord_ofEnd] using hk.le :
      N ≤ ((σ ^ k) (.of a)).toList.length).trans hsucc.length_le

/-- Any infinite fixed point `y` of `σ` with `y 0 = a` equals `morphicFixedPoint σ a h`. -/
theorem eq_morphicFixedPoint_of_isInfiniteFixedPoint {σ : Monoid.End (FreeMonoid α)} {a : α}
    (h : IsProlongableAt σ a) {y : ℕ → α} (hy : IsInfiniteFixedPoint σ y) (hy0 : y 0 = a) :
    y = morphicFixedPoint σ a h :=
  (WordMorphism.eq_fixedPoint_iff h).2 fun k ↦ by
    have h1 : List.infPrefix y 1 = [a] := by rw [List.infPrefix_one, hy0]
    simpa only [WordMorphism.iterWord_ofEnd, ofList_singleton] using hy.infPrefix_pow_ofList h1 k
end Morphisms
/-! ### 4. General `k`-Block Substitutions and the Conjugated Fixed-Point Theorem -/
/-- A two-block substitution on `α`, mapping each ordered pair `(a, b)` to `FreeMonoid α`. -/
@[ext] structure TwoBlockSubst (α : Type*) where
  /-- The image word assigned to the two-letter block `ab`. -/
  mapPair : α → α → FreeMonoid α

/-- A `k`-block substitution on `α`, mapping each `k`-block `Fin k → α` to `FreeMonoid α`. -/
@[ext] structure BlockSubst (k : ℕ) (α : Type*) where
  /-- The image word assigned to the `k`-letter block `b : Fin k → α`. -/
  blockMap : (Fin k → α) → FreeMonoid α
namespace BlockSubst
variable {k : ℕ} {α : Type*}
/-- Canonical equivalence between `TwoBlockSubst α` and `BlockSubst 2 α`. -/
@[expose] def twoBlockEquiv : TwoBlockSubst α ≃ BlockSubst 2 α where
  toFun κ := ⟨fun b ↦ κ.mapPair (b 0) (b 1)⟩
  invFun κ := ⟨fun a b ↦ κ.blockMap fun i ↦ if i.val = 0 then a else b⟩
  left_inv κ := by ext a b; rfl
  right_inv κ := by
    ext b : 2; refine congrArg κ.blockMap (funext fun i ↦ ?_)
    rcases i with ⟨_ | _ | i, hi⟩ <;> first | rfl | omega

@[simp, grind =] theorem twoBlockEquiv_apply_blockMap (κ : TwoBlockSubst α) (b : Fin 2 → α) :
    (twoBlockEquiv κ).blockMap b = κ.mapPair (b 0) (b 1) := rfl

@[simp, grind =] theorem twoBlockEquiv_symm_apply_mapPair (κ : BlockSubst 2 α) (a b : α) :
    (twoBlockEquiv.symm κ).mapPair a b = κ.blockMap (fun i ↦ if i.val = 0 then a else b) := rfl

/-- Evaluate a `k`-block substitution `κ` (`0 < k`) as a monoid homomorphism on
`multLengthSubmonoid k α`. -/
@[expose] def eval (κ : BlockSubst k α) (hk : 0 < k) : multLengthSubmonoid k α →* FreeMonoid α where
  toFun w := (List.ofFn fun i : Fin (w.val.toList.length / k) ↦
    κ.blockMap fun j : Fin k ↦ w.val.toList[k * i.val + j.val]'(by
      have h1 : k * (i.val + 1) ≤ k * (w.val.toList.length / k) := Nat.mul_le_mul_left k i.isLt
      have h2 := Nat.mul_div_le w.val.toList.length k
      have h3 : k * i.val + k = k * (i.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have hj := j.isLt; omega)).prod
  map_one' := by simp
  map_mul' u v := by
    have huv : (↑(u * v) : FreeMonoid α).toList = u.val.toList ++ v.val.toList := rfl
    rcases u.property with ⟨m₁, hm₁⟩
    have hdiv₁ : u.val.toList.length / k = m₁ := by rw [hm₁, Nat.mul_div_right _ hk]
    have hdiv : (u.val.toList.length + v.val.toList.length) / k =
        u.val.toList.length / k + v.val.toList.length / k := by rw [hdiv₁, hm₁, Nat.mul_add_div hk]
    change (List.ofFn _).prod = (List.ofFn _).prod * (List.ofFn _).prod
    rw [← List.prod_append]; congr 1
    apply List.ext_getElem (by simp only [List.length_ofFn, List.length_append, huv, hdiv])
    intro p hp₁ hp₂; rw [List.getElem_ofFn]
    by_cases hp : p < u.val.toList.length / k
    · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using hp), List.getElem_ofFn]
      refine congrArg κ.blockMap (funext fun j ↦ ?_)
      have h1 : k * (p + 1) ≤ k * m₁ := Nat.mul_le_mul_left k (by omega)
      have h3 : k * p + k = k * (p + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have hj := j.isLt; simpa only [huv] using List.getElem_append_left (by omega)
    · rw [List.getElem_append_right (by simpa only [List.length_ofFn] using Nat.not_lt.mp hp),
        List.getElem_ofFn]
      refine congrArg κ.blockMap (funext fun j ↦ ?_); simp only [List.length_ofFn]
      have hl₁_eq : u.val.toList.length = k * (u.val.toList.length / k) := by rw [hdiv₁]; exact hm₁
      have hkle : u.val.toList.length ≤ k * p := by
        rw [hl₁_eq]; exact Nat.mul_le_mul_left k (Nat.not_lt.mp hp)
      simp_rw [huv]; rw [List.getElem_append_right (by omega)]; congr 1
      have hp_sub : k * (p - u.val.toList.length / k) = k * p - u.val.toList.length := by
        rw [Nat.mul_sub_left_distrib, ← hl₁_eq]
      omega

@[simp, grind =] theorem eval_ofFn (κ : BlockSubst k α) (hk : 0 < k) (b : Fin k → α)
    (hb : ofList (List.ofFn b) ∈ multLengthSubmonoid k α) :
    κ.eval hk ⟨ofList (List.ofFn b), hb⟩ = κ.blockMap b := by
  dsimp only [eval, MonoidHom.coe_mk, OneHom.coe_mk, toList_ofList]
  suffices h1 : (List.ofFn fun i : Fin ((List.ofFn b).length / k) ↦
      κ.blockMap fun j : Fin k ↦ (List.ofFn b)[k * i.val + j.val]'(by
        have h1 : k * (i.val + 1) ≤ k * ((List.ofFn b).length / k) := Nat.mul_le_mul_left k i.isLt
        have h2 := Nat.mul_div_le (List.ofFn b).length k
        have h3 : k * i.val + k = k * (i.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
        have hj := j.isLt; omega)) = [κ.blockMap b] by rw [h1, List.prod_singleton]
  apply List.ext_getElem (by simp only [List.length_ofFn, Nat.div_self hk, List.length_singleton])
  intro p hp₁ _; have hp0 : p = 0 := by simp only [List.length_ofFn, Nat.div_self hk] at hp₁; omega
  subst hp0; rw [List.getElem_ofFn, List.getElem_singleton]
  exact congrArg κ.blockMap (funext fun j ↦ by simp)

private lemma multLengthSubmonoid_induction (hk : 0 < k) (w : multLengthSubmonoid k α)
    (P : multLengthSubmonoid k α → Prop) (h1 : P 1)
    (hmul : ∀ (b : Fin k → α) (u : multLengthSubmonoid k α),
      P u → P (⟨ofList (List.ofFn b), by simp⟩ * u)) : P w := by
  suffices ∀ (m : ℕ) (l : List α) (_ : l.length = k * m)
      (hw : ofList l ∈ multLengthSubmonoid k α), P ⟨ofList l, hw⟩ by
    rcases w with ⟨w, m, hm⟩; simpa only [ofList_toList] using this m w.toList hm
      (by rw [mem_multLengthSubmonoid_iff, toList_ofList, hm]; exact dvd_mul_right k m)
  intro m; induction m with
  | zero =>
    intro l hl hw; have hnil : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst hnil; exact h1
  | succ m ih =>
    intro l hl hw; have hkle : k ≤ l.length := by rw [hl, Nat.mul_succ]; omega
    let b : Fin k → α := fun j ↦ l[j.val]'(lt_of_lt_of_le j.isLt hkle)
    have htake : l.take k = List.ofFn b :=
      List.ext_getElem (by simp [Nat.min_eq_left hkle]) fun j _ _ ↦ by simp [b]
    have hdrop_len : (l.drop k).length = k * m := by rw [List.length_drop, hl, Nat.mul_succ]; omega
    have hdrop_mem : ofList (l.drop k) ∈ multLengthSubmonoid k α := by
      rw [mem_multLengthSubmonoid_iff, toList_ofList, hdrop_len]; exact dvd_mul_right k m
    let _ := hk; have heq : l = List.ofFn b ++ l.drop k := by rw [← htake, List.take_append_drop]
    rw [show (⟨ofList l, hw⟩ : multLengthSubmonoid k α) =
      ⟨ofList (List.ofFn b), by simp⟩ * ⟨ofList (l.drop k), hdrop_mem⟩ from
        Subtype.ext (FreeMonoid.ext heq)]
    exact hmul b ⟨ofList (l.drop k), hdrop_mem⟩ (ih (l.drop k) hdrop_len hdrop_mem)

private lemma multLengthSubmonoid_hom_ext {M : Type*} [Monoid M] (hk : 0 < k)
    {f g : multLengthSubmonoid k α →* M}
    (h : ∀ b : Fin k → α, f ⟨ofList (List.ofFn b), by simp⟩ = g ⟨ofList (List.ofFn b), by simp⟩) :
    f = g := by
  ext w; refine multLengthSubmonoid_induction hk w (fun u ↦ f u = g u) (by rw [map_one, map_one])
    fun b u ih ↦ by rw [map_mul, map_mul, h b, ih]

/-- A `k`-block substitution `κ` (`0 < k`) is stable if it preserves `multLengthSubmonoid k α`. -/
@[expose] def IsStable (κ : BlockSubst k α) (hk : 0 < k) : Prop :=
  ∀ w : multLengthSubmonoid k α, κ.eval hk w ∈ multLengthSubmonoid k α

@[simp, grind =] theorem isStable_iff_forall_block {κ : BlockSubst k α} {hk : 0 < k} :
    κ.IsStable hk ↔ ∀ b : Fin k → α, k ∣ (κ.blockMap b).toList.length :=
  ⟨fun h b ↦ by
      have hb : ofList (List.ofFn b) ∈ multLengthSubmonoid k α := by simp
      simpa only [eval_ofFn, mem_multLengthSubmonoid_iff] using h ⟨ofList (List.ofFn b), hb⟩,
    fun h w ↦ multLengthSubmonoid_induction hk w (fun u ↦ κ.eval hk u ∈ multLengthSubmonoid k α)
      (by rw [map_one]; exact one_mem _) fun b _ ih ↦ by
        rw [map_mul, eval_ofFn]; exact mul_mem (h b) ih⟩

/-- Restrict a `k`-block-stable substitution `κ` to `Monoid.End (multLengthSubmonoid k α)`. -/
@[expose] def restrictStable (κ : BlockSubst k α) (hk : 0 < k) (h : κ.IsStable hk) :
    Monoid.End (multLengthSubmonoid k α) := (κ.eval hk).codRestrict (multLengthSubmonoid k α) h

@[simp, grind =] theorem coe_restrictStable_apply (κ : BlockSubst k α) (hk : 0 < k)
    (h : κ.IsStable hk) (w : multLengthSubmonoid k α) :
    ((κ.restrictStable hk h w : multLengthSubmonoid k α) : FreeMonoid α) = κ.eval hk w := rfl

/-- Compose a `k`-block substitution `κ₁` with a `k`-block-stable substitution `κ₂`. -/
@[expose] def compStable (κ₁ κ₂ : BlockSubst k α) (hk : 0 < k) (h₂ : κ₂.IsStable hk) :
    BlockSubst k α where
  blockMap b := κ₁.eval hk (κ₂.restrictStable hk h₂ ⟨ofList (List.ofFn b), by simp⟩)

@[simp, grind =] theorem compStable_blockMap (κ₁ κ₂ : BlockSubst k α) (hk : 0 < k)
    (h₂ : κ₂.IsStable hk) (b : Fin k → α) : (κ₁.compStable κ₂ hk h₂).blockMap b =
      κ₁.eval hk (κ₂.restrictStable hk h₂ ⟨ofList (List.ofFn b), by simp⟩) := rfl

@[simp, grind =] theorem compStable_eval (κ₁ κ₂ : BlockSubst k α) (hk : 0 < k)
    (h₂ : κ₂.IsStable hk) (w : multLengthSubmonoid k α) :
    (κ₁.compStable κ₂ hk h₂).eval hk w = κ₁.eval hk (κ₂.restrictStable hk h₂ w) :=
  DFunLike.congr_fun (multLengthSubmonoid_hom_ext (M := FreeMonoid α) hk
    (g := MonoidHom.comp (κ₁.eval hk) (κ₂.restrictStable hk h₂)) fun b ↦ eval_ofFn _ hk b _) w

/-- View a word morphism `σ : Monoid.End (FreeMonoid α)` as a `k`-block substitution. -/
@[expose] def ofMorphism (k : ℕ) (σ : Monoid.End (FreeMonoid α)) : BlockSubst k α where
  blockMap b := σ (ofList (List.ofFn b))

@[simp, grind =] theorem ofMorphism_blockMap (k : ℕ) (σ : Monoid.End (FreeMonoid α))
    (b : Fin k → α) : (ofMorphism k σ).blockMap b = σ (ofList (List.ofFn b)) := rfl

@[simp, grind =] theorem ofMorphism_eval (hk : 0 < k) (σ : Monoid.End (FreeMonoid α))
    (w : multLengthSubmonoid k α) : (ofMorphism k σ).eval hk w = σ w.val :=
  DFunLike.congr_fun (multLengthSubmonoid_hom_ext (M := FreeMonoid α) hk
    (g := MonoidHom.comp σ (multLengthSubmonoid k α).subtype) fun b ↦ eval_ofFn _ hk b _) w

/-- `(ofMorphism k σ).IsStable hk` holds iff `σ` preserves `multLengthSubmonoid k α`. -/
theorem isStable_ofMorphism_iff (hk : 0 < k) {σ : Monoid.End (FreeMonoid α)} :
    (ofMorphism k σ).IsStable hk ↔ (multLengthSubmonoid k α).map σ ≤ multLengthSubmonoid k α :=
  ⟨fun h _ ⟨w, hw, hw'⟩ ↦ hw' ▸ by simpa only [ofMorphism_eval] using h ⟨w, hw⟩,
    fun h w ↦ by rw [ofMorphism_eval]; exact h (Submonoid.mem_map_of_mem σ w.property)⟩

/-- A `k`-block substitution `κ` (`0 < k`) is conjugated to `σ` if `σ` preserves
`multLengthSubmonoid k α` and `κ.eval hk` intertwines `σ` on `multLengthSubmonoid k α`. -/
@[expose] def IsConjugatedTo (κ : BlockSubst k α) (hk : 0 < k)
    (σ : Monoid.End (FreeMonoid α)) : Prop :=
  (multLengthSubmonoid k α).map σ ≤ multLengthSubmonoid k α ∧
    ∀ (w : FreeMonoid α) (hw : w ∈ multLengthSubmonoid k α)
      (hσw : σ w ∈ multLengthSubmonoid k α), κ.eval hk ⟨σ w, hσw⟩ = σ (κ.eval hk ⟨w, hw⟩)

theorem isConjugatedTo_def (κ : BlockSubst k α) (hk : 0 < k) (σ : Monoid.End (FreeMonoid α)) :
    κ.IsConjugatedTo hk σ = ((multLengthSubmonoid k α).map σ ≤ multLengthSubmonoid k α ∧
      ∀ (w : FreeMonoid α) (hw : w ∈ multLengthSubmonoid k α)
        (hσw : σ w ∈ multLengthSubmonoid k α),
        κ.eval hk ⟨σ w, hσw⟩ = σ (κ.eval hk ⟨w, hw⟩)) := rfl

/-- Commutation of `κ.eval hk` and `σ` on `multLengthSubmonoid k α` reduces to `b : Fin k → α`. -/
theorem isConjugatedTo_iff_forall_block {κ : BlockSubst k α} {hk : 0 < k}
    {σ : Monoid.End (FreeMonoid α)} :
    κ.IsConjugatedTo hk σ ↔ (multLengthSubmonoid k α).map σ ≤ multLengthSubmonoid k α ∧
      ∀ (b : Fin k → α) (hσ : σ (ofList (List.ofFn b)) ∈ multLengthSubmonoid k α),
        κ.eval hk ⟨σ (ofList (List.ofFn b)), hσ⟩ = σ (κ.blockMap b) := by
  refine ⟨fun ⟨hmap, hcomm⟩ ↦ ⟨hmap, fun b hσ ↦ ?_⟩,
    fun ⟨hmap, hblk⟩ ↦ ⟨hmap, fun w hw hσw ↦ ?_⟩⟩
  · have hb : ofList (List.ofFn b) ∈ multLengthSubmonoid k α := by simp
    rw [← eval_ofFn κ hk b hb]; exact hcomm (ofList (List.ofFn b)) hb hσ
  · let σRes : multLengthSubmonoid k α →* multLengthSubmonoid k α :=
      (MonoidHom.domRestrict σ (multLengthSubmonoid k α)).codRestrict (multLengthSubmonoid k α)
        fun x ↦ hmap (Submonoid.mem_map_of_mem σ x.property)
    have heq : (κ.eval hk).comp σRes = MonoidHom.comp σ (κ.eval hk) :=
      multLengthSubmonoid_hom_ext hk fun b ↦ by
        change κ.eval hk ⟨σ (ofList (List.ofFn b)), _⟩ = σ (κ.eval hk ⟨ofList (List.ofFn b), _⟩)
        rw [eval_ofFn]; exact hblk b (hmap (Submonoid.mem_map_of_mem σ (by simp)))
    exact DFunLike.congr_fun heq ⟨w, hw⟩

/-- If `κ` is conjugated to `σ`, then `κ` is conjugated to `σ ^ n` for every `n : ℕ`. -/
theorem IsConjugatedTo.pow {κ : BlockSubst k α} {hk : 0 < k} {σ : Monoid.End (FreeMonoid α)}
    (h : κ.IsConjugatedTo hk σ) (n : ℕ) : κ.IsConjugatedTo hk (σ ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun x hx ↦ ?_, fun w hw _ ↦ by simp⟩
    rw [pow_zero] at hx; rcases Submonoid.mem_map.mp hx with ⟨w, hw, rfl⟩; exact hw
  | succ n ih =>
    refine ⟨fun x hx ↦ ?_, fun w hw hσw ↦ ?_⟩
    · rcases Submonoid.mem_map.mp hx with ⟨w, hw, rfl⟩; rw [← end_pow_succ_apply]
      exact h.1 (Submonoid.mem_map_of_mem σ (ih.1 (Submonoid.mem_map_of_mem (σ ^ n) hw)))
    · have hnw := ih.1 (Submonoid.mem_map_of_mem (σ ^ n) hw)
      rw [show (⟨(σ ^ (n + 1)) w, hσw⟩ : multLengthSubmonoid k α) =
          ⟨σ ((σ ^ n) w), by simpa only [end_pow_succ_apply] using hσw⟩ from
        Subtype.ext (end_pow_succ_apply σ n w).symm,
        h.2 ((σ ^ n) w) hnw, ih.2 w hw hnw, end_pow_succ_apply]

/-- Conjugation to `σ` is preserved under `compStable` whenever `κ₂` is `k`-block stable. -/
theorem IsConjugatedTo.compStable {κ₁ κ₂ : BlockSubst k α} {hk : 0 < k}
    {σ : Monoid.End (FreeMonoid α)} (h₁ : κ₁.IsConjugatedTo hk σ)
    (h₂ : κ₂.IsConjugatedTo hk σ) (hstab₂ : κ₂.IsStable hk) :
    (κ₁.compStable κ₂ hk hstab₂).IsConjugatedTo hk σ := by
  refine ⟨h₁.1, fun w hw hσw ↦ ?_⟩; rw [compStable_eval, compStable_eval]
  have hv := hstab₂ ⟨w, hw⟩
  have hσv : σ (κ₂.eval hk ⟨w, hw⟩) ∈ multLengthSubmonoid k α := by
    rw [← h₂.2 w hw hσw]; exact hstab₂ ⟨σ w, hσw⟩
  rw [show κ₂.restrictStable hk hstab₂ ⟨σ w, hσw⟩ = ⟨σ (κ₂.eval hk ⟨w, hw⟩), hσv⟩ from
    Subtype.ext (h₂.2 w hw hσw), h₁.2 (κ₂.eval hk ⟨w, hw⟩) hv hσv]; rfl

/-- If `σ` preserves `multLengthSubmonoid k α`, then `(ofMorphism k σ).IsConjugatedTo hk σ`. -/
theorem isConjugatedTo_ofMorphism_of_mapsTo (hk : 0 < k) {σ : Monoid.End (FreeMonoid α)}
    (hmap : (multLengthSubmonoid k α).map σ ≤ multLengthSubmonoid k α) :
    (ofMorphism k σ).IsConjugatedTo hk σ := ⟨hmap, fun _ _ _ ↦ by simp⟩

/-- A right-infinite word `x : ℕ → α` is an infinite fixed point of `κ : BlockSubst k α` if
concatenating `(κ.blockMap (fun j : Fin k ↦ x (k * m + j.1))).toList` streams to `x`. -/
@[expose] def IsInfiniteFixedPoint (κ : BlockSubst k α) (x : ℕ → α) : Prop :=
  InfiniteWord.ConcatStreamsTo (fun m ↦ (κ.blockMap (fun j : Fin k ↦ x (k * m + j.val))).toList) x

theorem isInfiniteFixedPoint_def (κ : BlockSubst k α) (x : ℕ → α) :
    κ.IsInfiniteFixedPoint x = InfiniteWord.ConcatStreamsTo
      (fun m ↦ (κ.blockMap (fun j : Fin k ↦ x (k * m + j.val))).toList) x := rfl

@[simp, grind =] theorem isInfiniteFixedPoint_iff {κ : BlockSubst k α} {x : ℕ → α} :
    κ.IsInfiniteFixedPoint x ↔ InfiniteWord.ConcatStreamsTo
      (fun m ↦ (κ.blockMap (fun j : Fin k ↦ x (k * m + j.val))).toList) x := Iff.rfl

private lemma infPrefix_mul_mem_multLengthSubmonoid (x : ℕ → α) (M : ℕ) :
    ofList (List.infPrefix x (k * M)) ∈ multLengthSubmonoid k α := by
  rw [mem_multLengthSubmonoid_iff, toList_ofList, List.length_infPrefix]; exact dvd_mul_right k M

private lemma toList_eval_infPrefix_mul (κ : BlockSubst k α) (hk : 0 < k) (x : ℕ → α) :
    ∀ M : ℕ, (κ.eval hk ⟨ofList (List.infPrefix x (k * M)),
      infPrefix_mul_mem_multLengthSubmonoid x M⟩).toList =
      (List.range M).flatMap (fun m ↦ (κ.blockMap (fun j : Fin k ↦ x (k * m + j.val))).toList)
  | 0 => by
    rw [show (⟨ofList (List.infPrefix x (k * 0)),
        infPrefix_mul_mem_multLengthSubmonoid x 0⟩ : multLengthSubmonoid k α) = 1 from
      Subtype.ext (FreeMonoid.ext (by simp)), map_one]; simp
  | M + 1 => by
    rw [show (⟨ofList (List.infPrefix x (k * (M + 1))),
        infPrefix_mul_mem_multLengthSubmonoid x (M + 1)⟩ : multLengthSubmonoid k α) =
        ⟨ofList (List.infPrefix x (k * M)), infPrefix_mul_mem_multLengthSubmonoid x M⟩ *
          ⟨ofList (List.ofFn fun j : Fin k ↦ x (k * M + j.val)), by simp⟩ from
      Subtype.ext (FreeMonoid.ext (by
        change List.infPrefix x (k * (M + 1)) =
          List.infPrefix x (k * M) ++ List.ofFn (fun j : Fin k ↦ x (k * M + j.val))
        rw [Nat.mul_succ, List.infPrefix_add, List.infSlice_eq_ofFn])),
      map_mul, toList_mul, toList_eval_infPrefix_mul κ hk x M, eval_ofFn, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **Conjugated Fixed-Point Theorem for `k`-Block Substitutions**: if `κ.IsConjugatedTo hk σ`,
`List.ofFn b <+: (κ.blockMap b).toList`, `List.infPrefix x k = List.ofFn b`,
`FreeMonoid.IsInfiniteFixedPoint σ x`, and `((σ ^ n) (ofList (List.ofFn b))).toList.length` is
unbounded, then `κ.IsInfiniteFixedPoint x`. -/
theorem IsConjugatedTo.isInfiniteFixedPoint {κ : BlockSubst k α} {hk : 0 < k}
    {σ : Monoid.End (FreeMonoid α)} (hconj : κ.IsConjugatedTo hk σ) {b : Fin k → α} {x : ℕ → α}
    (hpref : List.ofFn b <+: (κ.blockMap b).toList) (hxb : List.infPrefix x k = List.ofFn b)
    (hfix : FreeMonoid.IsInfiniteFixedPoint σ x)
    (hgrow : ∀ N : ℕ, ∃ n : ℕ, N ≤ ((σ ^ n) (ofList (List.ofFn b))).toList.length) :
    κ.IsInfiniteFixedPoint x := by
  let u₀ : FreeMonoid α := ofList (List.ofFn b)
  have hu₀ : u₀ ∈ multLengthSubmonoid k α := by simp [u₀]
  have hu_mem : ∀ n : ℕ, (σ ^ n) u₀ ∈ multLengthSubmonoid k α := fun n ↦
    (hconj.pow n).1 (Submonoid.mem_map_of_mem (σ ^ n) hu₀)
  have heval_pow : ∀ n : ℕ, κ.eval hk ⟨(σ ^ n) u₀, hu_mem n⟩ = (σ ^ n) (κ.blockMap b) := fun n ↦ by
    have hcomm := (hconj.pow n).2 u₀ hu₀ (hu_mem n); rwa [eval_ofFn] at hcomm
  have hu_pref_eval : ∀ n : ℕ, ((σ ^ n) u₀).toList <+: ((σ ^ n) (κ.blockMap b)).toList := fun n ↦ by
    simpa only [ofList_toList] using prefix_toList_hom_of_prefix (σ ^ n) hpref
  have heval_pref : ∀ (u : multLengthSubmonoid k α) (m : ℕ),
      u.val.toList <+: ((σ ^ m) u₀).toList →
        (κ.eval hk u).toList <+: ((σ ^ m) (κ.blockMap b)).toList := by
    intro u m ⟨s, hs⟩
    have hdiv : k ∣ ((σ ^ m) u₀).toList.length := hu_mem m
    rw [← hs, List.length_append] at hdiv
    have hs_mem : ofList s ∈ multLengthSubmonoid k α := (Nat.dvd_add_right u.property).mp hdiv
    rw [← heval_pow m, show (⟨(σ ^ m) u₀, hu_mem m⟩ : multLengthSubmonoid k α) =
      u * ⟨ofList s, hs_mem⟩ from Subtype.ext (FreeMonoid.ext hs.symm), map_mul, toList_mul]
    exact List.prefix_append _ _
  have hblk_pref_x : List.infPrefix x (κ.blockMap b).toList.length = (κ.blockMap b).toList := by
    obtain ⟨n, hn⟩ := hgrow (κ.blockMap b).toList.length
    have hun_x := hfix.infPrefix_pow_ofList hxb n
    have hb_pref_un : List.ofFn b <+: ((σ ^ n) u₀).toList := by
      rw [← hxb, ← hun_x]
      exact List.infPrefix_prefix_of_le
        ((by simpa only [List.length_ofFn] using hpref.length_le : k ≤ _).trans hn)
    have hblk_W := heval_pref ⟨u₀, hu₀⟩ n hb_pref_un
    rw [eval_ofFn] at hblk_W
    have hblk_un := List.prefix_of_prefix_length_le hblk_W (hu_pref_eval n) hn
    rw [← hun_x] at hblk_un; exact infPrefix_eq_of_prefix_infPrefix hblk_un
  refine ⟨fun M ↦ ?_, fun N ↦ ?_⟩
  · rw [← toList_eval_infPrefix_mul κ hk x M]; obtain ⟨m, hm⟩ := hgrow (k * M)
    have hpref_M : List.infPrefix x (k * M) <+: ((σ ^ m) u₀).toList := by
      rw [← hfix.infPrefix_pow_ofList hxb m]; exact List.infPrefix_prefix_of_le hm
    have hU_W := heval_pref ⟨ofList (List.infPrefix x (k * M)),
      infPrefix_mul_mem_multLengthSubmonoid x M⟩ m hpref_M
    have hW_x : List.infPrefix x (((σ ^ m) (κ.blockMap b)).toList.length) =
        ((σ ^ m) (κ.blockMap b)).toList := by
      simpa only [ofList_toList] using hfix.infPrefix_pow_ofList hblk_pref_x m
    rw [← hW_x] at hU_W; exact infPrefix_eq_of_prefix_infPrefix hU_W
  · obtain ⟨m, hm⟩ := hgrow N; rcases hu_mem m with ⟨M, hM⟩; refine ⟨M, ?_⟩
    rw [← toList_eval_infPrefix_mul κ hk x M]
    have hun_x : List.infPrefix x (k * M) = ((σ ^ m) u₀).toList := by
      rw [← hM]; exact hfix.infPrefix_pow_ofList hxb m
    rw [show (⟨ofList (List.infPrefix x (k * M)),
        infPrefix_mul_mem_multLengthSubmonoid x M⟩ : multLengthSubmonoid k α) =
        ⟨(σ ^ m) u₀, hu_mem m⟩ from Subtype.ext (FreeMonoid.ext hun_x), heval_pow m]
    exact hm.trans (hu_pref_eval m).length_le
end BlockSubst
/-! ### 5. Two-Block Substitutions -/
namespace TwoBlockSubst
section General
variable {α : Type*}
private def pairVec (a b : α) : Fin 2 → α := fun i ↦ if i.val = 0 then a else b

private lemma ofFn_pairVec (a b : α) : List.ofFn (pairVec a b) = [a, b] := by
  simp [pairVec, List.ofFn_succ]

private lemma ofList_ofFn_pairVec (a b : α) : ofList (List.ofFn (pairVec a b)) = .of a * .of b := by
  rw [ofFn_pairVec]; rfl

/-- Evaluate a two-block substitution `κ` as a monoid homomorphism on `evenLengthSubmonoid α`. -/
@[expose] def eval (κ : TwoBlockSubst α) : evenLengthSubmonoid α →* FreeMonoid α :=
  ((BlockSubst.twoBlockEquiv κ).eval Nat.zero_lt_two).comp
    (MulEquiv.submonoidCongr (evenLengthSubmonoid_eq_multLengthSubmonoid_two α)).toMonoidHom

/-- Evaluation of `κ.eval` on `1`. -/
theorem eval_one (κ : TwoBlockSubst α) : κ.eval 1 = 1 := map_one κ.eval

/-- Multiplicativity of `κ.eval` on `evenLengthSubmonoid α`. -/
theorem eval_mul (κ : TwoBlockSubst α) (u v : evenLengthSubmonoid α) :
    κ.eval (u * v) = κ.eval u * κ.eval v := map_mul κ.eval u v

private lemma twoBlockEquiv_eval (κ : TwoBlockSubst α) (w : FreeMonoid α)
    (hw : w ∈ evenLengthSubmonoid α) : (BlockSubst.twoBlockEquiv κ).eval Nat.zero_lt_two
      ⟨w, by rwa [← evenLengthSubmonoid_eq_multLengthSubmonoid_two]⟩ = κ.eval ⟨w, hw⟩ := rfl

@[simp, grind =] theorem eval_pair (κ : TwoBlockSubst α) (a b : α)
    (hab : .of a * .of b ∈ evenLengthSubmonoid α) :
    κ.eval ⟨.of a * .of b, hab⟩ = κ.mapPair a b := by
  rw [← twoBlockEquiv_eval, show (⟨.of a * .of b, _⟩ : multLengthSubmonoid 2 α) =
    ⟨ofList (List.ofFn (pairVec a b)), by simp⟩ from
    Subtype.ext (ofList_ofFn_pairVec a b).symm, BlockSubst.eval_ofFn]; rfl

@[simp, grind =] theorem eval_of_mul_of_mul (κ : TwoBlockSubst α) (a b : α) (u : FreeMonoid α)
    (hu : .of a * (.of b * u) ∈ evenLengthSubmonoid α) :
    κ.eval ⟨.of a * (.of b * u), hu⟩ = κ.mapPair a b * κ.eval ⟨u, by
      rw [mem_evenLengthSubmonoid_iff] at hu ⊢
      simp only [toList_mul, toList_of, List.cons_append, List.nil_append, List.length_cons,
        Nat.even_iff] at hu ⊢
      omega⟩ := by
  have hu' : u ∈ evenLengthSubmonoid α := by
    rw [mem_evenLengthSubmonoid_iff] at hu ⊢
    simp only [toList_mul, toList_of, List.cons_append, List.nil_append, List.length_cons,
      Nat.even_iff] at hu ⊢
    omega
  rw [show (⟨.of a * (.of b * u), hu⟩ : evenLengthSubmonoid α) =
      ⟨.of a * .of b, by simp⟩ * ⟨u, hu'⟩ from Subtype.ext (mul_assoc _ _ _).symm,
    map_mul, eval_pair]

/-- Evaluate `κ.eval` on a word `ofList (a :: b :: w)` by peeling off the leading two-block. -/
theorem eval_cons_cons (κ : TwoBlockSubst α) (a b : α) (w : List α)
    (hw : ofList (a :: b :: w) ∈ evenLengthSubmonoid α) :
    κ.eval ⟨ofList (a :: b :: w), hw⟩ = κ.mapPair a b * κ.eval ⟨ofList w, by
      rw [mem_evenLengthSubmonoid_iff, toList_ofList] at hw ⊢
      simp only [List.length_cons, Nat.even_iff] at hw ⊢; omega⟩ :=
  eval_of_mul_of_mul κ a b (ofList w) hw

/-- A two-block substitution `κ` is two-block stable if it preserves `evenLengthSubmonoid α`. -/
@[expose] def IsTwoBlockStable (κ : TwoBlockSubst α) : Prop :=
  ∀ w : evenLengthSubmonoid α, κ.eval w ∈ evenLengthSubmonoid α

private lemma isStable_twoBlockEquiv_iff {κ : TwoBlockSubst α} :
    (BlockSubst.twoBlockEquiv κ).IsStable Nat.zero_lt_two ↔ κ.IsTwoBlockStable :=
  ⟨fun h ⟨w, hw⟩ ↦ by
      have hmem := h ⟨w, by rwa [← evenLengthSubmonoid_eq_multLengthSubmonoid_two]⟩
      rwa [twoBlockEquiv_eval κ w hw, ← evenLengthSubmonoid_eq_multLengthSubmonoid_two] at hmem,
    fun h ⟨w, hw⟩ ↦ by
      have he : w ∈ evenLengthSubmonoid α := by rwa [evenLengthSubmonoid_eq_multLengthSubmonoid_two]
      rw [twoBlockEquiv_eval κ w he, ← evenLengthSubmonoid_eq_multLengthSubmonoid_two]
      exact h ⟨w, he⟩⟩

@[simp, grind =] theorem isTwoBlockStable_iff_forall_pair {κ : TwoBlockSubst α} :
    κ.IsTwoBlockStable ↔ ∀ a b : α, Even (κ.mapPair a b).toList.length := by
  rw [← isStable_twoBlockEquiv_iff, BlockSubst.isStable_iff_forall_block]
  exact ⟨fun h a b ↦ even_iff_two_dvd.mpr (h (pairVec a b)),
    fun h blk ↦ even_iff_two_dvd.mp (h (blk 0) (blk 1))⟩

/-- Restrict a two-block-stable substitution `κ` to `Monoid.End (evenLengthSubmonoid α)`. -/
@[expose] def restrictStable (κ : TwoBlockSubst α) (h : κ.IsTwoBlockStable) :
    Monoid.End (evenLengthSubmonoid α) := κ.eval.codRestrict (evenLengthSubmonoid α) h

@[simp, grind =] theorem coe_restrictStable_apply (κ : TwoBlockSubst α) (h : κ.IsTwoBlockStable)
    (w : evenLengthSubmonoid α) :
    ((κ.restrictStable h w : evenLengthSubmonoid α) : FreeMonoid α) = κ.eval w := rfl

/-- Compose a two-block substitution `κ₁` with a two-block-stable substitution `κ₂`. -/
@[expose] def compStable (κ₁ κ₂ : TwoBlockSubst α) (h₂ : κ₂.IsTwoBlockStable) :
    TwoBlockSubst α where
  mapPair a b := κ₁.eval (κ₂.restrictStable h₂ ⟨.of a * .of b, by simp⟩)

@[simp, grind =] theorem compStable_mapPair (κ₁ κ₂ : TwoBlockSubst α) (h₂ : κ₂.IsTwoBlockStable)
    (a b : α) : (κ₁.compStable κ₂ h₂).mapPair a b =
      κ₁.eval (κ₂.restrictStable h₂ ⟨.of a * .of b, by simp⟩) := rfl

private lemma twoBlockEquiv_compStable (κ₁ κ₂ : TwoBlockSubst α) (h₂ : κ₂.IsTwoBlockStable) :
    BlockSubst.twoBlockEquiv (κ₁.compStable κ₂ h₂) =
      (BlockSubst.twoBlockEquiv κ₁).compStable (BlockSubst.twoBlockEquiv κ₂) Nat.zero_lt_two
        (isStable_twoBlockEquiv_iff.mpr h₂) := by
  ext b : 2
  rw [BlockSubst.twoBlockEquiv_apply_blockMap, compStable_mapPair, BlockSubst.compStable_blockMap,
    show (⟨ofList (List.ofFn b), by simp⟩ : multLengthSubmonoid 2 α) =
      ⟨.of (b 0) * .of (b 1), by simp⟩ from
      Subtype.ext (FreeMonoid.ext (by simp [List.ofFn_succ]))]; rfl

@[simp, grind =] theorem compStable_eval (κ₁ κ₂ : TwoBlockSubst α) (h₂ : κ₂.IsTwoBlockStable)
    (w : evenLengthSubmonoid α) :
    (κ₁.compStable κ₂ h₂).eval w = κ₁.eval (κ₂.restrictStable h₂ w) := by
  rcases w with ⟨w, hw⟩
  rw [← twoBlockEquiv_eval, twoBlockEquiv_compStable, BlockSubst.compStable_eval]; rfl

/-- View a word morphism `σ : Monoid.End (FreeMonoid α)` as a two-block substitution. -/
@[expose] def ofMorphism (σ : Monoid.End (FreeMonoid α)) : TwoBlockSubst α where
  mapPair a b := σ (.of a * .of b)

@[simp, grind =] theorem ofMorphism_mapPair (σ : Monoid.End (FreeMonoid α)) (a b : α) :
    (ofMorphism σ).mapPair a b = σ (.of a * .of b) := rfl

@[simp, grind =] theorem ofMorphism_eval (σ : Monoid.End (FreeMonoid α))
    (w : evenLengthSubmonoid α) : (ofMorphism σ).eval w = σ w.val := by
  have heq : BlockSubst.twoBlockEquiv (ofMorphism σ) = BlockSubst.ofMorphism 2 σ := by
    ext b : 2; simp [List.ofFn_succ]
  rcases w with ⟨w, hw⟩; rw [← twoBlockEquiv_eval, heq, BlockSubst.ofMorphism_eval]

/-- `(ofMorphism σ).IsTwoBlockStable` holds iff `σ` preserves `evenLengthSubmonoid α`. -/
theorem isTwoBlockStable_ofMorphism_iff {σ : Monoid.End (FreeMonoid α)} :
    (ofMorphism σ).IsTwoBlockStable ↔ (evenLengthSubmonoid α).map σ ≤ evenLengthSubmonoid α :=
  ⟨fun h _ ⟨w, hw, hw'⟩ ↦ hw' ▸ by simpa only [ofMorphism_eval] using h ⟨w, hw⟩,
    fun h w ↦ by rw [ofMorphism_eval]; exact h (Submonoid.mem_map_of_mem σ w.property)⟩

/-- Powers of `(ofMorphism σ).restrictStable hstab` agree with `ofMorphism (σ ^ n)`. -/
theorem ofMorphism_restrictStable_pow_val (σ : Monoid.End (FreeMonoid α))
    (hstab : (ofMorphism σ).IsTwoBlockStable) (n : ℕ) (w : evenLengthSubmonoid α) :
    (((ofMorphism σ).restrictStable hstab ^ n) w).val = (ofMorphism (σ ^ n)).eval w := by
  rw [ofMorphism_eval]; induction n with
  | zero => simp
  | succ n ih =>
    rw [← end_pow_succ_apply ((ofMorphism σ).restrictStable hstab) n w,
      coe_restrictStable_apply, ofMorphism_eval, ih, end_pow_succ_apply]

/-- A two-block substitution `κ` is conjugated to `σ` if `σ` preserves `evenLengthSubmonoid α` and
`κ.eval` intertwines `σ` on all even-length words. -/
@[expose] def IsConjugatedTo (κ : TwoBlockSubst α) (σ : Monoid.End (FreeMonoid α)) : Prop :=
  (evenLengthSubmonoid α).map σ ≤ evenLengthSubmonoid α ∧
    ∀ (w : FreeMonoid α) (hw : w ∈ evenLengthSubmonoid α)
      (hσw : σ w ∈ evenLengthSubmonoid α), κ.eval ⟨σ w, hσw⟩ = σ (κ.eval ⟨w, hw⟩)

theorem isConjugatedTo_def (κ : TwoBlockSubst α) (σ : Monoid.End (FreeMonoid α)) :
    κ.IsConjugatedTo σ = ((evenLengthSubmonoid α).map σ ≤ evenLengthSubmonoid α ∧
      ∀ (w : FreeMonoid α) (hw : w ∈ evenLengthSubmonoid α)
        (hσw : σ w ∈ evenLengthSubmonoid α), κ.eval ⟨σ w, hσw⟩ = σ (κ.eval ⟨w, hw⟩)) := rfl

private lemma isConjugatedTo_twoBlockEquiv_iff {κ : TwoBlockSubst α}
    {σ : Monoid.End (FreeMonoid α)} :
    (BlockSubst.twoBlockEquiv κ).IsConjugatedTo Nat.zero_lt_two σ ↔ κ.IsConjugatedTo σ :=
  ⟨fun ⟨hmap, hcomm⟩ ↦ ⟨by rwa [evenLengthSubmonoid_eq_multLengthSubmonoid_two],
      fun w hw hσw ↦ hcomm w (by rwa [← evenLengthSubmonoid_eq_multLengthSubmonoid_two])
        (by rwa [← evenLengthSubmonoid_eq_multLengthSubmonoid_two])⟩,
    fun ⟨hmap, hcomm⟩ ↦ ⟨by rwa [← evenLengthSubmonoid_eq_multLengthSubmonoid_two],
      fun w hw hσw ↦ hcomm w (by rwa [evenLengthSubmonoid_eq_multLengthSubmonoid_two])
        (by rwa [evenLengthSubmonoid_eq_multLengthSubmonoid_two])⟩⟩

/-- Commutation of `κ.eval` and `σ` on `evenLengthSubmonoid α` reduces to pairs `(a, b)`. -/
theorem isConjugatedTo_iff_forall_pair {κ : TwoBlockSubst α} {σ : Monoid.End (FreeMonoid α)} :
    κ.IsConjugatedTo σ ↔ (evenLengthSubmonoid α).map σ ≤ evenLengthSubmonoid α ∧
      ∀ (a b : α) (hσ : σ (.of a * .of b) ∈ evenLengthSubmonoid α),
        κ.eval ⟨σ (.of a * .of b), hσ⟩ = σ (κ.mapPair a b) := by
  rw [← isConjugatedTo_twoBlockEquiv_iff, BlockSubst.isConjugatedTo_iff_forall_block]
  refine ⟨fun ⟨hmap, h⟩ ↦
      ⟨by rwa [evenLengthSubmonoid_eq_multLengthSubmonoid_two], fun a b hσ ↦ ?_⟩,
    fun ⟨hmap, h⟩ ↦ ⟨by rwa [← evenLengthSubmonoid_eq_multLengthSubmonoid_two], fun blk hσ ↦ ?_⟩⟩
  · have hblk := ofList_ofFn_pairVec a b
    have h1 := h (pairVec a b) (by rwa [hblk, ← evenLengthSubmonoid_eq_multLengthSubmonoid_two])
    rwa [show (⟨σ (ofList (List.ofFn (pairVec a b))), _⟩ : multLengthSubmonoid 2 α) =
      ⟨σ (.of a * .of b), by rwa [← evenLengthSubmonoid_eq_multLengthSubmonoid_two]⟩ from
      Subtype.ext (congrArg σ hblk)] at h1
  · have hblk : ofList (List.ofFn blk) = .of (blk 0) * .of (blk 1) :=
      FreeMonoid.ext (by simp [List.ofFn_succ])
    rw [show (⟨σ (ofList (List.ofFn blk)), hσ⟩ : multLengthSubmonoid 2 α) =
      ⟨σ (.of (blk 0) * .of (blk 1)), by rwa [← hblk]⟩ from Subtype.ext (congrArg σ hblk)]
    exact h (blk 0) (blk 1) (by rwa [← hblk, evenLengthSubmonoid_eq_multLengthSubmonoid_two])

/-- If `κ` is conjugated to `σ`, then `κ` is conjugated to `σ ^ n` for every `n : ℕ`. -/
theorem IsConjugatedTo.pow {κ : TwoBlockSubst α} {σ : Monoid.End (FreeMonoid α)}
    (h : κ.IsConjugatedTo σ) (n : ℕ) : κ.IsConjugatedTo (σ ^ n) :=
  isConjugatedTo_twoBlockEquiv_iff.mp ((isConjugatedTo_twoBlockEquiv_iff.mpr h).pow n)

/-- Conjugation to `σ` is preserved under `compStable` whenever `κ₂` is two-block stable. -/
theorem IsConjugatedTo.compStable {κ₁ κ₂ : TwoBlockSubst α} {σ : Monoid.End (FreeMonoid α)}
    (h₁ : κ₁.IsConjugatedTo σ) (h₂ : κ₂.IsConjugatedTo σ) (hstab₂ : κ₂.IsTwoBlockStable) :
    (κ₁.compStable κ₂ hstab₂).IsConjugatedTo σ := by
  rw [← isConjugatedTo_twoBlockEquiv_iff, twoBlockEquiv_compStable]
  exact (isConjugatedTo_twoBlockEquiv_iff.mpr h₁).compStable
    (isConjugatedTo_twoBlockEquiv_iff.mpr h₂) (isStable_twoBlockEquiv_iff.mpr hstab₂)

/-- Every morphism `σ` preserving `evenLengthSubmonoid α` has `(ofMorphism σ).IsConjugatedTo σ`. -/
theorem isConjugatedTo_ofMorphism_of_mapsTo {σ : Monoid.End (FreeMonoid α)}
    (hmap : (evenLengthSubmonoid α).map σ ≤ evenLengthSubmonoid α) :
    (ofMorphism σ).IsConjugatedTo σ := ⟨hmap, fun _ _ _ ↦ by simp⟩

/-- A right-infinite word `x : ℕ → α` is an infinite fixed point of `κ : TwoBlockSubst α` if
concatenating `(κ.mapPair (x (2 * m)) (x (2 * m + 1))).toList` streams to `x`. -/
@[expose] def IsInfiniteFixedPoint (κ : TwoBlockSubst α) (x : ℕ → α) : Prop :=
  InfiniteWord.ConcatStreamsTo (fun m ↦ (κ.mapPair (x (2 * m)) (x (2 * m + 1))).toList) x

theorem isInfiniteFixedPoint_def (κ : TwoBlockSubst α) (x : ℕ → α) : κ.IsInfiniteFixedPoint x =
    InfiniteWord.ConcatStreamsTo (fun m ↦ (κ.mapPair (x (2 * m)) (x (2 * m + 1))).toList) x := rfl

@[simp, grind =] theorem isInfiniteFixedPoint_iff {κ : TwoBlockSubst α} {x : ℕ → α} :
    κ.IsInfiniteFixedPoint x ↔
      InfiniteWord.ConcatStreamsTo (fun m ↦ (κ.mapPair (x (2 * m)) (x (2 * m + 1))).toList) x :=
  Iff.rfl

private lemma isInfiniteFixedPoint_twoBlockEquiv_iff {κ : TwoBlockSubst α} {x : ℕ → α} :
    (BlockSubst.twoBlockEquiv κ).IsInfiniteFixedPoint x ↔ κ.IsInfiniteFixedPoint x := by
  rw [BlockSubst.isInfiniteFixedPoint_iff, isInfiniteFixedPoint_iff,
    show (fun m ↦ ((BlockSubst.twoBlockEquiv κ).blockMap
      (fun j : Fin 2 ↦ x (2 * m + j.val))).toList) =
      (fun m ↦ (κ.mapPair (x (2 * m)) (x (2 * m + 1))).toList) from funext fun _ ↦ rfl]

/-- **Conjugated Fixed-Point Theorem for Two-Block Substitutions**: if `κ.IsConjugatedTo σ`,
`[i, j] <+: (κ.mapPair i j).toList`, `List.infPrefix x 2 = [i, j]`,
`FreeMonoid.IsInfiniteFixedPoint σ x`, and `((σ ^ n) (.of i * .of j)).toList.length` is unbounded,
then `κ.IsInfiniteFixedPoint x`. -/
theorem IsConjugatedTo.isInfiniteFixedPoint {κ : TwoBlockSubst α}
    {σ : Monoid.End (FreeMonoid α)} (hconj : κ.IsConjugatedTo σ) {i j : α} {x : ℕ → α}
    (hpref : [i, j] <+: (κ.mapPair i j).toList) (hx2 : List.infPrefix x 2 = [i, j])
    (hfix : FreeMonoid.IsInfiniteFixedPoint σ x)
    (hgrow : ∀ N : ℕ, ∃ n : ℕ, N ≤ ((σ ^ n) (.of i * .of j)).toList.length) :
    κ.IsInfiniteFixedPoint x := by
  rw [← isInfiniteFixedPoint_twoBlockEquiv_iff]
  exact (isConjugatedTo_twoBlockEquiv_iff.mpr hconj).isInfiniteFixedPoint (b := pairVec i j)
    (by rw [ofFn_pairVec]; exact hpref) (by rwa [ofFn_pairVec]) hfix
    (by simpa only [ofList_ofFn_pairVec] using hgrow)

/-- Filter-tendsto version of `TwoBlockSubst.IsConjugatedTo.isInfiniteFixedPoint`. -/
theorem IsConjugatedTo.isInfiniteFixedPoint_of_tendsto {κ : TwoBlockSubst α}
    {σ : Monoid.End (FreeMonoid α)} (hconj : κ.IsConjugatedTo σ) {i j : α} {x : ℕ → α}
    (hpref : [i, j] <+: (κ.mapPair i j).toList) (hx2 : List.infPrefix x 2 = [i, j])
    (hfix : FreeMonoid.IsInfiniteFixedPoint σ x)
    (htend : Filter.Tendsto (fun n ↦ ((σ ^ n) (.of i * .of j)).toList.length)
      Filter.atTop Filter.atTop) : κ.IsInfiniteFixedPoint x :=
  hconj.isInfiniteFixedPoint hpref hx2 hfix fun N ↦ by
    obtain ⟨n, hn⟩ := Filter.tendsto_atTop_atTop.mp htend N; exact ⟨n, hn n le_rfl⟩

/-- Prolongable morphic fixed-point specialization of
`TwoBlockSubst.IsConjugatedTo.isInfiniteFixedPoint`. -/
theorem IsConjugatedTo.isInfiniteFixedPoint_morphicFixedPoint {κ : TwoBlockSubst α}
    {σ : Monoid.End (FreeMonoid α)} (hconj : κ.IsConjugatedTo σ) {i j : α}
    (hprol : IsProlongableAt σ i) (hpref : [i, j] <+: (κ.mapPair i j).toList)
    (hx2 : List.infPrefix (morphicFixedPoint σ i hprol) 2 = [i, j]) :
    κ.IsInfiniteFixedPoint (morphicFixedPoint σ i hprol) :=
  hconj.isInfiniteFixedPoint hpref hx2
    (FreeMonoid.isInfiniteFixedPoint_morphicFixedPoint σ i hprol) fun N ↦ by
      obtain ⟨n, hn⟩ := hprol.2 N; rw [WordMorphism.iterWord_ofEnd] at hn
      exact ⟨n, by rw [map_mul, toList_mul, List.length_append]; omega⟩

end General
/-! ### 6. Domain-Authentic Separation Witnesses -/
private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ a : Fin 2, P a
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, ha⟩ => absurd ha (by omega)

private lemma eval_four_eq {α : Type*} (κ : TwoBlockSubst α) (a b c d : α) {w : FreeMonoid α}
    (hw : w ∈ evenLengthSubmonoid α) (heq : w = ofList [a, b, c, d]) :
    κ.eval ⟨w, hw⟩ = κ.mapPair a b * κ.mapPair c d := by
  rw [show (⟨w, hw⟩ : evenLengthSubmonoid α) = ⟨ofList [a, b, c, d],
      mem_evenLengthSubmonoid_iff.mpr ⟨2, rfl⟩⟩ from Subtype.ext heq, eval_cons_cons,
    eval_cons_cons, show (⟨ofList [], _⟩ : evenLengthSubmonoid α) = 1 from Subtype.ext rfl,
    eval_one, mul_one]

private lemma eval_six_eq {α : Type*} (κ : TwoBlockSubst α) (a b c d e f : α) {w : FreeMonoid α}
    (hw : w ∈ evenLengthSubmonoid α) (heq : w = ofList [a, b, c, d, e, f]) :
    κ.eval ⟨w, hw⟩ = κ.mapPair a b * (κ.mapPair c d * κ.mapPair e f) := by
  rw [show (⟨w, hw⟩ : evenLengthSubmonoid α) = ⟨ofList [a, b, c, d, e, f],
      mem_evenLengthSubmonoid_iff.mpr ⟨3, rfl⟩⟩ from Subtype.ext heq, eval_cons_cons,
    eval_cons_cons, eval_cons_cons,
    show (⟨ofList [], _⟩ : evenLengthSubmonoid α) = 1 from Subtype.ext rfl, eval_one, mul_one]

private lemma fin2_isConjugatedTo {κ : TwoBlockSubst (Fin 2)} {σ : Monoid.End (FreeMonoid (Fin 2))}
    (hpar : (σ (.of 0)).toList.length % 2 = (σ (.of 1)).toList.length % 2)
    (h00 : ∀ hσ, κ.eval ⟨σ (.of 0 * .of 0), hσ⟩ = σ (κ.mapPair 0 0))
    (h01 : ∀ hσ, κ.eval ⟨σ (.of 0 * .of 1), hσ⟩ = σ (κ.mapPair 0 1))
    (h10 : ∀ hσ, κ.eval ⟨σ (.of 1 * .of 0), hσ⟩ = σ (κ.mapPair 1 0))
    (h11 : ∀ hσ, κ.eval ⟨σ (.of 1 * .of 1), hσ⟩ = σ (κ.mapPair 1 1)) : κ.IsConjugatedTo σ := by
  rw [isConjugatedTo_iff_forall_pair, mapsTo_evenLengthSubmonoid_iff]
  exact ⟨fin2_forall (fin2_forall rfl hpar) (fin2_forall hpar.symm rfl),
    fin2_forall (fin2_forall h00 h01) (fin2_forall h10 h11)⟩

/-- The binary Cantor morphism `0 ↦ 010`, `1 ↦ 1` on `FreeMonoid (Fin 2)`. -/
@[expose] def cantorMorphism : Monoid.End (FreeMonoid (Fin 2)) :=
  FreeMonoid.lift fun a ↦ if a = 0 then .of 0 * .of 1 * .of 0 else .of 1

/-- Non-two-block-stable substitution on `Fin 2` sending `00 ↦ 00`, `01 ↦ 01`, `10 ↦ 10`,
`11 ↦ 1`. -/
@[expose] def cantorTwoBlockSubst : TwoBlockSubst (Fin 2) where
  mapPair a b := if a = 0 then (if b = 0 then .of 0 * .of 0 else .of 0 * .of 1)
    else (if b = 0 then .of 1 * .of 0 else .of 1)

/-- The binary Cantor morphism `0 ↦ 010`, `1 ↦ 1` is prolongable at `0 : Fin 2`. -/
theorem isProlongableAt_cantorMorphism_zero : IsProlongableAt cantorMorphism 0 :=
  IsProlongableAt.of_nonErasing (fin2_forall (by decide) (by decide)) ⟨[1, 0], rfl⟩ (by decide)

/-- The pure morphic binary Cantor word generated by iterating `cantorMorphism` from `0`. -/
@[expose] noncomputable def cantorWord : ℕ → Fin 2 :=
  morphicFixedPoint cantorMorphism 0 isProlongableAt_cantorMorphism_zero

/-- `cantorTwoBlockSubst` is not two-block stable since `mapPair 1 1` has odd length `1`. -/
theorem not_isTwoBlockStable_cantorTwoBlockSubst : ¬ cantorTwoBlockSubst.IsTwoBlockStable := by
  rw [isTwoBlockStable_iff_forall_pair]; intro h
  have h11 := h 1 1; simp [cantorTwoBlockSubst] at h11

/-- `cantorTwoBlockSubst` is conjugated to `cantorMorphism`. -/
theorem isConjugatedTo_cantorTwoBlockSubst :
    cantorTwoBlockSubst.IsConjugatedTo cantorMorphism :=
  fin2_isConjugatedTo rfl (fun hσ ↦ by rw [eval_six_eq _ 0 1 0 0 1 0 hσ rfl]; rfl)
    (fun hσ ↦ by rw [eval_four_eq _ 0 1 0 1 hσ rfl]; rfl)
    (fun hσ ↦ by rw [eval_four_eq _ 1 0 1 0 hσ rfl]; rfl) fun hσ ↦ by
      rw [show (⟨cantorMorphism (.of 1 * .of 1), hσ⟩ : evenLengthSubmonoid (Fin 2)) =
        ⟨.of 1 * .of 1, mem_evenLengthSubmonoid_iff.mpr ⟨1, rfl⟩⟩ from Subtype.ext rfl, eval_pair]
      rfl

/-- Despite failing two-block stability, `cantorTwoBlockSubst` fixes `cantorWord`. -/
theorem isInfiniteFixedPoint_cantorTwoBlockSubst :
    cantorTwoBlockSubst.IsInfiniteFixedPoint cantorWord := by
  have hp := infPrefix_morphicFixedPoint cantorMorphism 0 isProlongableAt_cantorMorphism_zero 1
  rw [pow_one] at hp; have htake := congrArg (List.take 2) hp; rw [List.infPrefix_take] at htake
  exact isConjugatedTo_cantorTwoBlockSubst.isInfiniteFixedPoint_morphicFixedPoint
    isProlongableAt_cantorMorphism_zero ⟨[], rfl⟩ htake

/-- The binary morphism `0 ↦ 0`, `1 ↦ 111`, for which `|(σ ^ n)(00)| = 2` remains bounded. -/
@[expose] def boundedSeedMorphism : Monoid.End (FreeMonoid (Fin 2)) :=
  FreeMonoid.lift fun a ↦ if a = 0 then .of 0 else .of 1 * .of 1 * .of 1

/-- The two-block substitution `00 ↦ 0000`, `01 ↦ 01`, `10 ↦ 10`, `11 ↦ 11` on `Fin 2`. -/
@[expose] def boundedSeedTwoBlockSubst : TwoBlockSubst (Fin 2) where
  mapPair a b := if a = 0 ∧ b = 0 then .of 0 * .of 0 * .of 0 * .of 0 else .of a * .of b

/-- The right-infinite binary word `001^ω` on `Fin 2`. -/
@[expose] def boundedSeedWord (n : ℕ) : Fin 2 := if n < 2 then 0 else 1

/-- `boundedSeedTwoBlockSubst` is conjugated to `boundedSeedMorphism`. -/
theorem isConjugatedTo_boundedSeedTwoBlockSubst :
    boundedSeedTwoBlockSubst.IsConjugatedTo boundedSeedMorphism :=
  fin2_isConjugatedTo rfl
    (fun hσ ↦ by
      rw [show (⟨boundedSeedMorphism (.of 0 * .of 0), hσ⟩ : evenLengthSubmonoid (Fin 2)) =
        ⟨.of 0 * .of 0, mem_evenLengthSubmonoid_iff.mpr ⟨1, rfl⟩⟩ from Subtype.ext rfl, eval_pair]
      rfl)
    (fun hσ ↦ by rw [eval_four_eq _ 0 1 1 1 hσ rfl]; rfl)
    (fun hσ ↦ by rw [eval_four_eq _ 1 1 1 0 hσ rfl]; rfl)
    (fun hσ ↦ by rw [eval_six_eq _ 1 1 1 1 1 1 hσ rfl]; rfl)

/-- `[0, 0]` is a prefix of `(boundedSeedTwoBlockSubst.mapPair 0 0).toList` and
`boundedSeedWord`. -/
theorem prefix_boundedSeed_zero_zero :
    [0, 0] <+: (boundedSeedTwoBlockSubst.mapPair 0 0).toList ∧
      List.infPrefix boundedSeedWord 2 = [0, 0] := ⟨⟨[0, 0], rfl⟩, rfl⟩

/-- The word `boundedSeedWord` (`001^ω`) is an infinite fixed point of `boundedSeedMorphism`. -/
theorem isInfiniteFixedPoint_boundedSeedMorphism :
    FreeMonoid.IsInfiniteFixedPoint boundedSeedMorphism boundedSeedWord := by
  rw [FreeMonoid.isInfiniteFixedPoint_iff, InfiniteWord.concatStreamsTo_iff_of_ne_nil]
  · intro M; rcases M with _ | _ | k
    · rfl
    · rfl
    · have hflat : ∀ j : ℕ, (List.range (j + 2)).flatMap
          (fun m ↦ (boundedSeedMorphism (.of (boundedSeedWord m))).toList) =
          [0, 0] ++ List.replicate (3 * j) 1 := fun j ↦ by
        induction j with
        | zero => rfl
        | succ j ihj =>
          rw [show j + 1 + 2 = (j + 2) + 1 by omega, List.range_succ, List.flatMap_append, ihj,
            List.flatMap_cons, List.flatMap_nil, List.append_nil,
            show boundedSeedWord (j + 2) = 1 from rfl]
          change [0, 0] ++ List.replicate (3 * j) 1 ++ List.replicate 3 1 = _
          rw [List.append_assoc, ← List.replicate_add, Nat.mul_succ]
      rw [show k + 1 + 1 = k + 2 from rfl, hflat k]
      apply List.ext_getElem (by simp); intro p _ _; rw [List.getElem_infPrefix]
      rcases p with _ | _ | p <;> simp [boundedSeedWord]
  · intro m; rcases m with _ | _ | m
    · decide
    · decide
    · change (boundedSeedMorphism (.of 1)).toList ≠ []; decide

/-- Every iterate `(boundedSeedMorphism ^ n) (.of 0 * .of 0)` has bounded length `2`. -/
theorem length_pow_boundedSeedMorphism_zero_zero (n : ℕ) :
    ((boundedSeedMorphism ^ n) (.of 0 * .of 0)).toList.length = 2 := by
  suffices (boundedSeedMorphism ^ n) (.of 0 * .of 0) = .of 0 * .of 0 by rw [this]; rfl
  induction n with
  | zero => simp
  | succ n ih => rw [← end_pow_succ_apply, ih]; rfl

/-- Sharpness of unbounded seed growth: `boundedSeedWord` (`001^ω`) is not an infinite fixed point
of `boundedSeedTwoBlockSubst` despite satisfying all other conjugated fixed-point hypotheses. -/
theorem not_isInfiniteFixedPoint_boundedSeedTwoBlockSubst :
    ¬ boundedSeedTwoBlockSubst.IsInfiniteFixedPoint boundedSeedWord := by
  intro h; have h1 := h.1 1
  have hflat : (List.range 1).flatMap (fun m ↦ (boundedSeedTwoBlockSubst.mapPair
      (boundedSeedWord (2 * m)) (boundedSeedWord (2 * m + 1))).toList) = [0, 0, 0, 0] := rfl
  rw [hflat] at h1; have hget := congrArg (fun l ↦ l[2]?) h1; simp [boundedSeedWord] at hget
end TwoBlockSubst
end FreeMonoid
