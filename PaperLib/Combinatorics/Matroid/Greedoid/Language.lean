module

public import PaperLib.Combinatorics.Matroid.Greedoid.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Sublists

import Mathlib.Data.Finset.Max

/-!
# Language Greedoids, Contraction Minors, Interval Property, and Local Poset Greedoids

This module develops the ordered-language formulation of finite greedoids following
Korte–Lovász–Schrader (1991), bridging directly to the accessible set-system formulation
`PaperLib.Greedoid.IsGreedoid` in `PaperLib.Combinatorics.Matroid.Greedoid.Basic`.

A *language greedoid* (`PaperLib.Greedoid.LanguageGreedoid α`) over a ground alphabet `α` with
`DecidableEq α` is a nonempty, prefix-closed language `words : Set (List α)` of duplicate-free
(`List.Nodup`) words satisfying the augmentation/exchange axiom: whenever `u, v ∈ words` and
`v.length < u.length`, there exists `x ∈ u` such that `v ++ [x] ∈ words`.

## Main declarations

- `PaperLib.Greedoid.LanguageGreedoid`: ordered-language greedoid structure and basic API
  (`nil_mem`, `mem_of_prefix`, `exchange_notMem`, `exists_append_of_length_le`).
- `PaperLib.Greedoid.LanguageGreedoid.feasibleSupports`,
  `PaperLib.Greedoid.LanguageGreedoid.toIsGreedoid`: canonical bridge to
  `PaperLib.Greedoid.IsGreedoid`.
- `PaperLib.Greedoid.LanguageGreedoid.IsBasic`,
  `PaperLib.Greedoid.LanguageGreedoid.greedoidRank`, `PaperLib.Greedoid.LanguageGreedoid.rank`,
  `PaperLib.Greedoid.LanguageGreedoid.basisRank`, `PaperLib.Greedoid.LanguageGreedoid.cont`,
  `PaperLib.Greedoid.LanguageGreedoid.IsLoop`, `PaperLib.Greedoid.LanguageGreedoid.IsNormal`,
  `PaperLib.Greedoid.LanguageGreedoid.rankClosure`,
  `PaperLib.Greedoid.LanguageGreedoid.kernelClosure`,
  `PaperLib.Greedoid.LanguageGreedoid.IsPartialAlphabet`:
  rank, basis rank, continuations, loops, and closures.
- `PaperLib.Greedoid.LanguageGreedoid.contract`,
  `PaperLib.Greedoid.LanguageGreedoid.FlatEquiv`: contraction minors and flat equivalence.
- `PaperLib.Greedoid.LanguageGreedoid.IsInterval`,
  `PaperLib.Greedoid.LanguageGreedoid.IsSetInterval`,
  `PaperLib.Greedoid.LanguageGreedoid.isInterval_iff_isSetInterval`: equivalence of the word and
  set interval properties.
- `PaperLib.Greedoid.LanguageGreedoid.IsLocalPoset`,
  `PaperLib.Greedoid.LanguageGreedoid.IsLocalInter`,
  `PaperLib.Greedoid.LanguageGreedoid.isLocalPoset_iff_isInterval_and_isLocalInter`: equivalence
  of the local poset property with the interval and local intersection properties, plus closure of
  both properties under contraction minors.

## References

* Robert P. Streit, Vijay K. Garg, *The Polymatroid Representation of a Greedoid, and Associated
  Galois Connections*, arXiv:2411.15363 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Greedoid

/-- A simple ordered-language greedoid over an alphabet `α`. -/
structure LanguageGreedoid (α : Type*) [DecidableEq α] where
  /-- The set of feasible words of the greedoid. -/
  words : Set (List α)
  /-- Every feasible word is simple (contains no repeated letters). -/
  nodup : ∀ ⦃w : List α⦄, w ∈ words → w.Nodup
  /-- The feasible language is nonempty. -/
  nonempty : words.Nonempty
  /-- Prefix closure (hereditary axiom). -/
  prefix_closed : ∀ ⦃u v : List α⦄, u ++ v ∈ words → u ∈ words
  /-- Augmentation/exchange axiom for words of strictly different length. -/
  exchange : ∀ ⦃u v : List α⦄, u ∈ words → v ∈ words → v.length < u.length →
    ∃ x ∈ u, v ++ [x] ∈ words

namespace LanguageGreedoid

variable {α : Type*} [DecidableEq α]

/-! ### Basic Language Properties and Set-System Bridge -/

/-- The empty word is always feasible. -/
theorem nil_mem (G : LanguageGreedoid α) : [] ∈ G.words := by
  obtain ⟨w, hw⟩ := G.nonempty
  have h : [] ++ w ∈ G.words := by simpa using hw
  exact G.prefix_closed h

/-- Any prefix of a feasible word is feasible. -/
theorem mem_of_prefix (G : LanguageGreedoid α) {u v : List α} (huv : u <+: v)
    (hv : v ∈ G.words) : u ∈ G.words := by
  obtain ⟨s, rfl⟩ := huv
  exact G.prefix_closed hv

/-- The length of a feasible word equals the cardinality of its support. -/
theorem length_eq_card_toFinset (G : LanguageGreedoid α) {w : List α} (hw : w ∈ G.words) :
    w.length = w.toFinset.card :=
  (List.toFinset_card_of_nodup (G.nodup hw)).symm

/-- Every feasible word has length at most the cardinality of the finite alphabet. -/
theorem length_le_card [Fintype α] (G : LanguageGreedoid α) {w : List α} (hw : w ∈ G.words) :
    w.length ≤ Fintype.card α := by
  rw [G.length_eq_card_toFinset hw]
  exact Finset.card_le_univ _

/-- Any letter appended to a feasible word to form a feasible word is fresh. -/
theorem notMem_of_append_singleton_mem (G : LanguageGreedoid α) {u : List α} {x : α}
    (h : u ++ [x] ∈ G.words) : x ∉ u := by
  have hnd := G.nodup h
  rw [List.nodup_append] at hnd
  intro hx
  exact hnd.2.2 x hx x (List.mem_singleton_self x) rfl

/-- Exchange yields a letter `x ∈ u` not already appearing in `v`. -/
theorem exchange_notMem (G : LanguageGreedoid α) {u v : List α} (hu : u ∈ G.words)
    (hv : v ∈ G.words) (hlt : v.length < u.length) :
    ∃ x ∈ u, x ∉ v ∧ v ++ [x] ∈ G.words := by
  obtain ⟨x, hxu, hvx⟩ := G.exchange hu hv hlt
  exact ⟨x, hxu, G.notMem_of_append_singleton_mem hvx, hvx⟩

/-- Iterative exchange: any shorter feasible word `v` extends using letters from `u` to length
`u.length`. -/
theorem exists_append_of_length_le (G : LanguageGreedoid α) {u v : List α} (hu : u ∈ G.words)
    (hv : v ∈ G.words) (hle : v.length ≤ u.length) :
    ∃ s : List α, s.toFinset ⊆ u.toFinset \ v.toFinset ∧
      v ++ s ∈ G.words ∧ (v ++ s).length = u.length := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing v with
  | zero =>
    refine ⟨[], ?_, by simpa using hv, by simpa using hd.symm⟩
    simp
  | succ d ih =>
    have hlt : v.length < u.length := by omega
    obtain ⟨x, hxu, hxv, hvx⟩ := G.exchange_notMem hu hv hlt
    have hle' : (v ++ [x]).length ≤ u.length := by simp; omega
    have hd' : u.length = (v ++ [x]).length + d := by simp; omega
    obtain ⟨s, hs, hvs, hlen⟩ := ih hvx hle' hd'
    refine ⟨x :: s, ?_, by simpa [List.append_assoc] using hvs,
      by simpa [List.append_assoc] using hlen⟩
    intro y hy
    simp only [List.toFinset_cons, Finset.mem_insert] at hy
    rcases hy with rfl | hys
    · exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hxu, by simpa using hxv⟩
    · have hmem := hs hys
      rw [Finset.mem_sdiff] at hmem ⊢
      refine ⟨hmem.1, ?_⟩
      intro hyv
      exact hmem.2 (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hyv)))

/-- If `v` is feasible and its support is contained in a feasible support `X`, then `v` extends
to a feasible word with support `X`. -/
theorem exists_append_toFinset_eq (G : LanguageGreedoid α) {u v : List α} (hu : u ∈ G.words)
    (hv : v ∈ G.words) (hsub : v.toFinset ⊆ u.toFinset) :
    ∃ s : List α, v ++ s ∈ G.words ∧ (v ++ s).toFinset = u.toFinset := by
  have hle : v.length ≤ u.length := by
    rw [G.length_eq_card_toFinset hv, G.length_eq_card_toFinset hu]
    exact Finset.card_le_card hsub
  obtain ⟨s, hs, hvs, hlen⟩ := G.exists_append_of_length_le hu hv hle
  refine ⟨s, hvs, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [List.toFinset_append, Finset.mem_union] at hx
    rcases hx with hvx | hsx
    · exact hsub hvx
    · exact (Finset.mem_sdiff.mp (hs hsx)).1
  · rw [← G.length_eq_card_toFinset hvs, ← G.length_eq_card_toFinset hu, hlen]

/-- The family of feasible supports `{w.toFinset | w ∈ G.words}` of a language greedoid. -/
def feasibleSupports (G : LanguageGreedoid α) : Set (Finset α) :=
  {X | ∃ w ∈ G.words, w.toFinset = X}

theorem feasibleSupports_def (G : LanguageGreedoid α) :
    G.feasibleSupports = {X | ∃ w ∈ G.words, w.toFinset = X} := by rfl

theorem mem_feasibleSupports_iff (G : LanguageGreedoid α) {X : Finset α} :
    X ∈ G.feasibleSupports ↔ ∃ w ∈ G.words, w.toFinset = X := by rfl

theorem toFinset_mem_feasibleSupports (G : LanguageGreedoid α) {w : List α} (hw : w ∈ G.words) :
    w.toFinset ∈ G.feasibleSupports :=
  (G.mem_feasibleSupports_iff).mpr ⟨w, hw, rfl⟩

/-- The feasible supports of a language greedoid over a finite alphabet form a set-system
greedoid (`PaperLib.Greedoid.IsGreedoid`). -/
theorem toIsGreedoid [Fintype α] (G : LanguageGreedoid α) :
    IsGreedoid (Finset.univ : Finset α) G.feasibleSupports := by
  rw [isGreedoid_iff]
  refine ⟨fun X _ ↦ Finset.subset_univ X, (G.mem_feasibleSupports_iff).mpr ⟨[], G.nil_mem, rfl⟩, ?_⟩
  intro X Y hX hY hlt
  obtain ⟨v, hv, rfl⟩ := (G.mem_feasibleSupports_iff).mp hX
  obtain ⟨u, hu, rfl⟩ := (G.mem_feasibleSupports_iff).mp hY
  rw [← G.length_eq_card_toFinset hv, ← G.length_eq_card_toFinset hu] at hlt
  obtain ⟨x, hxu, hxv, hvx⟩ := G.exchange_notMem hu hv hlt
  refine ⟨x, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hxu, by simpa using hxv⟩,
    (G.mem_feasibleSupports_iff).mpr ⟨v ++ [x], hvx, ?_⟩⟩
  ext y
  simp

/-- Appending a single letter `x ∉ v` produces a feasible word iff `insert x v.toFinset` is a
feasible support. -/
theorem append_singleton_mem_iff_insert_mem_feasibleSupports (G : LanguageGreedoid α)
    {v : List α} (hv : v ∈ G.words) {x : α} (hx : x ∉ v) :
    v ++ [x] ∈ G.words ↔ insert x v.toFinset ∈ G.feasibleSupports := by
  constructor
  · intro hvx
    refine (G.mem_feasibleSupports_iff).mpr ⟨v ++ [x], hvx, ?_⟩
    ext y
    simp
  · intro hmem
    obtain ⟨u, hu, hux⟩ := (G.mem_feasibleSupports_iff).mp hmem
    have hlt : v.length < u.length := by
      rw [G.length_eq_card_toFinset hv, G.length_eq_card_toFinset hu, hux,
        Finset.card_insert_of_notMem (by simpa using hx)]
      exact Nat.lt_succ_self _
    obtain ⟨y, hyu, hyv, hvy⟩ := G.exchange_notMem hu hv hlt
    have hy : y ∈ insert x v.toFinset := by rw [← hux]; exact List.mem_toFinset.mpr hyu
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hyv'
    · exact hvy
    · exact absurd (List.mem_toFinset.mp hyv') hyv

/-! ### Basic Words, Ranks, Continuations, Loops, and Closures -/

/-- A word is *basic* if it is feasible and has maximum length in `G.words`. -/
def IsBasic (G : LanguageGreedoid α) (w : List α) : Prop :=
  w ∈ G.words ∧ ∀ u ∈ G.words, u.length ≤ w.length

theorem isBasic_def (G : LanguageGreedoid α) (w : List α) :
    G.IsBasic w = (w ∈ G.words ∧ ∀ u ∈ G.words, u.length ≤ w.length) := by rfl

theorem isBasic_iff (G : LanguageGreedoid α) {w : List α} :
    G.IsBasic w ↔ w ∈ G.words ∧ ∀ u ∈ G.words, u.length ≤ w.length := by rfl

theorem IsBasic.mem {G : LanguageGreedoid α} {w : List α} (hb : G.IsBasic w) :
    w ∈ G.words := ((G.isBasic_iff).mp hb).1

theorem IsBasic.length_eq {G : LanguageGreedoid α} {u v : List α}
    (hu : G.IsBasic u) (hv : G.IsBasic v) : u.length = v.length :=
  le_antisymm (((G.isBasic_iff).mp hv).2 u hu.mem) (((G.isBasic_iff).mp hu).2 v hv.mem)

/-- Every feasible word in a finite-alphabet greedoid extends to a basic word. -/
theorem exists_extend_basic [Finite α] (G : LanguageGreedoid α) {w : List α}
    (hw : w ∈ G.words) : ∃ s : List α, G.IsBasic (w ++ s) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let S : Finset (Finset α) :=
    Finset.univ.filter (fun X : Finset α ↦ X ∈ G.feasibleSupports ∧ w.toFinset ⊆ X)
  have hne : S.Nonempty := ⟨w.toFinset, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, G.toFinset_mem_feasibleSupports hw, Finset.Subset.refl _⟩⟩
  obtain ⟨X, hXS, hXmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  obtain ⟨-, hXfeas, hwX⟩ := Finset.mem_filter.mp hXS
  obtain ⟨u, hu, rfl⟩ := (G.mem_feasibleSupports_iff).mp hXfeas
  obtain ⟨s, hws, hws_eq⟩ := G.exists_append_toFinset_eq hu hw hwX
  refine ⟨s, (G.isBasic_iff).mpr ⟨hws, fun v hv ↦ ?_⟩⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨x, -, -, hwsx⟩ := G.exchange_notMem hv hws hlt
  have hmemS : (w ++ s ++ [x]).toFinset ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.toFinset_mem_feasibleSupports hwsx, ?_⟩
    intro z hz
    rw [List.mem_toFinset] at hz ⊢
    exact List.mem_append_left _ (List.mem_append_left _ hz)
  have hcard : (w ++ s ++ [x]).toFinset.card ≤ u.toFinset.card := by
    rw [← hXmax]
    exact Finset.le_sup (f := Finset.card) hmemS
  rw [← G.length_eq_card_toFinset hwsx, ← hws_eq, ← G.length_eq_card_toFinset hws] at hcard
  simp at hcard

/-- Every language greedoid over a finite alphabet has a basic word. -/
theorem exists_basic [Finite α] (G : LanguageGreedoid α) : ∃ w, G.IsBasic w := by
  obtain ⟨s, hs⟩ := G.exists_extend_basic G.nil_mem
  exact ⟨s, by simpa using hs⟩

/-- The greedoid rank of a subset `X ⊆ α`: the maximum length of a feasible word supported
in `X`. -/
noncomputable def rank [Fintype α] (G : LanguageGreedoid α) (X : Finset α) : ℕ :=
  (@Finset.filter (Finset α) (fun Y : Finset α ↦ Y ∈ G.feasibleSupports ∧ Y ⊆ X)
    (Classical.decPred _) Finset.univ).sup Finset.card

theorem length_le_rank [Fintype α] (G : LanguageGreedoid α) {w : List α} {X : Finset α}
    (hw : w ∈ G.words) (hsub : w.toFinset ⊆ X) : w.length ≤ G.rank X := by
  rw [G.length_eq_card_toFinset hw, rank]
  exact Finset.le_sup (f := Finset.card) (by
    simp [G.toFinset_mem_feasibleSupports hw, hsub])

theorem exists_word_length_eq_rank [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    ∃ w ∈ G.words, w.toFinset ⊆ X ∧ w.length = G.rank X := by
  let S := @Finset.filter (Finset α) (fun Y : Finset α ↦ Y ∈ G.feasibleSupports ∧ Y ⊆ X)
    (Classical.decPred _) Finset.univ
  have hne : S.Nonempty := ⟨∅, by simp [S, mem_feasibleSupports_iff, G.nil_mem]⟩
  obtain ⟨Y, hYS, hYmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  have hmem : Y ∈ G.feasibleSupports ∧ Y ⊆ X := by simpa [S] using hYS
  obtain ⟨w, hw, rfl⟩ := (G.mem_feasibleSupports_iff).mp hmem.1
  exact ⟨w, hw, hmem.2, by rw [G.length_eq_card_toFinset hw, ← hYmax]; rfl⟩

theorem rank_le_iff [Fintype α] (G : LanguageGreedoid α) (X : Finset α) (k : ℕ) :
    G.rank X ≤ k ↔ ∀ w ∈ G.words, w.toFinset ⊆ X → w.length ≤ k := by
  constructor
  · intro hk w hw hsub
    exact le_trans (G.length_le_rank hw hsub) hk
  · intro h
    obtain ⟨w, hw, hsub, hlen⟩ := G.exists_word_length_eq_rank X
    exact hlen ▸ h w hw hsub

theorem rank_mono [Fintype α] (G : LanguageGreedoid α) : Monotone G.rank := by
  intro X Y hXY
  rw [G.rank_le_iff]
  intro w hw hsub
  exact G.length_le_rank hw (hsub.trans hXY)

@[simp]
theorem rank_empty [Fintype α] (G : LanguageGreedoid α) : G.rank ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [G.rank_le_iff]
  intro w hw hsub
  rw [G.length_eq_card_toFinset hw, Finset.subset_empty.mp hsub, Finset.card_empty]

theorem rank_toFinset [Fintype α] (G : LanguageGreedoid α) {w : List α} (hw : w ∈ G.words) :
    G.rank w.toFinset = w.length := by
  apply le_antisymm
  · rw [G.rank_le_iff]
    intro u hu hsub
    rw [G.length_eq_card_toFinset hu, G.length_eq_card_toFinset hw]
    exact Finset.card_le_card hsub
  · exact G.length_le_rank hw (Finset.Subset.refl _)

/-- The rank of the greedoid `G`, equal to `G.rank Finset.univ` and the length of any basic word. -/
noncomputable def greedoidRank [Fintype α] (G : LanguageGreedoid α) : ℕ :=
  G.rank Finset.univ

theorem greedoidRank_def [Fintype α] (G : LanguageGreedoid α) :
    G.greedoidRank = G.rank Finset.univ := by rfl

theorem length_le_greedoidRank [Fintype α] (G : LanguageGreedoid α) {w : List α}
    (hw : w ∈ G.words) : w.length ≤ G.greedoidRank := by
  rw [greedoidRank_def]
  exact G.length_le_rank hw (Finset.subset_univ _)

theorem IsBasic.length_eq_greedoidRank [Fintype α] {G : LanguageGreedoid α} {w : List α}
    (hb : G.IsBasic w) : w.length = G.greedoidRank := by
  apply le_antisymm (G.length_le_greedoidRank hb.mem)
  rw [greedoidRank_def]
  obtain ⟨u, hu, -, hlen⟩ := G.exists_word_length_eq_rank Finset.univ
  rw [← hlen]
  exact ((G.isBasic_iff).mp hb).2 u hu

theorem isBasic_iff_length_eq_greedoidRank [Fintype α] (G : LanguageGreedoid α) {w : List α} :
    G.IsBasic w ↔ w ∈ G.words ∧ w.length = G.greedoidRank := by
  constructor
  · intro hb; exact ⟨hb.mem, hb.length_eq_greedoidRank⟩
  · rintro ⟨hw, hlen⟩
    exact (G.isBasic_iff).mpr ⟨hw, fun u hu ↦ hlen.symm ▸ G.length_le_greedoidRank hu⟩

/-- The basis rank `b(X) = max_{w ∈ G.words} |w.toFinset ∩ X|`. -/
noncomputable def basisRank [Fintype α] (G : LanguageGreedoid α) (X : Finset α) : ℕ :=
  (@Finset.filter (Finset α) (fun Y : Finset α ↦ Y ∈ G.feasibleSupports)
    (Classical.decPred _) Finset.univ).sup (fun Y ↦ (Y ∩ X).card)

theorem card_inter_le_basisRank [Fintype α] (G : LanguageGreedoid α) {w : List α}
    (hw : w ∈ G.words) (X : Finset α) : (w.toFinset ∩ X).card ≤ G.basisRank X := by
  classical
  rw [basisRank]
  exact Finset.le_sup (f := fun Y : Finset α ↦ (Y ∩ X).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.toFinset_mem_feasibleSupports hw⟩)

theorem exists_basic_card_inter_eq_basisRank [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    ∃ w, G.IsBasic w ∧ (w.toFinset ∩ X).card = G.basisRank X := by
  classical
  let S := Finset.univ.filter (fun Y : Finset α ↦ Y ∈ G.feasibleSupports)
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (G.mem_feasibleSupports_iff).mpr ⟨[], G.nil_mem, rfl⟩⟩⟩
  obtain ⟨Y, hYS, hYmax⟩ := Finset.exists_mem_eq_sup S hne (fun Z ↦ (Z ∩ X).card)
  obtain ⟨-, hYfeas⟩ := Finset.mem_filter.mp hYS
  obtain ⟨w, hw, rfl⟩ := (G.mem_feasibleSupports_iff).mp hYfeas
  obtain ⟨s, hbs⟩ := G.exists_extend_basic hw
  refine ⟨w ++ s, hbs, le_antisymm (G.card_inter_le_basisRank hbs.mem X) ?_⟩
  rw [basisRank]
  change S.sup (fun Z ↦ (Z ∩ X).card) ≤ _
  rw [hYmax]
  apply Finset.card_le_card
  intro z hz
  rw [Finset.mem_inter] at hz ⊢
  exact ⟨by rw [List.toFinset_append, Finset.mem_union]; left; exact hz.1, hz.2⟩

@[simp]
theorem basisRank_empty [Fintype α] (G : LanguageGreedoid α) : G.basisRank ∅ = 0 := by
  obtain ⟨w, -, h⟩ := G.exists_basic_card_inter_eq_basisRank ∅
  simpa using h.symm

theorem basisRank_mono [Fintype α] (G : LanguageGreedoid α) : Monotone G.basisRank := by
  intro X Y hXY
  obtain ⟨w, hw, h⟩ := G.exists_basic_card_inter_eq_basisRank X
  rw [← h]
  exact le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hXY))
    (G.card_inter_le_basisRank hw.mem Y)

theorem basisRank_insert_le [Fintype α] (G : LanguageGreedoid α) (X : Finset α) (x : α) :
    G.basisRank (insert x X) ≤ G.basisRank X + 1 := by
  obtain ⟨w, hw, h⟩ := G.exists_basic_card_inter_eq_basisRank (insert x X)
  rw [← h]
  have hsub : w.toFinset ∩ insert x X ⊆ insert x (w.toFinset ∩ X) := by
    intro y hy
    rw [Finset.mem_inter, Finset.mem_insert] at hy
    rcases hy.2 with rfl | hyX
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hy.1, hyX⟩)
  calc (w.toFinset ∩ insert x X).card
      ≤ (insert x (w.toFinset ∩ X)).card := Finset.card_le_card hsub
    _ ≤ (w.toFinset ∩ X).card + 1 := Finset.card_insert_le _ _
    _ ≤ G.basisRank X + 1 := Nat.add_le_add_right (G.card_inter_le_basisRank hw.mem X) 1

theorem basisRank_le_greedoidRank [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    G.basisRank X ≤ G.greedoidRank := by
  obtain ⟨w, hw, h⟩ := G.exists_basic_card_inter_eq_basisRank X
  rw [← h, ← hw.length_eq_greedoidRank, G.length_eq_card_toFinset hw.mem]
  exact Finset.card_le_card Finset.inter_subset_left

theorem basisRank_le_card [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    G.basisRank X ≤ X.card := by
  obtain ⟨w, -, h⟩ := G.exists_basic_card_inter_eq_basisRank X
  rw [← h]
  exact Finset.card_le_card Finset.inter_subset_right

theorem rank_le_basisRank [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    G.rank X ≤ G.basisRank X := by
  obtain ⟨w, hw, hsub, hlen⟩ := G.exists_word_length_eq_rank X
  rw [← hlen, G.length_eq_card_toFinset hw, ← Finset.inter_eq_left.mpr hsub]
  exact G.card_inter_le_basisRank hw X

theorem basisRank_toFinset [Fintype α] (G : LanguageGreedoid α) {w : List α} (hw : w ∈ G.words) :
    G.basisRank w.toFinset = w.length := by
  apply le_antisymm
  · rw [G.length_eq_card_toFinset hw]
    exact G.basisRank_le_card w.toFinset
  · rw [← G.rank_toFinset hw]
    exact G.rank_le_basisRank w.toFinset

/-- The set of feasible continuations `Γ[u]` of a word `u`. -/
noncomputable def cont [Fintype α] (G : LanguageGreedoid α) (u : List α) : Finset α :=
  @Finset.filter α (fun x ↦ u ++ [x] ∈ G.words) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_cont_iff [Fintype α] (G : LanguageGreedoid α) {u : List α} {x : α} :
    x ∈ G.cont u ↔ u ++ [x] ∈ G.words := by
  simp [cont]

theorem cont_eq_empty_iff_isBasic [Fintype α] (G : LanguageGreedoid α) {u : List α}
    (hu : u ∈ G.words) : G.cont u = ∅ ↔ G.IsBasic u := by
  constructor
  · intro hempty
    refine (G.isBasic_iff).mpr ⟨hu, fun v hv ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨x, -, hux⟩ := G.exchange hv hu hlt
    have hx : x ∈ G.cont u := (G.mem_cont_iff).mpr hux
    rw [hempty] at hx
    exact Finset.notMem_empty x hx
  · intro hb
    ext x
    simp only [mem_cont_iff, Finset.notMem_empty, iff_false]
    intro hux
    have hle := ((G.isBasic_iff).mp hb).2 (u ++ [x]) hux
    simp at hle

/-- A letter `x` is a *loop* if no feasible word contains it. -/
def IsLoop (G : LanguageGreedoid α) (x : α) : Prop :=
  ∀ w ∈ G.words, x ∉ w

theorem isLoop_def (G : LanguageGreedoid α) (x : α) :
    G.IsLoop x = ∀ w ∈ G.words, x ∉ w := by rfl

theorem isLoop_iff (G : LanguageGreedoid α) {x : α} :
    G.IsLoop x ↔ ∀ w ∈ G.words, x ∉ w := by rfl

/-- A greedoid is *normal* if it contains no loops. -/
def IsNormal (G : LanguageGreedoid α) : Prop :=
  ∀ x : α, ¬G.IsLoop x

theorem isNormal_def (G : LanguageGreedoid α) :
    G.IsNormal = ∀ x : α, ¬G.IsLoop x := by rfl

theorem isNormal_iff (G : LanguageGreedoid α) :
    G.IsNormal ↔ ∀ x : α, ∃ w ∈ G.words, x ∈ w := by
  simp [IsNormal, IsLoop]

/-- The rank closure `σ_r(X) = {y | r(X ∪ {y}) = r(X)}`. -/
noncomputable def rankClosure [Fintype α] (G : LanguageGreedoid α) (X : Finset α) : Finset α :=
  @Finset.filter α (fun y ↦ G.rank (insert y X) = G.rank X) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_rankClosure_iff [Fintype α] (G : LanguageGreedoid α) {X : Finset α} {y : α} :
    y ∈ G.rankClosure X ↔ G.rank (insert y X) = G.rank X := by
  simp [rankClosure]

theorem subset_rankClosure [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    X ⊆ G.rankClosure X := by
  intro y hy
  simp [Finset.insert_eq_of_mem hy]

/-- For a feasible word `u`, a letter lies in `σ_r(u.toFinset)` iff it is not a continuation
of `u`. -/
theorem mem_rankClosure_toFinset_iff [Fintype α] (G : LanguageGreedoid α) {u : List α}
    (hu : u ∈ G.words) (y : α) : y ∈ G.rankClosure u.toFinset ↔ y ∉ G.cont u := by
  rw [mem_rankClosure_iff, mem_cont_iff, G.rank_toFinset hu]
  constructor
  · intro heq huy
    have hle : (u ++ [y]).length ≤ u.length := by
      rw [← heq]
      apply G.length_le_rank huy
      intro z hz
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz
      rcases hz with hzu | rfl
      · exact Finset.mem_insert_of_mem hzu
      · exact Finset.mem_insert_self _ _
    simp at hle
  · intro hnuy
    apply le_antisymm
    · rw [G.rank_le_iff]
      intro v hv hsub
      by_contra hlt
      push Not at hlt
      obtain ⟨z, hzv, hzu, huz⟩ := G.exchange_notMem hv hu hlt
      have hz := hsub (List.mem_toFinset.mpr hzv)
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hzu'
      · exact hnuy huz
      · exact hzu (List.mem_toFinset.mp hzu')
    · rw [← G.rank_toFinset hu]
      exact G.rank_mono (Finset.subset_insert y u.toFinset)

/-- The kernel closure `κ(X) = ⋃ {w.toFinset | w ∈ G.words ∧ w.toFinset ⊆ σ_r(X)}`. -/
noncomputable def kernelClosure [Fintype α] (G : LanguageGreedoid α) (X : Finset α) : Finset α :=
  @Finset.filter α (fun y ↦ ∃ w ∈ G.words, w.toFinset ⊆ G.rankClosure X ∧ y ∈ w)
    (Classical.decPred _) Finset.univ

theorem mem_kernelClosure_iff [Fintype α] (G : LanguageGreedoid α) {X : Finset α} {y : α} :
    y ∈ G.kernelClosure X ↔ ∃ w ∈ G.words, w.toFinset ⊆ G.rankClosure X ∧ y ∈ w := by
  simp [kernelClosure]

theorem kernelClosure_subset_rankClosure [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    G.kernelClosure X ⊆ G.rankClosure X := by
  intro y hy
  obtain ⟨w, -, hsub, hyw⟩ := (G.mem_kernelClosure_iff).mp hy
  exact hsub (List.mem_toFinset.mpr hyw)

/-- A subset `X` is a *partial alphabet* if it is a union of feasible supports. -/
def IsPartialAlphabet (G : LanguageGreedoid α) (X : Finset α) : Prop :=
  ∀ x ∈ X, ∃ w ∈ G.words, w.toFinset ⊆ X ∧ x ∈ w

theorem isPartialAlphabet_def (G : LanguageGreedoid α) (X : Finset α) :
    G.IsPartialAlphabet X = ∀ x ∈ X, ∃ w ∈ G.words, w.toFinset ⊆ X ∧ x ∈ w := by rfl

theorem IsPartialAlphabet.subset_kernelClosure [Fintype α] {G : LanguageGreedoid α}
    {X : Finset α} (hP : G.IsPartialAlphabet X) : X ⊆ G.kernelClosure X := by
  intro x hx
  obtain ⟨w, hw, hsub, hxw⟩ := hP x hx
  exact (G.mem_kernelClosure_iff).mpr ⟨w, hw, hsub.trans (G.subset_rankClosure X), hxw⟩

theorem isPartialAlphabet_kernelClosure [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    G.IsPartialAlphabet (G.kernelClosure X) := by
  intro y hy
  obtain ⟨w, hw, hsub, hyw⟩ := (G.mem_kernelClosure_iff).mp hy
  refine ⟨w, hw, ?_, hyw⟩
  intro z hz
  exact (G.mem_kernelClosure_iff).mpr ⟨w, hw, hsub, List.mem_toFinset.mp hz⟩

theorem isPartialAlphabet_union {G : LanguageGreedoid α} {X Y : Finset α}
    (hX : G.IsPartialAlphabet X) (hY : G.IsPartialAlphabet Y) :
    G.IsPartialAlphabet (X ∪ Y) := by
  intro x hx
  rw [Finset.mem_union] at hx
  rcases hx with hxX | hxY
  · obtain ⟨w, hw, hsub, hxw⟩ := hX x hxX
    exact ⟨w, hw, hsub.trans Finset.subset_union_left, hxw⟩
  · obtain ⟨w, hw, hsub, hxw⟩ := hY x hxY
    exact ⟨w, hw, hsub.trans Finset.subset_union_right, hxw⟩

/-! ### Contraction Minors and Flat Equivalence -/

/-- The contraction minor `G / u` of a language greedoid `G` by a feasible word `u`. -/
def contract (G : LanguageGreedoid α) (u : List α) (hu : u ∈ G.words) : LanguageGreedoid α where
  words := {v | u ++ v ∈ G.words}
  nodup := fun v hv ↦ (List.nodup_append.mp (G.nodup hv)).2.1
  nonempty := ⟨[], by simpa using hu⟩
  prefix_closed := fun v₁ v₂ hv ↦ by
    change u ++ v₁ ∈ G.words
    exact G.prefix_closed (by simpa [List.append_assoc] using hv)
  exchange := fun v₁ v₂ hv₁ hv₂ hlt ↦ by
    have hlt' : (u ++ v₂).length < (u ++ v₁).length := by simp; omega
    obtain ⟨x, hx, hnot, hmem⟩ := G.exchange_notMem hv₁ hv₂ hlt'
    rw [List.mem_append] at hx
    rcases hx with hxu | hxv₁
    · exact absurd (List.mem_append_left _ hxu) hnot
    · exact ⟨x, hxv₁, by simpa [List.append_assoc] using hmem⟩

@[simp]
theorem mem_contract_iff (G : LanguageGreedoid α) {u : List α} (hu : u ∈ G.words) {v : List α} :
    v ∈ (G.contract u hu).words ↔ u ++ v ∈ G.words := by rfl

theorem contract_disjoint (G : LanguageGreedoid α) {u v : List α} (hu : u ∈ G.words)
    (hv : v ∈ (G.contract u hu).words) : Disjoint u.toFinset v.toFinset := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  have hnd := List.nodup_append.mp (G.nodup hv)
  exact hnd.2.2 x (List.mem_toFinset.mp hxu) x (List.mem_toFinset.mp hxv) rfl

theorem contract_cont [Fintype α] (G : LanguageGreedoid α) {u : List α} (hu : u ∈ G.words)
    (v : List α) : (G.contract u hu).cont v = G.cont (u ++ v) := by
  ext x
  simp [List.append_assoc]

theorem contract_isBasic_iff (G : LanguageGreedoid α) {u : List α} (hu : u ∈ G.words)
    {v : List α} : (G.contract u hu).IsBasic v ↔ G.IsBasic (u ++ v) := by
  constructor
  · intro hb
    obtain ⟨hv, hmax⟩ := ((G.contract u hu).isBasic_iff).mp hb
    refine (G.isBasic_iff).mpr ⟨hv, fun w hw ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨x, -, hux⟩ := G.exchange hw hv hlt
    have hle := hmax (v ++ [x]) (by simpa [List.append_assoc] using hux)
    simp at hle
  · intro hb
    obtain ⟨hv, hmax⟩ := (G.isBasic_iff).mp hb
    refine ((G.contract u hu).isBasic_iff).mpr ⟨hv, fun w hw ↦ ?_⟩
    have hle := hmax (u ++ w) hw
    simp only [List.length_append, add_le_add_iff_left] at hle
    exact hle

theorem contract_greedoidRank [Fintype α] (G : LanguageGreedoid α) {u : List α}
    (hu : u ∈ G.words) : (G.contract u hu).greedoidRank + u.length = G.greedoidRank := by
  obtain ⟨v, hv⟩ := (G.contract u hu).exists_basic
  have huv := (G.contract_isBasic_iff hu).mp hv
  rw [← hv.length_eq_greedoidRank, ← huv.length_eq_greedoidRank, List.length_append, add_comm]

/-- Flat equivalence `u ~ v` on words: `u` and `v` have the same contraction minor. -/
def FlatEquiv (G : LanguageGreedoid α) (u v : List α) : Prop :=
  ∀ s : List α, u ++ s ∈ G.words ↔ v ++ s ∈ G.words

theorem flatEquiv_def (G : LanguageGreedoid α) (u v : List α) :
    G.FlatEquiv u v = ∀ s : List α, u ++ s ∈ G.words ↔ v ++ s ∈ G.words := by rfl

theorem FlatEquiv.refl (G : LanguageGreedoid α) (u : List α) : G.FlatEquiv u u :=
  fun _ ↦ Iff.rfl

theorem FlatEquiv.symm {G : LanguageGreedoid α} {u v : List α} (h : G.FlatEquiv u v) :
    G.FlatEquiv v u :=
  fun s ↦ (h s).symm

theorem FlatEquiv.trans {G : LanguageGreedoid α} {u v w : List α}
    (h1 : G.FlatEquiv u v) (h2 : G.FlatEquiv v w) : G.FlatEquiv u w :=
  fun s ↦ (h1 s).trans (h2 s)

theorem FlatEquiv.cont_eq [Fintype α] {G : LanguageGreedoid α} {u v : List α}
    (h : G.FlatEquiv u v) : G.cont u = G.cont v := by
  ext x
  simp [h [x]]

theorem FlatEquiv.length_eq [Finite α] {G : LanguageGreedoid α} {u v : List α}
    (hu : u ∈ G.words) (hv : v ∈ G.words) (h : G.FlatEquiv u v) : u.length = v.length := by
  obtain ⟨s, hs⟩ := G.exists_extend_basic hu
  have hvs : G.IsBasic (v ++ s) := by
    rw [← G.contract_isBasic_iff hv]
    have hus := ((G.contract u hu).isBasic_iff).mp ((G.contract_isBasic_iff hu).mpr hs)
    exact ((G.contract v hv).isBasic_iff).mpr ⟨(h s).mp hus.1, fun t ht ↦ hus.2 t ((h t).mpr ht)⟩
  have hlen := hs.length_eq hvs
  simp only [List.length_append] at hlen
  omega

/-! ### Interval Property and Local Poset Property -/

/-- The word interval property of a greedoid: any shorter feasible word can be augmented by a
subword of any longer feasible word to reach at least the longer word's length. -/
def IsInterval (G : LanguageGreedoid α) : Prop :=
  ∀ ⦃u v : List α⦄, u ∈ G.words → v ∈ G.words → u.length < v.length →
    ∃ v' : List α, v'.Sublist v ∧ v.length - u.length ≤ v'.length ∧ u ++ v' ∈ G.words

theorem isInterval_def (G : LanguageGreedoid α) :
    G.IsInterval =
      ∀ ⦃u v : List α⦄, u ∈ G.words → v ∈ G.words → u.length < v.length →
        ∃ v' : List α, v'.Sublist v ∧ v.length - u.length ≤ v'.length ∧ u ++ v' ∈ G.words := by
  rfl

/-- The set interval property: if `X ⊆ Y ⊆ Z` are feasible supports, `x ∉ Z`, and both
`insert x X` and `insert x Z` are feasible supports, then `insert x Y` is a feasible support. -/
def IsSetInterval (G : LanguageGreedoid α) : Prop :=
  ∀ ⦃X Y Z : Finset α⦄, X ⊆ Y → Y ⊆ Z →
    X ∈ G.feasibleSupports → Y ∈ G.feasibleSupports → Z ∈ G.feasibleSupports →
    ∀ ⦃x : α⦄, x ∉ Z →
      insert x X ∈ G.feasibleSupports → insert x Z ∈ G.feasibleSupports →
      insert x Y ∈ G.feasibleSupports

theorem isSetInterval_def (G : LanguageGreedoid α) :
    G.IsSetInterval =
      ∀ ⦃X Y Z : Finset α⦄, X ⊆ Y → Y ⊆ Z →
        X ∈ G.feasibleSupports → Y ∈ G.feasibleSupports → Z ∈ G.feasibleSupports →
        ∀ ⦃x : α⦄, x ∉ Z →
          insert x X ∈ G.feasibleSupports → insert x Z ∈ G.feasibleSupports →
          insert x Y ∈ G.feasibleSupports := by
  rfl

private theorem isSetInterval_of_isInterval {G : LanguageGreedoid α} (hI : G.IsInterval) :
    G.IsSetInterval := by
  intro X Y Z hXY hYZ hX hY _hZ x hxZ hXx hZx
  obtain ⟨αw, hα, rfl⟩ := (G.mem_feasibleSupports_iff).mp hX
  obtain ⟨β0, hβ0, hβ0_eq⟩ := (G.mem_feasibleSupports_iff).mp hY
  obtain ⟨uZx, huZx, huZx_eq⟩ := (G.mem_feasibleSupports_iff).mp hZx
  obtain ⟨sY, hβ, hβ_eq⟩ := G.exists_append_toFinset_eq hβ0 hα (hβ0_eq.symm ▸ hXY)
  rw [hβ0_eq] at hβ_eq
  have hxα : x ∉ αw := fun h ↦ hxZ (hYZ (hXY (List.mem_toFinset.mpr h)))
  have hαx : αw ++ [x] ∈ G.words :=
    (G.append_singleton_mem_iff_insert_mem_feasibleSupports hα hxα).mpr hXx
  have hsub_αx : (αw ++ [x]).toFinset ⊆ uZx.toFinset := by
    rw [huZx_eq]
    intro z hz
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hz
    rcases hz with hzα | rfl
    · exact Finset.mem_insert_of_mem (hYZ (hXY hzα))
    · exact Finset.mem_insert_self _ _
  obtain ⟨π, hαxπ, hαxπ_eq⟩ := G.exists_append_toFinset_eq huZx hαx hsub_αx
  rw [huZx_eq] at hαxπ_eq
  have hlt : (αw ++ sY).length < (αw ++ [x] ++ π).length := by
    rw [G.length_eq_card_toFinset hβ, hβ_eq, G.length_eq_card_toFinset hαxπ, hαxπ_eq,
      Finset.card_insert_of_notMem hxZ]
    exact Nat.lt_succ_of_le (Finset.card_le_card hYZ)
  obtain ⟨v', hv'sub, hv'len, hβv'⟩ := hI hβ hαxπ hlt
  have hdisj : Disjoint (αw ++ sY).toFinset v'.toFinset := G.contract_disjoint hβ hβv'
  have hv'_sub_sdiff : v'.toFinset ⊆ insert x Z \ Y := by
    intro z hz
    rw [Finset.mem_sdiff]
    refine ⟨?_, fun hzY ↦ Finset.disjoint_left.mp hdisj (hβ_eq.symm ▸ hzY) hz⟩
    rw [← hαxπ_eq, List.mem_toFinset]
    exact hv'sub.subset (List.mem_toFinset.mp hz)
  have hcard_sdiff : (insert x Z \ Y).card = (αw ++ [x] ++ π).length - (αw ++ sY).length := by
    rw [G.length_eq_card_toFinset hαxπ, hαxπ_eq, G.length_eq_card_toFinset hβ, hβ_eq,
      Finset.card_sdiff_of_subset (hYZ.trans (Finset.subset_insert x Z))]
  have hv'_nd : v'.Nodup := (List.nodup_append.mp (G.nodup hβv')).2.1
  have hv'_eq : v'.toFinset = insert x Z \ Y := by
    apply Finset.eq_of_subset_of_card_le hv'_sub_sdiff
    rw [List.toFinset_card_of_nodup hv'_nd, hcard_sdiff]
    exact hv'len
  have hxv' : x ∈ v' := by
    rw [← List.mem_toFinset, hv'_eq, Finset.mem_sdiff]
    exact ⟨Finset.mem_insert_self _ _, fun hxY ↦ hxZ (hYZ hxY)⟩
  cases hv' : v' with
  | nil => exact absurd (hv' ▸ hxv') List.not_mem_nil
  | cons a t =>
    subst hv'
    have ha_eq : a = x := by
      have ha_sub : (a :: t).Sublist (αw ++ (x :: π)) := by simpa [List.append_assoc] using hv'sub
      have ha_not_α : a ∉ αw := by
        intro haα
        exact Finset.disjoint_left.mp hdisj
          (List.mem_toFinset.mpr (List.mem_append_left _ haα))
          (List.mem_toFinset.mpr List.mem_cons_self)
      have h_sub_xπ : ∀ l : List α, a ∉ l → (a :: t).Sublist (l ++ (x :: π)) →
          (a :: t).Sublist (x :: π) := by
        intro l
        induction l with
        | nil => intro _ h; simpa using h
        | cons c cs ih =>
          intro hnot h
          rw [List.cons_append] at h
          cases h with
          | cons _ h' => exact ih (fun hm ↦ hnot (List.mem_cons_of_mem c hm)) h'
          | cons_cons _ _ => exact absurd List.mem_cons_self hnot
      cases h_sub_xπ αw ha_not_α ha_sub with
      | cons_cons _ _ => rfl
      | cons _ hπ =>
        have hxπ : x ∈ π := hπ.subset hxv'
        have hnd := List.nodup_append.mp (G.nodup hαxπ)
        exact absurd hxπ (fun h ↦ hnd.2.2 x (List.mem_append_right _ List.mem_cons_self) x h rfl)
    subst ha_eq
    have hβx : (αw ++ sY) ++ [a] ∈ G.words :=
      G.mem_of_prefix ⟨t, by simp [List.append_assoc]⟩ hβv'
    refine (G.mem_feasibleSupports_iff).mpr ⟨(αw ++ sY) ++ [a], hβx, ?_⟩
    rw [List.toFinset_append, hβ_eq]
    ext z; simp

private theorem isSetInterval_contract {G : LanguageGreedoid α} (hSI : G.IsSetInterval)
    {u : List α} (hu : u ∈ G.words) : (G.contract u hu).IsSetInterval := by
  intro X Y Z hXY hYZ hX hY hZ x hxZ hXx hZx
  obtain ⟨vX, hvX, rfl⟩ := ((G.contract u hu).mem_feasibleSupports_iff).mp hX
  obtain ⟨vY, hvY, rfl⟩ := ((G.contract u hu).mem_feasibleSupports_iff).mp hY
  obtain ⟨vZ, hvZ, rfl⟩ := ((G.contract u hu).mem_feasibleSupports_iff).mp hZ
  have hx_not_u : x ∉ u.toFinset := by
    obtain ⟨w, hw, hw_eq⟩ := ((G.contract u hu).mem_feasibleSupports_iff).mp hZx
    have hdisjw := G.contract_disjoint hu hw
    exact fun hxu ↦ Finset.disjoint_left.mp hdisjw hxu (hw_eq.symm ▸ Finset.mem_insert_self _ _)
  have hx_not_uZ : x ∉ (u ++ vZ).toFinset := by
    rw [List.toFinset_append, Finset.mem_union]
    push Not; exact ⟨hx_not_u, hxZ⟩
  have hXx' : insert x (u ++ vX).toFinset ∈ G.feasibleSupports := by
    obtain ⟨w, hw, hw_eq⟩ := ((G.contract u hu).mem_feasibleSupports_iff).mp hXx
    refine (G.mem_feasibleSupports_iff).mpr ⟨u ++ w, hw, ?_⟩
    rw [List.toFinset_append, hw_eq, List.toFinset_append, Finset.union_insert]
  have hZx' : insert x (u ++ vZ).toFinset ∈ G.feasibleSupports := by
    obtain ⟨w, hw, hw_eq⟩ := ((G.contract u hu).mem_feasibleSupports_iff).mp hZx
    refine (G.mem_feasibleSupports_iff).mpr ⟨u ++ w, hw, ?_⟩
    rw [List.toFinset_append, hw_eq, List.toFinset_append, Finset.union_insert]
  have hXY' : (u ++ vX).toFinset ⊆ (u ++ vY).toFinset := by
    rw [List.toFinset_append, List.toFinset_append]
    exact Finset.union_subset_union_right hXY
  have hYZ' : (u ++ vY).toFinset ⊆ (u ++ vZ).toFinset := by
    rw [List.toFinset_append, List.toFinset_append]
    exact Finset.union_subset_union_right hYZ
  have hYx' := hSI hXY' hYZ' (G.toFinset_mem_feasibleSupports hvX)
    (G.toFinset_mem_feasibleSupports hvY) (G.toFinset_mem_feasibleSupports hvZ)
    hx_not_uZ hXx' hZx'
  have hx_not_uY : x ∉ u ++ vY := fun h ↦ hx_not_uZ (hYZ' (List.mem_toFinset.mpr h))
  have huvYx : (u ++ vY) ++ [x] ∈ G.words :=
    (G.append_singleton_mem_iff_insert_mem_feasibleSupports hvY hx_not_uY).mpr hYx'
  refine ((G.contract u hu).mem_feasibleSupports_iff).mpr
    ⟨vY ++ [x], by simpa [List.append_assoc] using huvYx, ?_⟩
  ext z; simp

private theorem exists_sublist_of_singleton_isSetInterval {G : LanguageGreedoid α}
    (hSI : G.IsSetInterval) {a : α} {v : List α} (ha : [a] ∈ G.words) (hv : v ∈ G.words)
    (hlt : 1 < v.length) :
    ∃ v' : List α, v'.Sublist v ∧ v.length - 1 ≤ v'.length ∧ a :: v' ∈ G.words := by
  by_cases hall : ∀ i ≤ v.length, a :: v.take i ∈ G.words
  · exact ⟨v, List.Sublist.refl v, Nat.sub_le _ _, by simpa using hall v.length le_rfl⟩
  · push Not at hall
    have hex : ∃ i, i ≤ v.length ∧ a :: v.take i ∉ G.words := hall
    classical
    let t := Nat.find hex
    have ht_spec : t ≤ v.length ∧ a :: v.take t ∉ G.words := Nat.find_spec hex
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := Nat.eq_zero_of_not_pos h0
      rw [ht0] at ht_spec
      exact ht_spec.2 (by simpa using ha)
    have ht_pred : a :: v.take (t - 1) ∈ G.words := by
      by_contra hnot
      exact Nat.find_min hex (Nat.sub_lt ht_pos Nat.zero_lt_one) ⟨by omega, hnot⟩
    let y : α := v[t - 1]'(by omega)
    have htake_t : v.take t = v.take (t - 1) ++ [y] := by
      have h1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [h1, List.take_succ_eq_append_getElem (by omega)]
    have h_step : ∀ j, t ≤ j → j ≤ v.length →
        a :: (v.take (t - 1) ++ (v.drop t).take (j - t)) ∈ G.words := by
      intro j htj hjv
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases hjeq : j + 1 = t
        · rw [hjeq]; simpa using ht_pred
        · have htj' : t ≤ j := by omega
          have hprev := ih htj' (by omega)
          let u_j : List α := a :: (v.take (t - 1) ++ (v.drop t).take (j - t))
          have hu_j_len : u_j.length = j := by
            simp only [u_j, List.length_cons, List.length_append, List.length_take,
              List.length_drop]
            omega
          have hvj : v.take (j + 1) ∈ G.words :=
            G.mem_of_prefix (List.take_prefix (j + 1) v) hv
          have hvj_len : (v.take (j + 1)).length = j + 1 := by simp; omega
          have hlt_j : u_j.length < (v.take (j + 1)).length := by rw [hu_j_len, hvj_len]; omega
          obtain ⟨z, hzvj, hzu, huz⟩ := G.exchange_notMem hvj hprev hlt_j
          have hv_split : v.take (j + 1) =
              v.take (t - 1) ++ [y] ++ (v.drop t).take (j - t) ++ [v[j]'(by omega)] := by
            rw [List.take_succ_eq_append_getElem (by omega)]
            congr 1
            have h2 : v.take j = v.take t ++ (v.drop t).take (j - t) := by
              have := List.take_add (l := v) (i := t) (j := j - t)
              rwa [show t + (j - t) = j by omega] at this
            rw [h2, htake_t]
          have hz_cases : z = y ∨ z = v[j]'(by omega) := by
            rw [hv_split] at hzvj
            simp only [List.mem_append, List.mem_singleton] at hzvj
            rcases hzvj with ((h1 | h2) | h3) | h4
            · exact absurd (List.mem_cons_of_mem a (List.mem_append_left _ h1)) hzu
            · left; exact h2
            · exact absurd (List.mem_cons_of_mem a (List.mem_append_right _ h3)) hzu
            · right; exact h4
          rcases hz_cases with rfl | rfl
          · exfalso
            have hy_not_u : y ∉ u_j.toFinset := List.mem_toFinset.not.mpr hzu
            have hX := G.toFinset_mem_feasibleSupports
              (G.mem_of_prefix (List.take_prefix (t - 1) v) hv)
            have hY := G.toFinset_mem_feasibleSupports ht_pred
            have hZ := G.toFinset_mem_feasibleSupports hprev
            have hXY : (v.take (t - 1)).toFinset ⊆ (a :: v.take (t - 1)).toFinset := by
              intro w hw; simp [hw]
            have hYZ : (a :: v.take (t - 1)).toFinset ⊆ u_j.toFinset := by
              intro w hw
              simp only [u_j, List.toFinset_cons, List.toFinset_append, Finset.mem_insert,
                Finset.mem_union] at hw ⊢
              rcases hw with rfl | hw'
              · left; rfl
              · right; left; exact hw'
            have hXy : insert y (v.take (t - 1)).toFinset ∈ G.feasibleSupports := by
              refine (G.mem_feasibleSupports_iff).mpr
                ⟨v.take t, G.mem_of_prefix (List.take_prefix t v) hv, ?_⟩
              rw [htake_t, List.toFinset_append]
              ext w; simp
            have hZy : insert y u_j.toFinset ∈ G.feasibleSupports := by
              refine (G.mem_feasibleSupports_iff).mpr ⟨u_j ++ [y], huz, ?_⟩
              ext w; simp
            have hYy := hSI hXY hYZ hX hY hZ hy_not_u hXy hZy
            have hy_not_a : y ∉ a :: v.take (t - 1) := fun h ↦
              hzu (List.mem_toFinset.mp (hYZ (List.mem_toFinset.mpr h)))
            have hat_mem : (a :: v.take (t - 1)) ++ [y] ∈ G.words :=
              (G.append_singleton_mem_iff_insert_mem_feasibleSupports ht_pred hy_not_a).mpr hYy
            rw [List.cons_append, ← htake_t] at hat_mem
            exact ht_spec.2 hat_mem
          · have hnext : (v.drop t).take (j + 1 - t) =
                (v.drop t).take (j - t) ++ [v[j]'(by omega)] := by
              have h1 : j + 1 - t = (j - t) + 1 := by omega
              rw [h1, List.take_succ_eq_append_getElem (by simp; omega)]
              simp [Nat.add_sub_of_le htj']
            rw [hnext, ← List.append_assoc, ← List.cons_append]
            exact huz
    refine ⟨v.take (t - 1) ++ v.drop t, ?_, ?_, ?_⟩
    · have hsub1 : (v.take (t - 1)).Sublist (v.take t) := by
        rw [htake_t]; exact List.sublist_append_left _ _
      have hfull := hsub1.append (List.Sublist.refl (v.drop t))
      rwa [List.take_append_drop] at hfull
    · simp only [List.length_append, List.length_take, List.length_drop]
      omega
    · have hfull := h_step v.length ht_spec.1 le_rfl
      have hdrop : (v.drop t).take (v.length - t) = v.drop t := by
        rw [List.take_of_length_le]; simp
      rwa [hdrop] at hfull

private theorem isInterval_of_isSetInterval {G : LanguageGreedoid α} (hSI : G.IsSetInterval) :
    G.IsInterval := by
  intro u v hu hv hlt
  induction u using List.reverseRecOn generalizing G v with
  | nil =>
    exact ⟨v, List.Sublist.refl v, by simp, by simpa using hv⟩
  | append_singleton u₀ a ih =>
    have hu₀ : u₀ ∈ G.words := G.prefix_closed hu
    have hlt₀ : u₀.length < v.length := by simp at hlt; omega
    obtain ⟨v₁, hv₁sub, hv₁len, hu₀v₁⟩ := ih hSI hu₀ hv hlt₀
    let G' := G.contract u₀ hu₀
    have hSI' : G'.IsSetInterval := isSetInterval_contract hSI hu₀
    have hlt₁ : 1 < v₁.length := by simp at hlt; omega
    obtain ⟨v₂, hv₂sub, hv₂len, hav₂⟩ :=
      exists_sublist_of_singleton_isSetInterval hSI' hu hu₀v₁ hlt₁
    refine ⟨v₂, hv₂sub.trans hv₁sub, ?_, ?_⟩
    · simp at hlt ⊢; omega
    · simpa [G', List.append_assoc] using hav₂

/-- The word interval property is equivalent to the set interval property. -/
theorem isInterval_iff_isSetInterval (G : LanguageGreedoid α) :
    G.IsInterval ↔ G.IsSetInterval :=
  ⟨isSetInterval_of_isInterval, isInterval_of_isSetInterval⟩

/-- Contraction minors preserve the interval property. -/
theorem IsInterval.contract {G : LanguageGreedoid α} (hI : G.IsInterval) {u : List α}
    (hu : u ∈ G.words) : (G.contract u hu).IsInterval :=
  (isInterval_iff_isSetInterval _).mpr
    (isSetInterval_contract ((isInterval_iff_isSetInterval _).mp hI) hu)

/-- In an interval greedoid, the union of two feasible supports contained in a common feasible
support is again a feasible support. -/
theorem IsInterval.union_mem_feasibleSupports {G : LanguageGreedoid α} (hI : G.IsInterval)
    {A B C : Finset α} (hA : A ∈ G.feasibleSupports) (hB : B ∈ G.feasibleSupports)
    (hC : C ∈ G.feasibleSupports) (hAC : A ⊆ C) (hBC : B ⊆ C) :
    A ∪ B ∈ G.feasibleSupports := by
  have hSI := (G.isInterval_iff_isSetInterval).mp hI
  obtain ⟨αw, hα, rfl⟩ := (G.mem_feasibleSupports_iff).mp hA
  obtain ⟨γ, hγ, rfl⟩ := (G.mem_feasibleSupports_iff).mp hC
  induction αw using List.reverseRecOn with
  | nil => simpa using hB
  | append_singleton u a ih =>
    have hu : u ∈ G.words := G.prefix_closed hα
    have hsub_u : u.toFinset ⊆ γ.toFinset := by
      intro z hz
      exact hAC (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hz)))
    have huB : u.toFinset ∪ B ∈ G.feasibleSupports :=
      ih hu (G.toFinset_mem_feasibleSupports hu) hsub_u
    have haγ : a ∈ γ.toFinset :=
      hAC (List.mem_toFinset.mpr (List.mem_append_right _ List.mem_cons_self))
    have h_eq : (u ++ [a]).toFinset ∪ B = insert a (u.toFinset ∪ B) := by
      ext z; simp [or_comm]
    rw [h_eq]
    by_cases ha_in : a ∈ u.toFinset ∪ B
    · rwa [Finset.insert_eq_of_mem ha_in]
    · obtain ⟨β, hβ, hβ_eq⟩ := (G.mem_feasibleSupports_iff).mp huB
      have hβsub : β.toFinset ⊆ γ.toFinset := by
        rw [hβ_eq]; exact Finset.union_subset hsub_u hBC
      obtain ⟨s, hβs, hβs_eq⟩ := G.exists_append_toFinset_eq hγ hβ hβsub
      have ha_in_s : a ∈ s := by
        have ha_in_βs : a ∈ β ++ s := List.mem_toFinset.mp (hβs_eq.symm ▸ haγ)
        rw [List.mem_append] at ha_in_βs
        rcases ha_in_βs with h1 | h2
        · exact absurd (hβ_eq ▸ List.mem_toFinset.mpr h1) ha_in
        · exact h2
      obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem ha_in_s
      have hZ_word : β ++ s₁ ∈ G.words :=
        G.prefix_closed (by simpa [List.append_assoc] using hβs)
      have hZa_word : (β ++ s₁) ++ [a] ∈ G.words :=
        G.mem_of_prefix ⟨s₂, by simp [List.append_assoc]⟩ hβs
      have ha_not_Z : a ∉ (β ++ s₁).toFinset := by
        simpa using G.notMem_of_append_singleton_mem hZa_word
      have h1 : u.toFinset ⊆ u.toFinset ∪ B := Finset.subset_union_left
      have h2 : u.toFinset ∪ B ⊆ (β ++ s₁).toFinset := by
        rw [← hβ_eq, List.toFinset_append]; exact Finset.subset_union_left
      have hXa : insert a u.toFinset ∈ G.feasibleSupports := by
        refine (G.mem_feasibleSupports_iff).mpr ⟨u ++ [a], hα, ?_⟩; ext z; simp
      have hZa : insert a (β ++ s₁).toFinset ∈ G.feasibleSupports := by
        refine (G.mem_feasibleSupports_iff).mpr ⟨(β ++ s₁) ++ [a], hZa_word, ?_⟩; ext z; simp
      exact hSI h1 h2 (G.toFinset_mem_feasibleSupports hu) huB
        (G.toFinset_mem_feasibleSupports hZ_word) ha_not_Z hXa hZa

/-- The local poset property: whenever two feasible supports lie inside a third feasible support,
both their union and intersection are feasible supports. -/
def IsLocalPoset (G : LanguageGreedoid α) : Prop :=
  ∀ ⦃u v w : List α⦄, u ∈ G.words → v ∈ G.words → w ∈ G.words →
    u.toFinset ∪ v.toFinset ⊆ w.toFinset →
    u.toFinset ∪ v.toFinset ∈ G.feasibleSupports ∧ u.toFinset ∩ v.toFinset ∈ G.feasibleSupports

theorem isLocalPoset_def (G : LanguageGreedoid α) :
    G.IsLocalPoset =
      ∀ ⦃u v w : List α⦄, u ∈ G.words → v ∈ G.words → w ∈ G.words →
        u.toFinset ∪ v.toFinset ⊆ w.toFinset →
        u.toFinset ∪ v.toFinset ∈ G.feasibleSupports ∧
          u.toFinset ∩ v.toFinset ∈ G.feasibleSupports := by
  rfl

/-- The local intersection property: if `X`, `X.erase y`, and `X.erase z` are feasible supports,
then `(X.erase y).erase z` is a feasible support. -/
def IsLocalInter (G : LanguageGreedoid α) : Prop :=
  ∀ ⦃X : Finset α⦄, X ∈ G.feasibleSupports →
    ∀ ⦃y z : α⦄, y ∈ X → z ∈ X →
      X.erase y ∈ G.feasibleSupports → X.erase z ∈ G.feasibleSupports →
      (X.erase y).erase z ∈ G.feasibleSupports

theorem isLocalInter_def (G : LanguageGreedoid α) :
    G.IsLocalInter =
      ∀ ⦃X : Finset α⦄, X ∈ G.feasibleSupports →
        ∀ ⦃y z : α⦄, y ∈ X → z ∈ X →
          X.erase y ∈ G.feasibleSupports → X.erase z ∈ G.feasibleSupports →
          (X.erase y).erase z ∈ G.feasibleSupports := by
  rfl

private theorem isInterval_and_isLocalInter_of_isLocalPoset {G : LanguageGreedoid α}
    (hLP : G.IsLocalPoset) : G.IsInterval ∧ G.IsLocalInter := by
  refine ⟨(G.isInterval_iff_isSetInterval).mpr ?_, ?_⟩
  · intro X Y Z hXY hYZ _hX hY _hZ x _ hXx hZx
    obtain ⟨v, hv, rfl⟩ := (G.mem_feasibleSupports_iff).mp hY
    obtain ⟨u, hu, hu_eq⟩ := (G.mem_feasibleSupports_iff).mp hXx
    obtain ⟨w, hw, hw_eq⟩ := (G.mem_feasibleSupports_iff).mp hZx
    have hsub : u.toFinset ∪ v.toFinset ⊆ w.toFinset := by
      rw [hu_eq, hw_eq]
      exact Finset.union_subset (Finset.insert_subset_insert x (hXY.trans hYZ))
        (hYZ.trans (Finset.subset_insert x Z))
    have hunion := (hLP hu hv hw hsub).1
    have heq : u.toFinset ∪ v.toFinset = insert x v.toFinset := by
      rw [hu_eq]
      ext a
      simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ((rfl | haX) | haY)
        · left; rfl
        · right; exact hXY haX
        · right; exact haY
      · rintro (rfl | haY)
        · left; left; rfl
        · right; exact haY
    rwa [heq] at hunion
  · intro X hX y z _ _ hXy hXz
    obtain ⟨w, hw, rfl⟩ := (G.mem_feasibleSupports_iff).mp hX
    obtain ⟨u, hu, hu_eq⟩ := (G.mem_feasibleSupports_iff).mp hXy
    obtain ⟨v, hv, hv_eq⟩ := (G.mem_feasibleSupports_iff).mp hXz
    have hsub : u.toFinset ∪ v.toFinset ⊆ w.toFinset := by
      rw [hu_eq, hv_eq]
      exact Finset.union_subset (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hinter := (hLP hu hv hw hsub).2
    have heq : u.toFinset ∩ v.toFinset = (w.toFinset.erase y).erase z := by
      rw [hu_eq, hv_eq]
      ext a
      simp only [Finset.mem_inter, Finset.mem_erase]
      tauto
    rwa [heq] at hinter

private theorem exists_erase_superset_feasible {G : LanguageGreedoid α} {A U : Finset α}
    (hA : A ∈ G.feasibleSupports) (hU : U ∈ G.feasibleSupports) (hAU : A ⊆ U) (hne : A ≠ U) :
    ∃ y ∈ U, A ⊆ U.erase y ∧ U.erase y ∈ G.feasibleSupports := by
  obtain ⟨uA, huA, rfl⟩ := (G.mem_feasibleSupports_iff).mp hA
  obtain ⟨uU, huU, rfl⟩ := (G.mem_feasibleSupports_iff).mp hU
  obtain ⟨s, hAs, hAs_eq⟩ := G.exists_append_toFinset_eq huU huA hAU
  cases s using List.reverseRecOn with
  | nil => exact absurd (by simpa using hAs_eq) hne
  | append_singleton s' y =>
    have hAs' : (uA ++ s') ++ [y] ∈ G.words := by simpa [List.append_assoc] using hAs
    have hword : uA ++ s' ∈ G.words := G.prefix_closed hAs'
    have hy_not : y ∉ (uA ++ s').toFinset := by
      simpa using G.notMem_of_append_singleton_mem hAs'
    have heq : (uA ++ s').toFinset = uU.toFinset.erase y := by
      rw [← hAs_eq]
      have htmp : (uA ++ (s' ++ [y])).toFinset = insert y (uA ++ s').toFinset := by
        ext z; simp
      rw [htmp, Finset.erase_insert hy_not]
    refine ⟨y, by rw [← hAs_eq]; simp, ?_, heq ▸ G.toFinset_mem_feasibleSupports hword⟩
    rw [← heq, List.toFinset_append]; exact Finset.subset_union_left

private theorem inter_mem_of_isLocalInter {G : LanguageGreedoid α}
    (hLI : G.IsLocalInter) :
    ∀ n : ℕ, ∀ ⦃A B U : Finset α⦄,
      A ∈ G.feasibleSupports → B ∈ G.feasibleSupports → U ∈ G.feasibleSupports →
      A ⊆ U → B ⊆ U → (U \ A).card + (U \ B).card ≤ n →
      A ∩ B ∈ G.feasibleSupports := by
  intro n
  induction n with
  | zero =>
    intro A B U _hA hB _ hAU hBU hle
    have h1 : U \ A = ∅ := Finset.card_eq_zero.mp (by omega)
    have hAU_eq : A = U := hAU.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1)
    rw [hAU_eq, Finset.inter_eq_right.mpr hBU]; exact hB
  | succ n ih =>
    intro A B U hA hB hU hAU hBU hle
    by_cases hAU_eq : A = U
    · rw [hAU_eq, Finset.inter_eq_right.mpr hBU]; exact hB
    by_cases hBU_eq : B = U
    · rw [hBU_eq, Finset.inter_eq_left.mpr hAU]; exact hA
    obtain ⟨y, hyU, hA_sub_A', hA'_mem⟩ := exists_erase_superset_feasible hA hU hAU hAU_eq
    obtain ⟨z, hzU, hB_sub_B', hB'_mem⟩ := exists_erase_superset_feasible hB hU hBU hBU_eq
    have hUA_pos : 0 < (U \ A).card :=
      Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr (fun h ↦ hAU_eq (hAU.antisymm h)))
    have hUB_pos : 0 < (U \ B).card :=
      Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr (fun h ↦ hBU_eq (hBU.antisymm h)))
    have hcard_A'A : (U.erase y \ A).card + 1 = (U \ A).card := by
      have hleA := Finset.card_le_card hA_sub_A'
      rw [Finset.card_erase_of_mem hyU] at hleA
      rw [Finset.card_sdiff_of_subset hA_sub_A', Finset.card_sdiff_of_subset hAU,
        Finset.card_erase_of_mem hyU]
      have := Finset.card_pos.mpr ⟨y, hyU⟩; omega
    have hcard_B'B : (U.erase z \ B).card + 1 = (U \ B).card := by
      have hleB := Finset.card_le_card hB_sub_B'
      rw [Finset.card_erase_of_mem hzU] at hleB
      rw [Finset.card_sdiff_of_subset hB_sub_B', Finset.card_sdiff_of_subset hBU,
        Finset.card_erase_of_mem hzU]
      have := Finset.card_pos.mpr ⟨z, hzU⟩; omega
    by_cases hyz : y = z
    · subst hyz
      exact ih hA hB hA'_mem hA_sub_A' hB_sub_B' (by omega)
    · let U' := (U.erase y).erase z
      have hU'_mem : U' ∈ G.feasibleSupports := hLI hU hyU hzU hA'_mem hB'_mem
      have hU'_sub_A' : U' ⊆ U.erase y := Finset.erase_subset _ _
      have hU'_sub_B' : U' ⊆ U.erase z := by
        intro w hw; simp only [U', Finset.mem_erase] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
      have hcard_A'U' : (U.erase y \ U').card = 1 := by
        have hze : z ∈ U.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyz, hzU⟩
        rw [Finset.card_sdiff_of_subset hU'_sub_A', Finset.card_erase_of_mem hze]
        have := Finset.card_pos.mpr ⟨z, hze⟩; omega
      have hcard_B'U' : (U.erase z \ U').card = 1 := by
        have hye : y ∈ U.erase z := Finset.mem_erase.mpr ⟨hyz, hyU⟩
        have hU'_eq_zy : U' = (U.erase z).erase y := Finset.erase_right_comm
        rw [hU'_eq_zy, Finset.card_sdiff_of_subset (Finset.erase_subset _ _),
          Finset.card_erase_of_mem hye]
        have := Finset.card_pos.mpr ⟨y, hye⟩; omega
      have hA1 := ih hA hU'_mem hA'_mem hA_sub_A' hU'_sub_A' (by omega)
      have hB1 := ih hB hU'_mem hB'_mem hB_sub_B' hU'_sub_B' (by omega)
      have hcard1 : (U' \ (A ∩ U')).card ≤ (U.erase y \ A).card := by
        apply Finset.card_le_card; intro w hw
        rw [Finset.mem_sdiff, Finset.mem_inter] at hw
        exact Finset.mem_sdiff.mpr ⟨hU'_sub_A' hw.1, fun h ↦ hw.2 ⟨h, hw.1⟩⟩
      have hcard2 : (U' \ (B ∩ U')).card ≤ (U.erase z \ B).card := by
        apply Finset.card_le_card; intro w hw
        rw [Finset.mem_sdiff, Finset.mem_inter] at hw
        exact Finset.mem_sdiff.mpr ⟨hU'_sub_B' hw.1, fun h ↦ hw.2 ⟨h, hw.1⟩⟩
      have hfin := ih hA1 hB1 hU'_mem Finset.inter_subset_right Finset.inter_subset_right (by omega)
      have h_eq_AB : (A ∩ U') ∩ (B ∩ U') = A ∩ B := by
        ext w
        simp only [Finset.mem_inter, U', Finset.mem_erase]
        constructor
        · rintro ⟨⟨hwA, -⟩, ⟨hwB, -⟩⟩; exact ⟨hwA, hwB⟩
        · rintro ⟨hwA, hwB⟩
          have hwy : w ≠ y := (Finset.mem_erase.mp (hA_sub_A' hwA)).1
          have hwz : w ≠ z := (Finset.mem_erase.mp (hB_sub_B' hwB)).1
          exact ⟨⟨hwA, hwz, hwy, hAU hwA⟩, ⟨hwB, hwz, hwy, hAU hwA⟩⟩
      rwa [h_eq_AB] at hfin

/-- A language greedoid has the local poset property if and only if it has both the interval
property and the local intersection property (Korte–Lovász–Schrader, Ch. VII, Thm. 2.2). -/
theorem isLocalPoset_iff_isInterval_and_isLocalInter (G : LanguageGreedoid α) :
    G.IsLocalPoset ↔ G.IsInterval ∧ G.IsLocalInter := by
  refine ⟨isInterval_and_isLocalInter_of_isLocalPoset, ?_⟩
  rintro ⟨hI, hLI⟩ u v w hu hv hw hsub
  have hAu : u.toFinset ⊆ w.toFinset := Finset.subset_union_left.trans hsub
  have hBv : v.toFinset ⊆ w.toFinset := Finset.subset_union_right.trans hsub
  refine ⟨hI.union_mem_feasibleSupports (G.toFinset_mem_feasibleSupports hu)
      (G.toFinset_mem_feasibleSupports hv) (G.toFinset_mem_feasibleSupports hw) hAu hBv,
    inter_mem_of_isLocalInter hLI _
      (G.toFinset_mem_feasibleSupports hu) (G.toFinset_mem_feasibleSupports hv)
      (G.toFinset_mem_feasibleSupports hw) hAu hBv le_rfl⟩

/-- Every local poset greedoid has the interval property. -/
theorem IsLocalPoset.isInterval {G : LanguageGreedoid α} (hLP : G.IsLocalPoset) :
    G.IsInterval :=
  ((G.isLocalPoset_iff_isInterval_and_isLocalInter).mp hLP).1

/-- Contraction minors preserve the local poset property. -/
theorem IsLocalPoset.contract {G : LanguageGreedoid α} (hLP : G.IsLocalPoset) {u : List α}
    (hu : u ∈ G.words) : (G.contract u hu).IsLocalPoset := by
  intro v₁ v₂ w hv₁ hv₂ hw hsub
  have hsub' : (u ++ v₁).toFinset ∪ (u ++ v₂).toFinset ⊆ (u ++ w).toFinset := by
    rw [List.toFinset_append, List.toFinset_append, List.toFinset_append,
      ← Finset.union_union_distrib_left]
    exact Finset.union_subset_union_right hsub
  obtain ⟨hU_mem, hI_mem⟩ := hLP hv₁ hv₂ hw hsub'
  obtain ⟨zU, hzU, hzU_eq⟩ := (G.mem_feasibleSupports_iff).mp hU_mem
  obtain ⟨zI, hzI, hzI_eq⟩ := (G.mem_feasibleSupports_iff).mp hI_mem
  have huU : u.toFinset ⊆ zU.toFinset := by
    rw [hzU_eq, List.toFinset_append]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨sU, husU, husU_eq⟩ := G.exists_append_toFinset_eq hzU hu huU
  have huI : u.toFinset ⊆ zI.toFinset := by
    rw [hzI_eq, List.toFinset_append, List.toFinset_append]
    exact Finset.subset_inter Finset.subset_union_left Finset.subset_union_left
  obtain ⟨sI, husI, husI_eq⟩ := G.exists_append_toFinset_eq hzI hu huI
  have hdisjU := G.contract_disjoint hu husU
  have hdisjI := G.contract_disjoint hu husI
  have hdisj1 := G.contract_disjoint hu hv₁
  have hdisj2 := G.contract_disjoint hu hv₂
  refine ⟨((G.contract u hu).mem_feasibleSupports_iff).mpr ⟨sU, husU, ?_⟩,
    ((G.contract u hu).mem_feasibleSupports_iff).mpr ⟨sI, husI, ?_⟩⟩
  · ext x
    have hmem : x ∈ (u ++ sU).toFinset ↔ x ∈ (u ++ v₁).toFinset ∪ (u ++ v₂).toFinset := by
      rw [husU_eq, hzU_eq]
    simp only [List.toFinset_append, Finset.mem_union] at hmem ⊢
    constructor
    · intro hxs
      have hxu : x ∉ u.toFinset := fun h ↦ Finset.disjoint_left.mp hdisjU h hxs
      rcases hmem.mp (Or.inr hxs) with (h | h) | (h | h)
      · exact absurd h hxu
      · exact Or.inl h
      · exact absurd h hxu
      · exact Or.inr h
    · rintro (hx1 | hx2)
      · have hxu : x ∉ u.toFinset := fun h ↦ Finset.disjoint_left.mp hdisj1 h hx1
        exact (hmem.mpr (Or.inl (Or.inr hx1))).resolve_left hxu
      · have hxu : x ∉ u.toFinset := fun h ↦ Finset.disjoint_left.mp hdisj2 h hx2
        exact (hmem.mpr (Or.inr (Or.inr hx2))).resolve_left hxu
  · ext x
    have hmem : x ∈ (u ++ sI).toFinset ↔ x ∈ (u ++ v₁).toFinset ∩ (u ++ v₂).toFinset := by
      rw [husI_eq, hzI_eq]
    simp only [List.toFinset_append, Finset.mem_union, Finset.mem_inter] at hmem ⊢
    constructor
    · intro hxs
      have hxu : x ∉ u.toFinset := fun h ↦ Finset.disjoint_left.mp hdisjI h hxs
      obtain ⟨h1, h2⟩ := hmem.mp (Or.inr hxs)
      exact ⟨h1.resolve_left hxu, h2.resolve_left hxu⟩
    · rintro ⟨hx1, hx2⟩
      have hxu : x ∉ u.toFinset := fun h ↦ Finset.disjoint_left.mp hdisj1 h hx1
      exact (hmem.mpr ⟨Or.inr hx1, Or.inr hx2⟩).resolve_left hxu

end LanguageGreedoid

end Greedoid

end PaperLib
