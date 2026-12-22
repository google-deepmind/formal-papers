module

public import PaperLib.Computability.ComputableAnalysis.WordMachine
public import PaperLib.Computability.KolmogorovComplexity.PrefixCode
public import Mathlib.Computability.RE
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import PaperLib.Computability.KolmogorovComplexity.PrefixMachine

/-!
# Cantor Space, Word Cylinders, Fair-Coin Measure, and Martin-Löf Randomness

This module develops the topological, measure-theoretic, and effective cylinder foundations on
infinite sequence spaces `ℕ → α` and binary Cantor space `ℕ → Bool` underlying algorithmic
randomness, building directly on `PiNat.prependWord` and `PiNat.wordCylinder` from
`TauCeti.Topology.Instances.CantorSpace` and `Computability.prefixWord` from
`PaperLib.Computability.ComputableAnalysis.WordMachine`:

- Additional initial-segment and word-cylinder lemmas (`Computability.take_prefixWord`,
  `Computability.prefixWord_eq_iff`, `Computability.prefixWord_prependWord`,
  `Computability.mem_wordCylinder_iff_prefixWord`, `Computability.mem_wordCylinder_iff_isPrefix`,
  `Computability.wordCylinder_append_singleton`, `Computability.wordCylinder_inj`,
  `Computability.wordCylinder_eq_union_children`, `Computability.disjoint_wordCylinder_children`,
  `Computability.isCompact_wordCylinder`, `Computability.exists_prefixWord_wordCylinder_subset`)
  and prefix-minimal cores `Computability.minimalPrefixes`.
- Primitive-recursive fixed-length decompositions `Computability.coveredWordsOfLength` and
  `Computability.cylinderDiffList` for finite binary cylinder unions and relative complements.
- Fair Bernoulli bit measure `Computability.fairCoinBitMeasure`, Cantor product measure
  `Computability.fairCoinMeasure`, cylinder and prefix-free union formulas, and the
  primitive-recursive dyadic bound test `Computability.finCylinderMeasureLeTwoPowInv`.
- Uniformly c.e. open sequences `Computability.IsUniformCEOpenSeq`, Martin-Löf tests
  `Computability.IsMartinLofTest`, and Martin-Löf randomness `Computability.IsMartinLofRandom`,
  with countability of tests, non-randomness of computable sequences, full measure, and witnesses.

## Main declarations

- `Computability.minimalPrefixes`, `Computability.coveredWordsOfLength`,
  `Computability.cylinderDiffList`: minimal prefix-free cores over an arbitrary alphabet `α` and
  primitive-recursive fixed-length decompositions of finite binary cylinder unions and
  cylinder-minus-union differences.
- `Computability.fairCoinBitMeasure`, `Computability.fairCoinMeasure`,
  `Computability.finCylinderMeasureLeTwoPowInv`: fair-coin Bernoulli and Cantor product measures,
  exact cylinder and prefix-free union formulas, and primitive-recursive dyadic measure comparison.
- `Computability.IsUniformCEOpenSeq`, `Computability.IsMartinLofTest`,
  `Computability.IsMartinLofRandom`, `Computability.fairCoinMeasure_isMartinLofRandom`,
  `Computability.ae_isMartinLofRandom`: Martin-Löf tests, Martin-Löf randomness, and full fair-coin
  measure of random sequences.

## References

* Mushfeq Khan, Joseph S. Miller, *Forcing with Bushy Trees*, arXiv:1503.08870 (2015) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open scoped ENNReal

section GeneralAlphabet

variable {α : Type*}

/-- Taking the first `m` elements of `prefixWord X n` (`m ≤ n`) yields `prefixWord X m`. -/
lemma take_prefixWord (X : ℕ → α) {m n : ℕ} (h : m ≤ n) :
    (prefixWord X n).take m = prefixWord X m := by
  refine List.ext_getElem (by simp [Nat.min_eq_left h]) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_take, getElem_prefixWord, getElem_prefixWord]

/-- `prefixWord X n = σ` holds iff `σ.length = n` and `X i = σ[i]` for all `i < σ.length`. -/
lemma prefixWord_eq_iff {X : ℕ → α} {n : ℕ} {σ : List α} :
    prefixWord X n = σ ↔ σ.length = n ∧ ∀ (i : ℕ) (hi : i < σ.length), X i = σ[i] := by
  refine ⟨fun h ↦ ?_, fun ⟨hlen, hget⟩ ↦ ?_⟩
  · subst h; exact ⟨length_prefixWord X n, fun i hi ↦ (getElem_prefixWord X n i hi).symm⟩
  · refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_prefixWord X n i hi₁, hget i hi₂]

/-- The initial segment of `PiNat.prependWord σ X` of length `σ.length` recovers `σ`. -/
@[simp, grind =] lemma prefixWord_prependWord (σ : List α) (X : ℕ → α) :
    prefixWord (PiNat.prependWord σ X) σ.length = σ :=
  prefixWord_eq_iff.mpr ⟨rfl, fun _ hi ↦ PiNat.prependWord_apply_of_lt hi⟩

/-- Membership in `PiNat.wordCylinder σ` holds iff `prefixWord X σ.length = σ`. -/
@[grind =] lemma mem_wordCylinder_iff_prefixWord {σ : List α} {X : ℕ → α} :
    X ∈ PiNat.wordCylinder σ ↔ prefixWord X σ.length = σ := by
  rw [PiNat.mem_wordCylinder_iff, prefixWord_eq_iff]; simp

/-- Every sequence `X : ℕ → α` belongs to the word cylinder of each of its initial segments. -/
@[simp] lemma prefixWord_self_mem_wordCylinder (X : ℕ → α) (n : ℕ) :
    X ∈ PiNat.wordCylinder (prefixWord X n) := by
  rw [mem_wordCylinder_iff_prefixWord, length_prefixWord]

/-- For `σ.length ≤ n`, `X ∈ PiNat.wordCylinder σ` holds iff `σ <+: prefixWord X n`. -/
lemma mem_wordCylinder_iff_isPrefix {σ : List α} {X : ℕ → α} {n : ℕ} (h : σ.length ≤ n) :
    X ∈ PiNat.wordCylinder σ ↔ σ <+: prefixWord X n := by
  rw [mem_wordCylinder_iff_prefixWord, List.prefix_iff_eq_take, take_prefixWord X h, eq_comm]

/-- Appending `a` to `σ` intersects `PiNat.wordCylinder σ` with `{X | X σ.length = a}`. -/
lemma wordCylinder_append_singleton (σ : List α) (a : α) :
    PiNat.wordCylinder (σ ++ [a]) = PiNat.wordCylinder σ ∩ {X : ℕ → α | X σ.length = a} := by
  ext X
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_wordCylinder_iff_prefixWord,
    List.length_append, List.length_singleton, prefixWord_succ]
  exact ⟨fun h ↦ ⟨by simpa using congr_arg (List.take σ.length) h,
      by have h' := congr_arg List.getLast? h; simpa using h'⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

end GeneralAlphabet

section NontrivialAlphabet

variable {α : Type*} [Nontrivial α]

/-- Over a nontrivial alphabet `α`, `PiNat.wordCylinder` is injective (`[σ] = [τ] ↔ σ = τ`). -/
@[simp, grind =] theorem wordCylinder_inj {σ τ : List α} :
    PiNat.wordCylinder σ = PiNat.wordCylinder τ ↔ σ = τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h₁ : τ <+: σ := PiNat.wordCylinder_subset_wordCylinder_iff.mp h.le
  have h₂ : σ <+: τ := PiNat.wordCylinder_subset_wordCylinder_iff.mp h.ge
  rcases h₂ with ⟨r, rfl⟩
  have hr : r = [] := List.eq_nil_of_length_eq_zero <| by
    have hlen := h₁.length_le; rw [List.length_append] at hlen; omega
  simp [hr]

end NontrivialAlphabet

section BinaryCylinderSplitting

/-- Every binary cylinder `PiNat.wordCylinder σ` splits into its `false` and `true` children. -/
theorem wordCylinder_eq_union_children (σ : List Bool) :
    PiNat.wordCylinder σ =
      PiNat.wordCylinder (σ ++ [false]) ∪ PiNat.wordCylinder (σ ++ [true]) := by
  ext X; rw [wordCylinder_append_singleton, wordCylinder_append_singleton]
  cases h : X σ.length <;> simp [h]

/-- The `false` and `true` child cylinders of `σ : List Bool` are disjoint. -/
theorem disjoint_wordCylinder_children (σ : List Bool) :
    Disjoint (PiNat.wordCylinder (σ ++ [false])) (PiNat.wordCylinder (σ ++ [true])) := by
  rw [PiNat.disjoint_wordCylinder_iff]; simp [List.prefix_append_right_inj]

end BinaryCylinderSplitting

section TopologyBasis

/-- Over a compact `T1Space` alphabet `α`, every `PiNat.wordCylinder σ` is compact in `ℕ → α`. -/
theorem isCompact_wordCylinder {α : Type*} [TopologicalSpace α] [T1Space α] [CompactSpace α]
    (σ : List α) : IsCompact (PiNat.wordCylinder σ) :=
  (PiNat.isClosed_wordCylinder σ).isCompact

/-- Every open neighborhood `U` of `X` in `ℕ → α` contains `PiNat.wordCylinder (prefixWord X n)`. -/
theorem exists_prefixWord_wordCylinder_subset {α : Type*} [TopologicalSpace α]
    {U : Set (ℕ → α)} {X : ℕ → α} (hU : IsOpen U) (hX : X ∈ U) :
    ∃ n : ℕ, PiNat.wordCylinder (prefixWord X n) ⊆ U := by
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hU X hX
  refine ⟨I.sup (fun i ↦ i + 1), fun Y hY ↦ hpi fun i hi ↦ ?_⟩
  have hlt : i < (prefixWord X (I.sup (fun j ↦ j + 1))).length := by
    rw [length_prefixWord]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := fun j ↦ j + 1) hi)
  have hYi : Y i = X i := by
    rw [PiNat.mem_wordCylinder_iff.mp hY i hlt, getElem_prefixWord]
  exact hYi ▸ (hu i hi).2

end TopologyBasis

section MinimalPrefixes

variable {α : Type*}

/-- The subset of `List.IsPrefix`-minimal words of `S : Set (List α)`. -/
def minimalPrefixes (S : Set (List α)) : Set (List α) := {σ ∈ S | ∀ τ ∈ S, τ <+: σ → τ = σ}

/-- Definitional characterization of `Computability.minimalPrefixes`. -/
lemma minimalPrefixes_def (S : Set (List α)) :
    minimalPrefixes S = {σ ∈ S | ∀ τ ∈ S, τ <+: σ → τ = σ} := rfl

/-- Membership characterization for `Computability.minimalPrefixes S`. -/
@[simp, grind =] lemma mem_minimalPrefixes_iff {S : Set (List α)} {σ : List α} :
    σ ∈ minimalPrefixes S ↔ σ ∈ S ∧ ∀ τ ∈ S, τ <+: σ → τ = σ := Iff.rfl

/-- `Computability.minimalPrefixes S` is contained in `S`. -/
lemma minimalPrefixes_subset (S : Set (List α)) : minimalPrefixes S ⊆ S := fun _ h ↦ h.1

/-- Every word `σ ∈ S` admits a prefix belonging to `Computability.minimalPrefixes S`. -/
theorem exists_mem_minimalPrefixes_isPrefix {S : Set (List α)} {σ : List α} (hσ : σ ∈ S) :
    ∃ τ ∈ minimalPrefixes S, τ <+: σ := by
  classical
  have hex : ∃ k : ℕ, ∃ τ ∈ S, τ <+: σ ∧ τ.length = k :=
    ⟨σ.length, σ, hσ, List.prefix_refl σ, rfl⟩
  obtain ⟨τ, hτS, hτσ, hlen⟩ := Nat.find_spec hex
  refine ⟨τ, ⟨hτS, fun ρ hρS hρτ ↦ ?_⟩, hτσ⟩
  have hmin : τ.length ≤ ρ.length := hlen ▸ Nat.find_min' hex ⟨ρ, hρS, hρτ.trans hτσ, rfl⟩
  rcases hρτ with ⟨u, rfl⟩
  have hu : u = [] := List.eq_nil_of_length_eq_zero <| by rw [List.length_append] at hmin; omega
  simp [hu]

/-- For every `S : Set (List α)`, `Computability.minimalPrefixes S` is prefix-free. -/
theorem isPrefixFree_minimalPrefixes (S : Set (List α)) :
    InformationTheory.IsPrefixFree (minimalPrefixes S) :=
  fun _ hσ _ hτ hpref ↦ hτ.2 _ hσ.1 hpref

/-- Replacing `S` by `minimalPrefixes S` preserves the union of prefix cylinders. -/
theorem biUnion_minimalPrefixes_wordCylinder (S : Set (List α)) :
    (⋃ σ ∈ minimalPrefixes S, PiNat.wordCylinder σ) = ⋃ σ ∈ S, PiNat.wordCylinder σ := by
  refine Set.Subset.antisymm (Set.biUnion_mono (minimalPrefixes_subset S) fun _ _ ↦ subset_rfl) ?_
  intro X hX
  rcases Set.mem_iUnion₂.mp hX with ⟨σ, hσ, hXσ⟩
  obtain ⟨τ, hτ, hτσ⟩ := exists_mem_minimalPrefixes_isPrefix hσ
  exact Set.mem_iUnion₂.mpr ⟨τ, hτ, hτσ.wordCylinder_subset hXσ⟩

end MinimalPrefixes

section EffectiveBinaryCylinderAlgebra

/-- Duplicate-free list of all binary words of length `N` extending at least one word in `L`. -/
def coveredWordsOfLength (L : List (List Bool)) (N : ℕ) : List (List Bool) :=
  (wordsOfLength N).filter (fun τ ↦ L.any (fun σ ↦ decide (σ <+: τ)))

/-- Definitional characterization of `Computability.coveredWordsOfLength`. -/
lemma coveredWordsOfLength_def (L : List (List Bool)) (N : ℕ) :
    coveredWordsOfLength L N =
      (wordsOfLength N).filter (fun τ ↦ L.any (fun σ ↦ decide (σ <+: τ))) := rfl

/-- Membership characterization for `coveredWordsOfLength L N`. -/
@[simp, grind =] lemma mem_coveredWordsOfLength_iff {L : List (List Bool)} {N : ℕ} {τ : List Bool} :
    τ ∈ coveredWordsOfLength L N ↔ τ.length = N ∧ ∃ σ ∈ L, σ <+: τ := by
  simp [coveredWordsOfLength]

/-- `Computability.coveredWordsOfLength` is primitive recursive in `(L, N)`. -/
theorem primrec_coveredWordsOfLength : Primrec₂ coveredWordsOfLength := by
  have hR : PrimrecRel (fun (τ : List Bool) (L : List (List Bool)) ↦ ∃ σ ∈ L, σ <+: τ) :=
    (PrimrecRel.exists_mem_list List.primrecRel_isPrefix).comp Primrec.snd Primrec.fst
  refine (hR.listFilter.comp
    (primrec_wordsOfLength.comp Primrec.snd) Primrec.fst).of_eq fun ⟨L, N⟩ ↦ ?_
  exact List.filter_congr fun τ _ ↦ by cases h : (L.any fun σ ↦ decide (σ <+: τ)) <;> simp_all

/-- For every `L` and `N`, `coveredWordsOfLength L N` has no duplicate elements. -/
theorem nodup_coveredWordsOfLength (L : List (List Bool)) (N : ℕ) :
    (coveredWordsOfLength L N).Nodup := (nodup_wordsOfLength N).filter _

/-- Every word in `coveredWordsOfLength L N` has length `N`. -/
lemma length_mem_coveredWordsOfLength {L : List (List Bool)} {N : ℕ} {τ : List Bool}
    (hτ : τ ∈ coveredWordsOfLength L N) : τ.length = N := (mem_coveredWordsOfLength_iff.mp hτ).1

/-- The set of words occurring in `coveredWordsOfLength L N` is prefix-free. -/
theorem isPrefixFree_coveredWordsOfLength (L : List (List Bool)) (N : ℕ) :
    InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ coveredWordsOfLength L N} :=
  InformationTheory.IsPrefixFree.of_length_eq N fun _ h ↦ length_mem_coveredWordsOfLength h

/-- When `∀ σ ∈ L, σ.length ≤ N`, the union over `L` normalizes to `coveredWordsOfLength L N`. -/
theorem biUnion_wordCylinder_eq_coveredWordsOfLength {L : List (List Bool)} {N : ℕ}
    (hL : ∀ σ ∈ L, σ.length ≤ N) :
    (⋃ σ ∈ L, PiNat.wordCylinder σ) = ⋃ τ ∈ coveredWordsOfLength L N, PiNat.wordCylinder τ := by
  ext X
  simp only [Set.mem_iUnion, exists_prop, mem_coveredWordsOfLength_iff]
  refine ⟨fun ⟨σ, hσ, hX⟩ ↦ ?_, fun ⟨τ, ⟨_, σ, hσ, hστ⟩, hX⟩ ↦
    ⟨σ, hσ, hστ.wordCylinder_subset hX⟩⟩
  exact ⟨prefixWord X N, ⟨length_prefixWord X N, σ, hσ,
    (mem_wordCylinder_iff_isPrefix (hL σ hσ)).mp hX⟩, by simp⟩

/-- The cylinder union over `L` equals the union over `coveredWordsOfLength L (maxLenList L)`. -/
theorem biUnion_wordCylinder_eq_coveredWordsOfLength_maxLenList (L : List (List Bool)) :
    (⋃ σ ∈ L, PiNat.wordCylinder σ) =
      ⋃ τ ∈ coveredWordsOfLength L (maxLenList L), PiNat.wordCylinder τ :=
  biUnion_wordCylinder_eq_coveredWordsOfLength fun _ h ↦ length_le_maxLenList h

/-- Duplicate-free list of all binary words of length `max σ.length (maxLenList L)` extending `σ`
and avoiding every prefix in `L`. -/
def cylinderDiffList (σ : List Bool) (L : List (List Bool)) : List (List Bool) :=
  (wordsOfLength (max σ.length (maxLenList L))).filter
    (fun τ ↦ decide (σ <+: τ) && !(L.any (fun ρ ↦ decide (ρ <+: τ))))

/-- Definitional characterization of `Computability.cylinderDiffList`. -/
lemma cylinderDiffList_def (σ : List Bool) (L : List (List Bool)) :
    cylinderDiffList σ L =
      (wordsOfLength (max σ.length (maxLenList L))).filter
        (fun τ ↦ decide (σ <+: τ) && !(L.any (fun ρ ↦ decide (ρ <+: τ)))) := rfl

/-- Membership characterization for `Computability.cylinderDiffList σ L`. -/
@[simp, grind =] lemma mem_cylinderDiffList_iff {σ : List Bool} {L : List (List Bool)}
    {τ : List Bool} :
    τ ∈ cylinderDiffList σ L ↔
      τ.length = max σ.length (maxLenList L) ∧ σ <+: τ ∧ ∀ ρ ∈ L, ¬ ρ <+: τ := by
  simp [cylinderDiffList]

/-- `Computability.cylinderDiffList` is primitive recursive in `(σ, L)`. -/
theorem primrec_cylinderDiffList : Primrec₂ cylinderDiffList := by
  have hR : PrimrecRel (fun (τ : List Bool) (p : List Bool × List (List Bool)) ↦
      p.1 <+: τ ∧ ∀ ρ ∈ p.2, ¬ ρ <+: τ) :=
    (List.primrecRel_isPrefix.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).and
      ((PrimrecRel.forall_mem_list List.primrecRel_isPrefix.not).comp
        (Primrec.snd.comp Primrec.snd) Primrec.fst)
  have hlen : Primrec (fun p : List Bool × List (List Bool) ↦
      max p.1.length (maxLenList p.2)) :=
    Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst)
      (primrec_maxLenList.comp Primrec.snd)
  refine (hR.listFilter.comp
    (primrec_wordsOfLength.comp hlen) Primrec.id).of_eq fun ⟨σ, L⟩ ↦ ?_
  exact List.filter_congr fun τ _ ↦ by cases h : (L.any fun ρ ↦ decide (ρ <+: τ)) <;> simp_all

/-- For every `σ` and `L`, `cylinderDiffList σ L` has no duplicate elements. -/
theorem nodup_cylinderDiffList (σ : List Bool) (L : List (List Bool)) :
    (cylinderDiffList σ L).Nodup := (nodup_wordsOfLength _).filter _

/-- Every word in `cylinderDiffList σ L` has length `max σ.length (maxLenList L)`. -/
lemma length_mem_cylinderDiffList {σ : List Bool} {L : List (List Bool)} {τ : List Bool}
    (hτ : τ ∈ cylinderDiffList σ L) : τ.length = max σ.length (maxLenList L) :=
  (mem_cylinderDiffList_iff.mp hτ).1

/-- The set of words occurring in `cylinderDiffList σ L` is prefix-free. -/
theorem isPrefixFree_cylinderDiffList (σ : List Bool) (L : List (List Bool)) :
    InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ cylinderDiffList σ L} :=
  InformationTheory.IsPrefixFree.of_length_eq _ fun _ h ↦ length_mem_cylinderDiffList h

/-- `PiNat.wordCylinder σ \ ⋃ ρ ∈ L, PiNat.wordCylinder ρ` equals the cylinder union over
`cylinderDiffList σ L`. -/
theorem wordCylinder_diff_biUnion_eq_cylinderDiffList (σ : List Bool) (L : List (List Bool)) :
    PiNat.wordCylinder σ \ (⋃ ρ ∈ L, PiNat.wordCylinder ρ) =
      ⋃ τ ∈ cylinderDiffList σ L, PiNat.wordCylinder τ := by
  let N := max σ.length (maxLenList L)
  ext X
  simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and,
    mem_cylinderDiffList_iff]
  refine ⟨fun ⟨hXσ, hXL⟩ ↦ ?_, fun ⟨τ, ⟨hτlen, hστ, hnot⟩, hXτ⟩ ↦ ?_⟩
  · refine ⟨prefixWord X N, ⟨length_prefixWord X N,
      (mem_wordCylinder_iff_isPrefix (le_max_left _ _)).mp hXσ, fun ρ hρ hρpref ↦ ?_⟩, by simp⟩
    have hρN : ρ.length ≤ N := (length_le_maxLenList hρ).trans (le_max_right _ _)
    exact hXL ρ hρ ((mem_wordCylinder_iff_isPrefix hρN).mpr hρpref)
  · refine ⟨hστ.wordCylinder_subset hXτ, fun ρ hρ hXρ ↦ hnot ρ hρ ?_⟩
    have hρτ : ρ.length ≤ τ.length :=
      hτlen.symm ▸ (length_le_maxLenList hρ).trans (le_max_right _ _)
    rw [← mem_wordCylinder_iff_prefixWord.mp hXτ]
    exact (mem_wordCylinder_iff_isPrefix hρτ).mp hXρ

end EffectiveBinaryCylinderAlgebra

section FairCoinMeasure

private lemma eq_zero_of_forall_le_two_inv_pow {x : ℝ≥0∞}
    (h : ∀ m : ℕ, x ≤ (2 : ℝ≥0∞)⁻¹ ^ m) : x = 0 := by
  have ht : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ m) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' ht h)

/-- Single-bit fair Bernoulli measure on `Bool` assigning mass `1 / 2` to each bit. -/
noncomputable def fairCoinBitMeasure : MeasureTheory.Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- Definitional characterization of `Computability.fairCoinBitMeasure`. -/
lemma fairCoinBitMeasure_def :
    fairCoinBitMeasure =
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ := rfl

/-- `Computability.fairCoinBitMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinBitMeasure :
    MeasureTheory.IsProbabilityMeasure fairCoinBitMeasure := by
  rw [fairCoinBitMeasure_def]; infer_instance

/-- Each singleton `{b}` in `Bool` has `fairCoinBitMeasure` equal to `2⁻¹`. -/
@[simp, grind =] lemma fairCoinBitMeasure_singleton (b : Bool) :
    fairCoinBitMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  have hp : unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ = (2 : NNReal)⁻¹ := by
    ext; simp
  have hq : unitInterval.toNNReal
      (unitInterval.symm ⟨1 / 2, by constructor <;> norm_num⟩) = (2 : NNReal)⁻¹ := by
    ext; simp; norm_num
  cases b
  · rw [fairCoinBitMeasure_def, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by decide) rfl, hq, ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_ofNat]
  · rw [fairCoinBitMeasure_def, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by decide), hp, ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_ofNat]

/-- The fair-coin product probability measure on Cantor space `ℕ → Bool`. -/
noncomputable def fairCoinMeasure : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ fairCoinBitMeasure)

/-- Definitional characterization of `Computability.fairCoinMeasure`. -/
lemma fairCoinMeasure_def :
    fairCoinMeasure = MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ fairCoinBitMeasure) := rfl

/-- `Computability.fairCoinMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure :
    MeasureTheory.IsProbabilityMeasure fairCoinMeasure := by
  rw [fairCoinMeasure_def]; infer_instance

/-- The fair-coin measure of `Set.univ` is `1`. -/
@[grind =] lemma fairCoinMeasure_univ : fairCoinMeasure Set.univ = 1 := MeasureTheory.measure_univ

/-- Every binary prefix cylinder `PiNat.wordCylinder σ` has fair-coin measure `2⁻¹ ^ σ.length`. -/
@[simp, grind =] theorem fairCoinMeasure_wordCylinder (σ : List Bool) :
    fairCoinMeasure (PiNat.wordCylinder σ) = (2 : ℝ≥0∞)⁻¹ ^ σ.length := by
  let t : ℕ → Set Bool := fun i ↦ if h : i < σ.length then {σ[i]} else Set.univ
  have hpi : PiNat.wordCylinder σ = Set.pi (Finset.range σ.length : Set ℕ) t := by
    ext X
    simp only [PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun h i hi ↦ by simp [t, hi, h i hi], fun h i hi ↦ ?_⟩
    have hi' := h i hi; simpa [t, hi] using hi'
  rw [fairCoinMeasure_def, hpi, MeasureTheory.Measure.infinitePi_pi]
  · have hprod : (∏ i ∈ Finset.range σ.length, fairCoinBitMeasure (t i)) =
        ∏ _i ∈ Finset.range σ.length, (2 : ℝ≥0∞)⁻¹ := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; simp [t, hi]
    rw [hprod, Finset.prod_const, Finset.card_range]
  · exact fun _ _ ↦ MeasurableSet.of_discrete

/-- Every binary prefix cylinder `PiNat.wordCylinder σ` has real measure `(2 : ℝ)⁻¹ ^ σ.length`. -/
@[simp, grind =] theorem fairCoinMeasure_real_wordCylinder (σ : List Bool) :
    fairCoinMeasure.real (PiNat.wordCylinder σ) = (2 : ℝ)⁻¹ ^ σ.length := by
  rw [MeasureTheory.measureReal_def, fairCoinMeasure_wordCylinder, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]

/-- Every individual sequence `X : ℕ → Bool` has fair-coin measure `0`. -/
@[simp, grind =] theorem fairCoinMeasure_singleton (X : ℕ → Bool) : fairCoinMeasure {X} = 0 := by
  refine eq_zero_of_forall_le_two_inv_pow fun m ↦ ?_
  calc fairCoinMeasure {X}
      ≤ fairCoinMeasure (PiNat.wordCylinder (prefixWord X m)) :=
        MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr (by simp))
    _ = (2 : ℝ≥0∞)⁻¹ ^ m := by simp

/-- For prefix-free `S`, `fairCoinMeasure (⋃ σ ∈ S, PiNat.wordCylinder σ)` equals the Kraft
`tsum`. -/
theorem fairCoinMeasure_biUnion_of_isPrefixFree {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) :
    fairCoinMeasure (⋃ σ ∈ S, PiNat.wordCylinder σ) = ∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length := by
  have : Countable S := S.to_countable
  rw [Set.biUnion_eq_iUnion, MeasureTheory.measure_iUnion]
  · simp only [fairCoinMeasure_wordCylinder]
  · intro σ τ hne
    exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
      h.elim (fun h1 ↦ hne (Subtype.ext (hS σ.val σ.property τ.val τ.property h1)))
        (fun h2 ↦ hne (Subtype.ext (hS τ.val τ.property σ.val σ.property h2)).symm)
  · exact fun σ ↦ PiNat.measurableSet_wordCylinder σ.val

/-- For any `S`, `fairCoinMeasure (⋃ σ ∈ S, PiNat.wordCylinder σ) ≤ ∑' σ : S, 2⁻¹ ^ σ.1.length`. -/
theorem fairCoinMeasure_biUnion_le_tsum (S : Set (List Bool)) :
    fairCoinMeasure (⋃ σ ∈ S, PiNat.wordCylinder σ) ≤ ∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length := by
  have : Countable S := S.to_countable
  rw [Set.biUnion_eq_iUnion]
  exact (MeasureTheory.measure_iUnion_le (fun σ : S ↦ PiNat.wordCylinder σ.val)).trans_eq (by simp)

/-- Dyadic formula for `fairCoinMeasure (⋃ σ ∈ L, PiNat.wordCylinder σ)` when
`∀ σ ∈ L, σ.length ≤ N`. -/
theorem fairCoinMeasure_biUnion_eq_coveredWordsOfLength {L : List (List Bool)} {N : ℕ}
    (hL : ∀ σ ∈ L, σ.length ≤ N) :
    fairCoinMeasure (⋃ σ ∈ L, PiNat.wordCylinder σ) =
      ((coveredWordsOfLength L N).length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
  let C := coveredWordsOfLength L N
  have hEq : (⋃ σ ∈ L, PiNat.wordCylinder σ) = ⋃ τ ∈ C.toFinset, PiNat.wordCylinder τ := by
    rw [biUnion_wordCylinder_eq_coveredWordsOfLength hL]; ext X; simp [C]
  rw [hEq, MeasureTheory.measure_biUnion_finset]
  · have hsum : (∑ τ ∈ C.toFinset, fairCoinMeasure (PiNat.wordCylinder τ)) =
        ∑ _τ ∈ C.toFinset, (2 : ℝ≥0∞)⁻¹ ^ N := by
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [fairCoinMeasure_wordCylinder,
        length_mem_coveredWordsOfLength (List.mem_toFinset.mp hτ)]
    rw [hsum, Finset.sum_const, nsmul_eq_mul,
      List.toFinset_card_of_nodup (nodup_coveredWordsOfLength L N)]
  · intro τ₁ hτ₁ τ₂ hτ₂ hne
    have hpf := isPrefixFree_coveredWordsOfLength L N
    exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
      h.elim (fun h1 ↦ hne (hpf τ₁ (List.mem_toFinset.mp hτ₁) τ₂ (List.mem_toFinset.mp hτ₂) h1))
        (fun h2 ↦ hne (hpf τ₂ (List.mem_toFinset.mp hτ₂) τ₁ (List.mem_toFinset.mp hτ₁) h2).symm)
  · exact fun τ _ ↦ PiNat.measurableSet_wordCylinder τ

/-- Dyadic formula for `fairCoinMeasure (⋃ σ ∈ L, PiNat.wordCylinder σ)` at `maxLenList L`. -/
theorem fairCoinMeasure_biUnion_eq_coveredWordsOfLength_maxLenList (L : List (List Bool)) :
    fairCoinMeasure (⋃ σ ∈ L, PiNat.wordCylinder σ) =
      ((coveredWordsOfLength L (maxLenList L)).length : ℝ≥0∞) *
        (2 : ℝ≥0∞)⁻¹ ^ maxLenList L :=
  fairCoinMeasure_biUnion_eq_coveredWordsOfLength fun _ h ↦ length_le_maxLenList h

/-- Primitive-recursive test deciding
`fairCoinMeasure (⋃ σ ∈ L, PiNat.wordCylinder σ) ≤ 2⁻¹ ^ m`. -/
def finCylinderMeasureLeTwoPowInv (L : List (List Bool)) (m : ℕ) : Bool :=
  decide (2 ^ m * (coveredWordsOfLength L (maxLenList L)).length ≤ 2 ^ maxLenList L)

/-- Definitional characterization of `Computability.finCylinderMeasureLeTwoPowInv`. -/
lemma finCylinderMeasureLeTwoPowInv_def (L : List (List Bool)) (m : ℕ) :
    finCylinderMeasureLeTwoPowInv L m =
      decide (2 ^ m * (coveredWordsOfLength L (maxLenList L)).length ≤ 2 ^ maxLenList L) := rfl

/-- `Computability.finCylinderMeasureLeTwoPowInv` is primitive recursive in `(L, m)`. -/
theorem primrec_finCylinderMeasureLeTwoPowInv : Primrec₂ finCylinderMeasureLeTwoPowInv := by
  have hpow : Primrec (fun n : ℕ ↦ 2 ^ n) := by
    refine (Primrec.nat_rec₁ 1
      (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun n ↦ ?_
    induction n with
    | zero => rfl
    | succ n ih => simp [Nat.pow_succ, ih]
  have hcov : Primrec (fun p : List (List Bool) × ℕ ↦
      (coveredWordsOfLength p.1 (maxLenList p.1)).length) :=
    Primrec.list_length.comp
      (primrec_coveredWordsOfLength.comp Primrec.fst (primrec_maxLenList.comp Primrec.fst))
  have hlhs : Primrec (fun p : List (List Bool) × ℕ ↦
      2 ^ p.2 * (coveredWordsOfLength p.1 (maxLenList p.1)).length) :=
    Primrec.nat_mul.comp (hpow.comp Primrec.snd) hcov
  have hrhs : Primrec (fun p : List (List Bool) × ℕ ↦ 2 ^ maxLenList p.1) :=
    hpow.comp (primrec_maxLenList.comp Primrec.fst)
  exact (Primrec.nat_le.comp hlhs hrhs).decide

/-- `finCylinderMeasureLeTwoPowInv L m = true` iff the cylinder union has measure `≤ 2⁻¹ ^ m`. -/
@[simp, grind =] theorem finCylinderMeasureLeTwoPowInv_eq_true_iff {L : List (List Bool)} {m : ℕ} :
    finCylinderMeasureLeTwoPowInv L m = true ↔
      fairCoinMeasure (⋃ σ ∈ L, PiNat.wordCylinder σ) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  let N := maxLenList L
  let k := (coveredWordsOfLength L N).length
  rw [finCylinderMeasureLeTwoPowInv_def, decide_eq_true_iff,
    fairCoinMeasure_biUnion_eq_coveredWordsOfLength_maxLenList]
  change 2 ^ m * k ≤ 2 ^ N ↔ (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N ≤ (2 : ℝ≥0∞)⁻¹ ^ m
  have hm0 : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hmtop : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hN0 : (2 : ℝ≥0∞) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
  have hNtop : (2 : ℝ≥0∞) ^ N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [← ENNReal.mul_le_mul_iff_left (mul_ne_zero hm0 hN0) (ENNReal.mul_ne_top hmtop hNtop)]
  have hlhs : ((k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N) * ((2 : ℝ≥0∞) ^ m * (2 : ℝ≥0∞) ^ N) =
      ((2 ^ m * k : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.inv_pow, mul_comm ((2 : ℝ≥0∞) ^ m) ((2 : ℝ≥0∞) ^ N), ← mul_assoc,
      mul_assoc (k : ℝ≥0∞), ENNReal.inv_mul_cancel hN0 hNtop, mul_one, mul_comm,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hrhs : (2 : ℝ≥0∞)⁻¹ ^ m * ((2 : ℝ≥0∞) ^ m * (2 : ℝ≥0∞) ^ N) =
      ((2 ^ N : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.inv_pow, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hmtop, one_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [hlhs, hrhs, Nat.cast_le]

end FairCoinMeasure

section MartinLofRandomness

/-- A sequence `V : ℕ → Set (ℕ → Bool)` is a uniformly c.e. sequence of open sets if some
`REPred R : ℕ × List Bool → Prop` enumerates prefix-cylinder generators for each `V m`. -/
def IsUniformCEOpenSeq (V : ℕ → Set (ℕ → Bool)) : Prop :=
  ∃ R : ℕ × List Bool → Prop, REPred R ∧
    ∀ m : ℕ, V m = ⋃ (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder σ

/-- Definitional equality unfolding `Computability.IsUniformCEOpenSeq`. -/
lemma isUniformCEOpenSeq_def (V : ℕ → Set (ℕ → Bool)) :
    IsUniformCEOpenSeq V =
      (∃ R : ℕ × List Bool → Prop, REPred R ∧
        ∀ m : ℕ, V m = ⋃ (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder σ) := rfl

/-- Logical characterization of `Computability.IsUniformCEOpenSeq`. -/
@[simp, grind =] lemma isUniformCEOpenSeq_iff {V : ℕ → Set (ℕ → Bool)} :
    IsUniformCEOpenSeq V ↔
      ∃ R : ℕ × List Bool → Prop, REPred R ∧
        ∀ m : ℕ, V m = ⋃ (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder σ := Iff.rfl

/-- Every level `V m` of a uniformly c.e. open sequence is open in `ℕ → Bool`. -/
theorem IsUniformCEOpenSeq.isOpen {V : ℕ → Set (ℕ → Bool)} (hV : IsUniformCEOpenSeq V) (m : ℕ) :
    IsOpen (V m) := by
  obtain ⟨R, -, hEq⟩ := hV
  rw [hEq m]; exact isOpen_iUnion fun σ ↦ isOpen_iUnion fun _ ↦ PiNat.isOpen_wordCylinder σ

/-- Every level `V m` of a uniformly c.e. open sequence is measurable in `ℕ → Bool`. -/
theorem IsUniformCEOpenSeq.measurableSet {V : ℕ → Set (ℕ → Bool)} (hV : IsUniformCEOpenSeq V)
    (m : ℕ) : MeasurableSet (V m) := by
  obtain ⟨R, -, hEq⟩ := hV
  rw [hEq m]
  exact MeasurableSet.biUnion (Set.to_countable _) fun σ _ ↦ PiNat.measurableSet_wordCylinder σ

/-- A sequence `V : ℕ → Set (ℕ → Bool)` is a Martin-Löf test if it is uniformly c.e. open and
satisfies `fairCoinMeasure (V m) ≤ 2⁻¹ ^ m` for every `m : ℕ`. -/
def IsMartinLofTest (V : ℕ → Set (ℕ → Bool)) : Prop :=
  IsUniformCEOpenSeq V ∧ ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m

/-- Definitional equality unfolding `Computability.IsMartinLofTest`. -/
lemma isMartinLofTest_def (V : ℕ → Set (ℕ → Bool)) :
    IsMartinLofTest V =
      (IsUniformCEOpenSeq V ∧ ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) := rfl

/-- Logical characterization of `Computability.IsMartinLofTest`. -/
@[simp, grind =] lemma isMartinLofTest_iff {V : ℕ → Set (ℕ → Bool)} :
    IsMartinLofTest V ↔
      IsUniformCEOpenSeq V ∧ ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := Iff.rfl

/-- Every Martin-Löf test is a uniformly c.e. open sequence. -/
lemma IsMartinLofTest.isUniformCEOpenSeq {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTest V) :
    IsUniformCEOpenSeq V := hV.1

/-- Level-`m` dyadic measure bound `fairCoinMeasure (V m) ≤ 2⁻¹ ^ m` for a Martin-Löf test `V`. -/
lemma IsMartinLofTest.measure_le {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTest V) (m : ℕ) :
    fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := hV.2 m

/-- Every level `V m` of a Martin-Löf test is open in `ℕ → Bool`. -/
lemma IsMartinLofTest.isOpen {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTest V) (m : ℕ) :
    IsOpen (V m) := hV.1.isOpen m

/-- Every level `V m` of a Martin-Löf test is measurable in `ℕ → Bool`. -/
lemma IsMartinLofTest.measurableSet {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTest V) (m : ℕ) :
    MeasurableSet (V m) := hV.1.measurableSet m

/-- For every Martin-Löf test `V`, the captured set `⋂ m : ℕ, V m` has fair-coin measure `0`. -/
theorem IsMartinLofTest.measure_iInter_eq_zero {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTest V) :
    fairCoinMeasure (⋂ m : ℕ, V m) = 0 :=
  eq_zero_of_forall_le_two_inv_pow fun m ↦
    (MeasureTheory.measure_mono (Set.iInter_subset V m)).trans (hV.measure_le m)

/-- An infinite binary sequence `X : ℕ → Bool` is Martin-Löf random if it avoids `⋂ m : ℕ, V m` for
every Martin-Löf test `V`. -/
def IsMartinLofRandom (X : ℕ → Bool) : Prop :=
  ∀ V : ℕ → Set (ℕ → Bool), IsMartinLofTest V → X ∉ ⋂ m : ℕ, V m

/-- Definitional equality unfolding `Computability.IsMartinLofRandom`. -/
lemma isMartinLofRandom_def (X : ℕ → Bool) :
    IsMartinLofRandom X = (∀ V : ℕ → Set (ℕ → Bool), IsMartinLofTest V → X ∉ ⋂ m : ℕ, V m) := rfl

/-- Logical characterization of `Computability.IsMartinLofRandom`. -/
@[simp, grind =] lemma isMartinLofRandom_iff {X : ℕ → Bool} :
    IsMartinLofRandom X ↔ ∀ V : ℕ → Set (ℕ → Bool), IsMartinLofTest V → X ∉ ⋂ m : ℕ, V m :=
  Iff.rfl

/-- `X` fails to be Martin-Löf random iff `X ∈ ⋂ m : ℕ, V m` for some Martin-Löf test `V`. -/
theorem not_isMartinLofRandom_iff {X : ℕ → Bool} :
    ¬ IsMartinLofRandom X ↔ ∃ V : ℕ → Set (ℕ → Bool), IsMartinLofTest V ∧ X ∈ ⋂ m : ℕ, V m := by
  rw [isMartinLofRandom_iff]; push Not; rfl

/-- The collection of all uniformly c.e. open sequences in Cantor space is countable. -/
theorem countable_isUniformCEOpenSeq :
    {V : ℕ → Set (ℕ → Bool) | IsUniformCEOpenSeq V}.Countable := by
  refine (Set.countable_range (fun (c : Nat.Partrec.Code) (m : ℕ) ↦
    ⋃ (σ : List Bool) (_ : (c.eval (Encodable.encode (m, σ))).Dom), PiNat.wordCylinder σ)).mono ?_
  rintro V ⟨R, hR, hEq⟩
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  refine ⟨c, funext fun m ↦ ?_⟩
  have hdom : ∀ σ : List Bool, R (m, σ) ↔ (c.eval (Encodable.encode (m, σ))).Dom := by
    intro σ
    have ha := congr_fun hc (Encodable.encode (m, σ))
    simp only [Encodable.encodek] at ha
    rw [ha, Part.dom_iff_mem]
    simp
  rw [hEq m]; ext X; simp [hdom]

/-- The collection of all Martin-Löf tests is countable. -/
theorem countable_isMartinLofTest :
    {V : ℕ → Set (ℕ → Bool) | IsMartinLofTest V}.Countable :=
  countable_isUniformCEOpenSeq.mono fun _ hV ↦ hV.isUniformCEOpenSeq

private lemma isMartinLofTest_prefixWord {X : ℕ → Bool} (hX : Computable X) :
    IsMartinLofTest (fun m : ℕ ↦ PiNat.wordCylinder (prefixWord X m)) := by
  have hcomp : ComputablePred (fun p : ℕ × List Bool ↦ p.2 = prefixWord X p.1) :=
    Computable.computablePred <|
      Primrec.eq.decide.to_comp.comp Computable.snd ((computable_prefixWord hX).comp Computable.fst)
  refine ⟨⟨fun p ↦ p.2 = prefixWord X p.1, hcomp.to_re, fun m ↦ ?_⟩, fun m ↦ by simp⟩
  ext Y; simp [mem_wordCylinder_iff_prefixWord]

/-- No computable binary sequence `X : ℕ → Bool` is Martin-Löf random. -/
theorem not_isMartinLofRandom_of_computable {X : ℕ → Bool} (hX : Computable X) :
    ¬ IsMartinLofRandom X :=
  not_isMartinLofRandom_iff.mpr
    ⟨fun m ↦ PiNat.wordCylinder (prefixWord X m), isMartinLofTest_prefixWord hX, by simp⟩

/-- Non-vacuity witness: there exists a Martin-Löf test on `ℕ → Bool`. -/
theorem exists_isMartinLofTest : ∃ V : ℕ → Set (ℕ → Bool), IsMartinLofTest V :=
  ⟨fun m ↦ PiNat.wordCylinder (prefixWord (fun _ ↦ false) m),
    isMartinLofTest_prefixWord (Computable.const false)⟩

/-- Non-vacuity witness: there exists a uniformly c.e. open sequence on `ℕ → Bool`. -/
theorem exists_isUniformCEOpenSeq : ∃ V : ℕ → Set (ℕ → Bool), IsUniformCEOpenSeq V :=
  let ⟨V, hV⟩ := exists_isMartinLofTest; ⟨V, hV.isUniformCEOpenSeq⟩

/-- Non-tautology witness: some sequence of subsets of `ℕ → Bool` is not uniformly c.e. open. -/
theorem exists_not_isUniformCEOpenSeq : ∃ V : ℕ → Set (ℕ → Bool), ¬ IsUniformCEOpenSeq V := by
  refine ⟨fun _ ↦ {(fun _ : ℕ ↦ false)}, fun hV ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_prefixWord_wordCylinder_subset (hV.isOpen 0) (Set.mem_singleton _)
  have hY := PiNat.prependWord_mem_wordCylinder (prefixWord (fun _ ↦ false) n) (fun _ ↦ true)
  have hEq : PiNat.prependWord (prefixWord (fun _ ↦ false) n) (fun _ ↦ true) n = false :=
    congr_fun (Set.mem_singleton_iff.mp (hn hY)) n
  rw [PiNat.prependWord_apply_of_le (by simp)] at hEq
  exact Bool.noConfusion hEq

/-- Non-tautology witness: some sequence of subsets of `ℕ → Bool` is not a Martin-Löf test. -/
theorem exists_not_isMartinLofTest : ∃ V : ℕ → Set (ℕ → Bool), ¬ IsMartinLofTest V := by
  refine ⟨fun _ ↦ Set.univ, fun hV ↦ ?_⟩
  have hle := hV.measure_le 1
  rw [fairCoinMeasure_univ, pow_one] at hle; norm_num at hle

private lemma setOf_not_isMartinLofRandom_eq :
    {X : ℕ → Bool | ¬ IsMartinLofRandom X} =
      ⋃ V ∈ {V : ℕ → Set (ℕ → Bool) | IsMartinLofTest V}, ⋂ m : ℕ, V m := by
  ext X; simp only [Set.mem_ofPred_eq, not_isMartinLofRandom_iff, Set.mem_iUnion, exists_prop]

private lemma compl_setOf_isMartinLofRandom :
    {X : ℕ → Bool | IsMartinLofRandom X}ᶜ = {X : ℕ → Bool | ¬ IsMartinLofRandom X} := by
  ext X; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]

/-- The set `{X | ¬ IsMartinLofRandom X}` of non-Martin-Löf-random sequences is measurable. -/
theorem measurableSet_not_isMartinLofRandom :
    MeasurableSet {X : ℕ → Bool | ¬ IsMartinLofRandom X} := by
  rw [setOf_not_isMartinLofRandom_eq]
  exact MeasurableSet.biUnion countable_isMartinLofTest fun _ hV ↦
    MeasurableSet.iInter hV.measurableSet

/-- The set `{X | IsMartinLofRandom X}` of Martin-Löf random sequences is measurable. -/
theorem measurableSet_isMartinLofRandom :
    MeasurableSet {X : ℕ → Bool | IsMartinLofRandom X} := by
  rw [← compl_compl {X : ℕ → Bool | IsMartinLofRandom X}, compl_setOf_isMartinLofRandom]
  exact measurableSet_not_isMartinLofRandom.compl

/-- The set `{X | ¬ IsMartinLofRandom X}` of non-random sequences has fair-coin measure `0`. -/
theorem fairCoinMeasure_not_isMartinLofRandom :
    fairCoinMeasure {X : ℕ → Bool | ¬ IsMartinLofRandom X} = 0 := by
  rw [setOf_not_isMartinLofRandom_eq,
    MeasureTheory.measure_biUnion_null_iff countable_isMartinLofTest]
  exact fun _ hV ↦ hV.measure_iInter_eq_zero

/-- Almost every sequence `X : ℕ → Bool` with respect to `fairCoinMeasure` is Martin-Löf random. -/
theorem ae_isMartinLofRandom : ∀ᵐ X ∂fairCoinMeasure, IsMartinLofRandom X :=
  MeasureTheory.mem_ae_iff.mpr
    (compl_setOf_isMartinLofRandom.symm ▸ fairCoinMeasure_not_isMartinLofRandom)

/-- The set `{X | IsMartinLofRandom X}` of Martin-Löf random sequences has fair-coin measure `1`. -/
theorem fairCoinMeasure_isMartinLofRandom :
    fairCoinMeasure {X : ℕ → Bool | IsMartinLofRandom X} = 1 :=
  (MeasureTheory.prob_compl_eq_zero_iff measurableSet_isMartinLofRandom).mp
    (compl_setOf_isMartinLofRandom.symm ▸ fairCoinMeasure_not_isMartinLofRandom)

/-- Existence witness: there exists a Martin-Löf random sequence `X : ℕ → Bool`. -/
theorem exists_isMartinLofRandom : ∃ X : ℕ → Bool, IsMartinLofRandom X :=
  ae_isMartinLofRandom.exists

/-- Non-tautology witness: there exists a sequence `X : ℕ → Bool` that is not Martin-Löf random. -/
theorem exists_not_isMartinLofRandom : ∃ X : ℕ → Bool, ¬ IsMartinLofRandom X :=
  ⟨fun _ ↦ false, not_isMartinLofRandom_of_computable (Computable.const false)⟩

end MartinLofRandomness


end Computability
