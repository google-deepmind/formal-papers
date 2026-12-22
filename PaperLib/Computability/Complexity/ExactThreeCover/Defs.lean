module

public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Canonical Exact Cover by 3-Sets (X3C): Carriers, Unary Encoding, and $\mathrm{NP}$ Membership

Formalizes canonical **Exact Cover by 3-Sets (X3C)** (`Computability.ExactThreeCoverTriple`,
`Computability.ExactThreeCoverInstance`, `Computability.exactThreeCoverLanguage`,
`Computability.canonicalExactThreeCoverLanguage`), its prefix-free unary bit-string encoding
(`Computability.encodeExactThreeCover`), polynomial-time parameter/triple extraction and
well-formedness/canonicity decision procedures, concrete non-vacuity witnesses, and unconditional
membership in `Computability.InNP` (`Computability.exactThreeCoverLanguage_inNP`,
`Computability.canonicalExactThreeCoverLanguage_inNP`).

## Main declarations

- **Carriers & predicates**: `ExactThreeCoverTriple`, `ExactThreeCoverTriple.WellFormed`,
  `ExactThreeCoverTriple.Lt`, `ExactThreeCoverTriple.toFinset`, `ExactThreeCoverInstance`,
  `ExactThreeCoverInstance.collection`, `ExactThreeCoverInstance.IsWellFormed`,
  `ExactThreeCoverInstance.IsCanonical`, `ExactThreeCoverInstance.IsExactCover`,
  `ExactThreeCoverInstance.HasExactCover`.
- **Languages & witnesses**: `exactThreeCoverLanguage`, `canonicalExactThreeCoverLanguage`,
  `yesWitnessExactThreeCover`, `noWitnessExactThreeCover`,
  `exists_mem_and_not_mem_canonicalExactThreeCoverLanguage`,
  `exists_mem_and_not_mem_exactThreeCoverLanguage`.
- **Unary encoding, extractors, & $\mathrm{NP}$ membership**: `encodeExactThreeCover`,
  `encodeExactThreeCover_injective`, `le_length_encodeExactThreeCover`,
  `one_add_three_mul_triples_le_length_encodeExactThreeCover`,
  `triples_length_le_length_encodeExactThreeCover`, `exactThreeCover_encode_id`,
  `computableInPolyTime_numElts_exactThreeCover`,
  `computableInPolyTime_numTriples_exactThreeCover`, `tripleA1`, `tripleA2`, `tripleA3`,
  `computableInPolyTime_tripleA1`, `computableInPolyTime_tripleA2`,
  `computableInPolyTime_tripleA3`, `computableInPolyTime_isWellFormed_exactThreeCover`,
  `computableInPolyTime_isCanonical_exactThreeCover`, `exactThreeCoverLanguage_inNP`,
  `canonicalExactThreeCoverLanguage_inNP`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Canonical X3C Carriers, Strict Order, and Exact-Cover Semantics -/

/-- An ordered triple `(a₁, a₂, a₃)` representing a candidate 3-element subset. -/
@[ext] structure ExactThreeCoverTriple where
  /-- First element index of the triple. -/
  a₁ : ℕ
  /-- Second element index of the triple. -/
  a₂ : ℕ
  /-- Third element index of the triple. -/
  a₃ : ℕ
  deriving DecidableEq, Repr

/-- A canonical instance of Exact Cover by 3-Sets (X3C): a universe size `numElts` and a list of
candidate triples over `ℕ`. -/
@[ext] structure ExactThreeCoverInstance where
  /-- Size of the ground universe `Fin numElts`. -/
  numElts : ℕ
  /-- List of candidate triples. -/
  triples : List ExactThreeCoverTriple
  deriving DecidableEq

namespace ExactThreeCoverTriple

/-- Well-formedness of a triple `t` over a universe of size `n`: strictly increasing coordinates
`t.a₁ < t.a₂ < t.a₃ < n`. -/
def WellFormed (n : ℕ) (t : ExactThreeCoverTriple) : Prop :=
  t.a₁ < t.a₂ ∧ t.a₂ < t.a₃ ∧ t.a₃ < n

/-- Definitional unfolding of `ExactThreeCoverTriple.WellFormed`. -/
lemma wellFormed_def (n : ℕ) (t : ExactThreeCoverTriple) :
    t.WellFormed n = (t.a₁ < t.a₂ ∧ t.a₂ < t.a₃ ∧ t.a₃ < n) := rfl

@[simp, grind =] lemma wellFormed_iff {n : ℕ} {t : ExactThreeCoverTriple} :
    t.WellFormed n ↔ t.a₁ < t.a₂ ∧ t.a₂ < t.a₃ ∧ t.a₃ < n := Iff.rfl

/-- Decidability of `ExactThreeCoverTriple.WellFormed`. -/
instance instDecidableWellFormed (n : ℕ) (t : ExactThreeCoverTriple) :
    Decidable (t.WellFormed n) :=
  inferInstanceAs (Decidable (t.a₁ < t.a₂ ∧ t.a₂ < t.a₃ ∧ t.a₃ < n))

/-- Strict lexicographic order on `ExactThreeCoverTriple`. -/
def Lt (t₁ t₂ : ExactThreeCoverTriple) : Prop :=
  t₁.a₁ < t₂.a₁ ∨ (t₁.a₁ = t₂.a₁ ∧ (t₁.a₂ < t₂.a₂ ∨ (t₁.a₂ = t₂.a₂ ∧ t₁.a₃ < t₂.a₃)))

/-- Definitional unfolding of `ExactThreeCoverTriple.Lt`. -/
lemma lt_def (t₁ t₂ : ExactThreeCoverTriple) :
    t₁.Lt t₂ =
      (t₁.a₁ < t₂.a₁ ∨ (t₁.a₁ = t₂.a₁ ∧ (t₁.a₂ < t₂.a₂ ∨ (t₁.a₂ = t₂.a₂ ∧ t₁.a₃ < t₂.a₃)))) :=
  rfl

@[simp, grind =] lemma lt_iff {t₁ t₂ : ExactThreeCoverTriple} :
    t₁.Lt t₂ ↔
      t₁.a₁ < t₂.a₁ ∨ (t₁.a₁ = t₂.a₁ ∧ (t₁.a₂ < t₂.a₂ ∨ (t₁.a₂ = t₂.a₂ ∧ t₁.a₃ < t₂.a₃))) :=
  Iff.rfl

/-- Decidability of `ExactThreeCoverTriple.Lt`. -/
instance instDecidableLt : DecidableRel Lt := fun t₁ t₂ ↦
  inferInstanceAs (Decidable
    (t₁.a₁ < t₂.a₁ ∨ (t₁.a₁ = t₂.a₁ ∧ (t₁.a₂ < t₂.a₂ ∨ (t₁.a₂ = t₂.a₂ ∧ t₁.a₃ < t₂.a₃)))))

/-- Irreflexivity of `ExactThreeCoverTriple.Lt`. -/
theorem lt_irrefl (t : ExactThreeCoverTriple) : ¬ t.Lt t := by
  simp only [lt_iff]; omega

/-- Transitivity of `ExactThreeCoverTriple.Lt`. -/
theorem lt_trans {t₁ t₂ t₃ : ExactThreeCoverTriple} (h₁₂ : t₁.Lt t₂) (h₂₃ : t₂.Lt t₃) :
    t₁.Lt t₃ := by
  simp only [lt_iff] at h₁₂ h₂₃ ⊢; omega

/-- Strict lexicographic order implies inequality. -/
theorem ne_of_lt {t₁ t₂ : ExactThreeCoverTriple} (h : t₁.Lt t₂) : t₁ ≠ t₂ := fun heq ↦
  lt_irrefl t₁ (heq ▸ h)

/-- Totalized conversion of a triple `t` to a `Finset (Fin n)`, retaining coordinates `< n`. -/
def toFinset (n : ℕ) (t : ExactThreeCoverTriple) : Finset (Fin n) :=
  (if h₁ : t.a₁ < n then {⟨t.a₁, h₁⟩} else ∅) ∪
  (if h₂ : t.a₂ < n then {⟨t.a₂, h₂⟩} else ∅) ∪
  (if h₃ : t.a₃ < n then {⟨t.a₃, h₃⟩} else ∅)

/-- Definitional unfolding of `ExactThreeCoverTriple.toFinset`. -/
lemma toFinset_def (n : ℕ) (t : ExactThreeCoverTriple) :
    t.toFinset n =
      (if h₁ : t.a₁ < n then {⟨t.a₁, h₁⟩} else ∅) ∪
      (if h₂ : t.a₂ < n then {⟨t.a₂, h₂⟩} else ∅) ∪
      (if h₃ : t.a₃ < n then {⟨t.a₃, h₃⟩} else ∅) := rfl

@[simp, grind =] lemma mem_toFinset_iff {n : ℕ} {t : ExactThreeCoverTriple} {x : Fin n} :
    x ∈ t.toFinset n ↔ x.val = t.a₁ ∨ x.val = t.a₂ ∨ x.val = t.a₃ := by
  simp only [toFinset, Finset.mem_union]
  have hmem (k : ℕ) :
      (x ∈ if hk : k < n then ({⟨k, hk⟩} : Finset (Fin n)) else ∅) ↔ x.val = k := by
    split_ifs with hk
    · simp [Fin.ext_iff]
    · constructor
      · intro hx; exact (Finset.notMem_empty x hx).elim
      · intro hxk; exact absurd (hxk ▸ x.isLt) hk
  rw [hmem t.a₁, hmem t.a₂, hmem t.a₃, or_assoc]

/-- First coordinate bound from `t.WellFormed n`. -/
theorem WellFormed.a₁_lt {n : ℕ} {t : ExactThreeCoverTriple} (ht : t.WellFormed n) :
    t.a₁ < n := Nat.lt_trans ht.1 (Nat.lt_trans ht.2.1 ht.2.2)

/-- Second coordinate bound from `t.WellFormed n`. -/
theorem WellFormed.a₂_lt {n : ℕ} {t : ExactThreeCoverTriple} (ht : t.WellFormed n) :
    t.a₂ < n := Nat.lt_trans ht.2.1 ht.2.2

/-- Third coordinate bound from `t.WellFormed n`. -/
theorem WellFormed.a₃_lt {n : ℕ} {t : ExactThreeCoverTriple} (ht : t.WellFormed n) :
    t.a₃ < n := ht.2.2

/-- Explicit 3-element `Finset` form of `t.toFinset n` when `t.WellFormed n`. -/
theorem toFinset_eq_of_wellFormed {n : ℕ} {t : ExactThreeCoverTriple} (ht : t.WellFormed n) :
    t.toFinset n = {⟨t.a₁, ht.a₁_lt⟩, ⟨t.a₂, ht.a₂_lt⟩, ⟨t.a₃, ht.a₃_lt⟩} := by
  ext x
  simp only [mem_toFinset_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]

/-- Every well-formed triple yields a 3-element subset of `Fin n`. -/
@[grind =] theorem card_toFinset_of_wellFormed {n : ℕ} {t : ExactThreeCoverTriple}
    (ht : t.WellFormed n) : (t.toFinset n).card = 3 := by
  rw [toFinset_eq_of_wellFormed ht]
  have h12 : (⟨t.a₁, ht.a₁_lt⟩ : Fin n) ∉
      ({⟨t.a₂, ht.a₂_lt⟩, ⟨t.a₃, ht.a₃_lt⟩} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have := ht.1; have := ht.2.1; omega
  have h23 : (⟨t.a₂, ht.a₂_lt⟩ : Fin n) ≠ ⟨t.a₃, ht.a₃_lt⟩ := by
    simp only [ne_eq, Fin.ext_iff]; exact Nat.ne_of_lt ht.2.1
  rw [Finset.card_insert_of_notMem h12, Finset.card_pair h23]

/-- `toFinset n` is injective on well-formed triples over `Fin n`. -/
theorem toFinset_injOn_wellFormed (n : ℕ) :
    Set.InjOn (fun t : ExactThreeCoverTriple ↦ t.toFinset n) {t | t.WellFormed n} := by
  intro t₁ ht₁ t₂ ht₂ heq
  rcases ht₁ with ⟨h12, h23, h3n⟩
  rcases ht₂ with ⟨k12, k23, k3n⟩
  dsimp only at heq
  have hmem₁ (k : ℕ) (hk : k < n) (h : k = t₁.a₁ ∨ k = t₁.a₂ ∨ k = t₁.a₃) :
      k = t₂.a₁ ∨ k = t₂.a₂ ∨ k = t₂.a₃ := by
    have hx : (⟨k, hk⟩ : Fin n) ∈ t₁.toFinset n := mem_toFinset_iff.mpr h
    rw [heq] at hx
    exact mem_toFinset_iff.mp hx
  have hmem₂ (k : ℕ) (hk : k < n) (h : k = t₂.a₁ ∨ k = t₂.a₂ ∨ k = t₂.a₃) :
      k = t₁.a₁ ∨ k = t₁.a₂ ∨ k = t₁.a₃ := by
    have hx : (⟨k, hk⟩ : Fin n) ∈ t₂.toFinset n := mem_toFinset_iff.mpr h
    rw [← heq] at hx
    exact mem_toFinset_iff.mp hx
  have ha₁ : t₁.a₁ = t₂.a₁ ∨ t₁.a₁ = t₂.a₂ ∨ t₁.a₁ = t₂.a₃ :=
    hmem₁ t₁.a₁ (by omega) (Or.inl rfl)
  have ha₂ : t₁.a₂ = t₂.a₁ ∨ t₁.a₂ = t₂.a₂ ∨ t₁.a₂ = t₂.a₃ :=
    hmem₁ t₁.a₂ (by omega) (Or.inr (Or.inl rfl))
  have ha₃ : t₁.a₃ = t₂.a₁ ∨ t₁.a₃ = t₂.a₂ ∨ t₁.a₃ = t₂.a₃ :=
    hmem₁ t₁.a₃ (by omega) (Or.inr (Or.inr rfl))
  have hb₁ : t₂.a₁ = t₁.a₁ ∨ t₂.a₁ = t₁.a₂ ∨ t₂.a₁ = t₁.a₃ :=
    hmem₂ t₂.a₁ (by omega) (Or.inl rfl)
  have hb₂ : t₂.a₂ = t₁.a₁ ∨ t₂.a₂ = t₁.a₂ ∨ t₂.a₂ = t₁.a₃ :=
    hmem₂ t₂.a₂ (by omega) (Or.inr (Or.inl rfl))
  have hb₃ : t₂.a₃ = t₁.a₁ ∨ t₂.a₃ = t₁.a₂ ∨ t₂.a₃ = t₁.a₃ :=
    hmem₂ t₂.a₃ (by omega) (Or.inr (Or.inr rfl))
  ext <;> omega

end ExactThreeCoverTriple

namespace ExactThreeCoverInstance

/-- The collection of candidate subsets of `Fin I.numElts` associated with `I`. -/
def collection (I : ExactThreeCoverInstance) : Finset (Finset (Fin I.numElts)) :=
  (I.triples.map (·.toFinset I.numElts)).toFinset

/-- Definitional unfolding of `ExactThreeCoverInstance.collection`. -/
lemma collection_def (I : ExactThreeCoverInstance) :
    I.collection = (I.triples.map (·.toFinset I.numElts)).toFinset := rfl

@[simp, grind =] lemma mem_collection_iff {I : ExactThreeCoverInstance}
    {S : Finset (Fin I.numElts)} :
    S ∈ I.collection ↔ ∃ t ∈ I.triples, t.toFinset I.numElts = S := by
  simp [collection]

/-- Well-formedness of an X3C instance: `3 ∣ I.numElts` and every triple is well-formed. -/
def IsWellFormed (I : ExactThreeCoverInstance) : Prop :=
  3 ∣ I.numElts ∧ ∀ t ∈ I.triples, t.WellFormed I.numElts

/-- Definitional unfolding of `ExactThreeCoverInstance.IsWellFormed`. -/
lemma isWellFormed_def (I : ExactThreeCoverInstance) :
    I.IsWellFormed = (3 ∣ I.numElts ∧ ∀ t ∈ I.triples, t.WellFormed I.numElts) := rfl

@[simp, grind =] lemma isWellFormed_iff {I : ExactThreeCoverInstance} :
    I.IsWellFormed ↔ 3 ∣ I.numElts ∧ ∀ t ∈ I.triples, t.WellFormed I.numElts := Iff.rfl

/-- Decidability of `ExactThreeCoverInstance.IsWellFormed`. -/
instance instDecidableIsWellFormed (I : ExactThreeCoverInstance) : Decidable I.IsWellFormed :=
  inferInstanceAs (Decidable (3 ∣ I.numElts ∧ ∀ t ∈ I.triples, t.WellFormed I.numElts))

/-- Every candidate subset in a well-formed X3C instance has cardinality `3`. -/
theorem IsWellFormed.card_eq_three {I : ExactThreeCoverInstance} (hI : I.IsWellFormed)
    {S : Finset (Fin I.numElts)} (hS : S ∈ I.collection) : S.card = 3 := by
  rcases mem_collection_iff.mp hS with ⟨t, ht, rfl⟩
  exact ExactThreeCoverTriple.card_toFinset_of_wellFormed (hI.2 t ht)

/-- Canonicity of an X3C instance: well-formed and sorted strictly in lexicographic order. -/
def IsCanonical (I : ExactThreeCoverInstance) : Prop :=
  I.IsWellFormed ∧ I.triples.Pairwise ExactThreeCoverTriple.Lt

/-- Definitional unfolding of `ExactThreeCoverInstance.IsCanonical`. -/
lemma isCanonical_def (I : ExactThreeCoverInstance) :
    I.IsCanonical = (I.IsWellFormed ∧ I.triples.Pairwise ExactThreeCoverTriple.Lt) := rfl

@[simp, grind =] lemma isCanonical_iff {I : ExactThreeCoverInstance} :
    I.IsCanonical ↔ I.IsWellFormed ∧ I.triples.Pairwise ExactThreeCoverTriple.Lt := Iff.rfl

/-- Decidability of `ExactThreeCoverInstance.IsCanonical`. -/
instance instDecidableIsCanonical (I : ExactThreeCoverInstance) : Decidable I.IsCanonical :=
  inferInstanceAs (Decidable (I.IsWellFormed ∧ I.triples.Pairwise ExactThreeCoverTriple.Lt))

/-- A canonical X3C instance has no duplicate triples. -/
theorem IsCanonical.nodup_triples {I : ExactThreeCoverInstance} (hI : I.IsCanonical) :
    I.triples.Nodup :=
  hI.2.imp fun h ↦ ExactThreeCoverTriple.ne_of_lt h

/-- In a canonical X3C instance, `I.collection.card` equals `I.triples.length`. -/
theorem IsCanonical.card_collection {I : ExactThreeCoverInstance} (hI : I.IsCanonical) :
    I.collection.card = I.triples.length := by
  have hnodup : (I.triples.map (·.toFinset I.numElts)).Nodup :=
    hI.nodup_triples.map_on fun t₁ ht₁ t₂ ht₂ heq ↦
      ExactThreeCoverTriple.toFinset_injOn_wellFormed I.numElts (hI.1.2 t₁ ht₁) (hI.1.2 t₂ ht₂)
        heq
  rw [collection, List.toFinset_card_of_nodup hnodup, List.length_map]

/-- Predicate asserting that `C` is an exact cover of `Fin I.numElts` drawn from `I.collection`. -/
def IsExactCover (I : ExactThreeCoverInstance) (C : Finset (Finset (Fin I.numElts))) : Prop :=
  C ⊆ I.collection ∧ ∀ x : Fin I.numElts, ∃! S, S ∈ C ∧ x ∈ S

/-- Definitional unfolding of `ExactThreeCoverInstance.IsExactCover`. -/
lemma isExactCover_def (I : ExactThreeCoverInstance) (C : Finset (Finset (Fin I.numElts))) :
    I.IsExactCover C = (C ⊆ I.collection ∧ ∀ x : Fin I.numElts, ∃! S, S ∈ C ∧ x ∈ S) := rfl

@[simp, grind =] lemma isExactCover_iff {I : ExactThreeCoverInstance}
    {C : Finset (Finset (Fin I.numElts))} :
    I.IsExactCover C ↔ C ⊆ I.collection ∧ ∀ x : Fin I.numElts, ∃! S, S ∈ C ∧ x ∈ S := Iff.rfl

/-- Characterization of `IsExactCover` via pairwise disjointness and `biUnion = Finset.univ`. -/
theorem isExactCover_iff_pairwiseDisjoint_biUnion (I : ExactThreeCoverInstance)
    (C : Finset (Finset (Fin I.numElts))) :
    I.IsExactCover C ↔
      C ⊆ I.collection ∧ (C : Set (Finset (Fin I.numElts))).PairwiseDisjoint id ∧
        C.biUnion id = Finset.univ := by
  constructor
  · rintro ⟨hsub, huniq⟩
    refine ⟨hsub, ?_, ?_⟩
    · intro S₁ h₁ S₂ h₂ hne
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨_, _, hu⟩ := huniq x
      exact hne ((hu S₁ ⟨h₁, hx₁⟩).trans (hu S₂ ⟨h₂, hx₂⟩).symm)
    · ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      obtain ⟨S, ⟨hSC, hxS⟩, _⟩ := huniq x
      exact ⟨S, hSC, hxS⟩
  · rintro ⟨hsub, hdisj, huniv⟩
    refine ⟨hsub, fun x ↦ ?_⟩
    have hx : x ∈ C.biUnion id := huniv.symm ▸ Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hx with ⟨S, hSC, hxS⟩
    refine ⟨S, ⟨hSC, hxS⟩, fun S' ⟨hS'C, hxS'⟩ ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hS'C hSC hne) hxS' hxS

/-- Any exact cover of a well-formed X3C instance uses exactly `I.numElts / 3` triples. -/
theorem IsWellFormed.card_cover_mul_three {I : ExactThreeCoverInstance} (hI : I.IsWellFormed)
    {C : Finset (Finset (Fin I.numElts))} (hC : I.IsExactCover C) :
    C.card * 3 = I.numElts := by
  have hchar := (isExactCover_iff_pairwiseDisjoint_biUnion I C).mp hC
  have hcard : (C.biUnion id).card = ∑ S ∈ C, S.card :=
    Finset.card_biUnion fun S₁ h₁ S₂ h₂ hne ↦ hchar.2.1 h₁ h₂ hne
  rw [hchar.2.2, Finset.card_univ, Fintype.card_fin] at hcard
  have hsum : ∑ S ∈ C, S.card = ∑ _ ∈ C, 3 :=
    Finset.sum_congr rfl fun S hS ↦ hI.card_eq_three (hchar.1 hS)
  rw [hsum, Finset.sum_const, smul_eq_mul] at hcard
  exact hcard.symm

/-- Existence of an exact cover for `I`. -/
def HasExactCover (I : ExactThreeCoverInstance) : Prop := ∃ C, I.IsExactCover C

/-- Definitional unfolding of `ExactThreeCoverInstance.HasExactCover`. -/
lemma hasExactCover_def (I : ExactThreeCoverInstance) :
    I.HasExactCover = (∃ C, I.IsExactCover C) := rfl

@[simp, grind =] lemma hasExactCover_iff {I : ExactThreeCoverInstance} :
    I.HasExactCover ↔ ∃ C, I.IsExactCover C := Iff.rfl

end ExactThreeCoverInstance

/-! ### Section 2: X3C Languages and Concrete Non-Vacuity Witnesses -/

/-- The canonical Exact Cover by 3-Sets (X3C) decision language: well-formed instances admitting an
exact cover. -/
def exactThreeCoverLanguage : Set ExactThreeCoverInstance :=
  {I | I.IsWellFormed ∧ I.HasExactCover}

/-- Definitional unfolding of `Computability.exactThreeCoverLanguage`. -/
lemma exactThreeCoverLanguage_def :
    exactThreeCoverLanguage = {I : ExactThreeCoverInstance | I.IsWellFormed ∧ I.HasExactCover} :=
  rfl

@[simp, grind =] lemma mem_exactThreeCoverLanguage_iff {I : ExactThreeCoverInstance} :
    I ∈ exactThreeCoverLanguage ↔ I.IsWellFormed ∧ I.HasExactCover := Iff.rfl

/-- The canonical sorted X3C decision language: canonical instances admitting an exact cover. -/
def canonicalExactThreeCoverLanguage : Set ExactThreeCoverInstance :=
  {I | I.IsCanonical ∧ I.HasExactCover}

/-- Definitional unfolding of `Computability.canonicalExactThreeCoverLanguage`. -/
lemma canonicalExactThreeCoverLanguage_def :
    canonicalExactThreeCoverLanguage =
      {I : ExactThreeCoverInstance | I.IsCanonical ∧ I.HasExactCover} := rfl

@[simp, grind =] lemma mem_canonicalExactThreeCoverLanguage_iff {I : ExactThreeCoverInstance} :
    I ∈ canonicalExactThreeCoverLanguage ↔ I.IsCanonical ∧ I.HasExactCover := Iff.rfl

/-- Inclusion of `canonicalExactThreeCoverLanguage` in `exactThreeCoverLanguage`. -/
theorem canonicalExactThreeCoverLanguage_subset :
    canonicalExactThreeCoverLanguage ⊆ exactThreeCoverLanguage :=
  fun _ h ↦ ⟨h.1.1, h.2⟩

/-- Concrete positive X3C witness: universe `Fin 3` covered by `{0, 1, 2}`. -/
def yesWitnessExactThreeCover : ExactThreeCoverInstance := ⟨3, [⟨0, 1, 2⟩]⟩

/-- Concrete negative X3C witness: universe `Fin 6` with triples `{0, 1, 2}` and `{2, 3, 4}`,
leaving `5` uncovered. -/
def noWitnessExactThreeCover : ExactThreeCoverInstance := ⟨6, [⟨0, 1, 2⟩, ⟨2, 3, 4⟩]⟩

/-- `yesWitnessExactThreeCover` is canonical. -/
theorem yesWitnessExactThreeCover_isCanonical : yesWitnessExactThreeCover.IsCanonical := by
  refine ⟨⟨⟨1, rfl⟩, fun t ht ↦ ?_⟩, List.pairwise_singleton _ _⟩
  simp only [yesWitnessExactThreeCover, List.mem_singleton] at ht
  subst ht
  decide

/-- `yesWitnessExactThreeCover` belongs to `canonicalExactThreeCoverLanguage`. -/
theorem yesWitnessExactThreeCover_mem :
    yesWitnessExactThreeCover ∈ canonicalExactThreeCoverLanguage := by
  refine ⟨yesWitnessExactThreeCover_isCanonical, {(⟨0, 1, 2⟩ : ExactThreeCoverTriple).toFinset 3},
    ?_, fun x ↦ ?_⟩
  · intro S hS
    rcases Finset.mem_singleton.mp hS with rfl
    exact ExactThreeCoverInstance.mem_collection_iff.mpr ⟨⟨0, 1, 2⟩, List.mem_cons_self .., rfl⟩
  · refine ⟨_, ⟨Finset.mem_singleton_self _, ?_⟩, fun S hS ↦ Finset.mem_singleton.mp hS.1⟩
    exact ExactThreeCoverTriple.mem_toFinset_iff.mpr (by dsimp only; omega)

/-- `noWitnessExactThreeCover` is canonical. -/
theorem noWitnessExactThreeCover_isCanonical : noWitnessExactThreeCover.IsCanonical := by
  refine ⟨⟨⟨2, rfl⟩, fun t ht ↦ ?_⟩, ?_⟩
  · simp only [noWitnessExactThreeCover, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> decide
  · refine List.Pairwise.cons (fun t ht ↦ ?_) (List.pairwise_singleton _ _)
    simp only [List.mem_singleton] at ht
    subst ht
    decide

/-- `noWitnessExactThreeCover` does not belong to `exactThreeCoverLanguage`. -/
theorem noWitnessExactThreeCover_not_mem :
    noWitnessExactThreeCover ∉ exactThreeCoverLanguage := by
  rintro ⟨_, C, hsub, huniq⟩
  obtain ⟨S, ⟨hSC, h5S⟩, _⟩ := huniq ⟨5, by decide⟩
  rcases ExactThreeCoverInstance.mem_collection_iff.mp (hsub hSC) with ⟨t, ht, rfl⟩
  have h5' := ExactThreeCoverTriple.mem_toFinset_iff.mp h5S
  simp only [noWitnessExactThreeCover, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp at h5'

/-- Non-vacuity: `canonicalExactThreeCoverLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_canonicalExactThreeCoverLanguage :
    ∃ I₁ I₂ : ExactThreeCoverInstance,
      I₁ ∈ canonicalExactThreeCoverLanguage ∧ I₂ ∉ canonicalExactThreeCoverLanguage :=
  ⟨yesWitnessExactThreeCover, noWitnessExactThreeCover, yesWitnessExactThreeCover_mem,
    fun h ↦ noWitnessExactThreeCover_not_mem (canonicalExactThreeCoverLanguage_subset h)⟩

/-- Non-vacuity: `exactThreeCoverLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_exactThreeCoverLanguage :
    ∃ I₁ I₂ : ExactThreeCoverInstance,
      I₁ ∈ exactThreeCoverLanguage ∧ I₂ ∉ exactThreeCoverLanguage :=
  ⟨yesWitnessExactThreeCover, noWitnessExactThreeCover,
    canonicalExactThreeCoverLanguage_subset yesWitnessExactThreeCover_mem,
    noWitnessExactThreeCover_not_mem⟩

/-! ### Section 3: Prefix-Free Unary Encoding and Polynomial-Time Token Extraction -/

/-- Canonical prefix-free bit-string encoding of `I : ExactThreeCoverInstance`: `numElts` in
unary (`1^k 0`) followed by three unary coordinate tokens per triple. -/
def encodeExactThreeCover (I : ExactThreeCoverInstance) : List Bool :=
  encodeUnaryNat I.numElts ++ I.triples.flatMap fun t ↦
    encodeUnaryNat t.a₁ ++ encodeUnaryNat t.a₂ ++ encodeUnaryNat t.a₃

/-- Definitional unfolding of `Computability.encodeExactThreeCover`. -/
lemma encodeExactThreeCover_def (I : ExactThreeCoverInstance) :
    encodeExactThreeCover I = encodeUnaryNat I.numElts ++ I.triples.flatMap fun t ↦
      encodeUnaryNat t.a₁ ++ encodeUnaryNat t.a₂ ++ encodeUnaryNat t.a₃ := rfl

/-- The universe size `I.numElts` is bounded by the bit-length of `encodeExactThreeCover I`. -/
theorem le_length_encodeExactThreeCover (I : ExactThreeCoverInstance) :
    I.numElts ≤ (encodeExactThreeCover I).length := by
  simp only [encodeExactThreeCover, List.length_append, length_encodeUnaryNat]; omega

private def exactThreeCoverTokens (I : ExactThreeCoverInstance) : List ℕ :=
  I.numElts :: I.triples.flatMap fun t ↦ [t.a₁, t.a₂, t.a₃]

private lemma encodeExactThreeCover_eq_flatMap_tokens (I : ExactThreeCoverInstance) :
    encodeExactThreeCover I = (exactThreeCoverTokens I).flatMap encodeUnaryNat := by
  rw [encodeExactThreeCover_def, exactThreeCoverTokens, List.flatMap_cons, List.flatMap_assoc]
  congr 1
  exact List.flatMap_congr fun _ _ ↦ by simp [List.append_assoc]

private lemma filterMap_false_flatMap_encodeUnaryNat' (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ts.length := by
  induction ts with
  | nil => simp [unaryUnit_zero]
  | cons k ts ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [List.flatMap_cons, List.filterMap_append, encodeUnaryNat_def, List.filterMap_append, hrep,
      ih, List.length_cons, unaryUnit_succ]; rfl

private lemma filterMap_false_encodeExactThreeCover (I : ExactThreeCoverInstance) :
    (encodeExactThreeCover I).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit (1 + 3 * I.triples.length) := by
  rw [encodeExactThreeCover_eq_flatMap_tokens, filterMap_false_flatMap_encodeUnaryNat']
  congr 1
  simp [exactThreeCoverTokens, List.length_flatMap, List.map_const', List.sum_replicate,
    Nat.add_comm, Nat.mul_comm]

/-- The bit-length of `encodeExactThreeCover I` is at least `1 + 3 * I.triples.length`. -/
theorem one_add_three_mul_triples_le_length_encodeExactThreeCover (I : ExactThreeCoverInstance) :
    1 + 3 * I.triples.length ≤ (encodeExactThreeCover I).length := by
  have h := congrArg List.length (filterMap_false_encodeExactThreeCover I)
  rw [length_unaryUnit] at h
  exact h ▸ List.length_filterMap_le _ _

/-- The number of triples `I.triples.length` is bounded by `(encodeExactThreeCover I).length`. -/
theorem triples_length_le_length_encodeExactThreeCover (I : ExactThreeCoverInstance) :
    I.triples.length ≤ (encodeExactThreeCover I).length := by
  have h := one_add_three_mul_triples_le_length_encodeExactThreeCover I
  omega

private lemma flatMap_three_getD (ts : List ExactThreeCoverTriple) (j : ℕ) :
    (ts.flatMap fun t ↦ [t.a₁, t.a₂, t.a₃]).getD (3 * j) 0 =
      (ts[j]?.map fun t ↦ t.a₁).getD 0 ∧
    (ts.flatMap fun t ↦ [t.a₁, t.a₂, t.a₃]).getD (3 * j + 1) 0 =
      (ts[j]?.map fun t ↦ t.a₂).getD 0 ∧
    (ts.flatMap fun t ↦ [t.a₁, t.a₂, t.a₃]).getD (3 * j + 2) 0 =
      (ts[j]?.map fun t ↦ t.a₃).getD 0 := by
  induction ts generalizing j with
  | nil => simp
  | cons t ts ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ]
      rw [show 3 * (j + 1) = 3 * j + 3 by omega,
        show 3 * j + 3 + 1 = 3 * j + 1 + 3 by omega,
        show 3 * j + 3 + 2 = 3 * j + 2 + 3 by omega]
      exact ih j

private lemma nthUnaryToken_encodeExactThreeCover (I : ExactThreeCoverInstance) (r : ℕ) :
    nthUnaryToken (encodeExactThreeCover I) r = (exactThreeCoverTokens I).getD r 0 := by
  rw [encodeExactThreeCover_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]

/-- `encodeExactThreeCover` is injective on `ExactThreeCoverInstance`. -/
theorem encodeExactThreeCover_injective : Function.Injective encodeExactThreeCover := by
  intro ⟨n₁, ts₁⟩ ⟨n₂, ts₂⟩ heq
  have hn : n₁ = n₂ := by
    simpa [nthUnaryToken_encodeExactThreeCover, exactThreeCoverTokens] using
      congrArg (fun s ↦ nthUnaryToken s 0) heq
  subst hn
  congr 1
  have hlen : ts₁.length = ts₂.length := by
    have h := congrArg (fun s ↦ (s.filterMap fun b ↦ if b then none else some ()).length) heq
    rw [filterMap_false_encodeExactThreeCover, filterMap_false_encodeExactThreeCover,
      length_unaryUnit, length_unaryUnit] at h
    dsimp only at h
    omega
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
  have htok (r : ℕ) : nthUnaryToken (encodeExactThreeCover ⟨n₁, ts₁⟩) (3 * j + (r + 1)) =
      nthUnaryToken (encodeExactThreeCover ⟨n₁, ts₂⟩) (3 * j + (r + 1)) :=
    congrArg (fun s ↦ nthUnaryToken s (3 * j + (r + 1))) heq
  have h0 := htok 0
  have h1 := htok 1
  have h2 := htok 2
  simp only [nthUnaryToken_encodeExactThreeCover, exactThreeCoverTokens,
    show ∀ k, 3 * j + (k + 1) = (3 * j + k) + 1 by intro k; omega,
    List.getD_cons_succ, (flatMap_three_getD ts₁ j).1, (flatMap_three_getD ts₂ j).1,
    (flatMap_three_getD ts₁ j).2.1, (flatMap_three_getD ts₂ j).2.1,
    (flatMap_three_getD ts₁ j).2.2, (flatMap_three_getD ts₂ j).2.2,
    List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂, Option.map_some,
    Option.getD_some] at h0 h1 h2
  exact ExactThreeCoverTriple.ext h0 h1 h2

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Viewing `encodeExactThreeCover I` directly as a bit-string is computable in poly time. -/
theorem exactThreeCover_encode_id :
    ComputableInPolyTime encodeExactThreeCover (id : List Bool → List Bool) encodeExactThreeCover :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `I.numElts` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numElts_exactThreeCover :
    ComputableInPolyTime encodeExactThreeCover unaryUnit (fun I ↦ I.numElts) :=
  ((exactThreeCover_encode_id.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq
    fun I ↦ nthUnaryToken_encodeExactThreeCover I 0

/-- Extracting `I.triples.length` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numTriples_exactThreeCover :
    ComputableInPolyTime encodeExactThreeCover unaryUnit (fun I ↦ I.triples.length) := by
  have htok : ComputableInPolyTime encodeExactThreeCover unaryUnit
      (fun I ↦ 1 + 3 * I.triples.length) :=
    (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode
      fun I ↦ (filterMap_false_encodeExactThreeCover I).symm
  exact (pdiv (psub htok (pconst 1)) (pconst 3)).of_eq fun _ ↦ by omega

private lemma computableInPolyTime_tripleToken (off : ℕ) :
    ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken (encodeExactThreeCover p.1) (3 * p.2 + off)) :=
  ((pfst.comp exactThreeCover_encode_id).prodMk
    (padd (pmul (pconst 3) psnd) (pconst off))).comp computableInPolyTime_nthUnaryToken

/-- First coordinate of triple `j` in `I` (`0` if `j` is out of bounds). -/
def tripleA1 (I : ExactThreeCoverInstance) (j : ℕ) : ℕ :=
  (I.triples[j]?.map fun t ↦ t.a₁).getD 0

/-- Second coordinate of triple `j` in `I` (`0` if `j` is out of bounds). -/
def tripleA2 (I : ExactThreeCoverInstance) (j : ℕ) : ℕ :=
  (I.triples[j]?.map fun t ↦ t.a₂).getD 0

/-- Third coordinate of triple `j` in `I` (`0` if `j` is out of bounds). -/
def tripleA3 (I : ExactThreeCoverInstance) (j : ℕ) : ℕ :=
  (I.triples[j]?.map fun t ↦ t.a₃).getD 0

/-- Definitional unfolding of `Computability.tripleA1`. -/
lemma tripleA1_def (I : ExactThreeCoverInstance) (j : ℕ) :
    tripleA1 I j = (I.triples[j]?.map fun t ↦ t.a₁).getD 0 := rfl

/-- Definitional unfolding of `Computability.tripleA2`. -/
lemma tripleA2_def (I : ExactThreeCoverInstance) (j : ℕ) :
    tripleA2 I j = (I.triples[j]?.map fun t ↦ t.a₂).getD 0 := rfl

/-- Definitional unfolding of `Computability.tripleA3`. -/
lemma tripleA3_def (I : ExactThreeCoverInstance) (j : ℕ) :
    tripleA3 I j = (I.triples[j]?.map fun t ↦ t.a₃).getD 0 := rfl

@[simp, grind =] lemma tripleA1_of_lt {I : ExactThreeCoverInstance} {j : ℕ}
    (hj : j < I.triples.length) : tripleA1 I j = (I.triples[j]'hj).a₁ := by
  simp [tripleA1, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma tripleA2_of_lt {I : ExactThreeCoverInstance} {j : ℕ}
    (hj : j < I.triples.length) : tripleA2 I j = (I.triples[j]'hj).a₂ := by
  simp [tripleA2, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma tripleA3_of_lt {I : ExactThreeCoverInstance} {j : ℕ}
    (hj : j < I.triples.length) : tripleA3 I j = (I.triples[j]'hj).a₃ := by
  simp [tripleA3, List.getElem?_eq_getElem hj]

/-- Extracting `tripleA1` is computable in polynomial time. -/
theorem computableInPolyTime_tripleA1 :
    ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p ↦ tripleA1 p.1 p.2) :=
  (computableInPolyTime_tripleToken 1).of_eq fun ⟨I, j⟩ ↦ by
    rw [nthUnaryToken_encodeExactThreeCover, exactThreeCoverTokens,
      show 3 * j + 1 = (3 * j) + 1 by omega, List.getD_cons_succ,
      (flatMap_three_getD I.triples j).1, tripleA1_def]

/-- Extracting `tripleA2` is computable in polynomial time. -/
theorem computableInPolyTime_tripleA2 :
    ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p ↦ tripleA2 p.1 p.2) :=
  (computableInPolyTime_tripleToken 2).of_eq fun ⟨I, j⟩ ↦ by
    rw [nthUnaryToken_encodeExactThreeCover, exactThreeCoverTokens,
      show 3 * j + 2 = (3 * j + 1) + 1 by omega, List.getD_cons_succ,
      (flatMap_three_getD I.triples j).2.1, tripleA2_def]

/-- Extracting `tripleA3` is computable in polynomial time. -/
theorem computableInPolyTime_tripleA3 :
    ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p ↦ tripleA3 p.1 p.2) :=
  (computableInPolyTime_tripleToken 3).of_eq fun ⟨I, j⟩ ↦ by
    rw [nthUnaryToken_encodeExactThreeCover, exactThreeCoverTokens,
      show 3 * j + 3 = (3 * j + 2) + 1 by omega, List.getD_cons_succ,
      (flatMap_three_getD I.triples j).2.2, tripleA3_def]

/-! ### Section 4: Polynomial-Time Decisions and $\mathrm{NP}$ Membership -/

/-- Deciding `I.IsWellFormed` is computable in polynomial time. -/
theorem computableInPolyTime_isWellFormed_exactThreeCover :
    ComputableInPolyTime encodeExactThreeCover encodeBool (fun I ↦ decide I.IsWellFormed) := by
  have hdiv := peq (pmod computableInPolyTime_numElts_exactThreeCover (pconst 3)) (pconst 0)
  have hn : ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p : ExactThreeCoverInstance × ℕ ↦ p.1.numElts) :=
    pfst.comp computableInPolyTime_numElts_exactThreeCover
  have hwf := ((plt computableInPolyTime_tripleA1 computableInPolyTime_tripleA2).and
    (plt computableInPolyTime_tripleA2 computableInPolyTime_tripleA3)).and
    (plt computableInPolyTime_tripleA3 hn)
  have hall := computableInPolyTime_numTriples_exactThreeCover.forall_lt hwf
  refine (hdiv.and hall).of_eq fun I ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    ExactThreeCoverInstance.isWellFormed_iff, Nat.dvd_iff_mod_eq_zero, and_assoc]
  constructor
  · rintro ⟨hmod, hall⟩
    refine ⟨hmod, fun t ht ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have h := hall j hj
    simpa [hj, and_assoc] using h
  · rintro ⟨hmod, hwf⟩
    refine ⟨hmod, fun j hj ↦ ?_⟩
    have h := hwf (I.triples[j]'hj) (List.getElem_mem hj)
    simpa [hj, and_assoc] using h

private lemma pairwise_iff_adjacent_of_trans {α : Type*} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) (L : List α) :
    L.Pairwise R ↔
      ∀ j : ℕ, (hj : j + 1 < L.length) → R (L[j]'(by omega)) (L[j + 1]'hj) := by
  constructor
  · intro hp j hj
    exact List.pairwise_iff_getElem.mp hp j (j + 1) (by omega) hj (Nat.lt_succ_self j)
  · induction L with
    | nil => intro _; exact List.Pairwise.nil
    | cons a xs ih =>
      intro hadj
      have hxs : xs.Pairwise R := ih fun j hj ↦ by
        have hstep := hadj (j + 1) (by simp only [List.length_cons]; omega)
        simpa only [List.getElem_cons_succ] using hstep
      refine List.Pairwise.cons (fun b hb ↦ ?_) hxs
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      have hstep : ∀ m : ℕ, (hm : m < xs.length) → R a (xs[m]'hm) := by
        intro m
        induction m with
        | zero =>
          intro hm0
          have h0 := hadj 0 (by simp only [List.length_cons]; omega)
          simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using h0
        | succ m ihm =>
          intro hms
          have hm1 := hadj (m + 1) (by simp only [List.length_cons]; omega)
          simp only [List.getElem_cons_succ] at hm1
          exact htrans a (xs[m]'(by omega)) (xs[m + 1]'hms) (ihm (by omega)) hm1
      exact hstep k hk

/-- Deciding `I.IsCanonical` is computable in polynomial time. -/
theorem computableInPolyTime_isCanonical_exactThreeCover :
    ComputableInPolyTime encodeExactThreeCover encodeBool (fun I ↦ decide I.IsCanonical) := by
  let encP := encodeProdList encodeExactThreeCover unaryUnit
  have h1 : ComputableInPolyTime encP unaryUnit
      (fun p : ExactThreeCoverInstance × ℕ ↦ tripleA1 p.1 p.2) := computableInPolyTime_tripleA1
  have h2 : ComputableInPolyTime encP unaryUnit
      (fun p : ExactThreeCoverInstance × ℕ ↦ tripleA2 p.1 p.2) := computableInPolyTime_tripleA2
  have h3 : ComputableInPolyTime encP unaryUnit
      (fun p : ExactThreeCoverInstance × ℕ ↦ tripleA3 p.1 p.2) := computableInPolyTime_tripleA3
  have hp1 : ComputableInPolyTime encP encP
      (fun p : ExactThreeCoverInstance × ℕ ↦ (p.1, p.2 + 1)) :=
    pfst.prodMk (padd psnd (pconst 1))
  have h1' := hp1.comp computableInPolyTime_tripleA1
  have h2' := hp1.comp computableInPolyTime_tripleA2
  have h3' := hp1.comp computableInPolyTime_tripleA3
  have hlt := (plt h1 h1').or ((peq h1 h1').and ((plt h2 h2').or ((peq h2 h2').and (plt h3 h3'))))
  have hbound := psub computableInPolyTime_numTriples_exactThreeCover (pconst 1)
  have hpair := hbound.forall_lt hlt
  refine (computableInPolyTime_isWellFormed_exactThreeCover.and hpair).of_eq fun I ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Function.comp_apply, ExactThreeCoverInstance.isCanonical_iff]
  rw [pairwise_iff_adjacent_of_trans (fun a b c ↦ @ExactThreeCoverTriple.lt_trans a b c)]
  constructor
  · rintro ⟨hwf, hadj⟩
    refine ⟨hwf, fun j hj ↦ ?_⟩
    have hj1 : j < I.triples.length := by omega
    have h := hadj j (by omega)
    simpa only [tripleA1_of_lt hj1, tripleA2_of_lt hj1, tripleA3_of_lt hj1,
      tripleA1_of_lt hj, tripleA2_of_lt hj, tripleA3_of_lt hj,
      ExactThreeCoverTriple.lt_iff] using h
  · rintro ⟨hwf, hadj⟩
    refine ⟨hwf, fun j hj ↦ ?_⟩
    have hj1 : j < I.triples.length := by omega
    have hj2 : j + 1 < I.triples.length := by omega
    have h := hadj j hj2
    simpa only [tripleA1_of_lt hj1, tripleA2_of_lt hj1, tripleA3_of_lt hj1,
      tripleA1_of_lt hj2, tripleA2_of_lt hj2, tripleA3_of_lt hj2,
      ExactThreeCoverTriple.lt_iff] using h

private lemma filter_range_length_eq_one_iff {N : ℕ} (p : ℕ → Bool) :
    ((List.range N).filter p).length = 1 ↔ ∃! j : Fin N, p j.val = true := by
  have hnodup : ((List.range N).filter p).Nodup := List.nodup_range.filter p
  constructor
  · intro hlen
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hlen
    have hmem : j ∈ (List.range N).filter p := by rw [hj]; exact List.mem_singleton_self j
    rcases List.mem_filter.mp hmem with ⟨hjN, hjp⟩
    refine ⟨⟨j, List.mem_range.mp hjN⟩, hjp, fun k hk ↦ Fin.ext ?_⟩
    have hkmem : k.val ∈ (List.range N).filter p :=
        List.mem_filter.mpr ⟨List.mem_range.mpr k.isLt, hk⟩
    rw [hj] at hkmem
    exact List.mem_singleton.mp hkmem
  · rintro ⟨j, hj, huniq⟩
    have hset : ((List.range N).filter p).toFinset = {j.val} := by
      ext k
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hkN, hkp⟩ ↦ congrArg Fin.val (huniq ⟨k, hkN⟩ hkp), fun hkj ↦ hkj ▸ ⟨j.isLt, hj⟩⟩
    rw [← List.toFinset_card_of_nodup hnodup, hset, Finset.card_singleton]

/-- `exactThreeCoverLanguage` belongs to `InNP encodeExactThreeCover`. -/
theorem exactThreeCoverLanguage_inNP : InNP encodeExactThreeCover exactThreeCoverLanguage := by
  let enc := encodeProdList encodeExactThreeCover (id : List Bool → List Bool)
  let encX := encodeProdList enc unaryUnit
  let encJ := encodeProdList encX unaryUnit
  have hI : ComputableInPolyTime encX encodeExactThreeCover
      (fun q : (ExactThreeCoverInstance × List Bool) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hIJ : ComputableInPolyTime encJ (encodeProdList encodeExactThreeCover unaryUnit)
      (fun r : ((ExactThreeCoverInstance × List Bool) × ℕ) × ℕ ↦ (r.1.1.1, r.2)) :=
    (pfst.comp (pfst.comp pfst)).prodMk psnd
  have hwJ : ComputableInPolyTime encJ (id : List Bool → List Bool)
      (fun r : ((ExactThreeCoverInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hxJ : ComputableInPolyTime encJ unaryUnit
      (fun r : ((ExactThreeCoverInstance × List Bool) × ℕ) × ℕ ↦ r.1.2) :=
    pfst.comp psnd
  have ha1 := hIJ.comp computableInPolyTime_tripleA1
  have ha2 := hIJ.comp computableInPolyTime_tripleA2
  have ha3 := hIJ.comp computableInPolyTime_tripleA3
  have hhit := ((peq ha1 hxJ).or (peq ha2 hxJ)).or (peq ha3 hxJ)
  have hsel := (pgetD hwJ psnd).and hhit
  have hcnt := (hI.comp computableInPolyTime_numTriples_exactThreeCover).count_lt hsel
  have hcov := (pfst.comp computableInPolyTime_numElts_exactThreeCover).forall_lt
    (peq hcnt (pconst 1))
  have hV := (pfst.comp computableInPolyTime_isWellFormed_exactThreeCover).and hcov
  refine inNP_iff.mpr ⟨Polynomial.X, _, hV, fun I ↦ ?_⟩
  simp only [mem_exactThreeCoverLanguage_iff, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨hwf, C, hsub, huniq⟩
    classical
    let chooseIdx : ∀ S ∈ C, Fin I.triples.length := fun S hS ↦
      let hmem := ExactThreeCoverInstance.mem_collection_iff.mp (hsub hS)
      let t := Classical.choose hmem
      have ht : t ∈ I.triples ∧ t.toFinset I.numElts = S := Classical.choose_spec hmem
      let hget := List.getElem_of_mem ht.1
      ⟨Classical.choose hget, (Classical.choose_spec hget).1⟩
    have hchoose_spec : ∀ (S : Finset (Fin I.numElts)) (hS : S ∈ C),
        (I.triples[(chooseIdx S hS).val]'(chooseIdx S hS).isLt).toFinset I.numElts = S := by
      intro S hS
      dsimp only [chooseIdx]
      generalize_proofs hmem hget
      have ht := Classical.choose_spec hmem
      have hj := (Classical.choose_spec hget).2
      rw [hj]
      exact ht.2
    let w : List Bool := (List.finRange I.triples.length).map
      fun j ↦ decide (∃ (S : Finset (Fin I.numElts)) (hS : S ∈ C), chooseIdx S hS = j)
    refine ⟨w, ?_, hwf, fun x hx ↦ ?_⟩
    · simp only [w, List.length_map, List.length_finRange]
      exact triples_length_le_length_encodeExactThreeCover I
    · rw [filter_range_length_eq_one_iff]
      obtain ⟨S₀, ⟨hS₀C, hxS₀⟩, hS₀uniq⟩ := huniq ⟨x, hx⟩
      have hw_get : ∀ j : Fin I.triples.length, w.getD j.val false = true ↔
          ∃ (S : Finset (Fin I.numElts)) (hS : S ∈ C), chooseIdx S hS = j := by
        intro j
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w])]
        simp [w]
      refine ⟨chooseIdx S₀ hS₀C, ?_, fun j hj ↦ ?_⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, hw_get,
          tripleA1_of_lt (chooseIdx S₀ hS₀C).isLt, tripleA2_of_lt (chooseIdx S₀ hS₀C).isLt,
          tripleA3_of_lt (chooseIdx S₀ hS₀C).isLt]
        refine ⟨⟨S₀, hS₀C, rfl⟩, ?_⟩
        have hmemS₀ : (⟨x, hx⟩ : Fin I.numElts) ∈
            (I.triples[(chooseIdx S₀ hS₀C).val]'(chooseIdx S₀ hS₀C).isLt).toFinset I.numElts := by
          rw [hchoose_spec S₀ hS₀C]; exact hxS₀
        rw [ExactThreeCoverTriple.mem_toFinset_iff] at hmemS₀
        rcases hmemS₀ with h | h | h
        · exact Or.inl (Or.inl h.symm)
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr h.symm
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, hw_get,
          tripleA1_of_lt j.isLt, tripleA2_of_lt j.isLt, tripleA3_of_lt j.isLt] at hj
        rcases hj with ⟨⟨S, hSC, rfl⟩, hxhit⟩
        have hxS : (⟨x, hx⟩ : Fin I.numElts) ∈ S := by
          rw [← hchoose_spec S hSC, ExactThreeCoverTriple.mem_toFinset_iff]
          rcases hxhit with (h | h) | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr h.symm)
        obtain rfl := hS₀uniq S ⟨hSC, hxS⟩
        rfl
  · rintro ⟨w, _, hwf, hcov⟩
    refine ⟨hwf, ?_⟩
    let J : Finset (Fin I.triples.length) :=
      Finset.univ.filter fun j ↦ w.getD j.val false = true
    let C : Finset (Finset (Fin I.numElts)) :=
      J.image fun j ↦ (I.triples[j.val]'j.isLt).toFinset I.numElts
    refine ⟨C, fun S hS ↦ ?_, fun x ↦ ?_⟩
    · rcases Finset.mem_image.mp hS with ⟨j, _, rfl⟩
      exact ExactThreeCoverInstance.mem_collection_iff.mpr
        ⟨I.triples[j.val]'j.isLt, List.getElem_mem j.isLt, rfl⟩
    · have hx := hcov x.val x.isLt
      rw [filter_range_length_eq_one_iff] at hx
      obtain ⟨j₀, hj₀, hj₀uniq⟩ := hx
      have hj₀' : w.getD j₀.val false = true ∧
          x ∈ (I.triples[j₀.val]'j₀.isLt).toFinset I.numElts := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, tripleA1_of_lt j₀.isLt,
          tripleA2_of_lt j₀.isLt, tripleA3_of_lt j₀.isLt, ExactThreeCoverTriple.mem_toFinset_iff]
          at hj₀ ⊢
        rcases hj₀ with ⟨hw0, (h1 | h2) | h3⟩
        · exact ⟨hw0, Or.inl h1.symm⟩
        · exact ⟨hw0, Or.inr (Or.inl h2.symm)⟩
        · exact ⟨hw0, Or.inr (Or.inr h3.symm)⟩
      refine ⟨(I.triples[j₀.val]'j₀.isLt).toFinset I.numElts, ⟨?_, hj₀'.2⟩, fun S ⟨hSC, hxS⟩ ↦ ?_⟩
      · exact Finset.mem_image.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀'.1⟩, rfl⟩
      · rcases Finset.mem_image.mp hSC with ⟨j, hjJ, rfl⟩
        have hjw : w.getD j.val false = true := (Finset.mem_filter.mp hjJ).2
        have hjcond : (w.getD j.val false && (decide (tripleA1 I j.val = x.val) ||
            decide (tripleA2 I j.val = x.val) || decide (tripleA3 I j.val = x.val))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, tripleA1_of_lt j.isLt,
            tripleA2_of_lt j.isLt, tripleA3_of_lt j.isLt]
          rw [ExactThreeCoverTriple.mem_toFinset_iff] at hxS
          rcases hxS with h1 | h2 | h3
          · exact ⟨hjw, Or.inl (Or.inl h1.symm)⟩
          · exact ⟨hjw, Or.inl (Or.inr h2.symm)⟩
          · exact ⟨hjw, Or.inr h3.symm⟩
        obtain rfl := hj₀uniq j hjcond
        rfl

/-- `canonicalExactThreeCoverLanguage` belongs to `InNP encodeExactThreeCover`. -/
theorem canonicalExactThreeCoverLanguage_inNP :
    InNP encodeExactThreeCover canonicalExactThreeCoverLanguage := by
  have hP : InP encodeExactThreeCover {I : ExactThreeCoverInstance | I.IsCanonical} := by
    have hdec := InP.of_bool_computableInPolyTime _ computableInPolyTime_isCanonical_exactThreeCover
    convert hdec using 1
    ext I
    simp
  have hinter := exactThreeCoverLanguage_inNP.inter_inP hP
  convert hinter using 1
  ext I
  simp [Set.mem_inter_iff, ExactThreeCoverInstance.isCanonical_iff]
  tauto

end Computability
