/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TightSeparations
public import Mathlib.Combinatorics.Hypergraph.Basic

import Mathlib.Order.Preorder.Finite

/-!
# Set Separations, Cardinal Submodularity, Separation Universes, and Maximal Elements

Under standard Lean axioms, this module develops the foundational lattice-theoretic and
cardinal-counting infrastructure for abstract set separations of an arbitrary ground type `V`,
following Diestel, Hundertmark, and Lemanczyk (*Combinatorica* 39 (2019), 37--75)
and Elbracht, Kneip, and Teegen (*Advances in Combinatorics* 2020:9).

## Main definitions

* `PaperLib.SetSeparation.IsSetSeparation`: covering pairs `(A, B)` of subsets of `V`.
* `PaperLib.SetSeparation.IsSmall`, `PaperLib.SetSeparation.IsCoSmall`: small and co-small oriented
  pairs in the separation partial order `SimpleGraph.TSepLe`.
* `PaperLib.SetSeparation.IsUniverse`, `PaperLib.SetSeparation.fullUniverse`,
  `PaperLib.SimpleGraph.sepUniverse`, `PaperLib.Hypergraph.IsSeparation`,
  `PaperLib.Hypergraph.vertexSepUniverse`, `PaperLib.Hypergraph.sepUniverse`: universes of set
  separations and canonical instances for arbitrary sets, simple graphs, and undirected hypergraphs.
* `PaperLib.SetSeparation.IsMaximalSep`: maximal elements under `SimpleGraph.TSepLe`.

## Main results

* `PaperLib.SetSeparation.isSetSeparation_def`, `PaperLib.SetSeparation.isSetSeparation_iff`,
  `PaperLib.SetSeparation.IsSetSeparation.symm`,
  `PaperLib.SetSeparation.IsSetSeparation.mem_or_mem`,
  `PaperLib.SetSeparation.IsSetSeparation.sepSup`,
  `PaperLib.SetSeparation.IsSetSeparation.sepInf`: basic API and closure under orientation reversal
  and corner operations `SimpleGraph.sepSup` and `SimpleGraph.sepInf`.
* `PaperLib.SetSeparation.isSmall_iff`, `PaperLib.SetSeparation.isCoSmall_iff`,
  `PaperLib.SetSeparation.isSmall_iff_sdiff_eq_empty`,
  `PaperLib.SetSeparation.isCoSmall_iff_sdiff_eq_empty`,
  `PaperLib.SetSeparation.not_isSmall_iff_sdiff_nonempty`,
  `PaperLib.SetSeparation.not_isCoSmall_iff_sdiff_nonempty`,
  `PaperLib.SetSeparation.IsSetSeparation.isSmall_iff_snd_eq_univ`,
  `PaperLib.SetSeparation.IsSetSeparation.isCoSmall_iff_fst_eq_univ`: characterizations of small and
  co-small oriented pairs.
* `PaperLib.SetSeparation.IsSetSeparation.encard_sepSup_add_encard_sepInf`,
  `PaperLib.SetSeparation.finite_sepSup_inter`, `PaperLib.SetSeparation.finite_sepInf_inter`,
  `PaperLib.SetSeparation.IsSetSeparation.ncard_sepSup_add_ncard_sepInf`,
  `PaperLib.SetSeparation.ncard_sepSup_inter_add_four`,
  `PaperLib.SetSeparation.ncard_sepInf_inter_add_four`,
  `PaperLib.SetSeparation.exists_encard_sepSup_add_sepInf_ne_of_not_isSetSeparation`: exact `ℕ∞` and
  `ℕ` separator submodularity and four-set cross-counting identities on arbitrary ground types.
* `PaperLib.SetSeparation.isUniverse_fullUniverse`, `PaperLib.SimpleGraph.isUniverse_sepUniverse`,
  `PaperLib.Hypergraph.isUniverse_vertexSepUniverse`, `PaperLib.Hypergraph.isUniverse_sepUniverse`,
  `PaperLib.Hypergraph.isUniverse_sepUniverse_iff`: universe closure for arbitrary sets, simple
  graphs, and undirected hypergraphs.
* `PaperLib.SetSeparation.exists_isMaximalSep_tsepLe`,
  `PaperLib.SetSeparation.not_exists_isMaximalSep_nat_chain`: existence of `TSepLe`-maximal
  elements on finite ground types and sharpness on infinite ground types.

## References

* R. Diestel, F. Hundertmark, and S. Lemanczyk, *Profiles of separations: in graphs, matroids, and
  beyond*, Combinatorica 39 (2019), 37--75, doi:10.1007/s00493-017-3595-y.
* C. Elbracht, J. Kneip, and M. Teegen, *Trees of tangles in abstract separation systems*,
  Advances in Combinatorics 2020:9 (2020).
* Christian Elbracht, Jay Lilian Kneip, Maximilian Teegen, *Tangles are Decided by Weighted
  Vertex Sets*, arXiv:1811.06821 (2018) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SetSeparation

section BasicAndSubmodularity

variable {V : Type*}

/-- An ordered pair of subsets `(A, B)` of `V` is a *set separation* of `V` if `A ∪ B = Set.univ`.
-/
def IsSetSeparation (A B : Set V) : Prop :=
  A ∪ B = Set.univ

/-- Definitional unfolding of `PaperLib.SetSeparation.IsSetSeparation`. -/
lemma isSetSeparation_def (A B : Set V) :
    IsSetSeparation A B ↔ A ∪ B = Set.univ := Iff.rfl

@[simp, grind =]
lemma isSetSeparation_iff {A B : Set V} :
    IsSetSeparation A B ↔ A ∪ B = Set.univ := Iff.rfl

/-- Symmetry of set separations under swapping the two sides. -/
theorem IsSetSeparation.symm {A B : Set V} (h : IsSetSeparation A B) :
    IsSetSeparation B A :=
  isSetSeparation_iff.mpr (Set.union_comm A B ▸ isSetSeparation_iff.mp h)

/-- Every element of `V` belongs to at least one side of a set separation `(A, B)`. -/
theorem IsSetSeparation.mem_or_mem {A B : Set V} (h : IsSetSeparation A B) (v : V) :
    v ∈ A ∨ v ∈ B :=
  Set.mem_union _ _ _ |>.mp ((isSetSeparation_iff.mp h).symm ▸ Set.mem_univ v)

/-- Closure of set separations under the upper corner `SimpleGraph.sepSup`. -/
theorem IsSetSeparation.sepSup {A B C D : Set V}
    (hAB : IsSetSeparation A B) (hCD : IsSetSeparation C D) :
    IsSetSeparation (SimpleGraph.sepSup (A, B) (C, D)).1
      (SimpleGraph.sepSup (A, B) (C, D)).2 := by
  rw [isSetSeparation_iff, SimpleGraph.sepSup_fst, SimpleGraph.sepSup_snd]
  ext v
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true]
  rcases hAB.mem_or_mem v with hvA | hvB
  · exact .inl (.inl hvA)
  · rcases hCD.mem_or_mem v with hvC | hvD
    · exact .inl (.inr hvC)
    · exact .inr ⟨hvB, hvD⟩

/-- Closure of set separations under the lower corner `SimpleGraph.sepInf`. -/
theorem IsSetSeparation.sepInf {A B C D : Set V}
    (hAB : IsSetSeparation A B) (hCD : IsSetSeparation C D) :
    IsSetSeparation (SimpleGraph.sepInf (A, B) (C, D)).1
      (SimpleGraph.sepInf (A, B) (C, D)).2 :=
  (hAB.symm.sepSup hCD.symm).symm

/-- An oriented pair `s = (A, B)` is *small* (following Diestel--Hundertmark--Lemanczyk) if
`s ≤ s.swap` in `SimpleGraph.TSepLe`, equivalently `A ⊆ B`. -/
def IsSmall (s : Set V × Set V) : Prop :=
  SimpleGraph.TSepLe s s.swap

/-- Definitional unfolding of `PaperLib.SetSeparation.IsSmall`. -/
lemma isSmall_def (s : Set V × Set V) :
    IsSmall s ↔ SimpleGraph.TSepLe s s.swap := Iff.rfl

@[simp, grind =]
lemma isSmall_iff {s : Set V × Set V} :
    IsSmall s ↔ s.1 ⊆ s.2 := by
  rw [isSmall_def, SimpleGraph.tsepLe_iff, Prod.fst_swap, Prod.snd_swap, and_self]

/-- An oriented pair `s` is small if and only if its strict left side `s.1 \ s.2` is empty. -/
theorem isSmall_iff_sdiff_eq_empty {s : Set V × Set V} :
    IsSmall s ↔ s.1 \ s.2 = ∅ := by
  rw [isSmall_iff, Set.sdiff_eq_empty]

/-- An oriented pair `s` is not small if and only if its strict left side `s.1 \ s.2` is nonempty.
-/
theorem not_isSmall_iff_sdiff_nonempty {s : Set V × Set V} :
    ¬ IsSmall s ↔ (s.1 \ s.2).Nonempty := by
  rw [isSmall_iff_sdiff_eq_empty, ← Set.ne_empty_iff_nonempty]

/-- A set separation `(A, B)` is small if and only if its right side equals `Set.univ`. -/
theorem IsSetSeparation.isSmall_iff_snd_eq_univ {A B : Set V} (h : IsSetSeparation A B) :
    IsSmall (A, B) ↔ B = Set.univ := by
  rw [isSmall_iff]
  dsimp only
  refine ⟨fun hAB ↦ ?_, fun hB ↦ hB ▸ Set.subset_univ A⟩
  rw [← Set.union_eq_self_of_subset_left hAB]
  exact isSetSeparation_iff.mp h

/-- An oriented pair `s = (A, B)` is *co-small* if `s.swap ≤ s` in `SimpleGraph.TSepLe`,
equivalently `B ⊆ A`. -/
def IsCoSmall (s : Set V × Set V) : Prop :=
  SimpleGraph.TSepLe s.swap s

/-- Definitional unfolding of `PaperLib.SetSeparation.IsCoSmall`. -/
lemma isCoSmall_def (s : Set V × Set V) :
    IsCoSmall s ↔ SimpleGraph.TSepLe s.swap s := Iff.rfl

@[simp, grind =]
lemma isCoSmall_iff {s : Set V × Set V} :
    IsCoSmall s ↔ s.2 ⊆ s.1 := by
  rw [isCoSmall_def, SimpleGraph.tsepLe_iff, Prod.fst_swap, Prod.snd_swap, and_self]

/-- Reversing orientation exchanges `IsCoSmall` and `IsSmall`. -/
theorem isCoSmall_swap_iff {s : Set V × Set V} :
    IsCoSmall s.swap ↔ IsSmall s := by
  rw [isCoSmall_iff, isSmall_iff, Prod.fst_swap, Prod.snd_swap]

/-- Reversing orientation exchanges `IsSmall` and `IsCoSmall`. -/
theorem isSmall_swap_iff {s : Set V × Set V} :
    IsSmall s.swap ↔ IsCoSmall s := by
  rw [isSmall_iff, isCoSmall_iff, Prod.fst_swap, Prod.snd_swap]

/-- An oriented pair `s` is co-small if and only if its strict right side `s.2 \ s.1` is empty. -/
theorem isCoSmall_iff_sdiff_eq_empty {s : Set V × Set V} :
    IsCoSmall s ↔ s.2 \ s.1 = ∅ := by
  rw [isCoSmall_iff, Set.sdiff_eq_empty]

/-- An oriented pair `s` is not co-small if and only if its strict right side `s.2 \ s.1` is
nonempty. -/
theorem not_isCoSmall_iff_sdiff_nonempty {s : Set V × Set V} :
    ¬ IsCoSmall s ↔ (s.2 \ s.1).Nonempty := by
  rw [isCoSmall_iff_sdiff_eq_empty, ← Set.ne_empty_iff_nonempty]

/-- A set separation `(A, B)` is co-small if and only if its left side equals `Set.univ`. -/
theorem IsSetSeparation.isCoSmall_iff_fst_eq_univ {A B : Set V} (h : IsSetSeparation A B) :
    IsCoSmall (A, B) ↔ A = Set.univ := by
  rw [← isSmall_swap_iff]
  exact h.symm.isSmall_iff_snd_eq_univ

/-- Exact submodularity in `ℕ∞` for separator cardinalities of set separations on an arbitrary
ground type `V`. -/
theorem IsSetSeparation.encard_sepSup_add_encard_sepInf {A B C D : Set V}
    (hAB : IsSetSeparation A B) (hCD : IsSetSeparation C D) :
    ((SimpleGraph.sepSup (A, B) (C, D)).1 ∩ (SimpleGraph.sepSup (A, B) (C, D)).2).encard +
      ((SimpleGraph.sepInf (A, B) (C, D)).1 ∩ (SimpleGraph.sepInf (A, B) (C, D)).2).encard =
      (A ∩ B).encard + (C ∩ D).encard := by
  have hunion :
      ((SimpleGraph.sepSup (A, B) (C, D)).1 ∩ (SimpleGraph.sepSup (A, B) (C, D)).2) ∪
        ((SimpleGraph.sepInf (A, B) (C, D)).1 ∩ (SimpleGraph.sepInf (A, B) (C, D)).2) =
      (A ∩ B) ∪ (C ∩ D) := by
    ext x
    simp only [SimpleGraph.sepSup_fst, SimpleGraph.sepSup_snd, SimpleGraph.sepInf_fst,
      SimpleGraph.sepInf_snd, Set.mem_union, Set.mem_inter_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨hxAC, hxB, hxD⟩ | ⟨⟨hxA, hxC⟩, hxBD⟩
      · exact hxAC.elim (fun hxA ↦ .inl ⟨hxA, hxB⟩) (fun hxC ↦ .inr ⟨hxC, hxD⟩)
      · exact hxBD.elim (fun hxB ↦ .inl ⟨hxA, hxB⟩) (fun hxD ↦ .inr ⟨hxC, hxD⟩)
    · rcases h with ⟨hxA, hxB⟩ | ⟨hxC, hxD⟩
      · exact (hCD.mem_or_mem x).elim (fun hxC ↦ .inr ⟨⟨hxA, hxC⟩, .inl hxB⟩)
          (fun hxD ↦ .inl ⟨.inl hxA, hxB, hxD⟩)
      · exact (hAB.mem_or_mem x).elim (fun hxA ↦ .inr ⟨⟨hxA, hxC⟩, .inr hxD⟩)
          (fun hxB ↦ .inl ⟨.inr hxC, hxB, hxD⟩)
  have hinter :
      ((SimpleGraph.sepSup (A, B) (C, D)).1 ∩ (SimpleGraph.sepSup (A, B) (C, D)).2) ∩
        ((SimpleGraph.sepInf (A, B) (C, D)).1 ∩ (SimpleGraph.sepInf (A, B) (C, D)).2) =
      (A ∩ B) ∩ (C ∩ D) := by
    ext x
    simp only [SimpleGraph.sepSup_fst, SimpleGraph.sepSup_snd, SimpleGraph.sepInf_fst,
      SimpleGraph.sepInf_snd, Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun ⟨⟨_, hxB, hxD⟩, ⟨hxA, hxC⟩, _⟩ ↦ ⟨⟨hxA, hxB⟩, ⟨hxC, hxD⟩⟩,
      fun ⟨⟨hxA, hxB⟩, ⟨hxC, hxD⟩⟩ ↦ ⟨⟨.inl hxA, hxB, hxD⟩, ⟨hxA, hxC⟩, .inl hxB⟩⟩
  rw [← Set.encard_union_add_encard_inter, hunion, hinter, Set.encard_union_add_encard_inter]

/-- If `A ∩ B` and `C ∩ D` are finite, then the upper-corner separator `(A ∪ C) ∩ (B ∩ D)` is
finite. -/
theorem finite_sepSup_inter {A B C D : Set V}
    (hfinAB : (A ∩ B).Finite) (hfinCD : (C ∩ D).Finite) :
    ((A ∪ C) ∩ (B ∩ D)).Finite :=
  (hfinAB.union hfinCD).subset fun _ ⟨hxAC, hxB, hxD⟩ ↦
    hxAC.elim (fun hxA ↦ .inl ⟨hxA, hxB⟩) (fun hxC ↦ .inr ⟨hxC, hxD⟩)

/-- If `A ∩ B` and `C ∩ D` are finite, then the lower-corner separator `(A ∩ C) ∩ (B ∪ D)` is
finite. -/
theorem finite_sepInf_inter {A B C D : Set V}
    (hfinAB : (A ∩ B).Finite) (hfinCD : (C ∩ D).Finite) :
    ((A ∩ C) ∩ (B ∪ D)).Finite :=
  (hfinAB.union hfinCD).subset fun _ ⟨⟨hxA, hxC⟩, hxBD⟩ ↦
    hxBD.elim (fun hxB ↦ .inl ⟨hxA, hxB⟩) (fun hxD ↦ .inr ⟨hxC, hxD⟩)

/-- Exact natural-cardinality submodularity for set separations with finite separators. -/
theorem IsSetSeparation.ncard_sepSup_add_ncard_sepInf {A B C D : Set V}
    (hAB : IsSetSeparation A B) (hCD : IsSetSeparation C D)
    (hfinAB : (A ∩ B).Finite) (hfinCD : (C ∩ D).Finite) :
    ((SimpleGraph.sepSup (A, B) (C, D)).1 ∩ (SimpleGraph.sepSup (A, B) (C, D)).2).ncard +
      ((SimpleGraph.sepInf (A, B) (C, D)).1 ∩ (SimpleGraph.sepInf (A, B) (C, D)).2).ncard =
      (A ∩ B).ncard + (C ∩ D).ncard := by
  have hfinSup : ((SimpleGraph.sepSup (A, B) (C, D)).1 ∩
      (SimpleGraph.sepSup (A, B) (C, D)).2).Finite :=
    finite_sepSup_inter hfinAB hfinCD
  have hfinInf : ((SimpleGraph.sepInf (A, B) (C, D)).1 ∩
      (SimpleGraph.sepInf (A, B) (C, D)).2).Finite :=
    finite_sepInf_inter hfinAB hfinCD
  have henc := hAB.encard_sepSup_add_encard_sepInf hCD
  rw [← hfinSup.cast_ncard_eq, ← hfinInf.cast_ncard_eq,
    ← hfinAB.cast_ncard_eq, ← hfinCD.cast_ncard_eq] at henc
  exact_mod_cast henc

/-- Exact four-set cross-counting identity decomposing the upper-corner separator
`(A ∪ C) ∩ (B ∩ D)` together with `A ∩ B ∩ C ∩ D` into `B ∩ (C ∩ D)` and `D ∩ (A ∩ B)`. -/
theorem ncard_sepSup_inter_add_four {A B C D : Set V}
    (hfinAB : (A ∩ B).Finite) (hfinCD : (C ∩ D).Finite) :
    ((A ∪ C) ∩ (B ∩ D)).ncard + (A ∩ B ∩ C ∩ D).ncard =
      (B ∩ (C ∩ D)).ncard + (D ∩ (A ∩ B)).ncard := by
  have hfin1 : (B ∩ (C ∩ D)).Finite := hfinCD.subset Set.inter_subset_right
  have hfin2 : (D ∩ (A ∩ B)).Finite := hfinAB.subset Set.inter_subset_right
  have hunion : (B ∩ (C ∩ D)) ∪ (D ∩ (A ∩ B)) = (A ∪ C) ∩ (B ∩ D) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨hxB, hxC, hxD⟩ ↦ ⟨.inr hxC, hxB, hxD⟩)
        (fun ⟨hxD, hxA, hxB⟩ ↦ ⟨.inl hxA, hxB, hxD⟩),
      fun ⟨hxAC, hxB, hxD⟩ ↦ hxAC.elim (fun hxA ↦ .inr ⟨hxD, hxA, hxB⟩)
        (fun hxC ↦ .inl ⟨hxB, hxC, hxD⟩)⟩
  have hinter : (B ∩ (C ∩ D)) ∩ (D ∩ (A ∩ B)) = A ∩ B ∩ C ∩ D := by
    ext x
    simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨⟨hxB, hxC, hxD⟩, ⟨_, hxA, _⟩⟩ ↦ ⟨⟨⟨hxA, hxB⟩, hxC⟩, hxD⟩,
      fun ⟨⟨⟨hxA, hxB⟩, hxC⟩, hxD⟩ ↦ ⟨⟨hxB, hxC, hxD⟩, ⟨hxD, hxA, hxB⟩⟩⟩
  rw [← hunion, ← hinter, Set.ncard_union_add_ncard_inter _ _ hfin1 hfin2]

/-- Exact four-set cross-counting identity decomposing the lower-corner separator
`(A ∩ C) ∩ (B ∪ D)` together with `A ∩ B ∩ C ∩ D` into `A ∩ (C ∩ D)` and `C ∩ (A ∩ B)`. -/
theorem ncard_sepInf_inter_add_four {A B C D : Set V}
    (hfinAB : (A ∩ B).Finite) (hfinCD : (C ∩ D).Finite) :
    ((A ∩ C) ∩ (B ∪ D)).ncard + (A ∩ B ∩ C ∩ D).ncard =
      (A ∩ (C ∩ D)).ncard + (C ∩ (A ∩ B)).ncard := by
  have h := ncard_sepSup_inter_add_four (A := B) (B := A) (C := D) (D := C)
    (Set.inter_comm A B ▸ hfinAB) (Set.inter_comm C D ▸ hfinCD)
  have hsup : (B ∪ D) ∩ (A ∩ C) = (A ∩ C) ∩ (B ∪ D) := Set.inter_comm _ _
  have hfour : B ∩ A ∩ D ∩ C = A ∩ B ∩ C ∩ D := by
    ext x
    simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨⟨⟨hxB, hxA⟩, hxD⟩, hxC⟩ ↦ ⟨⟨⟨hxA, hxB⟩, hxC⟩, hxD⟩,
      fun ⟨⟨⟨hxA, hxB⟩, hxC⟩, hxD⟩ ↦ ⟨⟨⟨hxB, hxA⟩, hxD⟩, hxC⟩⟩
  rw [hsup, hfour, Set.inter_comm D C, Set.inter_comm B A] at h
  exact h

/-- Sharpness witness for `IsSetSeparation.encard_sepSup_add_encard_sepInf`: without the covering
hypothesis `IsSetSeparation A B`, exact submodular equality can fail even on `Fin 1`. -/
theorem exists_encard_sepSup_add_sepInf_ne_of_not_isSetSeparation :
    ∃ A B C D : Set (Fin 1), ¬ IsSetSeparation A B ∧ IsSetSeparation C D ∧
      ((SimpleGraph.sepSup (A, B) (C, D)).1 ∩ (SimpleGraph.sepSup (A, B) (C, D)).2).encard +
        ((SimpleGraph.sepInf (A, B) (C, D)).1 ∩ (SimpleGraph.sepInf (A, B) (C, D)).2).encard ≠
        (A ∩ B).encard + (C ∩ D).encard := by
  refine ⟨∅, ∅, Set.univ, Set.univ, ?_, ?_, ?_⟩
  · rw [isSetSeparation_iff, Set.union_self]
    intro h
    exact Set.notMem_empty (0 : Fin 1) (h.symm ▸ Set.mem_univ 0)
  · rw [isSetSeparation_iff, Set.union_self]
  · simp [SimpleGraph.sepSup_fst, SimpleGraph.sepSup_snd, SimpleGraph.sepInf_fst,
      SimpleGraph.sepInf_snd]

end BasicAndSubmodularity

section UniversesAndMaximal

variable {V : Type*}

/-- A set `U` of oriented pairs of subsets of `V` is a *universe of set separations* if every
member of `U` is a set separation of `V` and `U` is closed under orientation swap and the lattice
corner operations `SimpleGraph.sepSup` and `SimpleGraph.sepInf`. -/
def IsUniverse (U : Set (Set V × Set V)) : Prop :=
  (∀ ⦃p : Set V × Set V⦄, p ∈ U → IsSetSeparation p.1 p.2) ∧
  (∀ ⦃p : Set V × Set V⦄, p ∈ U → p.swap ∈ U) ∧
  (∀ ⦃p q : Set V × Set V⦄, p ∈ U → q ∈ U → SimpleGraph.sepSup p q ∈ U) ∧
  (∀ ⦃p q : Set V × Set V⦄, p ∈ U → q ∈ U → SimpleGraph.sepInf p q ∈ U)

/-- Definitional unfolding of `PaperLib.SetSeparation.IsUniverse`. -/
lemma isUniverse_def (U : Set (Set V × Set V)) :
    IsUniverse U ↔
      (∀ ⦃p : Set V × Set V⦄, p ∈ U → IsSetSeparation p.1 p.2) ∧
      (∀ ⦃p : Set V × Set V⦄, p ∈ U → p.swap ∈ U) ∧
      (∀ ⦃p q : Set V × Set V⦄, p ∈ U → q ∈ U → SimpleGraph.sepSup p q ∈ U) ∧
      (∀ ⦃p q : Set V × Set V⦄, p ∈ U → q ∈ U → SimpleGraph.sepInf p q ∈ U) := Iff.rfl

/-- Characterization of `PaperLib.SetSeparation.IsUniverse`. -/
@[grind =]
lemma isUniverse_iff {U : Set (Set V × Set V)} :
    IsUniverse U ↔
      (∀ ⦃p : Set V × Set V⦄, p ∈ U → IsSetSeparation p.1 p.2) ∧
      (∀ ⦃p : Set V × Set V⦄, p ∈ U → p.swap ∈ U) ∧
      (∀ ⦃p q : Set V × Set V⦄, p ∈ U → q ∈ U → SimpleGraph.sepSup p q ∈ U) ∧
      (∀ ⦃p q : Set V × Set V⦄, p ∈ U → q ∈ U → SimpleGraph.sepInf p q ∈ U) := Iff.rfl

/-- Every member of a separation universe `U` is a set separation of `V`. -/
theorem IsUniverse.isSetSeparation {U : Set (Set V × Set V)} (hU : IsUniverse U)
    {p : Set V × Set V} (hp : p ∈ U) : IsSetSeparation p.1 p.2 :=
  hU.1 hp

/-- Separation universes are closed under orientation reversal `Prod.swap`. -/
theorem IsUniverse.swap_mem {U : Set (Set V × Set V)} (hU : IsUniverse U)
    {p : Set V × Set V} (hp : p ∈ U) : p.swap ∈ U :=
  hU.2.1 hp

/-- Separation universes are closed under `SimpleGraph.sepSup`. -/
theorem IsUniverse.sepSup_mem {U : Set (Set V × Set V)} (hU : IsUniverse U)
    {p q : Set V × Set V} (hp : p ∈ U) (hq : q ∈ U) : SimpleGraph.sepSup p q ∈ U :=
  hU.2.2.1 hp hq

/-- Separation universes are closed under `SimpleGraph.sepInf`. -/
theorem IsUniverse.sepInf_mem {U : Set (Set V × Set V)} (hU : IsUniverse U)
    {p q : Set V × Set V} (hp : p ∈ U) (hq : q ∈ U) : SimpleGraph.sepInf p q ∈ U :=
  hU.2.2.2 hp hq

/-- The *full universe* consisting of all set separations of `V`. -/
def fullUniverse (V : Type*) : Set (Set V × Set V) :=
  {p | IsSetSeparation p.1 p.2}

/-- Definitional unfolding of `PaperLib.SetSeparation.fullUniverse`. -/
lemma fullUniverse_def (V : Type*) :
    fullUniverse V = {p | IsSetSeparation p.1 p.2} := by rfl

@[simp, grind =]
lemma mem_fullUniverse_iff {p : Set V × Set V} :
    p ∈ fullUniverse V ↔ IsSetSeparation p.1 p.2 := Iff.rfl

/-- The full family of set separations of any type `V` forms a universe of set separations. -/
theorem isUniverse_fullUniverse (V : Type*) : IsUniverse (fullUniverse V) :=
  ⟨fun _ hp ↦ hp, fun _ hp ↦ hp.symm, fun _ _ hp hq ↦ hp.sepSup hq, fun _ _ hp hq ↦ hp.sepInf hq⟩

/-- An element `s` is *maximal* in a family `P` of oriented separations with respect to
`SimpleGraph.TSepLe` if `s ∈ P` and every `t ∈ P` with `s ≤ t` equals `s`. -/
def IsMaximalSep (P : Set (Set V × Set V)) (s : Set V × Set V) : Prop :=
  s ∈ P ∧ ∀ ⦃t : Set V × Set V⦄, t ∈ P → SimpleGraph.TSepLe s t → s = t

/-- Definitional unfolding of `PaperLib.SetSeparation.IsMaximalSep`. -/
lemma isMaximalSep_def (P : Set (Set V × Set V)) (s : Set V × Set V) :
    IsMaximalSep P s ↔ s ∈ P ∧ ∀ ⦃t : Set V × Set V⦄, t ∈ P → SimpleGraph.TSepLe s t → s = t :=
  Iff.rfl

/-- Characterization of `PaperLib.SetSeparation.IsMaximalSep`. -/
@[grind =]
lemma isMaximalSep_iff {P : Set (Set V × Set V)} {s : Set V × Set V} :
    IsMaximalSep P s ↔ s ∈ P ∧ ∀ ⦃t : Set V × Set V⦄, t ∈ P → SimpleGraph.TSepLe s t → s = t :=
  Iff.rfl

/-- Every `TSepLe`-maximal element of `P` belongs to `P`. -/
theorem IsMaximalSep.mem {P : Set (Set V × Set V)} {s : Set V × Set V}
    (hs : IsMaximalSep P s) : s ∈ P :=
  hs.1

/-- Equality characterization above a `TSepLe`-maximal element of `P`. -/
theorem IsMaximalSep.eq_of_tsepLe {P : Set (Set V × Set V)} {s t : Set V × Set V}
    (hs : IsMaximalSep P s) (ht : t ∈ P) (hle : SimpleGraph.TSepLe s t) : s = t :=
  hs.2 ht hle

/-- No element strictly above a `TSepLe`-maximal element `s` of `P` can belong to `P`. -/
theorem IsMaximalSep.notMem_of_tsepLe_of_ne {P : Set (Set V × Set V)} {s t : Set V × Set V}
    (hs : IsMaximalSep P s) (hle : SimpleGraph.TSepLe s t) (hne : s ≠ t) : t ∉ P :=
  fun ht ↦ hne (hs.eq_of_tsepLe ht hle)

/-- On a finite ground type `V`, every element `s ∈ P` lies below some `TSepLe`-maximal element of
`P`. -/
theorem exists_isMaximalSep_tsepLe [Finite V] {P : Set (Set V × Set V)} {s : Set V × Set V}
    (hs : s ∈ P) : ∃ m : Set V × Set V, IsMaximalSep P m ∧ SimpleGraph.TSepLe s m := by
  let e : Set V × Set V ≃ Set V × (Set V)ᵒᵈ :=
    Equiv.prodCongr (Equiv.refl (Set V)) OrderDual.toDual
  have hle_iff : ∀ x y : Set V × Set V, e x ≤ e y ↔ SimpleGraph.TSepLe x y := fun x y ↦ by
    rw [Prod.le_def, SimpleGraph.tsepLe_iff]
    exact Iff.rfl
  obtain ⟨b, hsb, hmax⟩ :=
    Finite.exists_le_maximal (p := fun z : Set V × (Set V)ᵒᵈ ↦ e.symm z ∈ P) (a := e s)
      (by simpa only [Equiv.symm_apply_apply] using hs)
  refine ⟨e.symm b, ⟨hmax.1, fun t ht hmt ↦ ?_⟩, ?_⟩
  · have hbt : b ≤ e t := by
      simpa only [Equiv.apply_symm_apply] using (hle_iff (e.symm b) t).mpr hmt
    have htb : e t ≤ b := hmax.2 (by simpa only [Equiv.symm_apply_apply] using ht) hbt
    exact congrArg e.symm (le_antisymm hbt htb)
  · simpa only [Equiv.apply_symm_apply] using (hle_iff s (e.symm b)).mp hsb

/-- Sharpness witness for `[Finite V]` in `exists_isMaximalSep_tsepLe`: on `ℕ`, the nonempty
chain `{({k | k < n}, Set.univ) | n : ℕ}` has no `TSepLe`-maximal element. -/
theorem not_exists_isMaximalSep_nat_chain :
    (∅, (Set.univ : Set ℕ)) ∈ {p : Set ℕ × Set ℕ | ∃ n : ℕ, p = ({k : ℕ | k < n}, Set.univ)} ∧
      ¬ ∃ m : Set ℕ × Set ℕ,
        IsMaximalSep {p : Set ℕ × Set ℕ | ∃ n : ℕ, p = ({k : ℕ | k < n}, Set.univ)} m := by
  refine ⟨⟨0, Prod.ext (by ext k; simp) rfl⟩, ?_⟩
  rintro ⟨m, ⟨n, rfl⟩, hmax⟩
  have hmem : ({k : ℕ | k < n + 1}, (Set.univ : Set ℕ)) ∈
      {p : Set ℕ × Set ℕ | ∃ n : ℕ, p = ({k : ℕ | k < n}, Set.univ)} := ⟨n + 1, rfl⟩
  have hle : SimpleGraph.TSepLe ({k : ℕ | k < n}, (Set.univ : Set ℕ))
      ({k : ℕ | k < n + 1}, Set.univ) := by
    rw [SimpleGraph.tsepLe_iff]
    exact ⟨fun k hk ↦ Nat.lt_succ_of_lt hk, Set.Subset.rfl⟩
  have heq := congrArg Prod.fst (hmax hmem hle)
  dsimp only at heq
  have hn : n ∈ ({k : ℕ | k < n + 1} : Set ℕ) := Nat.lt_succ_self n
  rw [← heq] at hn
  exact Nat.lt_irrefl n hn

end UniversesAndMaximal

end SetSeparation

namespace SimpleGraph

section GraphUniverse

variable {V : Type*}

/-- The universe of all separations of a simple graph `G`. -/
def sepUniverse (G : _root_.SimpleGraph V) : Set (Set V × Set V) :=
  {p | G.IsSeparation p.1 p.2}

/-- Definitional unfolding of `PaperLib.SimpleGraph.sepUniverse`. -/
lemma sepUniverse_def (G : _root_.SimpleGraph V) :
    sepUniverse G = {p | G.IsSeparation p.1 p.2} := by rfl

@[simp, grind =]
lemma mem_sepUniverse_iff {G : _root_.SimpleGraph V} {p : Set V × Set V} :
    p ∈ sepUniverse G ↔ G.IsSeparation p.1 p.2 := Iff.rfl

/-- All separations of a simple graph `G` form a universe of set separations of `V`. -/
theorem isUniverse_sepUniverse (G : _root_.SimpleGraph V) :
    SetSeparation.IsUniverse (sepUniverse G) :=
  ⟨fun _ hp ↦ (_root_.SimpleGraph.isSeparation_iff.mp hp).1,
   fun _ hp ↦ hp.symm,
   fun _ _ hp hq ↦ hp.sepSup hq,
   fun _ _ hp hq ↦ hp.sepInf hq⟩

end GraphUniverse

end SimpleGraph

namespace Hypergraph

section HypergraphSeparations

variable {V : Type*}

/-- An ordered pair `(A, B)` of subsets of `V` is a *separation* of a hypergraph `H` if `A` and
`B` lie in `H.vertexSet`, cover `H.vertexSet`, and every hyperedge `e ∈ H.edgeSet` is contained
wholly in `A` or wholly in `B`. -/
def IsSeparation (H : _root_.Hypergraph V) (A B : Set V) : Prop :=
  A ⊆ H.vertexSet ∧ B ⊆ H.vertexSet ∧ A ∪ B = H.vertexSet ∧
    ∀ ⦃e : Set V⦄, e ∈ H.edgeSet → e ⊆ A ∨ e ⊆ B

/-- Definitional unfolding of `PaperLib.Hypergraph.IsSeparation`. -/
lemma isSeparation_def (H : _root_.Hypergraph V) (A B : Set V) :
    IsSeparation H A B ↔
      A ⊆ H.vertexSet ∧ B ⊆ H.vertexSet ∧ A ∪ B = H.vertexSet ∧
        ∀ ⦃e : Set V⦄, e ∈ H.edgeSet → e ⊆ A ∨ e ⊆ B := Iff.rfl

/-- Characterization of `PaperLib.Hypergraph.IsSeparation`. -/
@[grind =]
lemma isSeparation_iff {H : _root_.Hypergraph V} {A B : Set V} :
    IsSeparation H A B ↔
      A ⊆ H.vertexSet ∧ B ⊆ H.vertexSet ∧ A ∪ B = H.vertexSet ∧
        ∀ ⦃e : Set V⦄, e ∈ H.edgeSet → e ⊆ A ∨ e ⊆ B := Iff.rfl

/-- Symmetry of hypergraph separations. -/
theorem IsSeparation.symm {H : _root_.Hypergraph V} {A B : Set V} (h : IsSeparation H A B) :
    IsSeparation H B A :=
  ⟨h.2.1, h.1, Set.union_comm A B ▸ h.2.2.1, fun _ he ↦ (h.2.2.2 he).symm⟩

/-- Closure of hypergraph separations under `SimpleGraph.sepSup`. -/
theorem IsSeparation.sepSup {H : _root_.Hypergraph V} {p q : Set V × Set V}
    (hp : IsSeparation H p.1 p.2) (hq : IsSeparation H q.1 q.2) :
    IsSeparation H (_root_.SimpleGraph.sepSup p q).1 (_root_.SimpleGraph.sepSup p q).2 := by
  refine ⟨Set.union_subset hp.1 hq.1, Set.inter_subset_left.trans hp.2.1, ?_, fun e he ↦ ?_⟩
  · refine Set.Subset.antisymm
      (Set.union_subset (Set.union_subset hp.1 hq.1) (Set.inter_subset_left.trans hp.2.1))
      fun v hv ↦ ?_
    have hvp : v ∈ p.1 ∪ p.2 := hp.2.2.1.symm ▸ hv
    have hvq : v ∈ q.1 ∪ q.2 := hq.2.2.1.symm ▸ hv
    rcases hvp with hvp1 | hvp2
    · exact .inl (.inl hvp1)
    · exact hvq.elim (fun hvq1 ↦ .inl (.inr hvq1)) (fun hvq2 ↦ .inr ⟨hvp2, hvq2⟩)
  · rcases hp.2.2.2 he with hep1 | hep2
    · exact .inl (hep1.trans Set.subset_union_left)
    · exact (hq.2.2.2 he).elim (fun heq1 ↦ .inl (heq1.trans Set.subset_union_right))
        (fun heq2 ↦ .inr (Set.subset_inter hep2 heq2))

/-- Closure of hypergraph separations under `SimpleGraph.sepInf`. -/
theorem IsSeparation.sepInf {H : _root_.Hypergraph V} {p q : Set V × Set V}
    (hp : IsSeparation H p.1 p.2) (hq : IsSeparation H q.1 q.2) :
    IsSeparation H (_root_.SimpleGraph.sepInf p q).1 (_root_.SimpleGraph.sepInf p q).2 :=
  (IsSeparation.sepSup (p := p.swap) (q := q.swap) hp.symm hq.symm).symm

/-- The separation universe of a hypergraph `H` on its intrinsic vertex subtype `H.vertexSet`. -/
def vertexSepUniverse (H : _root_.Hypergraph V) : Set (Set H.vertexSet × Set H.vertexSet) :=
  {p | p.1 ∪ p.2 = Set.univ ∧
    ∀ ⦃e : Set V⦄, e ∈ H.edgeSet → Subtype.val ⁻¹' e ⊆ p.1 ∨ Subtype.val ⁻¹' e ⊆ p.2}

/-- Definitional unfolding of `PaperLib.Hypergraph.vertexSepUniverse`. -/
lemma vertexSepUniverse_def (H : _root_.Hypergraph V) :
    vertexSepUniverse H =
      {p | p.1 ∪ p.2 = Set.univ ∧
        ∀ ⦃e : Set V⦄, e ∈ H.edgeSet → Subtype.val ⁻¹' e ⊆ p.1 ∨ Subtype.val ⁻¹' e ⊆ p.2} := by rfl

/-- Membership characterization for `PaperLib.Hypergraph.vertexSepUniverse`. -/
@[grind =]
lemma mem_vertexSepUniverse_iff {H : _root_.Hypergraph V}
    {p : Set H.vertexSet × Set H.vertexSet} :
    p ∈ vertexSepUniverse H ↔
      p.1 ∪ p.2 = Set.univ ∧
        ∀ ⦃e : Set V⦄, e ∈ H.edgeSet → Subtype.val ⁻¹' e ⊆ p.1 ∨ Subtype.val ⁻¹' e ⊆ p.2 :=
  Iff.rfl

/-- Equivalence between membership in `vertexSepUniverse H` and `IsSeparation H` of the coerced
vertex subsets in `V`. -/
theorem mem_vertexSepUniverse_iff_isSeparation_image {H : _root_.Hypergraph V}
    {p : Set H.vertexSet × Set H.vertexSet} :
    p ∈ vertexSepUniverse H ↔ IsSeparation H (Subtype.val '' p.1) (Subtype.val '' p.2) := by
  rw [mem_vertexSepUniverse_iff, isSeparation_iff]
  have hsub1 : Subtype.val '' p.1 ⊆ H.vertexSet := by rintro _ ⟨x, -, rfl⟩; exact x.property
  have hsub2 : Subtype.val '' p.2 ⊆ H.vertexSet := by rintro _ ⟨x, -, rfl⟩; exact x.property
  refine ⟨fun ⟨huniv, hedge⟩ ↦ ⟨hsub1, hsub2, ?_, fun e he ↦ ?_⟩,
    fun ⟨_, _, hunion, hedge⟩ ↦ ⟨?_, fun e he ↦ ?_⟩⟩
  · rw [← Set.image_union, huniv]
    ext v
    exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ x.property, fun hv ↦ ⟨⟨v, hv⟩, Set.mem_univ _, rfl⟩⟩
  · have heV := H.subset_vertexSet_of_mem_edgeSet he
    exact (hedge he).imp
      (fun h v hv ↦ ⟨⟨v, heV hv⟩, h hv, rfl⟩)
      (fun h v hv ↦ ⟨⟨v, heV hv⟩, h hv, rfl⟩)
  · ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    have hx : x.val ∈ Subtype.val '' p.1 ∪ Subtype.val '' p.2 := hunion.symm ▸ x.property
    rcases hx with ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩
    · exact .inl (Subtype.val_injective hyx ▸ hy)
    · exact .inr (Subtype.val_injective hyx ▸ hy)
  · exact (hedge he).imp
      (fun h x hx ↦ by
        obtain ⟨y, hy, hyx⟩ := h hx
        exact Subtype.val_injective hyx ▸ hy)
      (fun h x hx ↦ by
        obtain ⟨y, hy, hyx⟩ := h hx
        exact Subtype.val_injective hyx ▸ hy)

/-- For every hypergraph `H`, `vertexSepUniverse H` is a universe of set separations of
`H.vertexSet`. -/
theorem isUniverse_vertexSepUniverse (H : _root_.Hypergraph V) :
    SetSeparation.IsUniverse (vertexSepUniverse H) := by
  refine ⟨fun _ hp ↦ hp.1, fun _ hp ↦ ⟨Set.union_comm _ _ ▸ hp.1, fun _ he ↦ (hp.2 he).symm⟩,
    fun p q hp hq ↦ ?_, fun p q hp hq ↦ ?_⟩
  · refine ⟨SetSeparation.IsSetSeparation.sepSup hp.1 hq.1, fun e he ↦ ?_⟩
    rcases hp.2 he with hep1 | hep2
    · exact .inl (hep1.trans Set.subset_union_left)
    · exact (hq.2 he).elim (fun heq1 ↦ .inl (heq1.trans Set.subset_union_right))
        (fun heq2 ↦ .inr (Set.subset_inter hep2 heq2))
  · refine ⟨SetSeparation.IsSetSeparation.sepInf hp.1 hq.1, fun e he ↦ ?_⟩
    rcases hp.2 he with hep1 | hep2
    · exact (hq.2 he).elim (fun heq1 ↦ .inl (Set.subset_inter hep1 heq1))
        (fun heq2 ↦ .inr (heq2.trans Set.subset_union_right))
    · exact .inr (hep2.trans Set.subset_union_left)

/-- The family of separations of `H` viewed directly as subsets of the ambient type `V`. -/
def sepUniverse (H : _root_.Hypergraph V) : Set (Set V × Set V) :=
  {p | IsSeparation H p.1 p.2}

/-- Definitional unfolding of `PaperLib.Hypergraph.sepUniverse`. -/
lemma sepUniverse_def (H : _root_.Hypergraph V) :
    sepUniverse H = {p | IsSeparation H p.1 p.2} := by rfl

@[simp, grind =]
lemma mem_sepUniverse_iff {H : _root_.Hypergraph V} {p : Set V × Set V} :
    p ∈ sepUniverse H ↔ IsSeparation H p.1 p.2 := Iff.rfl

/-- For a spanning hypergraph (`H.vertexSet = Set.univ`), `sepUniverse H` is a universe of set
separations of `V`. -/
theorem isUniverse_sepUniverse {H : _root_.Hypergraph V} (hV : H.vertexSet = Set.univ) :
    SetSeparation.IsUniverse (sepUniverse H) :=
  ⟨fun _ hp ↦ SetSeparation.isSetSeparation_iff.mpr (hp.2.2.1.trans hV),
   fun _ hp ↦ hp.symm,
   fun _ _ hp hq ↦ hp.sepSup hq,
   fun _ _ hp hq ↦ hp.sepInf hq⟩

/-- Exact characterization: `sepUniverse H` is a universe of set separations of `V` if and only if
`H` spans `V` (`H.vertexSet = Set.univ`). -/
theorem isUniverse_sepUniverse_iff {H : _root_.Hypergraph V} :
    SetSeparation.IsUniverse (sepUniverse H) ↔ H.vertexSet = Set.univ := by
  refine ⟨fun hU ↦ ?_, isUniverse_sepUniverse⟩
  have hmem : (H.vertexSet, H.vertexSet) ∈ sepUniverse H :=
    ⟨Set.Subset.rfl, Set.Subset.rfl, Set.union_self _,
      fun _ he ↦ .inl (H.subset_vertexSet_of_mem_edgeSet he)⟩
  have hcov : H.vertexSet ∪ H.vertexSet = Set.univ := hU.isSetSeparation hmem
  rwa [Set.union_self] at hcov

end HypergraphSeparations

end Hypergraph

end PaperLib
