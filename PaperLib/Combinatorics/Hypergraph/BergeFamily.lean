module

public import PaperLib.Combinatorics.Hypergraph.Berge
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Berge Families, Family Saturation, and the Berge Family Saturation Conjecture

This module extends `TauCeti.UniformHypergraph` (`PaperLib.Combinatorics.Hypergraph.Berge`)
from single simple-graph patterns to indexed families `F : ∀ i : ι, SimpleGraph (W i)` of simple
graphs, developing Berge family containment, Berge family freeness, Berge family saturation, the
Berge family saturation number $\mathrm{sat}_k(n, \mathrm{Berge}\text{-}\mathcal{F})$, singleton
reduction to `bergeSaturationNumber`, the canonical Berge family saturation conjecture of
English–Gordon–Graber–Methuku–Sullivan (2019), and non-vacuity witnesses on `Fin 3`.

## Main declarations

- **Family containment, freeness, saturation, and saturation number**:
  `TauCeti.UniformHypergraph.ContainsBergeFamily`, `IsBergeFamilyFree`, `IsBergeFamilySaturated`,
  `bergeFamilySaturationNumber`, `ContainsBergeFamily.mono_edges`,
  `ContainsBergeFamily.mapEmb`, `containsBergeFamily_congr`, `Iso.containsBergeFamily_iff`,
  `isBergeFamilyFree_iff_forall`, `IsBergeFamilyFree.anti_edges`, `isBergeFamilyFree_congr`,
  `Iso.isBergeFamilyFree_iff`, `isBergeFamilyFree_empty_of_forall_ne_bot`,
  `Iso.isBergeFamilySaturated_iff`, `isBergeFamilySaturated_congr_right`,
  `exists_subset_isBergeFamilySaturated_of_isBergeFamilyFree`,
  `exists_isBergeFamilySaturated_of_forall_ne_bot`,
  `bergeFamilySaturationNumber_le_of_isBergeFamilySaturated`,
  `exists_isBergeFamilySaturated_card_eq_saturationNumber`,
  `bergeFamilySaturationNumber_le_choose`, `bergeFamilySaturationNumber_congr`.
- **Singleton reduction**: `containsBergeFamily_unique_iff`, `isBergeFamilyFree_unique_iff`,
  `isBergeFamilySaturated_unique_iff`, `bergeFamilySaturationNumber_unique_eq`,
  `containsBergeFamily_fin_one_iff`, `isBergeFamilyFree_fin_one_iff`,
  `isBergeFamilySaturated_fin_one_iff`, `bergeFamilySaturationNumber_fin_one_eq`.
- **Canonical open conjecture**: `BergeFamilySaturationConjecture`,
  `bergeFamilySaturationConjecture_def`, `bergeFamilySaturationConjecture_iff`,
  `BergeFamilySaturationConjecture.isBigO_of_finite`,
  `bergeFamilySaturationConjecture_iff_forall_finite`,
  `BergeFamilySaturationConjecture.single_isBigO`.
- **Non-vacuity witnesses**: `exists_nontrivial_bergeFamily_witnesses`.

## References

* Tianying Xie, *A linear upper bound for Berge saturation numbers*, arXiv:2610.11409 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Private structural helpers -/

section Helpers

private lemma exists_maximal_edges_of_prop {k : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    {P : UniformHypergraph k V → Prop} {H₀ : UniformHypergraph k V} (h₀ : P H₀) :
    ∃ H : UniformHypergraph k V, H₀.edges ⊆ H.edges ∧ P H ∧
      ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → ¬ P (H.insertEdge e he) := by
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ m (H : UniformHypergraph k V), (Fintype.card V).choose k - #H.edges = m → P H →
      ∃ H' : UniformHypergraph k V, H.edges ⊆ H'.edges ∧ P H' ∧
        ∀ (e : Finset V) (he : #e = k), e ∉ H'.edges → ¬ P (H'.insertEdge e he) from
    this _ H₀ rfl h₀
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H hm hPH
    by_cases hsat : ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → ¬ P (H.insertEdge e he)
    · exact ⟨H, Subset.rfl, hPH, hsat⟩
    · push Not at hsat
      rcases hsat with ⟨e, he, hnot, hP'⟩
      have hcard' := card_edges_insertEdge_of_notMem he hnot
      have hle' := (H.insertEdge e he).card_edges_le
      rcases ih _ (by omega) (H.insertEdge e he) rfl hP' with ⟨H', hsub', hPH', hsat'⟩
      exact ⟨H', (edges_subset_insertEdge H e he).trans hsub', hPH', hsat'⟩

private def Iso.insertEdgeIso {k : ℕ} {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : UniformHypergraph k V₁} {H₂ : UniformHypergraph k V₂} (eH : H₁.Iso H₂)
    (e : Finset V₁) (he : #e = k) :
    (H₁.insertEdge e he).Iso
      (H₂.insertEdge (e.map eH.toEquiv.toEmbedding) (by simpa using he)) where
  toEquiv := eH.toEquiv
  mem_edges_iff f _ := by
    simp only [mem_insertEdge_edges_iff, Iso.map_mem_edges_iff]
    exact or_congr (Finset.map_injective eH.toEquiv.toEmbedding).eq_iff.symm Iff.rfl

private lemma iso_saturated_mp {k : ℕ} {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {P₁ : UniformHypergraph k V₁ → Prop} {P₂ : UniformHypergraph k V₂ → Prop}
    {H₁ : UniformHypergraph k V₁} {H₂ : UniformHypergraph k V₂} (eH : H₁.Iso H₂)
    (hinv : ∀ {G₁ : UniformHypergraph k V₁} {G₂ : UniformHypergraph k V₂},
      G₁.Iso G₂ → (P₁ G₁ ↔ P₂ G₂))
    (hsat : ¬ P₁ H₁ ∧ ∀ (e : Finset V₁) (he : #e = k), e ∉ H₁.edges → P₁ (H₁.insertEdge e he)) :
    ¬ P₂ H₂ ∧ ∀ (e : Finset V₂) (he : #e = k), e ∉ H₂.edges → P₂ (H₂.insertEdge e he) := by
  refine ⟨fun h ↦ hsat.1 ((hinv eH).mpr h), fun e he hnot ↦ ?_⟩
  let e₀ : Finset V₁ := e.map eH.symm.toEquiv.toEmbedding
  have he₀ : #e₀ = k := by simpa [e₀] using he
  have hnot₀ : e₀ ∉ H₁.edges := fun hmem ↦ hnot (eH.symm.map_mem_edges_iff.mp hmem)
  have hmap : e₀.map eH.toEquiv.toEmbedding = e := by
    simp only [e₀, Iso.symm_toEquiv]; ext v; simp
  have hC := (hinv (eH.insertEdgeIso e₀ he₀)).mp (hsat.2 e₀ he₀ hnot₀)
  have hEq : H₂.insertEdge (e₀.map eH.toEquiv.toEmbedding) (by simpa using he₀) =
      H₂.insertEdge e he := UniformHypergraph.ext (by simp [hmap])
  rwa [hEq] at hC

end Helpers

/-! ### Berge family containment, freeness, saturation, and saturation number -/

section BergeFamily

variable {k : ℕ} {V V' ι ι₁ ι₂ : Type*}
  {W : ι → Type*} {W₁ : ι₁ → Type*} {W₂ : ι₂ → Type*}

/-- `H` **contains a Berge copy of a graph family** `F` if `H` contains a Berge copy of some
member `F i`. -/
def ContainsBergeFamily (H : UniformHypergraph k V) (F : ∀ i, SimpleGraph (W i)) : Prop :=
  ∃ i, H.ContainsBerge (F i)

/-- Definitional unfolding of `ContainsBergeFamily`. -/
lemma containsBergeFamily_def (H : UniformHypergraph k V) (F : ∀ i, SimpleGraph (W i)) :
    H.ContainsBergeFamily F = ∃ i, H.ContainsBerge (F i) := by rfl

@[grind =] lemma containsBergeFamily_iff {H : UniformHypergraph k V}
    {F : ∀ i, SimpleGraph (W i)} :
    H.ContainsBergeFamily F ↔ ∃ i, H.ContainsBerge (F i) := by rfl

/-- Containment of a single member `F i` implies containment of the family `F`. -/
lemma ContainsBerge.containsBergeFamily {H : UniformHypergraph k V} {F : ∀ i, SimpleGraph (W i)}
    {i : ι} (h : H.ContainsBerge (F i)) : H.ContainsBergeFamily F := ⟨i, h⟩

/-- Berge family containment is monotone under hyperedge inclusion. -/
lemma ContainsBergeFamily.mono_edges {H H' : UniformHypergraph k V} {F : ∀ i, SimpleGraph (W i)}
    (h : H.ContainsBergeFamily F) (hsub : H.edges ⊆ H'.edges) : H'.ContainsBergeFamily F :=
  let ⟨i, hi⟩ := h; ⟨i, hi.mono_edges hsub⟩

/-- Berge family containment is preserved under pushing `H` forward along a vertex embedding. -/
lemma ContainsBergeFamily.mapEmb {H : UniformHypergraph k V} {F : ∀ i, SimpleGraph (W i)}
    (h : H.ContainsBergeFamily F) (f : V ↪ V') : (H.map f).ContainsBergeFamily F :=
  let ⟨i, hi⟩ := h; ⟨i, hi.mapEmb f⟩

/-- `ContainsBergeFamily` is invariant under family index reindexing, member graph isomorphisms,
and host hypergraph isomorphisms. -/
theorem containsBergeFamily_congr {F₁ : ∀ i, SimpleGraph (W₁ i)} {F₂ : ∀ i, SimpleGraph (W₂ i)}
    {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'}
    (eι : ι₁ ≃ ι₂) (eF : ∀ i, F₁ i ≃g F₂ (eι i)) (eH : H₁.Iso H₂) :
    H₁.ContainsBergeFamily F₁ ↔ H₂.ContainsBergeFamily F₂ := by
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨eι i, (containsBerge_congr (eF i) eH).mp hi⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  rcases eι.surjective j with ⟨i, rfl⟩
  exact ⟨i, (containsBerge_congr (eF i) eH).mpr hj⟩

/-- Host hypergraph isomorphisms preserve `ContainsBergeFamily`. -/
theorem Iso.containsBergeFamily_iff {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'}
    (eH : H₁.Iso H₂) {F : ∀ i, SimpleGraph (W i)} :
    H₁.ContainsBergeFamily F ↔ H₂.ContainsBergeFamily F :=
  containsBergeFamily_congr (Equiv.refl ι) (fun _ ↦ SimpleGraph.Iso.refl) eH

/-- `H` is **Berge-`F`-free** for a graph family `F` if `H` contains no Berge copy of any member of
`F`. -/
def IsBergeFamilyFree (H : UniformHypergraph k V) (F : ∀ i, SimpleGraph (W i)) : Prop :=
  ¬ H.ContainsBergeFamily F

/-- Definitional unfolding of `IsBergeFamilyFree`. -/
lemma isBergeFamilyFree_def (H : UniformHypergraph k V) (F : ∀ i, SimpleGraph (W i)) :
    H.IsBergeFamilyFree F = ¬ H.ContainsBergeFamily F := by rfl

@[simp, grind =] lemma isBergeFamilyFree_iff {H : UniformHypergraph k V}
    {F : ∀ i, SimpleGraph (W i)} :
    H.IsBergeFamilyFree F ↔ ¬ H.ContainsBergeFamily F := by rfl

/-- `H` is Berge-`F`-free for a family `F` iff `H` is Berge-`F i`-free for every `i`. -/
theorem isBergeFamilyFree_iff_forall {H : UniformHypergraph k V} {F : ∀ i, SimpleGraph (W i)} :
    H.IsBergeFamilyFree F ↔ ∀ i, H.IsBergeFree (F i) := by
  simp [isBergeFamilyFree_iff, containsBergeFamily_iff, isBergeFree_iff]

/-- A Berge-`F`-free hypergraph is Berge-`F i`-free for each index `i`. -/
lemma IsBergeFamilyFree.isBergeFree {H : UniformHypergraph k V} {F : ∀ i, SimpleGraph (W i)}
    (h : H.IsBergeFamilyFree F) (i : ι) : H.IsBergeFree (F i) :=
  isBergeFamilyFree_iff_forall.mp h i

/-- Berge family freeness is downward closed under hyperedge inclusion. -/
lemma IsBergeFamilyFree.anti_edges {H H' : UniformHypergraph k V} {F : ∀ i, SimpleGraph (W i)}
    (h : H'.IsBergeFamilyFree F) (hsub : H.edges ⊆ H'.edges) : H.IsBergeFamilyFree F :=
  fun hH ↦ h (hH.mono_edges hsub)

/-- `IsBergeFamilyFree` is invariant under family reindexing, member graph isomorphisms, and host
hypergraph isomorphisms. -/
theorem isBergeFamilyFree_congr {F₁ : ∀ i, SimpleGraph (W₁ i)} {F₂ : ∀ i, SimpleGraph (W₂ i)}
    {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'}
    (eι : ι₁ ≃ ι₂) (eF : ∀ i, F₁ i ≃g F₂ (eι i)) (eH : H₁.Iso H₂) :
    H₁.IsBergeFamilyFree F₁ ↔ H₂.IsBergeFamilyFree F₂ :=
  not_congr (containsBergeFamily_congr eι eF eH)

/-- Host hypergraph isomorphisms preserve `IsBergeFamilyFree`. -/
theorem Iso.isBergeFamilyFree_iff {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'}
    (eH : H₁.Iso H₂) {F : ∀ i, SimpleGraph (W i)} :
    H₁.IsBergeFamilyFree F ↔ H₂.IsBergeFamilyFree F :=
  not_congr eH.containsBergeFamily_iff

/-- Whenever every graph in `F` has at least one edge (`∀ i, F i ≠ ⊥`), the empty `k`-uniform
hypergraph on any vertex type is Berge-`F`-free. -/
theorem isBergeFamilyFree_empty_of_forall_ne_bot {F : ∀ i, SimpleGraph (W i)}
    (hF : ∀ i, F i ≠ ⊥) : (empty k V).IsBergeFamilyFree F :=
  isBergeFamilyFree_iff_forall.mpr fun i ↦ isBergeFree_empty_of_ne_bot (hF i)

/-- `H` is **Berge-`F`-saturated** for a graph family `F` if `H` is Berge-`F`-free and inserting any
missing `k`-element hyperedge creates a Berge copy of some member of `F`. -/
def IsBergeFamilySaturated [DecidableEq V] (H : UniformHypergraph k V)
    (F : ∀ i, SimpleGraph (W i)) : Prop :=
  H.IsBergeFamilyFree F ∧
    ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → (H.insertEdge e he).ContainsBergeFamily F

/-- Definitional unfolding of `IsBergeFamilySaturated`. -/
lemma isBergeFamilySaturated_def [DecidableEq V] (H : UniformHypergraph k V)
    (F : ∀ i, SimpleGraph (W i)) :
    H.IsBergeFamilySaturated F = (H.IsBergeFamilyFree F ∧
      ∀ (e : Finset V) (he : #e = k), e ∉ H.edges →
        (H.insertEdge e he).ContainsBergeFamily F) := by rfl

@[grind =] lemma isBergeFamilySaturated_iff [DecidableEq V] {H : UniformHypergraph k V}
    {F : ∀ i, SimpleGraph (W i)} :
    H.IsBergeFamilySaturated F ↔ H.IsBergeFamilyFree F ∧
      ∀ (e : Finset V) (he : #e = k), e ∉ H.edges →
        (H.insertEdge e he).ContainsBergeFamily F := by rfl

/-- Host hypergraph isomorphisms preserve `IsBergeFamilySaturated`. -/
theorem Iso.isBergeFamilySaturated_iff [DecidableEq V] [DecidableEq V']
    {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'} (eH : H₁.Iso H₂)
    {F : ∀ i, SimpleGraph (W i)} :
    H₁.IsBergeFamilySaturated F ↔ H₂.IsBergeFamilySaturated F := by
  rw [isBergeFamilySaturated_def, isBergeFamilySaturated_def,
    isBergeFamilyFree_def, isBergeFamilyFree_def]
  exact ⟨iso_saturated_mp (P₁ := (·.ContainsBergeFamily F)) (P₂ := (·.ContainsBergeFamily F))
      eH (fun eG ↦ eG.containsBergeFamily_iff),
    iso_saturated_mp (P₁ := (·.ContainsBergeFamily F)) (P₂ := (·.ContainsBergeFamily F))
      eH.symm (fun eG ↦ eG.containsBergeFamily_iff)⟩

/-- Reindexing and graph isomorphisms on a family preserve `IsBergeFamilySaturated`. -/
theorem isBergeFamilySaturated_congr_right [DecidableEq V] {H : UniformHypergraph k V}
    {F₁ : ∀ i, SimpleGraph (W₁ i)} {F₂ : ∀ i, SimpleGraph (W₂ i)}
    (eι : ι₁ ≃ ι₂) (eF : ∀ i, F₁ i ≃g F₂ (eι i)) :
    H.IsBergeFamilySaturated F₁ ↔ H.IsBergeFamilySaturated F₂ := by
  simp only [isBergeFamilySaturated_iff, isBergeFamilyFree_iff]
  exact and_congr (not_congr (containsBergeFamily_congr eι eF (Iso.refl H)))
    (forall₃_congr fun e he _ ↦ containsBergeFamily_congr eι eF (Iso.refl (H.insertEdge e he)))

/-- **Greedy Berge family saturation extension**: every Berge-`F`-free `k`-uniform hypergraph on a
finite vertex type `V` extends to a Berge-`F`-saturated `k`-uniform hypergraph on `V`. -/
theorem exists_subset_isBergeFamilySaturated_of_isBergeFamilyFree [Finite V] [DecidableEq V]
    {H₀ : UniformHypergraph k V} {F : ∀ i, SimpleGraph (W i)} (hfree : H₀.IsBergeFamilyFree F) :
    ∃ H : UniformHypergraph k V, H₀.edges ⊆ H.edges ∧ H.IsBergeFamilySaturated F := by
  rcases exists_maximal_edges_of_prop (P := fun H ↦ H.IsBergeFamilyFree F) hfree with
    ⟨H, hsub, hHfree, hmax⟩
  exact ⟨H, hsub, hHfree, fun e he hnot ↦ by simpa [isBergeFamilyFree_iff] using hmax e he hnot⟩

/-- Whenever every graph in `F` satisfies `F i ≠ ⊥`, there exists a Berge-`F`-saturated
`k`-uniform hypergraph on `Fin n`. -/
theorem exists_isBergeFamilySaturated_of_forall_ne_bot {F : ∀ i, SimpleGraph (W i)}
    (hF : ∀ i, F i ≠ ⊥) (k n : ℕ) :
    ∃ H : UniformHypergraph k (Fin n), H.IsBergeFamilySaturated F :=
  let ⟨H, _, hsat⟩ := exists_subset_isBergeFamilySaturated_of_isBergeFamilyFree
    (H₀ := empty k (Fin n)) (isBergeFamilyFree_empty_of_forall_ne_bot hF)
  ⟨H, hsat⟩

/-- The **Berge family saturation number**
$\mathrm{sat}_k(n, \mathrm{Berge}\text{-}\mathcal{F})$: the minimum number of hyperedges in a
Berge-`F`-saturated `k`-uniform hypergraph on `Fin n`. -/
noncomputable def bergeFamilySaturationNumber (k n : ℕ) {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) : ℕ :=
  sInf {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.IsBergeFamilySaturated F ∧ #H.edges = m}

/-- Definitional unfolding of `bergeFamilySaturationNumber`. -/
lemma bergeFamilySaturationNumber_def (k n : ℕ) (F : ∀ i, SimpleGraph (W i)) :
    bergeFamilySaturationNumber k n F =
      sInf {m : ℕ | ∃ H : UniformHypergraph k (Fin n),
        H.IsBergeFamilySaturated F ∧ #H.edges = m} := by rfl

/-- Any Berge-`F`-saturated `k`-uniform hypergraph on `Fin n` bounds `bergeFamilySaturationNumber`
from above. -/
lemma bergeFamilySaturationNumber_le_of_isBergeFamilySaturated {n : ℕ}
    {H : UniformHypergraph k (Fin n)} {F : ∀ i, SimpleGraph (W i)}
    (hsat : H.IsBergeFamilySaturated F) :
    bergeFamilySaturationNumber k n F ≤ #H.edges :=
  Nat.sInf_le ⟨H, hsat, rfl⟩

/-- Whenever `∀ i, F i ≠ ⊥`, `bergeFamilySaturationNumber k n F` is attained by a
Berge-`F`-saturated `k`-uniform hypergraph on `Fin n`. -/
theorem exists_isBergeFamilySaturated_card_eq_saturationNumber {F : ∀ i, SimpleGraph (W i)}
    (hF : ∀ i, F i ≠ ⊥) (k n : ℕ) :
    ∃ H : UniformHypergraph k (Fin n),
      H.IsBergeFamilySaturated F ∧ #H.edges = bergeFamilySaturationNumber k n F := by
  rcases exists_isBergeFamilySaturated_of_forall_ne_bot hF k n with ⟨H₀, hsat₀⟩
  exact Nat.sInf_mem (s := {m : ℕ | ∃ H : UniformHypergraph k (Fin n),
    H.IsBergeFamilySaturated F ∧ #H.edges = m}) ⟨#H₀.edges, H₀, hsat₀, rfl⟩

/-- Every Berge family saturation number on `Fin n` is at most `n.choose k`. -/
theorem bergeFamilySaturationNumber_le_choose (k n : ℕ) (F : ∀ i, SimpleGraph (W i)) :
    bergeFamilySaturationNumber k n F ≤ n.choose k := by
  by_cases hne : ∃ H : UniformHypergraph k (Fin n), H.IsBergeFamilySaturated F
  · rcases hne with ⟨H, hsat⟩
    exact (bergeFamilySaturationNumber_le_of_isBergeFamilySaturated hsat).trans
      (by simpa using H.card_edges_le)
  · have hemp : {m : ℕ | ∃ H : UniformHypergraph k (Fin n),
        H.IsBergeFamilySaturated F ∧ #H.edges = m} = ∅ := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨H, hsat, _⟩; exact hne ⟨H, hsat⟩
    rw [bergeFamilySaturationNumber_def, hemp, Nat.sInf_empty]; exact Nat.zero_le _

/-- Reindexed and member-wise isomorphic graph families have the same Berge saturation number. -/
theorem bergeFamilySaturationNumber_congr (k n : ℕ)
    {F₁ : ∀ i, SimpleGraph (W₁ i)} {F₂ : ∀ i, SimpleGraph (W₂ i)}
    (eι : ι₁ ≃ ι₂) (eF : ∀ i, F₁ i ≃g F₂ (eι i)) :
    bergeFamilySaturationNumber k n F₁ = bergeFamilySaturationNumber k n F₂ := by
  rw [bergeFamilySaturationNumber_def, bergeFamilySaturationNumber_def]
  congr 1; ext m; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦ isBergeFamilySaturated_congr_right eι eF

end BergeFamily

/-! ### Singleton / `Unique` reduction to `bergeSaturationNumber` -/

section SingletonReduction

variable {k : ℕ} {V ι : Type*} {W : ι → Type*}

/-- On a `Unique` index type, `ContainsBergeFamily` reduces to `ContainsBerge (F default)`. -/
theorem containsBergeFamily_unique_iff [Unique ι] {H : UniformHypergraph k V}
    {F : ∀ i, SimpleGraph (W i)} :
    H.ContainsBergeFamily F ↔ H.ContainsBerge (F default) :=
  ⟨fun ⟨i, hi⟩ ↦ (Unique.eq_default i) ▸ hi, fun h ↦ ⟨default, h⟩⟩

/-- On a `Unique` index type, `IsBergeFamilyFree` reduces to `IsBergeFree (F default)`. -/
theorem isBergeFamilyFree_unique_iff [Unique ι] {H : UniformHypergraph k V}
    {F : ∀ i, SimpleGraph (W i)} :
    H.IsBergeFamilyFree F ↔ H.IsBergeFree (F default) := by
  rw [isBergeFamilyFree_iff, isBergeFree_iff]
  exact not_congr containsBergeFamily_unique_iff

/-- On a `Unique` index type, `IsBergeFamilySaturated` reduces to
`IsBergeSaturated (F default)`. -/
theorem isBergeFamilySaturated_unique_iff [Unique ι] [DecidableEq V] {H : UniformHypergraph k V}
    {F : ∀ i, SimpleGraph (W i)} :
    H.IsBergeFamilySaturated F ↔ H.IsBergeSaturated (F default) := by
  simp only [isBergeFamilySaturated_iff, isBergeSaturated_iff]
  exact and_congr isBergeFamilyFree_unique_iff
    (forall₃_congr fun _ _ _ ↦ containsBergeFamily_unique_iff)

/-- On a `Unique` index type, `bergeFamilySaturationNumber` equals `bergeSaturationNumber` of
the unique member `F default`. -/
theorem bergeFamilySaturationNumber_unique_eq [Unique ι] (k n : ℕ) (F : ∀ i, SimpleGraph (W i)) :
    bergeFamilySaturationNumber k n F = bergeSaturationNumber k n (F default) := by
  rw [bergeFamilySaturationNumber_def, bergeSaturationNumber_def]
  congr 1; ext m; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦ isBergeFamilySaturated_unique_iff

/-- Specialization of `containsBergeFamily_unique_iff` to `Fin 1`. -/
theorem containsBergeFamily_fin_one_iff {W : Fin 1 → Type*} {H : UniformHypergraph k V}
    {F : ∀ i, SimpleGraph (W i)} :
    H.ContainsBergeFamily F ↔ H.ContainsBerge (F 0) :=
  containsBergeFamily_unique_iff

/-- Specialization of `isBergeFamilyFree_unique_iff` to `Fin 1`. -/
theorem isBergeFamilyFree_fin_one_iff {W : Fin 1 → Type*} {H : UniformHypergraph k V}
    {F : ∀ i, SimpleGraph (W i)} :
    H.IsBergeFamilyFree F ↔ H.IsBergeFree (F 0) :=
  isBergeFamilyFree_unique_iff

/-- Specialization of `isBergeFamilySaturated_unique_iff` to `Fin 1`. -/
theorem isBergeFamilySaturated_fin_one_iff {W : Fin 1 → Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {F : ∀ i, SimpleGraph (W i)} :
    H.IsBergeFamilySaturated F ↔ H.IsBergeSaturated (F 0) :=
  isBergeFamilySaturated_unique_iff

/-- Specialization of `bergeFamilySaturationNumber_unique_eq` to `Fin 1`. -/
theorem bergeFamilySaturationNumber_fin_one_eq (k n : ℕ) {W : Fin 1 → Type*}
    (F : ∀ i, SimpleGraph (W i)) :
    bergeFamilySaturationNumber k n F = bergeSaturationNumber k n (F 0) :=
  bergeFamilySaturationNumber_unique_eq k n F

end SingletonReduction

/-! ### Canonical Open Conjecture: Berge Family Saturation -/

section Conjecture

private lemma map_ne_bot_of_iso {U V : Type*} {G : SimpleGraph U} {G' : SimpleGraph V}
    (e : G ≃g G') (hG : G ≠ ⊥) : G' ≠ ⊥ := by
  intro hbot
  apply hG
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  have hadj' : G'.Adj (e u) (e v) := (e.map_adj_iff).mpr hadj
  subst hbot
  exact hadj'

/-- **Berge Family Saturation Conjecture**: for every uniformity `2 ≤ k` and every nonempty finite
family `F` of finite simple graphs with `F i ≠ ⊥` for all `i`,
$\mathrm{sat}_k(n, \mathrm{Berge}\text{-}\mathcal{F}) = O(n)$ as $n \to \infty$. -/
def BergeFamilySaturationConjecture : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (r : ℕ), 1 ≤ r →
    ∀ (m : Fin r → ℕ) (F : ∀ i : Fin r, SimpleGraph (Fin (m i))),
      (∀ i, F i ≠ ⊥) →
        (fun n ↦ (bergeFamilySaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))

/-- Definitional unfolding of `BergeFamilySaturationConjecture`. -/
lemma bergeFamilySaturationConjecture_def : BergeFamilySaturationConjecture =
    ∀ (k : ℕ), 2 ≤ k → ∀ (r : ℕ), 1 ≤ r →
      ∀ (m : Fin r → ℕ) (F : ∀ i : Fin r, SimpleGraph (Fin (m i))),
        (∀ i, F i ≠ ⊥) →
          (fun n ↦ (bergeFamilySaturationNumber k n F : ℝ)) =O[Filter.atTop]
            (fun n : ℕ ↦ (n : ℝ)) := by rfl

/-- Logical characterization of `BergeFamilySaturationConjecture`. -/
theorem bergeFamilySaturationConjecture_iff : BergeFamilySaturationConjecture ↔
    ∀ (k : ℕ), 2 ≤ k → ∀ (r : ℕ), 1 ≤ r →
      ∀ (m : Fin r → ℕ) (F : ∀ i : Fin r, SimpleGraph (Fin (m i))),
        (∀ i, F i ≠ ⊥) →
          (fun n ↦ (bergeFamilySaturationNumber k n F : ℝ)) =O[Filter.atTop]
            (fun n : ℕ ↦ (n : ℝ)) := by rfl

/-- Assuming `BergeFamilySaturationConjecture`, every nonempty finite family `F` of finite simple
graphs with `F i ≠ ⊥` satisfies $\mathrm{sat}_k(n, \mathrm{Berge}\text{-}\mathcal{F}) = O(n)$ for
every `2 ≤ k`. -/
theorem BergeFamilySaturationConjecture.isBigO_of_finite {k : ℕ} {ι : Type*} [Finite ι]
    [Nonempty ι] {W : ι → Type*} [∀ i, Finite (W i)]
    (hconj : BergeFamilySaturationConjecture) (hk : 2 ≤ k)
    (F : ∀ i, SimpleGraph (W i)) (hF : ∀ i, F i ≠ ⊥) :
    (fun n ↦ (bergeFamilySaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  let eι : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  let m : Fin (Nat.card ι) → ℕ := fun j ↦ Nat.card (W (eι.symm j))
  let eW : ∀ j, W (eι.symm j) ≃ Fin (m j) := fun j ↦ Finite.equivFin (W (eι.symm j))
  let F' : ∀ j : Fin (Nat.card ι), SimpleGraph (Fin (m j)) :=
    fun j ↦ (F (eι.symm j)).map (eW j)
  have hcongr : (fun n ↦ (bergeFamilySaturationNumber k n F : ℝ)) =
      (fun n ↦ (bergeFamilySaturationNumber k n F' : ℝ)) := by
    funext n
    have h1 : bergeFamilySaturationNumber k n (fun j ↦ F (eι.symm j)) =
        bergeFamilySaturationNumber k n F :=
      bergeFamilySaturationNumber_congr k n eι.symm (fun _ ↦ SimpleGraph.Iso.refl)
    have h2 : bergeFamilySaturationNumber k n (fun j ↦ F (eι.symm j)) =
        bergeFamilySaturationNumber k n F' :=
      bergeFamilySaturationNumber_congr k n (Equiv.refl _)
        (fun j ↦ SimpleGraph.Iso.map (eW j) (F (eι.symm j)))
    rw [← h1, h2]
  have hF' : ∀ j, F' j ≠ ⊥ := fun j ↦
    map_ne_bot_of_iso (SimpleGraph.Iso.map (eW j) (F (eι.symm j))) (hF (eι.symm j))
  rw [hcongr]
  exact hconj k hk (Nat.card ι) Nat.card_pos m F' hF'

/-- Universe-polymorphic characterization of `BergeFamilySaturationConjecture` over all finite
nonempty index types `ι : Type v` and finite vertex types `W : ι → Type u`. -/
theorem bergeFamilySaturationConjecture_iff_forall_finite.{u, v} :
    BergeFamilySaturationConjecture ↔
      ∀ (k : ℕ), 2 ≤ k → ∀ (ι : Type v) [Finite ι] [Nonempty ι]
        (W : ι → Type u) [∀ i, Finite (W i)] (F : ∀ i, SimpleGraph (W i)),
        (∀ i, F i ≠ ⊥) →
          (fun n ↦ (bergeFamilySaturationNumber k n F : ℝ)) =O[Filter.atTop]
            (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨fun h k hk _ _ _ _ _ F hF ↦ h.isBigO_of_finite hk F hF, fun h k hk r hr m F hF ↦ ?_⟩
  let ι' : Type v := ULift.{v} (Fin r)
  have : Nonempty ι' := ⟨ULift.up ⟨0, hr⟩⟩
  let W' : ι' → Type u := fun j ↦ ULift.{u} (Fin (m j.down))
  let F' : ∀ j : ι', SimpleGraph (W' j) :=
    fun j ↦ (F j.down).map (Equiv.ulift.symm : Fin (m j.down) ≃ W' j)
  have hcongr : (fun n ↦ (bergeFamilySaturationNumber k n F : ℝ)) =
      (fun n ↦ (bergeFamilySaturationNumber k n F' : ℝ)) := by
    funext n
    exact congrArg Nat.cast (bergeFamilySaturationNumber_congr k n
      (Equiv.ulift.symm : Fin r ≃ ι')
      (fun i ↦ SimpleGraph.Iso.map (Equiv.ulift.symm : Fin (m i) ≃ W' (Equiv.ulift.symm i))
        (F i)))
  have hF' : ∀ j, F' j ≠ ⊥ := fun j ↦
    map_ne_bot_of_iso (SimpleGraph.Iso.map (Equiv.ulift.symm : Fin (m j.down) ≃ W' j) (F j.down))
      (hF j.down)
  rw [hcongr]
  exact h k hk ι' W' F' hF'

/-- Assuming `BergeFamilySaturationConjecture`, the single-graph Berge saturation number
$\mathrm{sat}_k(n, \mathrm{Berge}\text{-}F)$ grows linearly in `n` for every finite graph
`F ≠ ⊥` and every `2 ≤ k`. -/
theorem BergeFamilySaturationConjecture.single_isBigO {k : ℕ} {W : Type*} [Finite W]
    (hconj : BergeFamilySaturationConjecture) (hk : 2 ≤ k) {F : SimpleGraph W} (hF : F ≠ ⊥) :
    (fun n ↦ (bergeSaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have heq : (fun n ↦ (bergeSaturationNumber k n F : ℝ)) =
      (fun n ↦ (bergeFamilySaturationNumber k n (fun _ : Fin 1 ↦ F) : ℝ)) := by
    funext n; rw [bergeFamilySaturationNumber_fin_one_eq]
  rw [heq]
  exact hconj.isBigO_of_finite hk (fun _ : Fin 1 ↦ F) (fun _ ↦ hF)

end Conjecture

/-! ### Non-vacuity witnesses on `Fin 3` -/

section Witnesses

private lemma not_containsBerge_singleEdgeThreeFin3_pathGraph3 :
    ¬ singleEdgeThreeFin3.ContainsBerge (SimpleGraph.pathGraph 3) := by
  intro h
  rcases containsBerge_iff.mp h with ⟨b⟩
  have hle : Fintype.card (SimpleGraph.pathGraph 3).edgeSet ≤
      Fintype.card singleEdgeThreeFin3.edges :=
    Fintype.card_le_of_injective b.toEdge b.toEdge.injective
  have h1 : Fintype.card singleEdgeThreeFin3.edges = 1 := by
    rw [Fintype.card_coe, edges_singleEdgeThreeFin3, card_singleton]
  have h2 : 2 ≤ Fintype.card (SimpleGraph.pathGraph 3).edgeSet := by
    have hne : (⟨s((0 : Fin 3), 1), by simp [SimpleGraph.pathGraph_adj]⟩ :
        (SimpleGraph.pathGraph 3).edgeSet) ≠
        ⟨s(1, 2), by simp [SimpleGraph.pathGraph_adj]⟩ := by decide
    have hcard : #({⟨s((0 : Fin 3), 1), by simp [SimpleGraph.pathGraph_adj]⟩,
        ⟨s(1, 2), by simp [SimpleGraph.pathGraph_adj]⟩} :
        Finset (SimpleGraph.pathGraph 3).edgeSet) = 2 := card_pair hne
    exact hcard ▸ card_le_univ _
  omega

/-- Positive and negative non-vacuity witnesses on `Fin 3` for `ContainsBergeFamily`,
`IsBergeFamilyFree`, `IsBergeFamilySaturated`, and `bergeFamilySaturationNumber`, using the
mixed-order 2-graph family `{(⊤ : SimpleGraph (Fin 3)), (⊤ : SimpleGraph (Fin 2))}` and the
3-vertex 2-graph family `{(⊤ : SimpleGraph (Fin 3)), pathGraph 3}`. -/
theorem exists_nontrivial_bergeFamily_witnesses :
    let Fmix : ∀ b : Bool, SimpleGraph (cond b (Fin 3) (Fin 2)) := fun b ↦
      match b with
      | true => (⊤ : SimpleGraph (Fin 3))
      | false => (⊤ : SimpleGraph (Fin 2))
    let Fup : Fin 2 → SimpleGraph (Fin 3) := fun i ↦
      if i = 0 then (⊤ : SimpleGraph (Fin 3)) else SimpleGraph.pathGraph 3
    singleEdgeThreeFin3.ContainsBergeFamily Fmix ∧
      ¬ singleEdgeThreeFin3.ContainsBergeFamily Fup ∧
      (empty 3 (Fin 3)).IsBergeFamilyFree Fmix ∧
      singleEdgeThreeFin3.IsBergeFamilyFree Fup ∧
      (empty 3 (Fin 3)).IsBergeFamilySaturated Fmix ∧
      singleEdgeThreeFin3.IsBergeFamilySaturated Fup ∧
      ¬ singleEdgeThreeFin3.IsBergeFamilySaturated Fmix ∧
      ¬ (empty 3 (Fin 3)).IsBergeFamilySaturated Fup ∧
      bergeFamilySaturationNumber 3 3 Fmix = 0 ∧
      bergeFamilySaturationNumber 3 3 Fup = 1 := by
  intro Fmix Fup
  have hw := exists_nontrivial_berge_witnesses
  have hmix_pos : singleEdgeThreeFin3.ContainsBergeFamily Fmix := ⟨false, hw.1⟩
  have hup_neg : ¬ singleEdgeThreeFin3.ContainsBergeFamily Fup := by
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hw.2.1 hi
    · exact not_containsBerge_singleEdgeThreeFin3_pathGraph3 hi
  have hmix_empty_free : (empty 3 (Fin 3)).IsBergeFamilyFree Fmix := by
    refine isBergeFamilyFree_empty_of_forall_ne_bot fun b ↦ ?_
    cases b
    · intro h; have : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
      change (⊤ : SimpleGraph (Fin 2)) = ⊥ at h; rw [h] at this; exact this
    · intro h; have : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
      change (⊤ : SimpleGraph (Fin 3)) = ⊥ at h; rw [h] at this; exact this
  have hup_single_free : singleEdgeThreeFin3.IsBergeFamilyFree Fup := hup_neg
  have hmix_empty_sat : (empty 3 (Fin 3)).IsBergeFamilySaturated Fmix := by
    refine ⟨hmix_empty_free, fun e he _ ↦ ?_⟩
    have heq : e = {0, 1, 2} := by rw [eq_univ_of_card e (by simpa using he)]; decide
    have hEq : (empty 3 (Fin 3)).insertEdge e he = singleEdgeThreeFin3 :=
      UniformHypergraph.ext (by simp [heq])
    rw [hEq]; exact hmix_pos
  have hup_single_sat : singleEdgeThreeFin3.IsBergeFamilySaturated Fup := by
    refine ⟨hup_single_free, fun e he hnot ↦ ?_⟩
    have heq : e = {0, 1, 2} := by rw [eq_univ_of_card e (by simpa using he)]; decide
    exact absurd (by simp [heq]) hnot
  have hmix_single_unsat : ¬ singleEdgeThreeFin3.IsBergeFamilySaturated Fmix :=
    fun hsat ↦ hsat.1 hmix_pos
  have hup_empty_unsat : ¬ (empty 3 (Fin 3)).IsBergeFamilySaturated Fup := by
    intro hsat
    have hC := hsat.2 {0, 1, 2} (by decide) (by simp)
    have hEq : (empty 3 (Fin 3)).insertEdge {0, 1, 2} (by decide) = singleEdgeThreeFin3 :=
      UniformHypergraph.ext (by simp)
    rw [hEq] at hC; exact hup_neg hC
  have hsat_mix_zero : bergeFamilySaturationNumber 3 3 Fmix = 0 := by
    have hle := bergeFamilySaturationNumber_le_of_isBergeFamilySaturated hmix_empty_sat
    rw [edges_empty, card_empty] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hsat_up_one : bergeFamilySaturationNumber 3 3 Fup = 1 := by
    apply le_antisymm
    · have hle := bergeFamilySaturationNumber_le_of_isBergeFamilySaturated hup_single_sat
      simpa [edges_singleEdgeThreeFin3] using hle
    · refine le_csInf ⟨1, singleEdgeThreeFin3, hup_single_sat, by simp⟩ ?_
      rintro m ⟨H, hsat, rfl⟩
      by_contra! hlt
      have hcard0 : #H.edges = 0 := Nat.lt_one_iff.mp hlt
      have hEq : H = empty 3 (Fin 3) := UniformHypergraph.ext (by simp [card_eq_zero.mp hcard0])
      rw [hEq] at hsat
      exact hup_empty_unsat hsat
  exact ⟨hmix_pos, hup_neg, hmix_empty_free, hup_single_free, hmix_empty_sat, hup_single_sat,
    hmix_single_unsat, hup_empty_unsat, hsat_mix_zero, hsat_up_one⟩

end Witnesses

end TauCeti.UniformHypergraph
