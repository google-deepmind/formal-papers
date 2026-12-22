/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.HomogeneousPair.CliqueProjection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.HomogeneousPair.InnerGadget
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NotColourable
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.WeightedStableCover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# No proper homogeneous pair in a minimum imperfect graph

A proper homogeneous pair `(A, B)` is a pair of disjoint sets such that every vertex outside `A ∪ B`
is complete or anticomplete to `A`, and the same for `B`, with some extra conditions. This file
shows that a minimum imperfect graph has no proper homogeneous pair. Two small gadget graphs are
perfect, and weighted stable covers of them fit together into a colouring of the whole graph with
`ω` colours, which is impossible.

## Main results

* `false_of_properHomogeneousPair_of_minimumImperfect`: no proper homogeneous pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

private def innerRel {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    (↥(A ∪ B) ⊕ Fin 2) → (↥(A ∪ B) ⊕ Fin 2) → Prop
  | Sum.inl a, Sum.inl b => G.Adj a.val b.val
  | Sum.inl a, Sum.inr i =>
      (i = 0 ∧ a.val ∈ A) ∨ (i = 1 ∧ a.val ∈ B)
  | Sum.inr i, Sum.inl a =>
      (i = 0 ∧ a.val ∈ A) ∨ (i = 1 ∧ a.val ∈ B)
  | Sum.inr i, Sum.inr j =>
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

private lemma innerRel_symm {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    ∀ x y, innerRel G A B x y → innerRel G A B y x := by
  rintro (a | i) (b | j)
  · intro h
    exact h.symm
  · exact id
  · exact id
  · intro h
    rcases h with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩

private lemma innerRel_irrefl {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    Std.Irrefl (innerRel G A B) := by
  constructor
  rintro (a | i)
  · exact G.irrefl
  · fin_cases i <;> simp [innerRel]

private def innerGraph {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    SimpleGraph (↥(A ∪ B) ⊕ Fin 2) where
  Adj := innerRel G A B
  symm := ⟨innerRel_symm G A B⟩
  loopless := innerRel_irrefl G A B

private def outerRel {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    (↥((A ∪ B)ᶜ) ⊕ Fin 4) → (↥((A ∪ B)ᶜ) ⊕ Fin 4) → Prop
  | Sum.inl c, Sum.inl d => G.Adj c.val d.val
  | Sum.inl c, Sum.inr i =>
      (((i = 0 ∨ i = 1) ∧ VertexComplete G c.val A) ∨
        ((i = 2 ∨ i = 3) ∧ VertexComplete G c.val B))
  | Sum.inr i, Sum.inl c =>
      (((i = 0 ∨ i = 1) ∧ VertexComplete G c.val A) ∨
        ((i = 2 ∨ i = 3) ∧ VertexComplete G c.val B))
  | Sum.inr i, Sum.inr j =>
      (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
      (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

private lemma outerRel_symm {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    ∀ x y, outerRel G A B x y → outerRel G A B y x := by
  rintro (c | i) (d | j)
  · intro h
    exact h.symm
  · exact id
  · exact id
  · intro h
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))))

private lemma outerRel_irrefl {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    Std.Irrefl (outerRel G A B) := by
  constructor
  rintro (c | i)
  · exact G.irrefl
  · fin_cases i <;> simp [outerRel]

private def outerGraph {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    SimpleGraph (↥((A ∪ B)ᶜ) ⊕ Fin 4) where
  Adj := outerRel G A B
  symm := ⟨outerRel_symm G A B⟩
  loopless := outerRel_irrefl G A B

private lemma subtypeFinset_card_le_induce_cliqueNum
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (Y X : Set V) (R : Finset ↥Y)
    (hX : ∀ z ∈ R, z.val ∈ X)
    (hclique : ∀ z ∈ R, ∀ t ∈ R, z ≠ t → G.Adj z.val t.val) :
    R.card ≤ (G.induce X).cliqueNum := by
  classical
  let f : ↥R → ↥X := fun z => ⟨z.val.val, hX z.val z.property⟩
  let T : Finset ↥X := Finset.univ.image f
  have hf : Function.Injective f := by
    intro z t h
    exact Subtype.ext (Subtype.ext (congrArg Subtype.val h : (f z).val = (f t).val))
  have hcard : T.card = R.card := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  have hT : (G.induce X).IsClique (T : Set ↥X) := by
    intro z hz t ht hzt
    simp only [T, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hz ht
    rcases hz with ⟨z', rfl⟩
    rcases ht with ⟨t', rfl⟩
    exact hclique z'.val z'.property t'.val t'.property
      (fun h => hzt (congrArg f (Subtype.ext h)))
  rw [← hcard]
  exact hT.card_le_cliqueNum

/-- Every clique of the inner gadget has total weight at most `I1.card + I2.card + I3.card`. -/
private theorem inner_clique_weight_le
    {V : Type*} [Finite V] {k : ℕ}
    (G : SimpleGraph V) {A B : Set V} (hABdisj : Disjoint A B)
    (I1 I2 I3 : Finset (Fin k))
    (hJr : (G.induce (A ∪ B)).cliqueNum ≤ I1.card + I2.card + I3.card)
    (hJp : I2.card + (G.induce A).cliqueNum ≤ I1.card + I2.card + I3.card)
    (hJq : I1.card + (G.induce B).cliqueNum ≤ I1.card + I2.card + I3.card)
    (Q : Finset (↥(A ∪ B) ⊕ Fin 2))
    (hQ : (innerGraph G A B).IsClique (Q : Set (↥(A ∪ B) ⊕ Fin 2))) :
    let wF : (↥(A ∪ B) ⊕ Fin 2) → ℕ := fun x =>
      match x with
      | Sum.inl _ => 1
      | Sum.inr i => if i = 0 then I2.card else I1.card
    (∑ z ∈ Q, wF z) ≤ I1.card + I2.card + I3.card := by
  have := Fintype.ofFinite V
  classical
  intro wF
  let R : Finset ↥(A ∪ B) := Finset.univ.filter fun a => Sum.inl a ∈ Q
  have hRclique : ∀ z ∈ R, ∀ t ∈ R, z ≠ t → G.Adj z.val t.val := by
    intro z hz t ht hzt
    have hzQ : Sum.inl z ∈ Q := by simpa [R] using hz
    have htQ : Sum.inl t ∈ Q := by simpa [R] using ht
    exact hQ hzQ htQ (by simpa using hzt)
  have hsum : (∑ z ∈ Q, wF z) =
      R.card + (if Sum.inr (0 : Fin 2) ∈ Q then I2.card else 0) +
        (if Sum.inr (1 : Fin 2) ∈ Q then I1.card else 0) := by
    calc
      (∑ z ∈ Q, wF z) = ∑ z, if z ∈ Q then wF z else 0 := by simp
      _ = R.card + (if Sum.inr (0 : Fin 2) ∈ Q then I2.card else 0) +
          (if Sum.inr (1 : Fin 2) ∈ Q then I1.card else 0) := by
        rw [Fintype.sum_sum_type]
        simp [R, wF, Fin.sum_univ_two, add_assoc, add_comm, add_left_comm]
  by_cases h0 : Sum.inr (0 : Fin 2) ∈ Q
  · have hRA : ∀ z ∈ R, z.val ∈ A := by
      intro z hz
      have hadj := hQ (by simpa [R] using hz) h0 (by simp)
      simpa [innerGraph, innerRel] using hadj
    by_cases h1 : Sum.inr (1 : Fin 2) ∈ Q
    · have hRB : ∀ z ∈ R, z.val ∈ B := by
        intro z hz
        have hadj := hQ (by simpa [R] using hz) h1 (by simp)
        simpa [innerGraph, innerRel] using hadj
      have hRempty : R = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact Set.disjoint_left.mp hABdisj (hRA z hz) (hRB z hz)
      rw [hsum, ite_eq_left h0, ite_eq_left h1, hRempty]
      simp only [Finset.card_empty, zero_add]
      omega
    · have hRp := subtypeFinset_card_le_induce_cliqueNum G (A ∪ B) A R hRA hRclique
      rw [hsum, ite_eq_left h0, ite_eq_right h1]
      omega
  · by_cases h1 : Sum.inr (1 : Fin 2) ∈ Q
    · have hRB : ∀ z ∈ R, z.val ∈ B := by
        intro z hz
        have hadj := hQ (by simpa [R] using hz) h1 (by simp)
        simpa [innerGraph, innerRel] using hadj
      have hRq := subtypeFinset_card_le_induce_cliqueNum G (A ∪ B) B R hRB hRclique
      rw [hsum, ite_eq_right h0, ite_eq_left h1]
      omega
    · have hRr := subtypeFinset_card_le_induce_cliqueNum G (A ∪ B) (A ∪ B) R
        (fun z _ => z.property) hRclique
      rw [hsum, ite_eq_right h0, ite_eq_right h1]
      omega

/-- A vertex in `A ∪ B` and an adjacent vertex outside `A ∪ B` cannot receive the same colour from
the matched inner and outer stable covers. -/
private theorem false_of_cross_edge_same_color
    {V : Type*} {k omegaF : ℕ}
    {G : SimpleGraph V} {A B : Set V}
    (hAcover : {v : V | VertexComplete G v A} ∪ {v : V | v ∉ A ∧ VertexAnticomplete G v A} =
      (A ∪ B)ᶜ)
    (hBcover : {v : V | VertexComplete G v B} ∪ {v : V | v ∉ B ∧ VertexAnticomplete G v B} =
      (A ∪ B)ᶜ)
    {C : Fin k → Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)}
    (hCstable : ∀ i : Fin k, (outerGraph G A B).IsIndepSet (C i))
    {S : Fin omegaF → Set (↥(A ∪ B) ⊕ Fin 2)}
    (hSstable : ∀ i : Fin omegaF, (innerGraph G A B).IsIndepSet (S i))
    {I1 I2 I3 : Finset (Fin k)}
    (hI1 : ∀ i : Fin k, i ∈ I1 ↔
      (Sum.inr (0 : Fin 4) ∈ C i ∨ Sum.inr (1 : Fin 4) ∈ C i) ∧
      ¬ (Sum.inr (2 : Fin 4) ∈ C i ∨ Sum.inr (3 : Fin 4) ∈ C i))
    (hI2 : ∀ i : Fin k, i ∈ I2 ↔
      ¬ (Sum.inr (0 : Fin 4) ∈ C i ∨ Sum.inr (1 : Fin 4) ∈ C i) ∧
      (Sum.inr (2 : Fin 4) ∈ C i ∨ Sum.inr (3 : Fin 4) ∈ C i))
    (hI3 : ∀ i : Fin k, i ∈ I3 ↔
      (Sum.inr (0 : Fin 4) ∈ C i ∨ Sum.inr (1 : Fin 4) ∈ C i) ∧
      (Sum.inr (2 : Fin 4) ∈ C i ∨ Sum.inr (3 : Fin 4) ∈ C i))
    {v w : V} (hv : v ∈ A ∪ B) (hw : w ∈ (A ∪ B)ᶜ) (hvw : G.Adj v w)
    {c : Fin k} {s : Fin omegaF}
    (hc : Sum.inl ⟨w, hw⟩ ∈ C c) (hs : Sum.inl ⟨v, hv⟩ ∈ S s)
    (hmatch : (c ∈ I1 ∧ Sum.inr (1 : Fin 2) ∈ S s) ∨
      (c ∈ I2 ∧ Sum.inr (0 : Fin 2) ∈ S s) ∨
      c ∈ I3) : False := by
  have hantiA : (Sum.inr (0 : Fin 4) ∈ C c ∨ Sum.inr (1 : Fin 4) ∈ C c) →
      VertexAnticomplete G w A := by
    intro htag
    have hncomp : ¬ VertexComplete G w A := by
      intro hh
      rcases htag with ht | ht
      · exact hCstable c hc ht (by simp) (Or.inl ⟨Or.inl rfl, hh⟩)
      · exact hCstable c hc ht (by simp) (Or.inl ⟨Or.inr rfl, hh⟩)
    have hm : w ∈ {x : V | VertexComplete G x A} ∪ {x : V | x ∉ A ∧ VertexAnticomplete G x A} := by
      rw [hAcover]; exact hw
    rcases hm with hm | hm
    · exact (hncomp hm).elim
    · exact hm.2
  have hantiB : (Sum.inr (2 : Fin 4) ∈ C c ∨ Sum.inr (3 : Fin 4) ∈ C c) →
      VertexAnticomplete G w B := by
    intro htag
    have hncomp : ¬ VertexComplete G w B := by
      intro hh
      rcases htag with ht | ht
      · exact hCstable c hc ht (by simp) (Or.inr ⟨Or.inl rfl, hh⟩)
      · exact hCstable c hc ht (by simp) (Or.inr ⟨Or.inr rfl, hh⟩)
    have hm : w ∈ {x : V | VertexComplete G x B} ∪ {x : V | x ∉ B ∧ VertexAnticomplete G x B} := by
      rw [hBcover]; exact hw
    rcases hm with hm | hm
    · exact (hncomp hm).elim
    · exact hm.2
  rcases hmatch with ⟨hc1, hs1⟩ | ⟨hc2, hs0⟩ | hc3
  · rcases hv with hvA | hvB
    · exact hantiA ((hI1 c).mp hc1).1 v hvA hvw.symm
    · exact hSstable s hs hs1 (by simp) (by simp [innerGraph, innerRel, hvB])
  · rcases hv with hvA | hvB
    · exact hSstable s hs hs0 (by simp) (by simp [innerGraph, innerRel, hvA])
    · exact hantiB ((hI2 c).mp hc2).2 v hvB hvw.symm
  · rcases hv with hvA | hvB
    · exact hantiA ((hI3 c).mp hc3).1 v hvA hvw.symm
    · exact hantiB ((hI3 c).mp hc3).2 v hvB hvw.symm

/-- Embeds inner stable-cover indices into `I1 ∪ I2 ∪ I3` preserving the three tag classes. -/
private theorem exists_inner_color_matching
    {V : Type*} {k omegaF : ℕ}
    {G : SimpleGraph V} {A B : Set V}
    {C : Fin k → Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)}
    {I1 I2 I3 : Finset (Fin k)}
    (hI1 : ∀ i : Fin k, i ∈ I1 ↔
      (Sum.inr (0 : Fin 4) ∈ C i ∨ Sum.inr (1 : Fin 4) ∈ C i) ∧
      ¬ (Sum.inr (2 : Fin 4) ∈ C i ∨ Sum.inr (3 : Fin 4) ∈ C i))
    (hI2 : ∀ i : Fin k, i ∈ I2 ↔
      ¬ (Sum.inr (0 : Fin 4) ∈ C i ∨ Sum.inr (1 : Fin 4) ∈ C i) ∧
      (Sum.inr (2 : Fin 4) ∈ C i ∨ Sum.inr (3 : Fin 4) ∈ C i))
    (hI3 : ∀ i : Fin k, i ∈ I3 ↔
      (Sum.inr (0 : Fin 4) ∈ C i ∨ Sum.inr (1 : Fin 4) ∈ C i) ∧
      (Sum.inr (2 : Fin 4) ∈ C i ∨ Sum.inr (3 : Fin 4) ∈ C i))
    (homegaF : omegaF ≤ I1.card + I2.card + I3.card)
    {S : Fin omegaF → Set (↥(A ∪ B) ⊕ Fin 2)}
    (hSstable : ∀ i : Fin omegaF, (innerGraph G A B).IsIndepSet (S i))
    (hSocc : ∀ z, ({i : Fin omegaF | z ∈ S i} : Set (Fin omegaF)).ncard =
      match z with
      | Sum.inl _ => 1
      | Sum.inr i => if i = 0 then I2.card else I1.card) :
    ∃ φ : Fin omegaF → Fin k, Function.Injective φ ∧
      ∀ s : Fin omegaF,
        (φ s ∈ I1 ∧ Sum.inr (1 : Fin 2) ∈ S s) ∨
        (φ s ∈ I2 ∧ Sum.inr (0 : Fin 2) ∈ S s) ∨
        φ s ∈ I3 := by
  classical
  let T1 : Set (Fin omegaF) := {i | Sum.inr (1 : Fin 2) ∈ S i}
  let T2 : Set (Fin omegaF) := {i | Sum.inr (0 : Fin 2) ∈ S i}
  let T3 : Set (Fin omegaF) := (T1 ∪ T2)ᶜ
  have hT1 : T1.ncard = I1.card := by simpa [T1] using hSocc (Sum.inr (1 : Fin 2))
  have hT2 : T2.ncard = I2.card := by simpa [T2] using hSocc (Sum.inr (0 : Fin 2))
  have hT12 : Disjoint T1 T2 := Set.disjoint_left.mpr fun i hi1 hi2 =>
    hSstable i hi1 hi2 (by simp) (by simp [innerGraph, innerRel])
  have hT3 : T3.ncard ≤ I3.card := by
    have hparts := Set.ncard_add_ncard_compl (T1 ∪ T2)
    rw [Set.ncard_union_eq hT12, hT1, hT2] at hparts
    simp only [Nat.card_fin] at hparts
    dsimp only [T3]
    omega
  let U1 : Set (Fin k) := (I1 : Set (Fin k))
  let U2 : Set (Fin k) := (I2 : Set (Fin k))
  let U3 : Set (Fin k) := (I3 : Set (Fin k))
  have he1card : Fintype.card ↥T1 ≤ Fintype.card ↥U1 := by
    simpa [Set.ncard_eq_toFinset_card', U1] using hT1.le
  have he2card : Fintype.card ↥T2 ≤ Fintype.card ↥U2 := by
    simpa [Set.ncard_eq_toFinset_card', U2] using hT2.le
  have he3card : Fintype.card ↥T3 ≤ Fintype.card ↥U3 := by
    simpa [Set.ncard_eq_toFinset_card', U3] using hT3
  let e1 : ↥T1 ↪ ↥U1 := (Fintype.equivFin T1).toEmbedding.trans
    ((Fin.castLEEmb he1card).trans (Fintype.equivFin U1).symm.toEmbedding)
  let e2 : ↥T2 ↪ ↥U2 := (Fintype.equivFin T2).toEmbedding.trans
    ((Fin.castLEEmb he2card).trans (Fintype.equivFin U2).symm.toEmbedding)
  let e3 : ↥T3 ↪ ↥U3 := (Fintype.equivFin T3).toEmbedding.trans
    ((Fin.castLEEmb he3card).trans (Fintype.equivFin U3).symm.toEmbedding)
  let φ : Fin omegaF → Fin k := fun s =>
    if h1 : s ∈ T1 then (e1 ⟨s, h1⟩).val
    else if h2 : s ∈ T2 then (e2 ⟨s, h2⟩).val
    else (e3 ⟨s, by simp [T3, h1, h2]⟩).val
  have hmem (s : Fin omegaF) :
      (φ s ∈ I1 ∧ s ∈ T1) ∨ (φ s ∈ I2 ∧ s ∈ T2) ∨ (φ s ∈ I3 ∧ s ∈ T3) := by
    by_cases h1 : s ∈ T1
    · exact Or.inl ⟨by simp [φ, h1, U1], h1⟩
    · by_cases h2 : s ∈ T2
      · exact Or.inr (Or.inl ⟨by simp [φ, h1, h2, U2], h2⟩)
      · exact Or.inr (Or.inr ⟨by simp [φ, h1, h2, U3], by simp [T3, h1, h2]⟩)
  have hI12 : Disjoint (I1 : Set (Fin k)) (I2 : Set (Fin k)) :=
    Set.disjoint_left.mpr fun i hi1 hi2 => ((hI2 i).mp hi2).1 ((hI1 i).mp hi1).1
  have hI13 : Disjoint (I1 : Set (Fin k)) (I3 : Set (Fin k)) :=
    Set.disjoint_left.mpr fun i hi1 hi3 => ((hI1 i).mp hi1).2 ((hI3 i).mp hi3).2
  have hI23 : Disjoint (I2 : Set (Fin k)) (I3 : Set (Fin k)) :=
    Set.disjoint_left.mpr fun i hi2 hi3 => ((hI2 i).mp hi2).1 ((hI3 i).mp hi3).1
  refine ⟨φ, fun a b hcol => ?_, fun s => ?_⟩
  · rcases hmem a with ha | ha | ha <;> rcases hmem b with hb | hb | hb
    · have hcol' : (e1 ⟨a, ha.2⟩).val = (e1 ⟨b, hb.2⟩).val := by
        simpa [φ, ha.2, hb.2] using hcol
      exact congrArg Subtype.val (e1.injective (Subtype.ext hcol'))
    · exact (Set.disjoint_left.mp hI12 ha.1 (hcol ▸ hb.1)).elim
    · exact (Set.disjoint_left.mp hI13 ha.1 (hcol ▸ hb.1)).elim
    · exact (Set.disjoint_left.mp hI12 (hcol ▸ hb.1) ha.1).elim
    · have hna : a ∉ T1 := fun h => Set.disjoint_left.mp hT12 h ha.2
      have hnb : b ∉ T1 := fun h => Set.disjoint_left.mp hT12 h hb.2
      have hcol' : (e2 ⟨a, ha.2⟩).val = (e2 ⟨b, hb.2⟩).val := by
        simpa [φ, hna, hnb, ha.2, hb.2] using hcol
      exact congrArg Subtype.val (e2.injective (Subtype.ext hcol'))
    · exact (Set.disjoint_left.mp hI23 ha.1 (hcol ▸ hb.1)).elim
    · exact (Set.disjoint_left.mp hI13 (hcol ▸ hb.1) ha.1).elim
    · exact (Set.disjoint_left.mp hI23 (hcol ▸ hb.1) ha.1).elim
    · have hna : a ∉ T1 ∧ a ∉ T2 := by simpa [T3] using ha.2
      have hnb : b ∉ T1 ∧ b ∉ T2 := by simpa [T3] using hb.2
      have hcol' : (e3 ⟨a, ha.2⟩).val = (e3 ⟨b, hb.2⟩).val := by
        simpa [φ, hna.1, hna.2, hnb.1, hnb.2] using hcol
      exact congrArg Subtype.val (e3.injective (Subtype.ext hcol'))
  · rcases hmem s with hs | hs | hs
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr hs.1)

/-- Matching the stable cover of the inner gadget into the colour classes `I1, I2, I3` of the outer
cover produces a `k`-colouring of `G`. -/
private theorem colorable_of_gadget_covers
    {V : Type*} {k omegaF : ℕ}
    {G : SimpleGraph V} {A B : Set V} (hAB : IsProperHomogeneousPair G A B)
    {C : Fin k → Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)}
    (hCstable : ∀ i : Fin k, (outerGraph G A B).IsIndepSet (C i))
    (hCold : ∀ c : ↥((A ∪ B)ᶜ), ({i : Fin k | Sum.inl c ∈ C i} : Set (Fin k)).ncard = 1)
    {I1 I2 I3 : Finset (Fin k)}
    (hI1 : ∀ i : Fin k, i ∈ I1 ↔
      (Sum.inr (0 : Fin 4) ∈ C i ∨ Sum.inr (1 : Fin 4) ∈ C i) ∧
      ¬ (Sum.inr (2 : Fin 4) ∈ C i ∨ Sum.inr (3 : Fin 4) ∈ C i))
    (hI2 : ∀ i : Fin k, i ∈ I2 ↔
      ¬ (Sum.inr (0 : Fin 4) ∈ C i ∨ Sum.inr (1 : Fin 4) ∈ C i) ∧
      (Sum.inr (2 : Fin 4) ∈ C i ∨ Sum.inr (3 : Fin 4) ∈ C i))
    (hI3 : ∀ i : Fin k, i ∈ I3 ↔
      (Sum.inr (0 : Fin 4) ∈ C i ∨ Sum.inr (1 : Fin 4) ∈ C i) ∧
      (Sum.inr (2 : Fin 4) ∈ C i ∨ Sum.inr (3 : Fin 4) ∈ C i))
    (homegaF : omegaF ≤ I1.card + I2.card + I3.card)
    {S : Fin omegaF → Set (↥(A ∪ B) ⊕ Fin 2)}
    (hSstable : ∀ i : Fin omegaF, (innerGraph G A B).IsIndepSet (S i))
    (hSocc : ∀ z, ({i : Fin omegaF | z ∈ S i} : Set (Fin omegaF)).ncard =
      match z with
      | Sum.inl _ => 1
      | Sum.inr i => if i = 0 then I2.card else I1.card) :
    G.Colorable k := by
  classical
  obtain ⟨-, -, -, hAcover, hBcover, -⟩ := hAB
  obtain ⟨φ, hφinj, hφmatch⟩ :=
    exists_inner_color_matching hI1 hI2 hI3 homegaF hSstable hSocc
  choose cIndex hcIndex using fun c : ↥((A ∪ B)ᶜ) => Set.ncard_eq_one.mp (hCold c)
  choose sIndex hsIndex using fun a : ↥(A ∪ B) =>
    Set.ncard_eq_one.mp (by simpa using hSocc (Sum.inl a))
  have hc_mem (c : ↥((A ∪ B)ᶜ)) : Sum.inl c ∈ C (cIndex c) := by
    have : cIndex c ∈ ({j : Fin k | Sum.inl c ∈ C j} : Set (Fin k)) := by
      rw [hcIndex c]; simp
    exact this
  have hs_mem (a : ↥(A ∪ B)) : Sum.inl a ∈ S (sIndex a) := by
    have : sIndex a ∈ ({j : Fin omegaF | Sum.inl a ∈ S j} : Set (Fin omegaF)) := by
      rw [hsIndex a]; simp
    exact this
  let color : V → Fin k := fun v =>
    if hv : v ∈ A ∪ B then φ (sIndex ⟨v, hv⟩) else cIndex ⟨v, hv⟩
  refine ⟨SimpleGraph.Coloring.mk color fun {v w} hvw heq => ?_⟩
  by_cases hv : v ∈ A ∪ B
  · by_cases hw : w ∈ A ∪ B
    · have hinside : φ (sIndex ⟨v, hv⟩) = φ (sIndex ⟨w, hw⟩) := by
        dsimp only [color] at heq
        rw [dite_eq_left hv, dite_eq_left hw] at heq
        exact heq
      have hsidx := hφinj hinside
      have hne : (⟨v, hv⟩ : ↥(A ∪ B)) ≠ ⟨w, hw⟩ :=
        fun h => G.ne_of_adj hvw (congrArg Subtype.val h)
      have hnot := hSstable (sIndex ⟨v, hv⟩) (hs_mem ⟨v, hv⟩) (hsidx ▸ hs_mem ⟨w, hw⟩)
        (by simpa using hne)
      exact hnot hvw
    · have hci : cIndex ⟨w, hw⟩ = φ (sIndex ⟨v, hv⟩) := by
        dsimp only [color] at heq
        rw [dite_eq_left hv, dite_eq_right hw] at heq
        exact heq.symm
      exact false_of_cross_edge_same_color hAcover hBcover hCstable hSstable hI1 hI2 hI3
        hv hw hvw (hci ▸ hc_mem ⟨w, hw⟩) (hs_mem ⟨v, hv⟩) (hφmatch (sIndex ⟨v, hv⟩))
  · by_cases hw : w ∈ A ∪ B
    · have hci : cIndex ⟨v, hv⟩ = φ (sIndex ⟨w, hw⟩) := by
        dsimp only [color] at heq
        rw [dite_eq_right hv, dite_eq_left hw] at heq
        exact heq
      exact false_of_cross_edge_same_color hAcover hBcover hCstable hSstable hI1 hI2 hI3
        hw hv hvw.symm (hci ▸ hc_mem ⟨v, hv⟩) (hs_mem ⟨w, hw⟩) (hφmatch (sIndex ⟨w, hw⟩))
    · have hci : cIndex ⟨v, hv⟩ = cIndex ⟨w, hw⟩ := by
        dsimp only [color] at heq
        rw [dite_eq_right hv, dite_eq_right hw] at heq
        exact heq
      have hne : (⟨v, hv⟩ : ↥((A ∪ B)ᶜ)) ≠ ⟨w, hw⟩ :=
        fun h => G.ne_of_adj hvw (congrArg Subtype.val h)
      have hnot := hCstable (cIndex ⟨v, hv⟩) (hc_mem ⟨v, hv⟩) (hci ▸ hc_mem ⟨w, hw⟩)
        (by simpa using hne)
      exact hnot hvw

/-- A minimum imperfect graph has no proper homogeneous pair. The stable covers of the inner and
outer gadgets fit together into a colouring of the graph with as many colours as its clique number.
-/
theorem false_of_properHomogeneousPair_of_minimumImperfect
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : MinimumImperfect G)
    (A B : Set V) (hAB : IsProperHomogeneousPair G A B) :
    False := by
  have := Fintype.ofFinite V
  classical
  let F := innerGraph G A B
  let H := outerGraph G A B
  have hFperfect := isPerfect_innerGadget G hG A B hAB F (fun _ _ => Iff.rfl)
  rcases exists_outer_cover_projection G hG A B hAB H (fun _ _ => Iff.rfl) with
    ⟨k, C, I0, I1, I2, I3, -, -, hk, hCstable, -, hCold, -, hI1, hI2, hI3, hJr, hJp, hJq⟩
  let wF : (↥(A ∪ B) ⊕ Fin 2) → ℕ := fun x =>
    match x with
    | Sum.inl _ => 1
    | Sum.inr i => if i = 0 then I2.card else I1.card
  let cliqueWeightsF : Finset ℕ :=
    (@Finset.filter (Finset (↥(A ∪ B) ⊕ Fin 2))
      (fun Q ↦ F.IsClique (Q : Set (↥(A ∪ B) ⊕ Fin 2)))
      (fun _ ↦ Classical.propDecidable _)
      Finset.univ.powerset).image (fun Q ↦ ∑ z ∈ Q, wF z)
  have hcwF : cliqueWeightsF.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [cliqueWeightsF, Finset.mem_image]
    refine ⟨∅, ?_, by simp⟩
    simp
  let omegaF := cliqueWeightsF.max' hcwF
  have homegaF : omegaF ≤ I1.card + I2.card + I3.card := by
    rcases Finset.mem_image.mp (Finset.max'_mem cliqueWeightsF hcwF) with ⟨Q, hQ, hEq⟩
    have hQ' : Q ∈ Finset.univ.powerset ∧ F.IsClique (Q : Set (↥(A ∪ B) ⊕ Fin 2)) := by
      simpa only [Finset.mem_filter] using hQ
    dsimp only [omegaF]
    rw [← hEq]
    exact inner_clique_weight_le G hAB.1 I1 I2 I3 hJr hJp hJq Q hQ'.2
  obtain ⟨S, hSstable, hSocc⟩ : ∃ S : Fin omegaF → Set (↥(A ∪ B) ⊕ Fin 2),
      (∀ i, Set.Pairwise (S i) (fun x y ↦ ¬ F.Adj x y)) ∧
      ∀ z, {i | z ∈ S i}.ncard = wF z :=
    exists_weighted_stable_cover F wF hFperfect
  have hcolk : G.Colorable k :=
    colorable_of_gadget_covers hAB hCstable hCold hI1 hI2 hI3 homegaF hSstable hSocc
  apply not_colorable_cliqueNum hG
  exact ⟨G.recolorOfCardLE (by simpa using hk) hcolk.some⟩

end PaperLib.PerfectGraph
