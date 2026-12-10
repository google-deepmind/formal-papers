/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.HomogeneousPair.OuterGadget
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.WeightedStableCover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Projecting the cover of the outer gadget

A proper homogeneous pair `(A, B)` is a pair of disjoint sets such that every vertex outside `A ∪ B`
is complete or anticomplete to `A`, and the same for `B`, with some extra conditions. This file
takes a weighted stable cover of the outer gadget and projects it to the original graph. The result
is a family of stable sets of the right size, and the number of sets meeting each of the four new
vertices satisfies the three counting bounds that the final colouring needs.

## Main results

* `exists_outer_cover_projection`: the projected family

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The clique number of a disjoint union is at most the sum of the two clique numbers. -/
private theorem cliqueNum_union_le_add {V : Type*} [Finite V]
    (G : SimpleGraph V) {A B : Set V} (hABdisj : Disjoint A B) :
    (G.induce (A ∪ B)).cliqueNum ≤ (G.induce A).cliqueNum + (G.induce B).cliqueNum := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨RAB, hRABsub, hRABclique, hRABcard⟩ := exists_clique_card_eq_cliqueNum G (A ∪ B)
  let RA' := RAB.filter (fun x ↦ x ∈ A)
  let RB' := RAB.filter (fun x ↦ x ∈ B)
  have hRA'le : RA'.card ≤ (G.induce A).cliqueNum :=
    card_le_cliqueNum_induce G (fun _ hx => (Finset.mem_filter.mp hx).2)
      (hRABclique.subset fun _ hx => (Finset.mem_filter.mp hx).1)
  have hRB'le : RB'.card ≤ (G.induce B).cliqueNum :=
    card_le_cliqueNum_induce G (fun _ hx => (Finset.mem_filter.mp hx).2)
      (hRABclique.subset fun _ hx => (Finset.mem_filter.mp hx).1)
  have hdisj : Disjoint RA' RB' := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact Set.disjoint_left.mp hABdisj
      (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
  have hunion : RA' ∪ RB' = RAB := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_filter.mp hx).1
    · intro hx
      rcases hRABsub hx with hxA | hxB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hxB⟩)
  rw [← hRABcard, ← hunion, Finset.card_union_of_disjoint hdisj]
  omega

/-- A clique in `(A ∪ B)ᶜ` and a clique in `A ∪ B` that are complete to each other combine to a
clique of `G`. -/
private theorem card_add_le_cliqueNum_of_complete {V : Type*} [Finite V]
    (G : SimpleGraph V) {A B : Set V}
    (Csub : Finset ↥((A ∪ B)ᶜ))
    (hCclique : ∀ c ∈ Csub, ∀ d ∈ Csub, c ≠ d → G.Adj c.1 d.1)
    (R : Finset V) (hRsub : (↑R : Set V) ⊆ A ∪ B) (hRclique : G.IsClique (↑R : Set V))
    (hcross : ∀ c ∈ Csub, ∀ a ∈ R, G.Adj c.1 a) :
    Csub.card + R.card ≤ G.cliqueNum := by
  have := Fintype.ofFinite V
  classical
  let valEmb : ↥((A ∪ B)ᶜ) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let Cold : Finset V := Csub.map valEmb
  have hColdcard : Cold.card = Csub.card := by simp [Cold]
  have hColdclique : G.IsClique (↑Cold : Set V) := by
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨c, hc, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨d, hd, rfl⟩
    exact hCclique c hc d hd (fun h => hxy (congrArg Subtype.val h))
  have hdisj : Disjoint Cold R := by
    rw [Finset.disjoint_left]
    intro x hxCold hxR
    rcases Finset.mem_map.mp hxCold with ⟨c, -, rfl⟩
    exact c.2 (hRsub hxR)
  have hunionClique : G.IsClique (↑(Cold ∪ R) : Set V) := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxC | hxR <;>
      rcases Finset.mem_union.mp hy with hyC | hyR
    · exact hColdclique hxC hyC hxy
    · rcases Finset.mem_map.mp hxC with ⟨c, hc, rfl⟩
      exact hcross c hc y hyR
    · rcases Finset.mem_map.mp hyC with ⟨c, hc, rfl⟩
      exact (hcross c hc x hxR).symm
    · exact hRclique hxR hyR hxy
  have hle := hunionClique.card_le_cliqueNum
  rw [Finset.card_union_of_disjoint hdisj, hColdcard] at hle
  exact hle

/-- Arithmetic bound for the weighted clique sum in the outer gadget over all valid subsets of the
four gadget vertices. -/
private lemma outer_weight_bound {c p q r m : ℕ} {b0 b1 b2 b3 : Prop}
    [Decidable b0] [Decidable b1] [Decidable b2] [Decidable b3]
    (hp : p ≤ r) (hq : q ≤ r) (hr : r ≤ p + q)
    (h01 : ¬ (b0 ∧ b1)) (h02 : ¬ (b0 ∧ b2)) (h23 : ¬ (b2 ∧ b3))
    (hOld : c ≤ m)
    (hA : b0 ∨ b1 → c + p ≤ m) (hB : b2 ∨ b3 → c + q ≤ m)
    (hAB : b0 ∨ b1 → b2 ∨ b3 → c + r ≤ m) :
    c + (if b0 then p else 0) + (if b1 then r - q else 0) +
      (if b2 then q else 0) + (if b3 then r - p else 0) ≤ m := by
  by_cases hb0 : b0 <;> by_cases hb1 : b1 <;> by_cases hb2 : b2 <;> by_cases hb3 : b3 <;>
    simp only [hb0, hb1, hb2, hb3, ↓reduceIte]
  all_goals first
    | exact (h01 ⟨hb0, hb1⟩).elim
    | exact (h02 ⟨hb0, hb2⟩).elim
    | exact (h23 ⟨hb2, hb3⟩).elim
    | (have := hAB (Or.inl hb0) (Or.inr hb3); omega)
    | (have := hAB (Or.inr hb1) (Or.inl hb2); omega)
    | (have := hAB (Or.inr hb1) (Or.inr hb3); omega)
    | (have := hA (Or.inl hb0); omega)
    | (have := hA (Or.inr hb1); omega)
    | (have := hB (Or.inl hb2); omega)
    | (have := hB (Or.inr hb3); omega)
    | omega

/-- Every clique of the outer gadget has total weight at most the clique number of `G`. -/
private theorem weighted_clique_le_cliqueNum {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B : Set V) (hABdisj : Disjoint A B)
    (H : SimpleGraph (↥((A ∪ B)ᶜ) ⊕ Fin 4))
    (hH : ∀ x y, H.Adj x y ↔
      match x, y with
      | Sum.inl c, Sum.inl d => G.Adj c.1 d.1
      | Sum.inl c, Sum.inr i =>
          (((i = 0 ∨ i = 1) ∧ VertexComplete G c.1 A) ∨
            ((i = 2 ∨ i = 3) ∧ VertexComplete G c.1 B))
      | Sum.inr i, Sum.inl c =>
          (((i = 0 ∨ i = 1) ∧ VertexComplete G c.1 A) ∨
            ((i = 2 ∨ i = 3) ∧ VertexComplete G c.1 B))
      | Sum.inr i, Sum.inr j =>
          (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
          (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨
          (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
    (Q : Finset (↥((A ∪ B)ᶜ) ⊕ Fin 4))
    (hQ : H.IsClique (↑Q : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4))) :
    let p := (G.induce A).cliqueNum
    let q := (G.induce B).cliqueNum
    let r := (G.induce (A ∪ B)).cliqueNum
    let w : (↥((A ∪ B)ᶜ) ⊕ Fin 4) → ℕ := fun x =>
      match x with
      | Sum.inl _ => 1
      | Sum.inr i =>
          if i = 0 then p
          else if i = 1 then r - q
          else if i = 2 then q
          else r - p
    (∑ x ∈ Q, w x) ≤ G.cliqueNum := by
  have := Fintype.ofFinite V
  classical
  intro p q r w
  obtain ⟨RAB, hRABsub, hRABclique, hRABcard⟩ := exists_clique_card_eq_cliqueNum G (A ∪ B)
  obtain ⟨RA, hRAsub, hRAclique, hRAcard⟩ := exists_clique_card_eq_cliqueNum G A
  obtain ⟨RB, hRBsub, hRBclique, hRBcard⟩ := exists_clique_card_eq_cliqueNum G B
  let Csub : Finset ↥((A ∪ B)ᶜ) := Finset.univ.filter (fun c ↦ Sum.inl c ∈ Q)
  have hcQ : ∀ {c : ↥((A ∪ B)ᶜ)}, c ∈ Csub → Sum.inl c ∈ Q := fun hc => by simpa [Csub] using hc
  have hCclique : ∀ c ∈ Csub, ∀ d ∈ Csub, c ≠ d → G.Adj c.1 d.1 := fun c hc d hd hcd =>
    (hH (Sum.inl c) (Sum.inl d)).mp (hQ (hcQ hc) (hcQ hd) (by simpa using hcd))
  have hcompA : (Sum.inr (0 : Fin 4) ∈ Q ∨ Sum.inr (1 : Fin 4) ∈ Q) →
      ∀ c ∈ Csub, VertexComplete G c.1 A := by
    rintro (h0 | h1) c hc
    · simpa using (hH (Sum.inl c) (Sum.inr 0)).mp (hQ (hcQ hc) h0 (by simp))
    · simpa using (hH (Sum.inl c) (Sum.inr 1)).mp (hQ (hcQ hc) h1 (by simp))
  have hcompB : (Sum.inr (2 : Fin 4) ∈ Q ∨ Sum.inr (3 : Fin 4) ∈ Q) →
      ∀ c ∈ Csub, VertexComplete G c.1 B := by
    rintro (h2 | h3) c hc
    · simpa using (hH (Sum.inl c) (Sum.inr 2)).mp (hQ (hcQ hc) h2 (by simp))
    · simpa using (hH (Sum.inl c) (Sum.inr 3)).mp (hQ (hcQ hc) h3 (by simp))
  have hsum : (∑ x ∈ Q, w x) =
      Csub.card + (if Sum.inr (0 : Fin 4) ∈ Q then p else 0) +
        (if Sum.inr (1 : Fin 4) ∈ Q then r - q else 0) +
        (if Sum.inr (2 : Fin 4) ∈ Q then q else 0) +
        (if Sum.inr (3 : Fin 4) ∈ Q then r - p else 0) := by
    calc
      (∑ x ∈ Q, w x) = ∑ x, if x ∈ Q then w x else 0 := by simp
      _ = Csub.card + (if Sum.inr (0 : Fin 4) ∈ Q then p else 0) +
          (if Sum.inr (1 : Fin 4) ∈ Q then r - q else 0) +
          (if Sum.inr (2 : Fin 4) ∈ Q then q else 0) +
          (if Sum.inr (3 : Fin 4) ∈ Q then r - p else 0) := by
        rw [Fintype.sum_sum_type]
        have hleft : (∑ c : ↥((A ∪ B)ᶜ),
            if Sum.inl c ∈ Q then w (Sum.inl c) else 0) = Csub.card := by simp [Csub, w]
        rw [hleft, Fin.sum_univ_four]
        simp only [w, ↓reduceIte, Fin.isValue, Fin.reduceEq]
        ac_rfl
  rw [hsum]
  refine outer_weight_bound
    (b0 := Sum.inr (0 : Fin 4) ∈ Q) (b1 := Sum.inr (1 : Fin 4) ∈ Q)
    (b2 := Sum.inr (2 : Fin 4) ∈ Q) (b3 := Sum.inr (3 : Fin 4) ∈ Q)
    (cliqueNum_induce_mono G Set.subset_union_left)
    (cliqueNum_induce_mono G Set.subset_union_right) (cliqueNum_union_le_add G hABdisj)
    (fun ⟨h0, h1⟩ => by have := (hH _ _).mp (hQ h0 h1 (by simp)); omega)
    (fun ⟨h0, h2⟩ => by have := (hH _ _).mp (hQ h0 h2 (by simp)); omega)
    (fun ⟨h2, h3⟩ => by have := (hH _ _).mp (hQ h2 h3 (by simp)); omega)
    (by
      simpa using card_add_le_cliqueNum_of_complete G Csub hCclique ∅
        (by simp) (by simp) (by simp))
    (fun ht => by
      simpa [p, hRAcard] using card_add_le_cliqueNum_of_complete G Csub hCclique RA
        (hRAsub.trans Set.subset_union_left) hRAclique
        (fun c hc a ha => hcompA ht c hc a (hRAsub ha)))
    (fun ht => by
      simpa [q, hRBcard] using card_add_le_cliqueNum_of_complete G Csub hCclique RB
        (hRBsub.trans Set.subset_union_right) hRBclique
        (fun c hc b hb => hcompB ht c hc b (hRBsub hb)))
    (fun htA htB => by
      simpa [r, hRABcard] using card_add_le_cliqueNum_of_complete G Csub hCclique RAB
        hRABsub hRABclique (fun c hc a ha => by
          rcases hRABsub ha with haA | haB
          · exact hcompA htA c hc a haA
          · exact hcompB htB c hc a haB))

/-- Partitioning the stable sets of a weighted cover of the outer gadget by which gadget vertices
they contain yields the three counting bounds needed for the colouring. -/
private theorem exists_cover_partition_bounds {V : Type*}
    (G : SimpleGraph V) (A B : Set V)
    (H : SimpleGraph (↥((A ∪ B)ᶜ) ⊕ Fin 4))
    (hH : ∀ x y, H.Adj x y ↔
      match x, y with
      | Sum.inl c, Sum.inl d => G.Adj c.1 d.1
      | Sum.inl c, Sum.inr i =>
          (((i = 0 ∨ i = 1) ∧ VertexComplete G c.1 A) ∨
            ((i = 2 ∨ i = 3) ∧ VertexComplete G c.1 B))
      | Sum.inr i, Sum.inl c =>
          (((i = 0 ∨ i = 1) ∧ VertexComplete G c.1 A) ∨
            ((i = 2 ∨ i = 3) ∧ VertexComplete G c.1 B))
      | Sum.inr i, Sum.inr j =>
          (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
          (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨
          (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
    {k p q r : ℕ} (cover : Fin k → Set (↥((A ∪ B)ᶜ) ⊕ Fin 4))
    (hstable : ∀ i : Fin k, H.IsIndepSet (cover i))
    (h0 : ({i : Fin k | Sum.inr (0 : Fin 4) ∈ cover i} : Set (Fin k)).ncard = p)
    (h2 : ({i : Fin k | Sum.inr (2 : Fin 4) ∈ cover i} : Set (Fin k)).ncard = q)
    (h3 : ({i : Fin k | Sum.inr (3 : Fin 4) ∈ cover i} : Set (Fin k)).ncard = r - p) :
    ∃ I0 I1 I2 I3 : Finset (Fin k),
      (∀ i : Fin k, i ∈ I0 ↔
        ¬ (Sum.inr (0 : Fin 4) ∈ cover i ∨ Sum.inr (1 : Fin 4) ∈ cover i) ∧
        ¬ (Sum.inr (2 : Fin 4) ∈ cover i ∨ Sum.inr (3 : Fin 4) ∈ cover i)) ∧
      (∀ i : Fin k, i ∈ I1 ↔
        (Sum.inr (0 : Fin 4) ∈ cover i ∨ Sum.inr (1 : Fin 4) ∈ cover i) ∧
        ¬ (Sum.inr (2 : Fin 4) ∈ cover i ∨ Sum.inr (3 : Fin 4) ∈ cover i)) ∧
      (∀ i : Fin k, i ∈ I2 ↔
        ¬ (Sum.inr (0 : Fin 4) ∈ cover i ∨ Sum.inr (1 : Fin 4) ∈ cover i) ∧
        (Sum.inr (2 : Fin 4) ∈ cover i ∨ Sum.inr (3 : Fin 4) ∈ cover i)) ∧
      (∀ i : Fin k, i ∈ I3 ↔
        (Sum.inr (0 : Fin 4) ∈ cover i ∨ Sum.inr (1 : Fin 4) ∈ cover i) ∧
        (Sum.inr (2 : Fin 4) ∈ cover i ∨ Sum.inr (3 : Fin 4) ∈ cover i)) ∧
      r ≤ I1.card + I2.card + I3.card ∧
      I2.card + p ≤ I1.card + I2.card + I3.card ∧
      I1.card + q ≤ I1.card + I2.card + I3.card := by
  classical
  let first : Fin k → Prop := fun i ↦
    Sum.inr (0 : Fin 4) ∈ cover i ∨ Sum.inr (1 : Fin 4) ∈ cover i
  let second : Fin k → Prop := fun i ↦
    Sum.inr (2 : Fin 4) ∈ cover i ∨ Sum.inr (3 : Fin 4) ∈ cover i
  let I0 := Finset.univ.filter (fun i ↦ ¬ first i ∧ ¬ second i)
  let I1 := Finset.univ.filter (fun i ↦ first i ∧ ¬ second i)
  let I2 := Finset.univ.filter (fun i ↦ ¬ first i ∧ second i)
  let I3 := Finset.univ.filter (fun i ↦ first i ∧ second i)
  have hI0 (i : Fin k) : i ∈ I0 ↔ ¬ first i ∧ ¬ second i := by simp [I0]
  have hI1 (i : Fin k) : i ∈ I1 ↔ first i ∧ ¬ second i := by simp [I1]
  have hI2 (i : Fin k) : i ∈ I2 ↔ ¬ first i ∧ second i := by simp [I2]
  have hI3 (i : Fin k) : i ∈ I3 ↔ first i ∧ second i := by simp [I3]
  have hI13 : Disjoint I1 I3 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi3
    exact (hI1 i).mp hi1 |>.2 ((hI3 i).mp hi3).2
  have hI23 : Disjoint I2 I3 := by
    rw [Finset.disjoint_left]
    intro i hi2 hi3
    exact (hI2 i).mp hi2 |>.1 ((hI3 i).mp hi3).1
  let T0 := Finset.univ.filter (fun i : Fin k ↦ Sum.inr (0 : Fin 4) ∈ cover i)
  let T2 := Finset.univ.filter (fun i : Fin k ↦ Sum.inr (2 : Fin 4) ∈ cover i)
  let T3 := Finset.univ.filter (fun i : Fin k ↦ Sum.inr (3 : Fin 4) ∈ cover i)
  have hT0card : T0.card = p := by simpa [T0, Set.ncard_eq_toFinset_card'] using h0
  have hT2card : T2.card = q := by simpa [T2, Set.ncard_eq_toFinset_card'] using h2
  have hT3card : T3.card = r - p := by simpa [T3, Set.ncard_eq_toFinset_card'] using h3
  have hT0sub : T0 ⊆ I1 ∪ I3 := by
    intro i hi
    have hfirst : first i := Or.inl (by simpa [T0] using hi)
    by_cases hs : second i
    · exact Finset.mem_union_right _ ((hI3 i).mpr ⟨hfirst, hs⟩)
    · exact Finset.mem_union_left _ ((hI1 i).mpr ⟨hfirst, hs⟩)
  have hT2sub : T2 ⊆ I2 ∪ I3 := by
    intro i hi
    have hsecond : second i := Or.inl (by simpa [T2] using hi)
    by_cases hf : first i
    · exact Finset.mem_union_right _ ((hI3 i).mpr ⟨hf, hsecond⟩)
    · exact Finset.mem_union_left _ ((hI2 i).mpr ⟨hf, hsecond⟩)
  have hT3sub : T3 ⊆ I2 := by
    intro i hi
    have hi3 : Sum.inr (3 : Fin 4) ∈ cover i := by simpa [T3] using hi
    have hnfirst : ¬ first i := by
      rintro (hi0 | hi1)
      · exact hstable i hi3 hi0 (by simp) ((hH _ _).mpr (by simp))
      · exact hstable i hi3 hi1 (by simp) ((hH _ _).mpr (by simp))
    exact (hI2 i).mpr ⟨hnfirst, Or.inr hi3⟩
  have hp_count : p ≤ I1.card + I3.card := by
    have hc := Finset.card_le_card hT0sub
    rw [hT0card, Finset.card_union_of_disjoint hI13] at hc
    exact hc
  have hq_count : q ≤ I2.card + I3.card := by
    have hc := Finset.card_le_card hT2sub
    rw [hT2card, Finset.card_union_of_disjoint hI23] at hc
    exact hc
  have hrp_count : r - p ≤ I2.card := by
    have hc := Finset.card_le_card hT3sub
    rwa [hT3card] at hc
  refine ⟨I0, I1, I2, I3, ?_, ?_, ?_, ?_, by omega, by omega, by omega⟩
  · intro i; simpa [first, second] using hI0 i
  · intro i; simpa [first, second] using hI1 i
  · intro i; simpa [first, second] using hI2 i
  · intro i; simpa [first, second] using hI3 i

/-- Let `(A, B)` be a proper homogeneous pair in a minimum imperfect graph with outer gadget `H`. A
weighted stable cover of `H` projects to a family of stable sets of the original graph of size its
clique number, and the incidences of the four new vertices satisfy the three counting bounds used to
assemble the colouring. -/
theorem exists_outer_cover_projection
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : MinimumImperfect G)
    (A B : Set V) (hAB : IsProperHomogeneousPair G A B)
    (H : SimpleGraph (↥((A ∪ B)ᶜ) ⊕ Fin 4))
    (hH : ∀ x y, H.Adj x y ↔
      match x, y with
      | Sum.inl c, Sum.inl d => G.Adj c.1 d.1
      | Sum.inl c, Sum.inr i =>
          (((i = 0 ∨ i = 1) ∧ VertexComplete G c.1 A) ∨
            ((i = 2 ∨ i = 3) ∧ VertexComplete G c.1 B))
      | Sum.inr i, Sum.inl c =>
          (((i = 0 ∨ i = 1) ∧ VertexComplete G c.1 A) ∨
            ((i = 2 ∨ i = 3) ∧ VertexComplete G c.1 B))
      | Sum.inr i, Sum.inr j =>
          (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
          (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨
          (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) :
    let p := (G.induce A).cliqueNum
    let q := (G.induce B).cliqueNum
    let r := (G.induce (A ∪ B)).cliqueNum
    let w : (↥((A ∪ B)ᶜ) ⊕ Fin 4) → ℕ := fun x =>
      match x with
      | Sum.inl _ => 1
      | Sum.inr i =>
          if i = 0 then p
          else if i = 1 then r - q
          else if i = 2 then q
          else r - p
    ∃ (k : ℕ)
        (cover : Fin k → Set (↥((A ∪ B)ᶜ) ⊕ Fin 4))
        (I0 I1 I2 I3 : Finset (Fin k)),
      (∀ Q : Finset (↥((A ∪ B)ᶜ) ⊕ Fin 4),
          H.IsClique (↑Q : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)) →
            (∑ x ∈ Q, w x) ≤ k) ∧
      (∃ Q : Finset (↥((A ∪ B)ᶜ) ⊕ Fin 4),
          H.IsClique (↑Q : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)) ∧
            (∑ x ∈ Q, w x) = k) ∧
      k ≤ G.cliqueNum ∧
      (∀ i : Fin k, H.IsIndepSet (cover i)) ∧
      (∀ x : ↥((A ∪ B)ᶜ) ⊕ Fin 4,
          ({i : Fin k | x ∈ cover i} : Set (Fin k)).ncard = w x) ∧
      (∀ c : ↥((A ∪ B)ᶜ),
          ({i : Fin k | Sum.inl c ∈ cover i} : Set (Fin k)).ncard = 1) ∧
      (∀ i : Fin k, i ∈ I0 ↔
        ¬ (Sum.inr (0 : Fin 4) ∈ cover i ∨ Sum.inr (1 : Fin 4) ∈ cover i) ∧
        ¬ (Sum.inr (2 : Fin 4) ∈ cover i ∨ Sum.inr (3 : Fin 4) ∈ cover i)) ∧
      (∀ i : Fin k, i ∈ I1 ↔
        (Sum.inr (0 : Fin 4) ∈ cover i ∨ Sum.inr (1 : Fin 4) ∈ cover i) ∧
        ¬ (Sum.inr (2 : Fin 4) ∈ cover i ∨ Sum.inr (3 : Fin 4) ∈ cover i)) ∧
      (∀ i : Fin k, i ∈ I2 ↔
        ¬ (Sum.inr (0 : Fin 4) ∈ cover i ∨ Sum.inr (1 : Fin 4) ∈ cover i) ∧
        (Sum.inr (2 : Fin 4) ∈ cover i ∨ Sum.inr (3 : Fin 4) ∈ cover i)) ∧
      (∀ i : Fin k, i ∈ I3 ↔
        (Sum.inr (0 : Fin 4) ∈ cover i ∨ Sum.inr (1 : Fin 4) ∈ cover i) ∧
        (Sum.inr (2 : Fin 4) ∈ cover i ∨ Sum.inr (3 : Fin 4) ∈ cover i)) ∧
      r ≤ I1.card + I2.card + I3.card ∧
      I2.card + p ≤ I1.card + I2.card + I3.card ∧
      I1.card + q ≤ I1.card + I2.card + I3.card := by
  have := Fintype.ofFinite V
  classical
  intro p q r w
  let cliqueWeights : Finset ℕ :=
    (@Finset.filter (Finset (↥((A ∪ B)ᶜ) ⊕ Fin 4))
      (fun Q ↦ H.IsClique (Q : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)))
      (fun _ ↦ Classical.propDecidable _)
      Finset.univ.powerset).image (fun Q ↦ ∑ z ∈ Q, w z)
  let hnonempty : cliqueWeights.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [cliqueWeights, Finset.mem_image]
    refine ⟨∅, ?_, by simp⟩
    simp
  let k := cliqueWeights.max' hnonempty
  have hweight_le_k : ∀ Q : Finset (↥((A ∪ B)ᶜ) ⊕ Fin 4),
      H.IsClique (↑Q : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)) → (∑ x ∈ Q, w x) ≤ k := by
    intro Q hQ
    apply Finset.le_max' cliqueWeights
    refine Finset.mem_image.mpr ⟨Q, ?_, rfl⟩
    simpa [cliqueWeights] using hQ
  obtain ⟨Qmax, hQmaxClique, hQmaxWeight⟩ : ∃ Q : Finset (↥((A ∪ B)ᶜ) ⊕ Fin 4),
      H.IsClique (↑Q : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)) ∧ (∑ x ∈ Q, w x) = k := by
    rcases Finset.mem_image.mp (Finset.max'_mem cliqueWeights hnonempty) with ⟨Q, hQ, hQweight⟩
    have hQ' : Q ∈ Finset.univ.powerset ∧ H.IsClique (↑Q : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)) := by
      simpa only [Finset.mem_filter] using hQ
    exact ⟨Q, hQ'.2, hQweight⟩
  have hk_le : k ≤ G.cliqueNum := by
    rw [← hQmaxWeight]
    exact weighted_clique_le_cliqueNum G A B hAB.1 H hH Qmax hQmaxClique
  have hHperfect := isPerfect_outerGadget G hG A B hAB H hH
  obtain ⟨cover, hstable, hocc⟩ : ∃ cover : Fin k → Set (↥((A ∪ B)ᶜ) ⊕ Fin 4),
      (∀ i, Set.Pairwise (cover i) (fun x y ↦ ¬ H.Adj x y)) ∧
      ∀ x, {i | x ∈ cover i}.ncard = w x :=
    exists_weighted_stable_cover H w hHperfect
  obtain ⟨I0, I1, I2, I3, hI0, hI1, hI2, hI3, hcr, hcp, hcq⟩ :=
    exists_cover_partition_bounds G A B H hH cover hstable
      (by simpa [w] using hocc (Sum.inr (0 : Fin 4)))
      (by simpa [w] using hocc (Sum.inr (2 : Fin 4)))
      (by simpa [w] using hocc (Sum.inr (3 : Fin 4)))
  refine ⟨k, cover, I0, I1, I2, I3, hweight_le_k, ⟨Qmax, hQmaxClique, hQmaxWeight⟩, hk_le,
    hstable, hocc, ?_, hI0, hI1, hI2, hI3, hcr, hcp, hcq⟩
  intro c
  simpa [w] using hocc (Sum.inl c)

end PaperLib.PerfectGraph
