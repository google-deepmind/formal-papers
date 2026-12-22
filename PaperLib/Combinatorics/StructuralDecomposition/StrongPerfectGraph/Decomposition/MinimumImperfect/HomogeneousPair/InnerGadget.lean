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
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NoAntitwins
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import Mathlib.Basic.Finite.Sum
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# The inner gadget is perfect

A proper homogeneous pair `(A, B)` is a pair of disjoint sets such that every vertex outside `A ∪ B`
is complete or anticomplete to `A`, and the same for `B`, with some extra conditions. The inner
gadget keeps `A ∪ B` and adds two adjacent vertices `x₁` and `x₂`, with `x₁` complete to `A` and
`x₂` complete to `B`. This file shows that the inner gadget of a proper homogeneous pair in a
minimum imperfect graph is perfect. It is smaller than the graph and Berge, and the absence of
antitwins is used to check this.

## Main results

* `isPerfect_innerGadget`: the inner gadget is perfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A minimally imperfect induced subgraph of the inner gadget cannot contain both new vertices,
because they would be antitwins. -/
private theorem not_both_inr_of_minimal_imperfect {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B : Set V} (hABdisj : Disjoint A B)
    {F : SimpleGraph (↥(A ∪ B) ⊕ Fin 2)}
    (hF : ∀ x y, F.Adj x y ↔
      match x, y with
      | Sum.inl a, Sum.inl b => G.Adj a.val b.val
      | Sum.inl a, Sum.inr i => (i = 0 ∧ a.val ∈ A) ∨ (i = 1 ∧ a.val ∈ B)
      | Sum.inr i, Sum.inl a => (i = 0 ∧ a.val ∈ A) ∨ (i = 1 ∧ a.val ∈ B)
      | Sum.inr i, Sum.inr j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    {X : Set (↥(A ∪ B) ⊕ Fin 2)} (hXnonperfect : ¬ (F.induce X).IsPerfect)
    (hXproper : ∀ Y : Set X, Y ≠ Set.univ → ((F.induce X).induce Y).IsPerfect) :
    ¬ (Sum.inr (0 : Fin 2) ∈ X ∧ Sum.inr (1 : Fin 2) ∈ X) := by
  rintro ⟨h0, h1⟩
  let x₁ : X := ⟨Sum.inr 0, h0⟩
  let x₂ : X := ⟨Sum.inr 1, h1⟩
  have hx₁x₂ : x₁ ≠ x₂ := by
    intro h
    have := congrArg (fun z : X ↦ z.val) h
    simp [x₁, x₂] at this
  apply not_exists_antitwins (F.induce X) hXnonperfect hXproper
  refine ⟨x₁, x₂, hx₁x₂, ?_⟩
  intro z hzx₁ hzx₂
  rcases z with ⟨(a | i), hai⟩
  · simp only [SimpleGraph.induce_adj, x₁, x₂, hF]
    rcases a.property with haA | haB
    · have haB' : a.val ∉ B := fun haB ↦ Set.disjoint_left.mp hABdisj haA haB
      simp [haA, haB']
    · have haA' : a.val ∉ A := fun haA ↦ Set.disjoint_left.mp hABdisj haA haB
      simp [haA', haB]
  · fin_cases i
    · exact False.elim (hzx₁ (Subtype.ext rfl))
    · exact False.elim (hzx₂ (Subtype.ext rfl))

/-- An induced subgraph of the inner gadget missing at least one new vertex embeds as a proper
induced subgraph of `G`. -/
private theorem exists_proper_iso_of_not_both_inr {V : Type*}
    {G : SimpleGraph V} {A B : Set V}
    {F : SimpleGraph (↥(A ∪ B) ⊕ Fin 2)}
    (hF : ∀ x y, F.Adj x y ↔
      match x, y with
      | Sum.inl a, Sum.inl b => G.Adj a.val b.val
      | Sum.inl a, Sum.inr i => (i = 0 ∧ a.val ∈ A) ∨ (i = 1 ∧ a.val ∈ B)
      | Sum.inr i, Sum.inl a => (i = 0 ∧ a.val ∈ A) ∨ (i = 1 ∧ a.val ∈ B)
      | Sum.inr i, Sum.inr j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    {c₁₂ c₂₁ : V} (hc₁₂C : c₁₂ ∈ (A ∪ B)ᶜ) (hc₂₁C : c₂₁ ∈ (A ∪ B)ᶜ) (hcne : c₁₂ ≠ c₂₁)
    (hc₁₂_old : ∀ a : ↥(A ∪ B), G.Adj a.val c₁₂ ↔ a.val ∈ A)
    (hc₂₁_old : ∀ a : ↥(A ∪ B), G.Adj a.val c₂₁ ↔ a.val ∈ B)
    {X : Set (↥(A ∪ B) ⊕ Fin 2)}
    (hnotboth : ¬ (Sum.inr (0 : Fin 2) ∈ X ∧ Sum.inr (1 : Fin 2) ∈ X)) :
    ∃ R : Set V, R ≠ Set.univ ∧ Nonempty (F.induce X ≃g G.induce R) := by
  let f : X → V := fun x ↦
    match x.val with
    | Sum.inl a => a.val
    | Sum.inr i => if i = 0 then c₁₂ else c₂₁
  have hf_injective : Function.Injective f := by
    rintro ⟨(a | i), hai⟩ ⟨(b | j), hbj⟩ hab
    · exact Subtype.ext (congrArg Sum.inl (Subtype.ext hab))
    · dsimp only [f] at hab
      split at hab
      · exact False.elim (hc₁₂C (hab ▸ a.property))
      · exact False.elim (hc₂₁C (hab ▸ a.property))
    · dsimp only [f] at hab
      split at hab
      · exact False.elim (hc₁₂C (hab.symm ▸ b.property))
      · exact False.elim (hc₂₁C (hab.symm ▸ b.property))
    · have hij : i = j := by
        fin_cases i <;> fin_cases j
        · rfl
        · exact False.elim (hcne (by simpa [f] using hab))
        · exact False.elim (hcne (by simpa [f] using hab.symm))
        · rfl
      subst j
      rfl
  have hf_adj : ∀ x y : X, (F.induce X).Adj x y ↔ G.Adj (f x) (f y) := by
    rintro ⟨(a | i), hai⟩ ⟨(b | j), hbj⟩
    · simpa [f] using hF (Sum.inl a) (Sum.inl b)
    · rw [SimpleGraph.induce_adj]
      fin_cases j
      · rw [hF]; simpa [f] using (hc₁₂_old a).symm
      · rw [hF]; simpa [f] using (hc₂₁_old a).symm
    · rw [SimpleGraph.induce_adj]
      fin_cases i
      · rw [hF]; simpa [f, G.adj_comm] using (hc₁₂_old b).symm
      · rw [hF]; simpa [f, G.adj_comm] using (hc₂₁_old b).symm
    · rw [SimpleGraph.induce_adj]
      fin_cases i <;> fin_cases j
      · simp
      · exact False.elim (hnotboth ⟨hai, hbj⟩)
      · exact False.elim (hnotboth ⟨hbj, hai⟩)
      · simp
  let f' : X → {v : V | v ∈ Set.range f} := fun x ↦ ⟨f x, x, rfl⟩
  have hf'bij : Function.Bijective f' :=
    ⟨fun _ _ hxy => hf_injective (congrArg Subtype.val hxy), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let e : F.induce X ≃g G.induce (Set.range f) :=
    { Equiv.ofBijective f' hf'bij with map_rel_iff' := fun {x y} => (hf_adj x y).symm }
  have hrange_ne : Set.range f ≠ (Set.univ : Set V) := by
    by_cases h0 : Sum.inr (0 : Fin 2) ∈ X
    · have h1 : Sum.inr (1 : Fin 2) ∉ X := fun h1 => hnotboth ⟨h0, h1⟩
      have hc₂₁range : c₂₁ ∉ Set.range f := by
        rintro ⟨⟨(a | i), hai⟩, hi⟩
        · have ha : a.val = c₂₁ := by simpa only [f] using hi
          exact hc₂₁C (ha ▸ a.property)
        · fin_cases i
          · exact hcne (by simpa [f] using hi)
          · exact h1 hai
      intro h
      exact hc₂₁range (h.symm ▸ Set.mem_univ c₂₁)
    · have hc₁₂range : c₁₂ ∉ Set.range f := by
        rintro ⟨⟨(a | i), hai⟩, hi⟩
        · have ha : a.val = c₁₂ := by simpa only [f] using hi
          exact hc₁₂C (ha ▸ a.property)
        · fin_cases i
          · exact h0 hai
          · exact hcne (by simpa [f] using hi.symm)
      intro h
      exact hc₁₂range (h.symm ▸ Set.mem_univ c₁₂)
  exact ⟨Set.range f, hrange_ne, ⟨e⟩⟩

/-- Let `(A, B)` be a proper homogeneous pair in a minimum imperfect graph. The graph on `A ∪ B`
plus two adjacent new vertices, the first complete exactly to `A` and the second complete exactly to
`B`, is perfect. -/
theorem isPerfect_innerGadget
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : MinimumImperfect G)
    (A B : Set V) (hAB : IsProperHomogeneousPair G A B)
    (F : SimpleGraph (↥(A ∪ B) ⊕ Fin 2))
    (hF : ∀ x y, F.Adj x y ↔
      match x, y with
      | Sum.inl a, Sum.inl b => G.Adj a.val b.val
      | Sum.inl a, Sum.inr i =>
          (i = 0 ∧ a.val ∈ A) ∨ (i = 1 ∧ a.val ∈ B)
      | Sum.inr i, Sum.inl a =>
          (i = 0 ∧ a.val ∈ A) ∨ (i = 1 ∧ a.val ∈ B)
      | Sum.inr i, Sum.inr j =>
          (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) :
    F.IsPerfect := by
  classical
  rcases hAB with
    ⟨hABdisj, hAne, hBne, hAcover, hBcover, hCC, hCA, hAC, hAA⟩
  obtain ⟨c₁₂, hc₁₂A, hc₁₂B⟩ := hCA
  obtain ⟨c₂₁, hc₂₁A, hc₂₁B⟩ := hAC
  have hc₁₂C : c₁₂ ∈ (A ∪ B)ᶜ := by rw [← hAcover]; exact Or.inl hc₁₂A
  have hc₂₁C : c₂₁ ∈ (A ∪ B)ᶜ := by rw [← hBcover]; exact Or.inl hc₂₁B
  have hc₁₂_ne_c₂₁ : c₁₂ ≠ c₂₁ := by
    intro h
    obtain ⟨a, haA⟩ := hAne
    exact hc₂₁A a haA (h ▸ hc₁₂A a haA)
  have hc₁₂_old (a : ↥(A ∪ B)) : G.Adj a.val c₁₂ ↔ a.val ∈ A := by
    constructor
    · intro hac
      rcases a.property with haA | haB
      · exact haA
      · exact False.elim (hc₁₂B a.val haB hac.symm)
    · intro haA
      exact (hc₁₂A a.val haA).symm
  have hc₂₁_old (a : ↥(A ∪ B)) : G.Adj a.val c₂₁ ↔ a.val ∈ B := by
    constructor
    · intro hac
      rcases a.property with haA | haB
      · exact False.elim (hc₂₁A a.val haA hac.symm)
      · exact haB
    · intro haB
      exact (hc₂₁B a.val haB).symm
  have hcritical : ∀ n : ℕ, ∀ X : Set (↥(A ∪ B) ⊕ Fin 2), Nat.card X = n →
      (F.induce X).IsPerfect := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X hXcard
      by_contra hXnonperfect
      have hXproper : ∀ Y : Set X, Y ≠ Set.univ → ((F.induce X).induce Y).IsPerfect := by
        intro Y hY
        let Z : Set (↥(A ∪ B) ⊕ Fin 2) := Subtype.val '' Y
        have hZX : Z ⊆ X := by rintro z ⟨y, -, rfl⟩; exact y.property
        have hZXstrict : Z ⊂ X := by
          refine ⟨hZX, fun hXZ => hY ?_⟩
          ext y
          simp only [Set.mem_univ, iff_true]
          rcases hXZ y.property with ⟨z, hzY, hz⟩
          simpa [Subtype.ext hz] using hzY
        have hZcard : Nat.card Z < n := by
          rw [← hXcard]
          exact Set.Finite.card_lt_card (Set.toFinite X) hZXstrict
        have hZperfect : (F.induce Z).IsPerfect := ih (Nat.card Z) hZcard Z rfl
        let e : (F.induce X).induce Y ≃g F.induce Z :=
          { Equiv.Set.image (Subtype.val : X → (↥(A ∪ B) ⊕ Fin 2)) Y Subtype.val_injective with
            map_rel_iff' := fun {_ _} => Iff.rfl }
        exact (SimpleGraph.Iso.isPerfect_iff e.symm).mp hZperfect
      have hnotboth := not_both_inr_of_minimal_imperfect hABdisj hF hXnonperfect hXproper
      obtain ⟨R, hRne, ⟨e⟩⟩ :=
        exists_proper_iso_of_not_both_inr hF hc₁₂C hc₂₁C hc₁₂_ne_c₂₁ hc₁₂_old hc₂₁_old hnotboth
      exact hXnonperfect
        ((SimpleGraph.Iso.isPerfect_iff e.symm).mp (isPerfect_induce_of_ne_univ hG hRne))
  intro X _
  have h := hcritical (Nat.card X) X rfl Set.finite_univ
  rw [SimpleGraph.chromaticNumber_congr (SimpleGraph.induceUnivIso (F.induce X)),
    SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso (F.induce X))] at h
  exact h

end PaperLib.PerfectGraph
