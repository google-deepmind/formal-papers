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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NoDominatedPair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import Mathlib.Basic.Finite.Sum
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The outer gadget is perfect

A proper homogeneous pair `(A, B)` is a pair of disjoint sets such that every vertex outside `A ∪ B`
is complete or anticomplete to `A`, and the same for `B`, with some extra conditions. The outer
gadget keeps the vertices outside `A ∪ B` and adds four vertices `u₁, v₁, u₂, v₂` forming the path
`u₁-v₂-v₁-u₂`, attached to the rest according to how `A` and `B` attach. This file shows that the
outer gadget of a proper homogeneous pair in a minimum imperfect graph is perfect. The absence of
dominated vertices is used to check this.

## Main results

* `isPerfect_outerGadget`: the outer gadget is perfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A proper homogeneous pair `(A, B)` contains vertices `a₀, a₁ ∈ A` and `bplus, bminus ∈ B` such
that `a₀` is adjacent to `bplus` and not to `bminus`, and `bplus` is not adjacent to `a₁`. -/
private theorem exists_homogeneousPair_witnesses {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : IsProperHomogeneousPair G A B) :
    ∃ a₀ a₁ bplus bminus : V,
      a₀ ∈ A ∧ a₁ ∈ A ∧ bplus ∈ B ∧ bminus ∈ B ∧
      G.Adj a₀ bplus ∧ ¬ G.Adj a₀ bminus ∧ ¬ G.Adj bplus a₁ ∧
      a₀ ≠ a₁ ∧ a₀ ≠ bplus ∧ a₀ ≠ bminus := by
  rcases hAB with ⟨hABdisj, hAne, -, hAcover, hBcover, -⟩
  obtain ⟨a₀, ha₀A⟩ := hAne
  have ha₀B : a₀ ∉ B := fun ha₀B ↦ Set.disjoint_left.mp hABdisj ha₀A ha₀B
  have ha₀C : a₀ ∉ (A ∪ B)ᶜ := by simp [ha₀A]
  have ha₀_not_B_complete : ¬ VertexComplete G a₀ B := by
    intro h
    have hm : a₀ ∈ {v : V | VertexComplete G v B} ∪ {v : V | v ∉ B ∧ VertexAnticomplete G v B} :=
      Or.inl h
    rw [hBcover] at hm
    exact ha₀C hm
  have ha₀_not_B_anticomplete : ¬ VertexAnticomplete G a₀ B := by
    intro h
    have hm : a₀ ∈ {v : V | VertexComplete G v B} ∪ {v : V | v ∉ B ∧ VertexAnticomplete G v B} :=
      Or.inr ⟨ha₀B, h⟩
    rw [hBcover] at hm
    exact ha₀C hm
  simp only [VertexComplete, not_forall] at ha₀_not_B_complete
  obtain ⟨bminus, hbminusB, ha₀bminus⟩ := ha₀_not_B_complete
  simp only [VertexAnticomplete, not_forall, not_not] at ha₀_not_B_anticomplete
  obtain ⟨bplus, hbplusB, ha₀bplus⟩ := ha₀_not_B_anticomplete
  have hbplusC : bplus ∉ (A ∪ B)ᶜ := by simp [hbplusB]
  have hbplus_not_A_complete : ¬ VertexComplete G bplus A := by
    intro h
    have hm : bplus ∈ {v : V | VertexComplete G v A} ∪ {v : V | v ∉ A ∧ VertexAnticomplete G v A} :=
      Or.inl h
    rw [hAcover] at hm
    exact hbplusC hm
  simp only [VertexComplete, not_forall] at hbplus_not_A_complete
  obtain ⟨a₁, ha₁A, hbplusa₁⟩ := hbplus_not_A_complete
  refine ⟨a₀, a₁, bplus, bminus, ha₀A, ha₁A, hbplusB, hbminusB,
    ha₀bplus, ha₀bminus, hbplusa₁, ?_, ?_, ?_⟩
  · rintro rfl; exact hbplusa₁ ha₀bplus.symm
  · intro h; exact Set.disjoint_left.mp hABdisj ha₀A (h ▸ hbplusB)
  · intro h; exact Set.disjoint_left.mp hABdisj ha₀A (h ▸ hbminusB)

/-- Two distinct gadget vertices where one dominates every neighbour of the other cannot both lie
in a minimally imperfect induced subgraph. -/
private theorem not_both_inr_of_domination {V : Type*} [Finite V]
    {A B : Set V} {H : SimpleGraph (↥((A ∪ B)ᶜ) ⊕ Fin 4)}
    {X : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)} (hXnonperfect : ¬ (H.induce X).IsPerfect)
    (hXproper : ∀ Y : Set X, Y ≠ Set.univ → ((H.induce X).induce Y).IsPerfect)
    {pIdx qIdx : Fin 4} (hpqIdx : pIdx ≠ qIdx)
    (hdom : ∀ z : ↥((A ∪ B)ᶜ) ⊕ Fin 4, H.Adj (Sum.inr qIdx) z → H.Adj (Sum.inr pIdx) z) :
    ¬ (Sum.inr qIdx ∈ X ∧ Sum.inr pIdx ∈ X) := by
  rintro ⟨hq, hp⟩
  let p : X := ⟨Sum.inr pIdx, hp⟩
  let q : X := ⟨Sum.inr qIdx, hq⟩
  have hpq : p ≠ q := fun h => hpqIdx (Sum.inr.inj (congrArg Subtype.val h))
  apply not_neighborSet_subset (H.induce X) hXnonperfect hXproper p q hpq
  intro z ⟨hzq, _⟩
  have hzq' : (H.induce X).Adj q z := by simpa only [SimpleGraph.mem_neighborSet] using hzq
  refine ⟨?_, ?_⟩
  · simp only [SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj]
    exact hdom z.val hzq'
  · simp only [Set.mem_singleton_iff]
    rintro rfl
    exact (H.induce X).irrefl hzq'

/-- Maps vertices of a restricted induced subgraph of the outer gadget into `G`. -/
private noncomputable def outerEmbed {V : Type*} {A B : Set V}
    (H : SimpleGraph (↥((A ∪ B)ᶜ) ⊕ Fin 4)) (X : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4))
    (a₀ bplus bminus : V) (x : X) : V :=
  open Classical in
  match x.val with
  | Sum.inl c => c.val
  | Sum.inr i =>
      if i = 0 ∨ i = 1 then a₀
      else if (Sum.inr (0 : Fin 4) ∈ X ∧ H.Adj (Sum.inr (0 : Fin 4)) (Sum.inr i)) ∨
        (Sum.inr (1 : Fin 4) ∈ X ∧ H.Adj (Sum.inr (1 : Fin 4)) (Sum.inr i))
      then bplus else bminus

/-- The outer gadget embedding is injective when `X` contains at most one of `{0, 1}` and at most
one of `{2, 3}`. -/
private lemma outerEmbed_injective {V : Type*} {A B : Set V}
    {H : SimpleGraph (↥((A ∪ B)ᶜ) ⊕ Fin 4)} {X : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)}
    {a₀ bplus bminus : V} (ha₀A : a₀ ∈ A) (hbplusB : bplus ∈ B) (hbminusB : bminus ∈ B)
    (ha₀_ne_bplus : a₀ ≠ bplus) (ha₀_ne_bminus : a₀ ≠ bminus)
    (hnot01 : ¬ (Sum.inr (0 : Fin 4) ∈ X ∧ Sum.inr (1 : Fin 4) ∈ X))
    (hnot23 : ¬ (Sum.inr (2 : Fin 4) ∈ X ∧ Sum.inr (3 : Fin 4) ∈ X)) :
    Function.Injective (outerEmbed H X a₀ bplus bminus) := by
  classical
  have htag (i : Fin 4) : (i = 0 ∨ i = 1) ∨ (i = 2 ∨ i = 3) := by fin_cases i <;> simp
  have htag_disj (i : Fin 4) (hi : i = 0 ∨ i = 1) (hj : i = 2 ∨ i = 3) : False := by
    rcases hi with rfl | rfl <;> rcases hj with h | h <;> simp at h
  rintro ⟨(c | i), hci⟩ ⟨(d | j), hdj⟩ hfd
  · exact Subtype.ext (congrArg Sum.inl (Subtype.ext hfd))
  · simp only [outerEmbed] at hfd
    split at hfd
    · exact False.elim (c.property (Or.inl (by simpa [hfd] using ha₀A)))
    · split at hfd
      · exact False.elim (c.property (Or.inr (by simpa [hfd] using hbplusB)))
      · exact False.elim (c.property (Or.inr (by simpa [hfd] using hbminusB)))
  · simp only [outerEmbed] at hfd
    split at hfd
    · exact False.elim (d.property (Or.inl (by simpa [hfd.symm] using ha₀A)))
    · split at hfd
      · exact False.elim (d.property (Or.inr (by simpa [hfd.symm] using hbplusB)))
      · exact False.elim (d.property (Or.inr (by simpa [hfd.symm] using hbminusB)))
  · have hij : i = j := by
      rcases htag i with hi | hi <;> rcases htag j with hj | hj
      · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · rfl
        · exact False.elim (hnot01 ⟨hci, hdj⟩)
        · exact False.elim (hnot01 ⟨hdj, hci⟩)
        · rfl
      · dsimp only [outerEmbed] at hfd
        rw [ite_eq_left hi, ite_eq_right (fun h ↦ htag_disj j h hj)] at hfd
        split at hfd
        · exact False.elim (ha₀_ne_bplus hfd)
        · exact False.elim (ha₀_ne_bminus hfd)
      · dsimp only [outerEmbed] at hfd
        rw [ite_eq_right (fun h ↦ htag_disj i h hi), ite_eq_left hj] at hfd
        split at hfd
        · exact False.elim (ha₀_ne_bplus hfd.symm)
        · exact False.elim (ha₀_ne_bminus hfd.symm)
      · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · rfl
        · exact False.elim (hnot23 ⟨hci, hdj⟩)
        · exact False.elim (hnot23 ⟨hdj, hci⟩)
        · rfl
    subst j
    rfl

/-- The outer gadget embedding preserves adjacency between `{0, 1}` and `{2, 3}` vertices. -/
private lemma outerEmbed_adj_cross {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {H : SimpleGraph (↥((A ∪ B)ᶜ) ⊕ Fin 4)} {X : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)}
    {a₀ bplus bminus : V} (ha₀bplus : G.Adj a₀ bplus) (ha₀bminus : ¬ G.Adj a₀ bminus)
    (hnot01 : ¬ (Sum.inr (0 : Fin 4) ∈ X ∧ Sum.inr (1 : Fin 4) ∈ X))
    {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hiX : Sum.inr i ∈ X) (hjX : Sum.inr j ∈ X) :
    H.Adj (Sum.inr i) (Sum.inr j) ↔
      G.Adj (outerEmbed H X a₀ bplus bminus ⟨Sum.inr i, hiX⟩)
        (outerEmbed H X a₀ bplus bminus ⟨Sum.inr j, hjX⟩) := by
  classical
  have htag_disj (k : Fin 4) (h1 : k = 0 ∨ k = 1) (h2 : k = 2 ∨ k = 3) : False := by
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp at h
  have hfirst_uniq (u v : Fin 4) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
      (huX : Sum.inr u ∈ X) (hvX : Sum.inr v ∈ X) : u = v := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact False.elim (hnot01 ⟨huX, hvX⟩)
    · exact False.elim (hnot01 ⟨hvX, huX⟩)
    · rfl
  have hfi : outerEmbed H X a₀ bplus bminus ⟨Sum.inr i, hiX⟩ = a₀ := by simp [outerEmbed, hi]
  have hchoose : ((Sum.inr (0 : Fin 4) ∈ X ∧ H.Adj (Sum.inr (0 : Fin 4)) (Sum.inr j)) ∨
      (Sum.inr (1 : Fin 4) ∈ X ∧ H.Adj (Sum.inr (1 : Fin 4)) (Sum.inr j))) ↔
      H.Adj (Sum.inr i) (Sum.inr j) := by
    constructor
    · rintro (⟨h0X, h0j⟩ | ⟨h1X, h1j⟩)
      · simpa [hfirst_uniq 0 i (Or.inl rfl) hi h0X hiX] using h0j
      · simpa [hfirst_uniq 1 i (Or.inr rfl) hi h1X hiX] using h1j
    · intro hij
      rcases hi with rfl | rfl
      · exact Or.inl ⟨hiX, hij⟩
      · exact Or.inr ⟨hiX, hij⟩
  have hfj : outerEmbed H X a₀ bplus bminus ⟨Sum.inr j, hjX⟩ =
      if H.Adj (Sum.inr i) (Sum.inr j) then bplus else bminus := by
    dsimp only [outerEmbed]
    rw [ite_eq_right (fun h ↦ htag_disj j h hj)]
    by_cases hij : H.Adj (Sum.inr i) (Sum.inr j)
    · rw [ite_eq_left hij, ite_eq_left (hchoose.mpr hij)]
    · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij (hchoose.mp h))]
  rw [hfi, hfj]
  by_cases hij : H.Adj (Sum.inr i) (Sum.inr j)
  · simp [hij, ha₀bplus]
  · simp [hij, ha₀bminus]

/-- The outer gadget embedding preserves and reflects adjacency on `H.induce X`. -/
private lemma outerEmbed_adj_iff {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {H : SimpleGraph (↥((A ∪ B)ᶜ) ⊕ Fin 4)}
    (hH : ∀ x y, H.Adj x y ↔
      match x, y with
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
          (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
    {a₀ bplus bminus : V} (ha₀A : a₀ ∈ A) (hbplusB : bplus ∈ B) (hbminusB : bminus ∈ B)
    (ha₀bplus : G.Adj a₀ bplus) (ha₀bminus : ¬ G.Adj a₀ bminus)
    (hadjA : ∀ (c : ↥((A ∪ B)ᶜ)) (a : V), a ∈ A → (G.Adj c.val a ↔ VertexComplete G c.val A))
    (hadjB : ∀ (c : ↥((A ∪ B)ᶜ)) (b : V), b ∈ B → (G.Adj c.val b ↔ VertexComplete G c.val B))
    {X : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)}
    (hnot01 : ¬ (Sum.inr (0 : Fin 4) ∈ X ∧ Sum.inr (1 : Fin 4) ∈ X))
    (hnot23 : ¬ (Sum.inr (2 : Fin 4) ∈ X ∧ Sum.inr (3 : Fin 4) ∈ X)) :
    ∀ x y : X, (H.induce X).Adj x y ↔
      G.Adj (outerEmbed H X a₀ bplus bminus x) (outerEmbed H X a₀ bplus bminus y) := by
  classical
  have htag (i : Fin 4) : (i = 0 ∨ i = 1) ∨ (i = 2 ∨ i = 3) := by fin_cases i <;> simp
  have h_inl_inr (c : ↥((A ∪ B)ᶜ)) (j : Fin 4) (hjX : Sum.inr j ∈ X) :
      H.Adj (Sum.inl c) (Sum.inr j) ↔
        G.Adj c.val (outerEmbed H X a₀ bplus bminus ⟨Sum.inr j, hjX⟩) := by
    rw [hH]
    fin_cases j
    · simpa [outerEmbed] using (hadjA c a₀ ha₀A).symm
    · simpa [outerEmbed] using (hadjA c a₀ ha₀A).symm
    · dsimp only [outerEmbed]
      rw [ite_eq_right (by decide)]
      split_ifs
      · simpa using (hadjB c bplus hbplusB).symm
      · simpa using (hadjB c bminus hbminusB).symm
    · dsimp only [outerEmbed]
      rw [ite_eq_right (by decide)]
      split_ifs
      · simpa using (hadjB c bplus hbplusB).symm
      · simpa using (hadjB c bminus hbminusB).symm
  rintro ⟨(c | i), hci⟩ ⟨(d | j), hdj⟩
  · simpa [outerEmbed] using hH (Sum.inl c) (Sum.inl d)
  · exact h_inl_inr c j hdj
  · rw [SimpleGraph.induce_adj, H.adj_comm, G.adj_comm]
    exact h_inl_inr d i hci
  · rw [SimpleGraph.induce_adj]
    rcases htag i with hi | hi <;> rcases htag j with hj | hj
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp
      · exact False.elim (hnot01 ⟨hci, hdj⟩)
      · exact False.elim (hnot01 ⟨hdj, hci⟩)
      · simp
    · exact outerEmbed_adj_cross ha₀bplus ha₀bminus hnot01 hi hj hci hdj
    · rw [H.adj_comm, G.adj_comm]
      exact outerEmbed_adj_cross ha₀bplus ha₀bminus hnot01 hj hi hdj hci
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp
      · exact False.elim (hnot23 ⟨hci, hdj⟩)
      · exact False.elim (hnot23 ⟨hdj, hci⟩)
      · simp

/-- When an induced subgraph `H.induce X` of the outer gadget contains at most one of `{0, 1}` and
at most one of `{2, 3}`, it embeds as a proper induced subgraph of `G`. -/
private theorem exists_proper_iso_outer_of_not_both {V : Type*}
    {G : SimpleGraph V} {A B : Set V} (hABdisj : Disjoint A B)
    {H : SimpleGraph (↥((A ∪ B)ᶜ) ⊕ Fin 4)}
    (hH : ∀ x y, H.Adj x y ↔
      match x, y with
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
          (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
    {a₀ a₁ bplus bminus : V}
    (ha₀A : a₀ ∈ A) (ha₁A : a₁ ∈ A) (hbplusB : bplus ∈ B) (hbminusB : bminus ∈ B)
    (ha₀bplus : G.Adj a₀ bplus) (ha₀bminus : ¬ G.Adj a₀ bminus)
    (ha₀a₁ : a₀ ≠ a₁) (ha₀_ne_bplus : a₀ ≠ bplus) (ha₀_ne_bminus : a₀ ≠ bminus)
    (hadjA : ∀ (c : ↥((A ∪ B)ᶜ)) (a : V), a ∈ A → (G.Adj c.val a ↔ VertexComplete G c.val A))
    (hadjB : ∀ (c : ↥((A ∪ B)ᶜ)) (b : V), b ∈ B → (G.Adj c.val b ↔ VertexComplete G c.val B))
    {X : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4)}
    (hnot01 : ¬ (Sum.inr (0 : Fin 4) ∈ X ∧ Sum.inr (1 : Fin 4) ∈ X))
    (hnot23 : ¬ (Sum.inr (2 : Fin 4) ∈ X ∧ Sum.inr (3 : Fin 4) ∈ X)) :
    ∃ R : Set V, R ≠ Set.univ ∧ Nonempty (H.induce X ≃g G.induce R) := by
  let f := outerEmbed H X a₀ bplus bminus
  have hf_injective :=
    outerEmbed_injective (H := H) ha₀A hbplusB hbminusB ha₀_ne_bplus ha₀_ne_bminus hnot01 hnot23
  have hf_adj :=
    outerEmbed_adj_iff hH ha₀A hbplusB hbminusB ha₀bplus ha₀bminus hadjA hadjB hnot01 hnot23
  let F : X → {v : V | v ∈ Set.range f} := fun x ↦ ⟨f x, x, rfl⟩
  have hFbij : Function.Bijective F :=
    ⟨fun _ _ hxy => hf_injective (congrArg Subtype.val hxy), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let e : H.induce X ≃g G.induce (Set.range f) :=
    { Equiv.ofBijective F hFbij with map_rel_iff' := fun {x y} => (hf_adj x y).symm }
  have ha₁range : a₁ ∉ Set.range f := by
    rintro ⟨⟨(c | i), _⟩, hi⟩
    · have hc : c.val = a₁ := by simpa only [f, outerEmbed] using hi
      exact c.property (Or.inl (hc ▸ ha₁A))
    · simp only [f, outerEmbed] at hi
      split at hi
      · exact ha₀a₁ hi
      · split at hi
        · exact Set.disjoint_left.mp hABdisj ha₁A (by simpa [hi.symm] using hbplusB)
        · exact Set.disjoint_left.mp hABdisj ha₁A (by simpa [hi.symm] using hbminusB)
  exact ⟨Set.range f, fun h => ha₁range (h.symm ▸ Set.mem_univ a₁), ⟨e⟩⟩

/-- Let `(A, B)` be a proper homogeneous pair in a minimum imperfect graph. The graph on the
vertices outside `A ∪ B` plus four new vertices `u₁, v₁, u₂, v₂`, forming the path `u₁-v₂-v₁-u₂` and
attached as described, is perfect. -/
theorem isPerfect_outerGadget
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : MinimumImperfect G)
    (A B : Set V) (hAB : IsProperHomogeneousPair G A B)
    (H : SimpleGraph (↥((A ∪ B)ᶜ) ⊕ Fin 4))
    (hH : ∀ x y, H.Adj x y ↔
      match x, y with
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
          (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) :
    H.IsPerfect := by
  classical
  obtain ⟨a₀, a₁, bplus, bminus, ha₀A, ha₁A, hbplusB, hbminusB,
    ha₀bplus, ha₀bminus, -, ha₀a₁, ha₀_ne_bplus, ha₀_ne_bminus⟩ :=
    exists_homogeneousPair_witnesses hAB
  obtain ⟨hABdisj, -, -, hAcover, hBcover, -⟩ := hAB
  have hadjA (c : ↥((A ∪ B)ᶜ)) (a : V) (ha : a ∈ A) :
      G.Adj c.val a ↔ VertexComplete G c.val A := by
    constructor
    · intro hca
      have hm : c.val ∈ {v : V | VertexComplete G v A} ∪
          {v : V | v ∉ A ∧ VertexAnticomplete G v A} := by rw [hAcover]; exact c.property
      rcases hm with hc | ⟨-, hc⟩
      · exact hc
      · exact False.elim (hc a ha hca)
    · exact fun hc => hc a ha
  have hadjB (c : ↥((A ∪ B)ᶜ)) (b : V) (hb : b ∈ B) :
      G.Adj c.val b ↔ VertexComplete G c.val B := by
    constructor
    · intro hcb
      have hm : c.val ∈ {v : V | VertexComplete G v B} ∪
          {v : V | v ∉ B ∧ VertexAnticomplete G v B} := by rw [hBcover]; exact c.property
      rcases hm with hc | ⟨-, hc⟩
      · exact hc
      · exact False.elim (hc b hb hcb)
    · exact fun hc => hc b hb
  have hcritical : ∀ n : ℕ, ∀ X : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4), Nat.card X = n →
      (H.induce X).IsPerfect := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X hXcard
      by_contra hXnonperfect
      have hXproper : ∀ Y : Set X, Y ≠ Set.univ → ((H.induce X).induce Y).IsPerfect := by
        intro Y hY
        let Z : Set (↥((A ∪ B)ᶜ) ⊕ Fin 4) := Subtype.val '' Y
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
        have hZperfect : (H.induce Z).IsPerfect := ih (Nat.card Z) hZcard Z rfl
        let e : (H.induce X).induce Y ≃g H.induce Z :=
          { Equiv.Set.image (Subtype.val : X → (↥((A ∪ B)ᶜ) ⊕ Fin 4)) Y Subtype.val_injective with
            map_rel_iff' := fun {_ _} => Iff.rfl }
        exact (SimpleGraph.Iso.isPerfect_iff e.symm).mp hZperfect
      have hnot01 : ¬ (Sum.inr (0 : Fin 4) ∈ X ∧ Sum.inr (1 : Fin 4) ∈ X) :=
        not_both_inr_of_domination hXnonperfect hXproper (by decide) fun z hz => by
          rcases z with c | i
          · rw [hH] at hz ⊢; simpa using hz
          · rw [hH] at hz ⊢; fin_cases i <;> simp at hz ⊢
      have hnot23 : ¬ (Sum.inr (2 : Fin 4) ∈ X ∧ Sum.inr (3 : Fin 4) ∈ X) :=
        not_both_inr_of_domination hXnonperfect hXproper (by decide) fun z hz => by
          rcases z with c | i
          · rw [hH] at hz ⊢; simpa using hz
          · rw [hH] at hz ⊢; fin_cases i <;> simp at hz ⊢
      obtain ⟨R, hRne, ⟨e⟩⟩ := exists_proper_iso_outer_of_not_both hABdisj hH
        ha₀A ha₁A hbplusB hbminusB ha₀bplus ha₀bminus ha₀a₁ ha₀_ne_bplus ha₀_ne_bminus
        hadjA hadjB hnot01 hnot23
      exact hXnonperfect
        ((SimpleGraph.Iso.isPerfect_iff e.symm).mp (isPerfect_induce_of_ne_univ hG hRne))
  intro X _
  have h := hcritical (Nat.card X) X rfl Set.finite_univ
  rw [SimpleGraph.chromaticNumber_congr (SimpleGraph.induceUnivIso (H.induce X)),
    SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso (H.induce X))] at h
  exact h

end PaperLib.PerfectGraph
