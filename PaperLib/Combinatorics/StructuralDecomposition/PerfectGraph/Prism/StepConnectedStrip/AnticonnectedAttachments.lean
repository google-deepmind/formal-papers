/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.AntipathContradiction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.BalancedPair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.LeftStarCriterion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.MinimalAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.MixedNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No anticonnected set between the stars

Let `F` be a connected set outside a step-connected strip with no edges to it. There is no
anticonnected set `Q` outside the strip and `F` with these properties: some right star sees `F` and
misses part of `Q`, some vertex of `B` misses part of `Q`, some left star seeing `F` is complete to
`Q`, every vertex of `Q` sees both `F` and the strip, and no vertex of `Q` is a left star. The proof
takes a shortest antipath in `Q` and uses a balanced pair to reach a contradiction.

## Main results

* `no_anticonnected_set_between_stars`: no such set exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 11.4)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- A vertex outside a step-connected strip and `F` that sees both `F` and the strip, misses some
vertex of `B`, and is not a left star, sees one right end of some step and misses the other. -/
private theorem exists_mixed_step_of_non_leftStar [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    {A C B F : Set V} (hS : StepConnected G A C B)
    (hFout : ∀ x ∈ F, x ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hFedges : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    (ha₀notF : a₀ ∉ F) (ha₀b₀ : a₀ ≠ b₀) (hb₀Fnbr : ∃ f ∈ F, G.Adj b₀ f)
    {qn : V} (hqnS : qn ∉ A ∪ B ∪ C) (hqna₀ : qn ≠ a₀)
    (hqnFnbr : ∃ f ∈ F, G.Adj qn f) (hqnSnbr : ∃ w ∈ A ∪ B ∪ C, G.Adj qn w)
    (hqnnotLeft : ¬ IsLeftStar G A C B qn) (hBqn : ∃ b ∈ B, ¬ G.Adj b qn) :
    ∃ a₁ b₁ a₂ b₂ R₁ R₂,
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ b₁ ∈ B ∧ b₂ ∈ B ∧ G.Adj qn b₁ ∧ ¬ G.Adj qn b₂ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨P, hP, hPintF⟩ := exists_path_interior_in hFconn hqnFnbr hb₀Fnbr
  have hPavoid : ∀ x ∈ P, x ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V) :=
    path_not_mem_strip_union_singleton hFout hP hPintF hqnS hban.isRightStar.notMem
      hqna₀ ha₀b₀.symm ha₀notF
  have hPintAnti : G.IsAntiCompleteBetween {x : V | x ∈ interior P} (A ∪ B ∪ C) :=
    fun x hx y hy => hFedges (hPintF x hx) hy
  let B₁ : Set V := {b : V | b ∈ B ∧ G.Adj qn b}
  let B₂ : Set V := {b : V | b ∈ B ∧ ¬ G.Adj qn b}
  have hB₂ne : B₂.Nonempty := by
    obtain ⟨b, hb, hbad⟩ := hBqn
    exact ⟨b, hb, fun h => hbad h.symm⟩
  have hK4nondeg : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
    rintro ⟨n, H, K, happ, -⟩
    exact hK4 ⟨n, H, K, happ⟩
  have hB₁ne : B₁.Nonempty := by
    by_contra hB₁empty
    have hqnB : VertexAnticomplete G qn B := fun b hb hadj => hB₁empty ⟨b, hb, hadj⟩
    obtain ⟨x, hxS, hqnx⟩ := hqnSnbr
    have hqnAC : ∃ x ∈ A ∪ C, G.Adj qn x := by
      refine ⟨x, ?_, hqnx⟩
      rcases hxS with (hxA | hxB) | hxC
      · exact Or.inl hxA
      · exact (hqnB x hxB hqnx).elim
      · exact Or.inr hxC
    exact hqnnotLeft (isLeftStar_of_path_to_right_end G hG hK4nondeg A C B hS
      a₀ b₀ R₀ hban qn hqnS hqnAC hqnB P hP hPavoid hPintAnti)
  have hBunion : B₁ ∪ B₂ = B := by
    ext b
    simp only [B₁, B₂, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hBdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr (fun _ hb₁ hb₂ => hb₂.2 hb₁.2)
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hend₁, hend₂⟩ :=
    hS.exists_step_of_partition B₁ B₂ (Or.inr hBunion) hBdisj hB₁ne hB₂ne
  have hb₁B₁ : b₁ ∈ B₁ := by
    rcases hend₁ with ha₁B₁ | hb₁B₁
    · exact (Set.disjoint_left.mp hS.disjoint.1 hstep.rung₁.left_mem ha₁B₁.1).elim
    · exact hb₁B₁
  have hb₂B₂ : b₂ ∈ B₂ := by
    rcases hend₂ with ha₂B₂ | hb₂B₂
    · exact (Set.disjoint_left.mp hS.disjoint.1 hstep.rung₂.left_mem ha₂B₂.1).elim
    · exact hb₂B₂
  exact ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, hb₁B₁.1, hb₂B₂.1, hb₁B₁.2, hb₂B₂.2⟩

omit [DecidableEq V] [Fintype V] in
/-- From a minimal antipath `qs` of length at least two in `Q` and a right end `b₁ ∈ B` adjacent to
`qn`, the strip and `insert b₀ {x | x ∈ qs}` form a balanced pair, and `qs` avoids `R₀`. -/
private theorem balanced_of_minimal_antipath_ends [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F Q : Set V} (hFout : ∀ x ∈ F, x ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hFedges : G.IsAntiCompleteBetween F (A ∪ B ∪ C)) (hQout : Q ⊆ ((A ∪ B ∪ C) ∪ F)ᶜ)
    (hQFnbr : ∀ q ∈ Q, ∃ f ∈ F, G.Adj q f) (hQnotLeft : ∀ q ∈ Q, ¬ IsLeftStar G A C B q)
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    (hR₀F : ∀ w ∈ interior R₀, w ∈ F) (hb₀notF : b₀ ∉ F) (hb₀Fnbr : ∃ f ∈ F, G.Adj b₀ f)
    {qs : List V} {q₁ qn : V} (hqs : IsAntipathFrom G qs q₁ qn) (hlen2 : 2 ≤ qs.length)
    (hqsQ : ∀ x ∈ qs, x ∈ Q) (hb₀tail : ∀ x ∈ qs.tail, G.Adj b₀ x)
    (hBdrop : ∀ x ∈ qs.dropLast, ∀ b ∈ B, G.Adj x b)
    {b₁ : V} (hb₁B : b₁ ∈ B) (hb₁qn : G.Adj qn b₁) :
    (∀ x ∈ qs, x ∉ A ∪ B ∪ C) ∧ (∀ x ∈ qs, x ∉ R₀) ∧ (∀ x ∈ qs, G.Adj b₁ x) ∧
      Balanced G (A ∪ B ∪ C) (insert b₀ {x : V | x ∈ qs}) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hqsPath, hqsHead, hqsLast⟩ := hqs
  obtain ⟨hqsNe, hqsNd, -⟩ := id hqsPath
  have hqsS : ∀ x ∈ qs, x ∉ A ∪ B ∪ C := fun x hx hmem => hQout (hqsQ x hx) (Or.inl hmem)
  have hqsF : ∀ x ∈ qs, x ∉ F := fun x hx hmem => hQout (hqsQ x hx) (Or.inr hmem)
  have hmemTail : ∀ x : V, x ∈ qs.tail ↔ x ∈ qs ∧ x ≠ q₁ := by
    intro x
    constructor
    · intro hx
      refine ⟨List.mem_of_mem_tail hx, ?_⟩
      intro he
      cases qs with
      | nil => exact hqsNe rfl
      | cons y ys =>
        have hy : y = q₁ := Option.some_injective _ hqsHead
        subst y
        exact (List.nodup_cons.mp hqsNd).1 (he ▸ hx)
    · rintro ⟨hx, hxne⟩
      cases qs with
      | nil => exact (hqsNe rfl).elim
      | cons y ys =>
        have hy : y = q₁ := Option.some_injective _ hqsHead
        subst y
        simp only [List.tail_cons, List.mem_cons] at hx ⊢
        exact hx.resolve_left hxne
  have hq₁b₀ : q₁ ≠ b₀ := by
    intro he
    have hi : 0 < qs.tail.length := by rw [List.length_tail]; omega
    have htail : (qs[1]'(by omega)) ∈ qs.tail := by
      simpa only [List.getElem_tail] using List.getElem_mem hi
    have hc := path_adj_succ hqsPath (i := 0) (by omega)
    have hzero : qs[0]'(by omega) = q₁ := getElem_zero_of_head? hqsHead (by omega)
    rw [hzero] at hc
    exact hc.2 (he ▸ hb₀tail _ htail)
  have hqsR₀ : ∀ x ∈ qs, x ∉ R₀ := by
    intro x hxq hxR
    have hxQ := hqsQ x hxq
    by_cases hxa : x = a₀
    · exact hQnotLeft x hxQ (hxa ▸ hban.isLeftStar)
    by_cases hxb : x = b₀
    · by_cases hx₁ : x = q₁
      · exact hq₁b₀ (hx₁.symm.trans hxb)
      · have hadj := hb₀tail x ((hmemTail x).2 ⟨hxq, hx₁⟩)
        rw [hxb] at hadj
        exact G.irrefl hadj
    · exact hqsF x hxq
        (hR₀F x ((mem_interior_iff_of_pathFrom hban.isPathFrom).2 ⟨hxR, hxa, hxb⟩))
  have hlast : qs.getLast hqsNe = qn := by
    rw [List.getLast?_eq_some_getLast hqsNe] at hqsLast
    exact Option.some_injective _ hqsLast
  have hb₁qs : ∀ x ∈ qs, G.Adj b₁ x := by
    intro x hx
    by_cases he : x = qn
    · exact he ▸ hb₁qn.symm
    · have hxdrop : x ∈ qs.dropLast :=
        (mem_dropLast_iff hqsNd hqsNe).2 ⟨hx, hlast.symm ▸ he⟩
      exact (hBdrop x hxdrop b₁ hb₁B).symm
  let X : Set V := insert b₀ {x : V | x ∈ qs}
  have hSFX : A ∪ B ∪ C ⊆ (F ∪ X)ᶜ := by
    intro x hxS hx
    rcases hx with hxF | hxX
    · exact hFout x hxF hxS
    · rcases hxX with rfl | hxqs
      · exact hban.isRightStar.notMem hxS
      · exact hqsS x hxqs hxS
  have hFX : Disjoint F X := by
    rw [Set.disjoint_left]
    intro x hxF hxX
    rcases hxX with rfl | hxqs
    · exact hb₀notF hxF
    · exact hqsF x hxqs hxF
  have hXnbr : ∀ x ∈ X, ∃ f ∈ F, G.Adj x f := by
    intro x hx
    rcases hx with rfl | hxqs
    · exact hb₀Fnbr
    · exact hQFnbr x (hqsQ x hxqs)
  have hb₁S : b₁ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₁B)
  have hb₁FX : b₁ ∉ F ∪ X := by
    rintro (hb₁F | hb₁X)
    · exact hFout b₁ hb₁F hb₁S
    · rcases hb₁X with hb₁b₀ | hb₁qs'
      · exact hban.isRightStar.notMem (hb₁b₀.symm ▸ hb₁S)
      · exact hqsS b₁ hb₁qs' hb₁S
  have hb₁X : VertexComplete G b₁ X := by
    intro x hx
    rcases hx with rfl | hxqs
    · exact (hban.isRightStar.complete b₁ hb₁B).symm
    · exact hb₁qs x hxqs
  have hb₁F : VertexAnticomplete G b₁ F := fun f hf hadj => hFedges hf hb₁S hadj.symm
  exact ⟨hqsS, hqsR₀, hb₁qs,
    balanced_of_complete_star hG (A ∪ B ∪ C) F X hFconn hFedges hSFX hXnbr b₁
      hb₁FX hb₁X hb₁F⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of `K₄` and no even prism, let `(A, C, B)` be a
step-connected strip, and let `F` be a connected set outside the strip with no edges to it. Then
there is no anticonnected set `Q` outside the strip and `F` such that some right star with a
neighbour in `F` has a nonneighbour in `Q`, some vertex of `B` has a nonneighbour in `Q`, some left
star with a neighbour in `F` is complete to `Q`, every vertex of `Q` has a neighbour in `F` and a
neighbour in the strip, and no vertex of `Q` is a left star. This is statement 11.4 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem no_anticonnected_set_between_stars [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (A C B : Set V) (hS : StepConnected G A C B)
    (F : Set V) (hF : F ⊆ (A ∪ B ∪ C)ᶜ) (hFconn : ConnectedSet G F)
    (hFedges : G.IsAntiCompleteBetween F (A ∪ B ∪ C)) :
    ¬ ∃ Q : Set V, Q ⊆ ((A ∪ B ∪ C) ∪ F)ᶜ ∧ AnticonnectedSet G Q ∧
      (∃ w : V, IsRightStar G A C B w ∧ (∃ f ∈ F, G.Adj w f) ∧ (∃ q ∈ Q, ¬ G.Adj w q)) ∧
      (∃ b ∈ B, ∃ q ∈ Q, ¬ G.Adj b q) ∧
      (∃ u : V, IsLeftStar G A C B u ∧ (∃ f ∈ F, G.Adj u f) ∧ VertexComplete G u Q) ∧
      (∀ q ∈ Q, ∃ f ∈ F, G.Adj q f) ∧
      (∀ q ∈ Q, ∃ w ∈ A ∪ B ∪ C, G.Adj q w) ∧
      (∀ q ∈ Q, ¬ IsLeftStar G A C B q) := by
  have := Fintype.ofFinite V
  classical
  rintro ⟨Q, hQout, hQanti,
    ⟨b₀, hb₀star, hb₀Fnbr, hb₀bad⟩,
    hBbad,
    ⟨a₀, ha₀star, ha₀Fnbr, ha₀Q⟩,
    hQFnbr, hQSnbr, hQnotLeft⟩
  have hFout : ∀ x ∈ F, x ∉ A ∪ B ∪ C := fun x hx => hF hx
  obtain ⟨aA, haA⟩ := hS.nonempty.1
  obtain ⟨bB, hbB⟩ := hS.nonempty.2
  have ha₀notF : a₀ ∉ F :=
    not_mem_of_adj_strip hFedges (Or.inl (Or.inl haA)) (ha₀star.complete aA haA)
  have hb₀notF : b₀ ∉ F :=
    not_mem_of_adj_strip hFedges (Or.inl (Or.inr hbB)) (hb₀star.complete bB hbB)
  have ha₀b₀ : a₀ ≠ b₀ := fun he =>
    hb₀star.anticomplete aA (Or.inl haA) (he ▸ ha₀star.complete aA haA)
  obtain ⟨R₀, hban, hR₀F⟩ := exists_banister_through_connected_set hFout hFedges hFconn
    ha₀star hb₀star hS.nonempty.1 hS.nonempty.2 ha₀Fnbr hb₀Fnbr
  have hodd := odd_rungs_and_odd_banister G hG hprism A C B hS a₀ b₀ R₀ hban
  obtain ⟨qs, q₁, qn, hqs, hqsQ, hb₀q₁, hBqn, hb₀tail, hBdrop⟩ :=
    exists_minimal_antipath Q B b₀ hQanti hb₀bad hBbad
  have hqnQ : qn ∈ Q := hqsQ qn (mem_of_getLast?_eq_some hqs.2.2)
  have hqnS : qn ∉ A ∪ B ∪ C := fun hmem => hQout hqnQ (Or.inl hmem)
  have hqnF : qn ∉ F := fun hmem => hQout hqnQ (Or.inr hmem)
  obtain ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, hb₁B, hb₂B, hqnb₁, hqnb₂⟩ :=
    exists_mixed_step_of_non_leftStar hG hK4 hS hFout hFconn hFedges hban
      ha₀notF ha₀b₀ hb₀Fnbr hqnS (ha₀Q qn hqnQ).ne.symm
      (hQFnbr qn hqnQ) (hQSnbr qn hqnQ) (hQnotLeft qn hqnQ) hBqn
  have hlen2 : 2 ≤ qs.length := by
    by_contra hshort
    have hpos := path_length_pos hqs.1
    obtain ⟨q, hshape⟩ := List.length_eq_one_iff.mp (by omega : qs.length = 1)
    have hq₁eq : q = q₁ := Option.some_injective _ (by have h := hqs.2.1; rw [hshape] at h; exact h)
    have hqneq : q = qn := Option.some_injective _ (by have h := hqs.2.2; rw [hshape] at h; exact h)
    have heq : q₁ = qn := hq₁eq.symm.trans hqneq
    exact false_of_mixed_step_neighbour hG hK4 hprism A C B F hFout hFconn hFedges
      a₀ b₀ R₀ hban hR₀F hb₀Fnbr a₁ b₁ a₂ b₂ R₁ R₂ hstep qn hqnS hqnF (hQFnbr qn hqnQ)
      (ha₀Q qn hqnQ) hqnb₁.symm (heq ▸ hb₀q₁) (fun h => hqnb₂ h.symm)
  obtain ⟨hqsS, hqsR₀, hb₁qs, hbal⟩ := balanced_of_minimal_antipath_ends hG hFout hFconn hFedges
    hQout hQFnbr hQnotLeft hban hR₀F hb₀notF hb₀Fnbr hqs hlen2 hqsQ hb₀tail hBdrop hb₁B hqnb₁
  exact false_of_minimal_antipath_balanced hG A C B a₀ b₀ R₀ hban hodd.2
    a₁ b₁ a₂ b₂ R₁ R₂ hstep (hodd.1 a₂ R₂ b₂ hstep.rung₂) qs q₁ qn hqs hlen2 hqsS hqsR₀
    (fun x hx => ha₀Q x (hqsQ x hx)) hb₁qs hb₀q₁ hb₀tail
    (fun h => hqnb₂ h.symm) (fun x hx => (hBdrop x hx b₂ hb₂B).symm) hbal

end PaperLib.PerfectGraph
