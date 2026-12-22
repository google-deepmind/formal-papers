module

public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.ChainBlock

/-!
# Universal Ladder Induction for Prime $P_7$-Free Bipartite Graphs

This file defines a self-reproducing partition configuration
(`PaperLib.SimpleGraph.LadderConfig`) in a finite prime $P_7$-free bipartite graph `(G, A, B)` and
proves that no such configuration exists (`PaperLib.SimpleGraph.not_exists_ladderConfig`) by strong
induction on the size of the remaining set `bRem`.

## Main declarations

- `PaperLib.SimpleGraph.LadderConfig`
- `PaperLib.SimpleGraph.not_exists_ladderConfig`

## References

* Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, *Graph
  parameters, implicit representations and factorial properties*, arXiv:2303.04453 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

open SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*}

/-! ### 2. Universal Ladder Configuration and Termination -/

section Ladder

/-- A self-reproducing **ladder configuration** in a finite bipartite graph `(G, A, B)`:
partitions `B = bPrev ⊔ Y₁ ⊔ Y₂ ⊔ bRem` and `A = aDead ∪ rA ∪ Z₁ ∪ Z₂ ∪ X₁ ∪ X₂ ∪ aRem`
equipped with top subsets `y1Top ⊆ Y₁` and `y2Top ⊆ Y₂` of size at least `2` satisfying the
cross-layer adjacency, non-adjacency, and uniformity invariants. -/
structure LadderConfig [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) where
  /-- Previously peeled vertices in `B`. -/
  bPrev : Finset V
  /-- Active side-1 frontier in `B`. -/
  Y₁ : Finset V
  /-- Active side-2 frontier in `B`. -/
  Y₂ : Finset V
  /-- Remaining unprocessed vertices in `B`. -/
  bRem : Finset V
  /-- Dead vertices in `A` anticomplete to `Y₁ ∪ Y₂ ∪ bRem`. -/
  aDead : Finset V
  /-- Residual vertices in `A` anticomplete to `bPrev ∪ Y₁ ∪ Y₂`. -/
  rA : Finset V
  /-- Side-1 support vertices in `A` hitting `Y₁` and avoiding `Y₂ ∪ bRem`. -/
  Z₁ : Finset V
  /-- Side-2 support vertices in `A` hitting `Y₂` and avoiding `Y₁ ∪ bRem`. -/
  Z₂ : Finset V
  /-- Side-1 mixed frontier in `A`. -/
  X₁ : Finset V
  /-- Side-2 mixed frontier in `A`. -/
  X₂ : Finset V
  /-- Remaining vertices in `A` complete to `bPrev ∪ Y₁ ∪ Y₂`. -/
  aRem : Finset V
  /-- Uniform top slice of `Y₁` of size at least `2`. -/
  y1Top : Finset V
  /-- Uniform top slice of `Y₂` of size at least `2`. -/
  y2Top : Finset V
  hB_prev_sub : bPrev ⊆ B
  hY₁_sub : Y₁ ⊆ B
  hY₂_sub : Y₂ ⊆ B
  hB_rem_sub : bRem ⊆ B
  hB_cover : ∀ b ∈ B, b ∈ bPrev ∨ b ∈ Y₁ ∨ b ∈ Y₂ ∨ b ∈ bRem
  hB_disj_p1 : Disjoint bPrev Y₁
  hB_disj_p2 : Disjoint bPrev Y₂
  hB_disj_pr : Disjoint bPrev bRem
  hB_disj_12 : Disjoint Y₁ Y₂
  hB_disj_1r : Disjoint Y₁ bRem
  hB_disj_2r : Disjoint Y₂ bRem
  hB_prev_ne : bPrev.Nonempty
  hY₁_ne : Y₁.Nonempty
  hY₂_ne : Y₂.Nonempty
  hA_dead_sub : aDead ⊆ A
  hR_A_sub : rA ⊆ A
  hZ₁_sub : Z₁ ⊆ A
  hZ₂_sub : Z₂ ⊆ A
  hX₁_sub : X₁ ⊆ A
  hX₂_sub : X₂ ⊆ A
  hA_rem_sub : aRem ⊆ A
  hA_cover : ∀ a ∈ A, a ∈ aDead ∨ a ∈ rA ∨ a ∈ Z₁ ∨ a ∈ Z₂ ∨ a ∈ X₁ ∨ a ∈ X₂ ∨ a ∈ aRem
  hX₁_ne : X₁.Nonempty
  hX₂_ne : X₂.Nonempty
  hA_dead_anti : ∀ a ∈ aDead, ∀ b ∈ Y₁ ∪ Y₂ ∪ bRem, ¬ G.Adj a b
  hR_A_anti : ∀ a ∈ rA, ∀ b ∈ bPrev ∪ Y₁ ∪ Y₂, ¬ G.Adj a b
  hZ₁_hit : ∀ y ∈ Y₁, ∃ z ∈ Z₁, G.Adj z y
  hZ₁_anti : ∀ z ∈ Z₁, ∀ b ∈ Y₂ ∪ bRem, ¬ G.Adj z b
  hZ₁_miss : ∀ z ∈ Z₁, ∃ b ∈ bPrev, ¬ G.Adj z b
  hZ₂_hit : ∀ y ∈ Y₂, ∃ z ∈ Z₂, G.Adj z y
  hZ₂_anti : ∀ z ∈ Z₂, ∀ b ∈ Y₁ ∪ bRem, ¬ G.Adj z b
  hZ₂_miss : ∀ z ∈ Z₂, ∃ b ∈ bPrev, ¬ G.Adj z b
  hX₁_comp : ∀ x ∈ X₁, ∀ b ∈ bPrev ∪ Y₂, G.Adj x b
  hX₁_miss : ∀ x ∈ X₁, ∃ y ∈ Y₁, ¬ G.Adj x y
  hX₂_comp : ∀ x ∈ X₂, ∀ b ∈ bPrev ∪ Y₁, G.Adj x b
  hX₂_miss : ∀ x ∈ X₂, ∃ y ∈ Y₂, ¬ G.Adj x y
  hA_rem_comp : ∀ a ∈ aRem, ∀ b ∈ bPrev ∪ Y₁ ∪ Y₂, G.Adj a b
  hY₁_top_sub : y1Top ⊆ Y₁
  hY₁_top_card : 2 ≤ #y1Top
  hY₁_top_unifA : ∀ a ∈ A, a ∉ X₁ →
    (∀ y ∈ y1Top, G.Adj a y) ∨ (∀ y ∈ y1Top, ¬ G.Adj a y)
  hY₁_rest_unifX : ∀ y ∈ Y₁, y ∉ y1Top →
    (∀ x ∈ X₁, (∃ y₁ ∈ y1Top, G.Adj x y₁) → (∃ y₂ ∈ y1Top, ¬ G.Adj x y₂) → G.Adj x y) ∨
    (∀ x ∈ X₁, (∃ y₁ ∈ y1Top, G.Adj x y₁) → (∃ y₂ ∈ y1Top, ¬ G.Adj x y₂) → ¬ G.Adj x y)
  hY₂_top_sub : y2Top ⊆ Y₂
  hY₂_top_card : 2 ≤ #y2Top
  hY₂_top_unifA : ∀ a ∈ A, a ∉ X₂ →
    (∀ y ∈ y2Top, G.Adj a y) ∨ (∀ y ∈ y2Top, ¬ G.Adj a y)
  hY₂_rest_unifX : ∀ y ∈ Y₂, y ∉ y2Top →
    (∀ x ∈ X₂, (∃ y₁ ∈ y2Top, G.Adj x y₁) → (∃ y₂ ∈ y2Top, ¬ G.Adj x y₂) → G.Adj x y) ∨
    (∀ x ∈ X₂, (∃ y₁ ∈ y2Top, G.Adj x y₁) → (∃ y₂ ∈ y2Top, ¬ G.Adj x y₂) → ¬ G.Adj x y)

private def LadderConfig.swap [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (L : LadderConfig G A B) : LadderConfig G A B where
  bPrev := L.bPrev
  Y₁ := L.Y₂
  Y₂ := L.Y₁
  bRem := L.bRem
  aDead := L.aDead
  rA := L.rA
  Z₁ := L.Z₂
  Z₂ := L.Z₁
  X₁ := L.X₂
  X₂ := L.X₁
  aRem := L.aRem
  y1Top := L.y2Top
  y2Top := L.y1Top
  hB_prev_sub := L.hB_prev_sub
  hY₁_sub := L.hY₂_sub
  hY₂_sub := L.hY₁_sub
  hB_rem_sub := L.hB_rem_sub
  hB_cover := fun b hb ↦ by
    rcases L.hB_cover b hb with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  hB_disj_p1 := L.hB_disj_p2
  hB_disj_p2 := L.hB_disj_p1
  hB_disj_pr := L.hB_disj_pr
  hB_disj_12 := L.hB_disj_12.symm
  hB_disj_1r := L.hB_disj_2r
  hB_disj_2r := L.hB_disj_1r
  hB_prev_ne := L.hB_prev_ne
  hY₁_ne := L.hY₂_ne
  hY₂_ne := L.hY₁_ne
  hA_dead_sub := L.hA_dead_sub
  hR_A_sub := L.hR_A_sub
  hZ₁_sub := L.hZ₂_sub
  hZ₂_sub := L.hZ₁_sub
  hX₁_sub := L.hX₂_sub
  hX₂_sub := L.hX₁_sub
  hA_rem_sub := L.hA_rem_sub
  hA_cover := fun a ha ↦ by
    rcases L.hA_cover a ha with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  hX₁_ne := L.hX₂_ne
  hX₂_ne := L.hX₁_ne
  hA_dead_anti := fun a ha b hb ↦ L.hA_dead_anti a ha b (by
    simp only [Finset.mem_union] at hb ⊢; tauto)
  hR_A_anti := fun a ha b hb ↦ L.hR_A_anti a ha b (by
    simp only [Finset.mem_union] at hb ⊢; tauto)
  hZ₁_hit := L.hZ₂_hit
  hZ₁_anti := L.hZ₂_anti
  hZ₁_miss := L.hZ₂_miss
  hZ₂_hit := L.hZ₁_hit
  hZ₂_anti := L.hZ₁_anti
  hZ₂_miss := L.hZ₁_miss
  hX₁_comp := L.hX₂_comp
  hX₁_miss := L.hX₂_miss
  hX₂_comp := L.hX₁_comp
  hX₂_miss := L.hX₁_miss
  hA_rem_comp := fun a ha b hb ↦ L.hA_rem_comp a ha b (by
    simp only [Finset.mem_union] at hb ⊢; tauto)
  hY₁_top_sub := L.hY₂_top_sub
  hY₁_top_card := L.hY₂_top_card
  hY₁_top_unifA := L.hY₂_top_unifA
  hY₁_rest_unifX := L.hY₂_rest_unifX
  hY₂_top_sub := L.hY₁_top_sub
  hY₂_top_card := L.hY₁_top_card
  hY₂_top_unifA := L.hY₁_top_unifA
  hY₂_rest_unifX := L.hY₁_rest_unifX

/-- Step L1: some `q ∈ bRem` is mixed on `X₁_mix`, hence `Y₁'` is nonempty. -/
private lemma ladder_exists_mixed_B_rem [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (L : LadderConfig G A B) :
    let X₁_mix := L.X₁.filter fun x ↦
      (∃ y₁ ∈ L.y1Top, G.Adj x y₁) ∧ (∃ y₂ ∈ L.y1Top, ¬ G.Adj x y₂)
    ∃ q ∈ L.bRem, (∃ x ∈ X₁_mix, G.Adj x q) ∧ (∃ x ∈ X₁_mix, ¬ G.Adj x q) := by
  intro X₁_mix
  have hAB : Disjoint A B := Finset.disjoint_coe.mp hbip.disjoint
  by_contra hno
  push Not at hno
  let U := X₁_mix ∪ L.y1Top
  have hU_ne : ∃ v : V, v ∉ U := by
    obtain ⟨b, hb⟩ := L.hB_prev_ne
    refine ⟨b, fun hbU ↦ ?_⟩
    rcases Finset.mem_union.mp hbU with hbX | hbY
    · exact Finset.disjoint_left.mp hAB (L.hX₁_sub (Finset.mem_filter.mp hbX).1) (L.hB_prev_sub hb)
    · exact Finset.disjoint_left.mp L.hB_disj_p1 hb (L.hY₁_top_sub hbY)
  have hAU : A ∩ U = X₁_mix := by
    ext x; simp only [Finset.mem_inter, U, Finset.mem_union]
    refine ⟨fun ⟨hxA, hx⟩ ↦ hx.elim id fun hxY ↦
      False.elim (Finset.disjoint_left.mp hAB hxA (L.hY₁_sub (L.hY₁_top_sub hxY))),
      fun hx ↦ ⟨L.hX₁_sub (Finset.mem_filter.mp hx).1, Or.inl hx⟩⟩
  have hBU : B ∩ U = L.y1Top := by
    ext x; simp only [Finset.mem_inter, U, Finset.mem_union]
    refine ⟨fun ⟨hxB, hx⟩ ↦ hx.elim (fun hxX ↦
      False.elim (Finset.disjoint_left.mp hAB (L.hX₁_sub (Finset.mem_filter.mp hxX).1) hxB)) id,
      fun hx ↦ ⟨L.hY₁_sub (L.hY₁_top_sub hx), Or.inr hx⟩⟩
  have hmod : G.IsBipartiteBiModule (A : Set V) (B : Set V) (U : Set V) := by
    refine exists_finset_biModule_of_finset (fun b hbB hbU ↦ ?_) (fun a haA haU ↦ ?_)
    · have hX : ∀ x, x ∈ A ∧ x ∈ U ↔ x ∈ X₁_mix := fun x ↦ by rw [← Finset.mem_inter, hAU]
      rcases L.hB_cover b hbB with hbP | hbY1 | hbY2 | hbR
      · left; intro a haA haU
        exact L.hX₁_comp a (Finset.mem_filter.mp ((hX a).mp ⟨haA, haU⟩)).1 b
          (Finset.mem_union_left _ hbP)
      · have hbNotTop : b ∉ L.y1Top := fun h ↦ hbU (Finset.mem_union_right _ h)
        rcases L.hY₁_rest_unifX b hbY1 hbNotTop with hall | hnone
        · left; intro a haA haU
          have haM := Finset.mem_filter.mp ((hX a).mp ⟨haA, haU⟩)
          exact hall a haM.1 haM.2.1 haM.2.2
        · right; intro a haA haU
          have haM := Finset.mem_filter.mp ((hX a).mp ⟨haA, haU⟩)
          exact hnone a haM.1 haM.2.1 haM.2.2
      · left; intro a haA haU
        exact L.hX₁_comp a (Finset.mem_filter.mp ((hX a).mp ⟨haA, haU⟩)).1 b
          (Finset.mem_union_right _ hbY2)
      · by_cases hex : ∃ x ∈ X₁_mix, G.Adj x b
        · left; intro a haA haU
          exact hno b hbR hex a ((hX a).mp ⟨haA, haU⟩)
        · right; intro a haA haU hadj
          exact hex ⟨a, (hX a).mp ⟨haA, haU⟩, hadj⟩
    · have hY : ∀ x, x ∈ B ∧ x ∈ U ↔ x ∈ L.y1Top := fun x ↦ by rw [← Finset.mem_inter, hBU]
      by_cases haX1 : a ∈ L.X₁
      · have haNotMix : a ∉ X₁_mix := fun h ↦ haU (Finset.mem_union_left _ h)
        by_cases hhit : ∃ y ∈ L.y1Top, G.Adj a y
        · left; intro b hbB hbU
          by_contra hmiss
          exact haNotMix (Finset.mem_filter.mpr ⟨haX1, hhit, ⟨b, (hY b).mp ⟨hbB, hbU⟩, hmiss⟩⟩)
        · right; intro b hbB hbU hadj
          exact hhit ⟨b, (hY b).mp ⟨hbB, hbU⟩, hadj⟩
      · rcases L.hY₁_top_unifA a haA haX1 with hall | hnone
        · left; intro b hbB hbU; exact hall b ((hY b).mp ⟨hbB, hbU⟩)
        · right; intro b hbB hbU; exact hnone b ((hY b).mp ⟨hbB, hbU⟩)
  have ⟨_, hB1⟩ := finset_card_le_one_of_isBipartitePrime hprime hU_ne hmod
  rw [hBU] at hB1
  have := L.hY₁_top_card
  omega

/-- Step L2: `Y₁'` and `Y₂'` are disjoint. -/
private lemma ladder_Y1'_disjoint_Y2' [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (L : LadderConfig G A B) {b : V} (hb : b ∈ L.bRem)
    {x₁ x₂ : V} (hx₁ : x₁ ∈ L.X₁) (hx₂ : x₂ ∈ L.X₂)
    (h1 : G.Adj x₁ b) (h2 : G.Adj x₂ b) : False := by
  obtain ⟨y₁, hy₁, hnx1y1⟩ := L.hX₁_miss x₁ hx₁
  obtain ⟨z₁, hz₁, hz1y1⟩ := L.hZ₁_hit y₁ hy₁
  obtain ⟨y₂, hy₂, hnx2y2⟩ := L.hX₂_miss x₂ hx₂
  obtain ⟨z₂, hz₂, hz2y2⟩ := L.hZ₂_hit y₂ hy₂
  exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
    (L.hZ₁_sub hz₁) (L.hX₂_sub hx₂) (L.hX₁_sub hx₁) (L.hZ₂_sub hz₂)
    (L.hY₁_sub hy₁) (L.hB_rem_sub hb) (L.hY₂_sub hy₂)
    hz1y1 (L.hX₂_comp x₂ hx₂ y₁ (Finset.mem_union_right _ hy₁)) h2 h1
    (L.hX₁_comp x₁ hx₁ y₂ (Finset.mem_union_right _ hy₂)) hz2y2
    (L.hZ₁_anti z₁ hz₁ b (Finset.mem_union_right _ hb))
    (L.hZ₁_anti z₁ hz₁ y₂ (Finset.mem_union_left _ hy₂))
    hnx2y2 hnx1y1
    (L.hZ₂_anti z₂ hz₂ y₁ (Finset.mem_union_left _ hy₁))
    (L.hZ₂_anti z₂ hz₂ b (Finset.mem_union_right _ hb)) hfree

/-- Step L3: `rA` is anticomplete to `Y₁'`. -/
private lemma ladder_RA_anti_Y1' [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (L : LadderConfig G A B) {r_a b x₁ : V} (hra : r_a ∈ L.rA) (hb : b ∈ L.bRem)
    (hx₁ : x₁ ∈ L.X₁) (h1 : G.Adj x₁ b) (hra_b : G.Adj r_a b) : False := by
  obtain ⟨y₁, hy₁, hnx1y1⟩ := L.hX₁_miss x₁ hx₁
  obtain ⟨z₁, hz₁, hz1y1⟩ := L.hZ₁_hit y₁ hy₁
  obtain ⟨bp, hbp, hnz1bp⟩ := L.hZ₁_miss z₁ hz₁
  obtain ⟨x₂, hx₂⟩ := L.hX₂_ne
  have hnx2b : ¬ G.Adj x₂ b := fun h2 ↦ ladder_Y1'_disjoint_Y2' hbip hfree L hb hx₁ hx₂ h1 h2
  exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
    (L.hR_A_sub hra) (L.hX₁_sub hx₁) (L.hX₂_sub hx₂) (L.hZ₁_sub hz₁)
    (L.hB_rem_sub hb) (L.hB_prev_sub hbp) (L.hY₁_sub hy₁)
    hra_b h1 (L.hX₁_comp x₁ hx₁ bp (Finset.mem_union_left _ hbp))
    (L.hX₂_comp x₂ hx₂ bp (Finset.mem_union_left _ hbp))
    (L.hX₂_comp x₂ hx₂ y₁ (Finset.mem_union_right _ hy₁)) hz1y1
    (L.hR_A_anti r_a hra bp (Finset.mem_union_left _ (Finset.mem_union_left _ hbp)))
    (L.hR_A_anti r_a hra y₁ (Finset.mem_union_left _ (Finset.mem_union_right _ hy₁)))
    hnx1y1 hnx2b
    (L.hZ₁_anti z₁ hz₁ b (Finset.mem_union_right _ hb)) hnz1bp hfree

/-- Step L4: order law of `Y₁'` on `X₁` with respect to `Y₁`. -/
private lemma ladder_order_Y1'_on_X1 [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (L : LadderConfig G A B) {q p x₁p x₁m x₂ y₁ : V}
    (hq : q ∈ L.bRem) (hp : p ∈ L.bRem)
    (hx₁p : x₁p ∈ L.X₁) (hx₁m : x₁m ∈ L.X₁) (hx₂ : x₂ ∈ L.X₂) (hy₁ : y₁ ∈ L.Y₁)
    (hx2p : G.Adj x₂ p) (hx1pq : G.Adj x₁p q) (hnx1mq : ¬ G.Adj x₁m q)
    (hx1my1 : G.Adj x₁m y₁) : G.Adj x₁p y₁ := by
  by_contra hnx1py1
  obtain ⟨y₂, hy₂, hnx2y2⟩ := L.hX₂_miss x₂ hx₂
  have hnx2q : ¬ G.Adj x₂ q := fun h ↦ ladder_Y1'_disjoint_Y2' hbip hfree L hq hx₁p hx₂ hx1pq h
  have hnx1pp : ¬ G.Adj x₁p p := fun h ↦ ladder_Y1'_disjoint_Y2' hbip hfree L hp hx₁p hx₂ h hx2p
  have hnx1mp : ¬ G.Adj x₁m p := fun h ↦ ladder_Y1'_disjoint_Y2' hbip hfree L hp hx₁m hx₂ h hx2p
  exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip.symm
    (L.hB_rem_sub hq) (L.hY₂_sub hy₂) (L.hY₁_sub hy₁) (L.hB_rem_sub hp)
    (L.hX₁_sub hx₁p) (L.hX₁_sub hx₁m) (L.hX₂_sub hx₂)
    hx1pq.symm (L.hX₁_comp x₁p hx₁p y₂ (Finset.mem_union_right _ hy₂)).symm
    (L.hX₁_comp x₁m hx₁m y₂ (Finset.mem_union_right _ hy₂)).symm
    hx1my1.symm (L.hX₂_comp x₂ hx₂ y₁ (Finset.mem_union_right _ hy₁)).symm hx2p.symm
    (mt G.adj_symm hnx1mq) (mt G.adj_symm hnx2q)
    (mt G.adj_symm hnx2y2) (mt G.adj_symm hnx1py1)
    (mt G.adj_symm hnx1pp) (mt G.adj_symm hnx1mp) hfree

/-- Step L6a: no vertex of `aRem` misses both `q ∈ Y₁'` and `p ∈ Y₂'`. -/
private lemma ladder_Arem_no_double_miss [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (L : LadderConfig G A B) {a q p x₁ x₂ : V}
    (ha : a ∈ L.aRem) (hq : q ∈ L.bRem) (hp : p ∈ L.bRem)
    (hx₁ : x₁ ∈ L.X₁) (hx₂ : x₂ ∈ L.X₂) (hx1q : G.Adj x₁ q) (hx2p : G.Adj x₂ p)
    (hnaq : ¬ G.Adj a q) (hnap : ¬ G.Adj a p) : False := by
  obtain ⟨y₁, hy₁, hnx1y1⟩ := L.hX₁_miss x₁ hx₁
  obtain ⟨y₂, hy₂, hnx2y2⟩ := L.hX₂_miss x₂ hx₂
  have hnx2q : ¬ G.Adj x₂ q := fun h ↦ ladder_Y1'_disjoint_Y2' hbip hfree L hq hx₁ hx₂ hx1q h
  have hnx1p : ¬ G.Adj x₁ p := fun h ↦ ladder_Y1'_disjoint_Y2' hbip hfree L hp hx₁ hx₂ h hx2p
  exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip.symm
    (L.hB_rem_sub hq) (L.hY₂_sub hy₂) (L.hY₁_sub hy₁) (L.hB_rem_sub hp)
    (L.hX₁_sub hx₁) (L.hA_rem_sub ha) (L.hX₂_sub hx₂)
    hx1q.symm (L.hX₁_comp x₁ hx₁ y₂ (Finset.mem_union_right _ hy₂)).symm
    (L.hA_rem_comp a ha y₂ (Finset.mem_union_right _ hy₂)).symm
    (L.hA_rem_comp a ha y₁ (Finset.mem_union_left _ (Finset.mem_union_right _ hy₁))).symm
    (L.hX₂_comp x₂ hx₂ y₁ (Finset.mem_union_right _ hy₁)).symm hx2p.symm
    (mt G.adj_symm hnaq) (mt G.adj_symm hnx2q)
    (mt G.adj_symm hnx2y2) (mt G.adj_symm hnx1y1)
    (mt G.adj_symm hnx1p) (mt G.adj_symm hnap) hfree

/-- Step L7a: order law of `X₁'` on `Y₁'` with respect to `X₁`. -/
private lemma ladder_order_X1'_on_Y1' [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (L : LadderConfig G A B) {a₁ a₂ qp qm pm x₁ x₂ : V}
    (ha₁ : a₁ ∈ L.aRem) (ha₂ : a₂ ∈ L.aRem)
    (hqp : qp ∈ L.bRem) (hqm : qm ∈ L.bRem) (hpm : pm ∈ L.bRem)
    (hx₁ : x₁ ∈ L.X₁) (hx₂ : x₂ ∈ L.X₂)
    (hqp_hit : ∃ x ∈ L.X₁, G.Adj x qp) (hx2pm : G.Adj x₂ pm)
    (ha1qp : G.Adj a₁ qp) (hna1qm : ¬ G.Adj a₁ qm) (hna2pm : ¬ G.Adj a₂ pm)
    (hx1qm : G.Adj x₁ qm) : G.Adj x₁ qp := by
  by_contra hnx1qp
  obtain ⟨x₁', hx₁', hx1'qp⟩ := hqp_hit
  have ha1pm : G.Adj a₁ pm := by
    by_contra h
    exact ladder_Arem_no_double_miss hbip hfree L ha₁ hqm hpm hx₁ hx₂ hx1qm hx2pm hna1qm h
  have ha2qm : G.Adj a₂ qm := by
    by_contra h
    exact ladder_Arem_no_double_miss hbip hfree L ha₂ hqm hpm hx₁ hx₂ hx1qm hx2pm h hna2pm
  have ha2qp : G.Adj a₂ qp := by
    by_contra h
    exact ladder_Arem_no_double_miss hbip hfree L ha₂ hqp hpm hx₁' hx₂ hx1'qp hx2pm h hna2pm
  have hnx1pm : ¬ G.Adj x₁ pm := fun h ↦ ladder_Y1'_disjoint_Y2' hbip hfree L hpm hx₁ hx₂ h hx2pm
  have hnx2qm : ¬ G.Adj x₂ qm := fun h ↦ ladder_Y1'_disjoint_Y2' hbip hfree L hqm hx₁ hx₂ hx1qm h
  have hnx2qp : ¬ G.Adj x₂ qp := fun h ↦ ladder_Y1'_disjoint_Y2' hbip hfree L hqp hx₁' hx₂ hx1'qp h
  exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
    (L.hX₁_sub hx₁) (L.hA_rem_sub ha₂) (L.hA_rem_sub ha₁) (L.hX₂_sub hx₂)
    (L.hB_rem_sub hqm) (L.hB_rem_sub hqp) (L.hB_rem_sub hpm)
    hx1qm ha2qm ha2qp ha1qp ha1pm hx2pm
    hnx1qp hnx1pm hna2pm hna1qm hnx2qm hnx2qp hfree

/-- Helper for one side of L5 + L6b: produces `X₁_same ⊆ X₁_mix` (`#X₁_same ≥ 2`) and proves that
some `a ∈ X₁'` is mixed on `Y₁'_mix` (in particular `X₁'` is nonempty) and every vertex of `X₁`
outside `X₁_same` is uniform on `Y₁'_mix`. -/
private lemma ladder_side_X1'_mixed [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (L : LadderConfig G A B) :
    let Y₁' := L.bRem.filter fun b ↦ ∃ x ∈ L.X₁, G.Adj x b
    let X₁' := L.aRem.filter fun a ↦ ∃ q ∈ Y₁', ¬ G.Adj a q
    ∃ (X₁_same : Finset V) (Y₁'_mix : Finset V),
      X₁_same ⊆ L.X₁ ∧ 2 ≤ #X₁_same ∧
      Y₁'_mix = Y₁'.filter (fun q ↦ (∃ x ∈ X₁_same, G.Adj x q) ∧ (∃ x ∈ X₁_same, ¬ G.Adj x q)) ∧
      (∀ b ∈ L.Y₁, (∀ x ∈ X₁_same, G.Adj x b) ∨ (∀ x ∈ X₁_same, ¬ G.Adj x b)) ∧
      (∀ x ∈ L.X₁, x ∉ X₁_same →
        (∀ q ∈ Y₁'_mix, G.Adj x q) ∨ (∀ q ∈ Y₁'_mix, ¬ G.Adj x q)) ∧
      (∃ a ∈ X₁', (∃ q ∈ Y₁'_mix, G.Adj a q) ∧ (∃ q ∈ Y₁'_mix, ¬ G.Adj a q)) := by
  intro Y₁' X₁'
  have hAB : Disjoint A B := Finset.disjoint_coe.mp hbip.disjoint
  let X₁_mix := L.X₁.filter fun x ↦
    (∃ y₁ ∈ L.y1Top, G.Adj x y₁) ∧ (∃ y₂ ∈ L.y1Top, ¬ G.Adj x y₂)
  obtain ⟨q_mix, hq_mixR, ⟨x_h, hx_h, hxhq⟩, ⟨x_m, hx_m, hnxmq⟩⟩ :=
    ladder_exists_mixed_B_rem hbip hprime L
  have hq_mixY1' : q_mix ∈ Y₁' :=
    Finset.mem_filter.mpr ⟨hq_mixR, ⟨x_h, (Finset.mem_filter.mp hx_h).1, hxhq⟩⟩
  obtain ⟨p_ex, hp_exR, ⟨x₂_ex, hx₂_ex, hx2p⟩, _⟩ :=
    ladder_exists_mixed_B_rem hbip hprime L.swap
  have hx₂_ex' : x₂_ex ∈ L.X₂ := (Finset.mem_filter.mp hx₂_ex).1
  have hOrd : ∀ p₁ ∈ X₁_mix, ∀ p₂ ∈ X₁_mix, (∃ r ∈ Y₁', G.Adj p₂ r ∧ ¬ G.Adj p₁ r) →
      ∀ q ∈ L.y1Top, G.Adj p₁ q → G.Adj p₂ q := by
    intro p₁ hp₁ p₂ hp₂ ⟨r, hrY1', hp2r, hnp1r⟩ y hy h1
    exact ladder_order_Y1'_on_X1 hbip hfree L (Finset.mem_filter.mp hrY1').1 hp_exR
      (Finset.mem_filter.mp hp₂).1 (Finset.mem_filter.mp hp₁).1 hx₂_ex'
      (L.hY₁_top_sub hy) hx2p hp2r hnp1r h1
  have hUnifP : ∀ b ∈ B, b ∉ L.y1Top → b ∉ Y₁' →
      (∀ p ∈ X₁_mix, G.Adj p b) ∨ (∀ p ∈ X₁_mix, ¬ G.Adj p b) := by
    intro b hbB hbNotTop hbNotY1'
    rcases L.hB_cover b hbB with hbP | hbY1 | hbY2 | hbR
    · left; intro p hp; exact L.hX₁_comp p (Finset.mem_filter.mp hp).1 b
        (Finset.mem_union_left _ hbP)
    · rcases L.hY₁_rest_unifX b hbY1 hbNotTop with hall | hnone
      · left; intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact hall p hp'.1 hp'.2.1 hp'.2.2
      · right; intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact hnone p hp'.1 hp'.2.1 hp'.2.2
    · left; intro p hp; exact L.hX₁_comp p (Finset.mem_filter.mp hp).1 b
        (Finset.mem_union_right _ hbY2)
    · right; intro p hp hadj
      exact hbNotY1' (Finset.mem_filter.mpr ⟨hbR, ⟨p, (Finset.mem_filter.mp hp).1, hadj⟩⟩)
  have hUnifQ : ∀ a ∈ A, a ∉ X₁_mix →
      (∀ q ∈ L.y1Top, G.Adj a q) ∨ (∀ q ∈ L.y1Top, ¬ G.Adj a q) := by
    intro a haA haNotMix
    by_cases haX1 : a ∈ L.X₁
    · by_cases hhit : ∃ y ∈ L.y1Top, G.Adj a y
      · left; intro y hy; by_contra hmiss
        exact haNotMix (Finset.mem_filter.mpr ⟨haX1, hhit, ⟨y, hy, hmiss⟩⟩)
      · right; intro y hy hadj; exact hhit ⟨y, hy, hadj⟩
    · exact L.hY₁_top_unifA a haA haX1
  have hQR : Disjoint L.y1Top Y₁' :=
    Finset.disjoint_left.mpr fun b hb1 hb2 ↦
      Finset.disjoint_left.mp L.hB_disj_1r (L.hY₁_top_sub hb1) (Finset.mem_filter.mp hb2).1
  obtain ⟨e₀, he₀Top, he₀Hit, hXsame_card⟩ :=
    exists_minNbr_pair_of_order_law hbip hprime
      ((Finset.filter_subset _ _).trans L.hX₁_sub)
      (L.hY₁_top_sub.trans L.hY₁_sub)
      ((Finset.filter_subset _ _).trans L.hB_rem_sub)
      hQR hUnifP hUnifQ hOrd
      ⟨q_mix, hq_mixY1', ⟨x_h, hx_h, hxhq⟩, ⟨x_m, hx_m, hnxmq⟩⟩
      (fun x hx ↦ (Finset.mem_filter.mp hx).2.1)
  let X₁_same := X₁_mix.filter fun x ↦ L.y1Top.filter (G.Adj x) = {e₀}
  let Y₁'_mix := Y₁'.filter fun q ↦ (∃ x ∈ X₁_same, G.Adj x q) ∧ (∃ x ∈ X₁_same, ¬ G.Adj x q)
  have hXsame_sub_mix : X₁_same ⊆ X₁_mix := Finset.filter_subset _ _
  have hXsame_sub_X1 : X₁_same ⊆ L.X₁ := hXsame_sub_mix.trans (Finset.filter_subset _ _)
  have hY1_unif_same : ∀ b ∈ L.Y₁,
      (∀ x ∈ X₁_same, G.Adj x b) ∨ (∀ x ∈ X₁_same, ¬ G.Adj x b) := by
    intro b hbY1
    by_cases hbTop : b ∈ L.y1Top
    · by_cases hbe : b = e₀
      · left; intro x hx; exact hbe ▸ he₀Hit x (hXsame_sub_mix hx)
      · right; intro x hx hadj
        have hmem : b ∈ L.y1Top.filter (G.Adj x) := Finset.mem_filter.mpr ⟨hbTop, hadj⟩
        rw [(Finset.mem_filter.mp hx).2] at hmem
        exact hbe (Finset.mem_singleton.mp hmem)
    · rcases L.hY₁_rest_unifX b hbY1 hbTop with hall | hnone
      · left; intro x hx
        have hxM := Finset.mem_filter.mp (hXsame_sub_mix hx)
        exact hall x hxM.1 hxM.2.1 hxM.2.2
      · right; intro x hx
        have hxM := Finset.mem_filter.mp (hXsame_sub_mix hx)
        exact hnone x hxM.1 hxM.2.1 hxM.2.2
  have hX1_rest_unif : ∀ x ∈ L.X₁, x ∉ X₁_same →
      (∀ q ∈ Y₁'_mix, G.Adj x q) ∨ (∀ q ∈ Y₁'_mix, ¬ G.Adj x q) := by
    intro x hxX1 hxNotSame
    by_cases hxHitOther : ∃ y ∈ L.y1Top, y ≠ e₀ ∧ G.Adj x y
    · obtain ⟨y, hyTop, hyne, hxy⟩ := hxHitOther
      left; intro q hqMix
      have hqY1' : q ∈ Y₁' := (Finset.mem_filter.mp hqMix).1
      obtain ⟨x₀, hx₀Same, hx₀q⟩ := (Finset.mem_filter.mp hqMix).2.1
      by_contra hnxq
      have hxy₀ := ladder_order_Y1'_on_X1 hbip hfree L (Finset.mem_filter.mp hqY1').1 hp_exR
        (hXsame_sub_X1 hx₀Same) hxX1 hx₂_ex' (L.hY₁_top_sub hyTop) hx2p hx₀q hnxq hxy
      have hy_in : y ∈ L.y1Top.filter (G.Adj x₀) := Finset.mem_filter.mpr ⟨hyTop, hxy₀⟩
      rw [(Finset.mem_filter.mp hx₀Same).2] at hy_in
      exact hyne (Finset.mem_singleton.mp hy_in)
    · by_cases hxHitE0 : G.Adj x e₀
      · exfalso
        have hEq : L.y1Top.filter (G.Adj x) = {e₀} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hyTop, hxy⟩ ↦ ?_, fun h ↦ h ▸ ⟨he₀Top, hxHitE0⟩⟩
          by_contra hyne
          exact hxHitOther ⟨y, hyTop, hyne, hxy⟩
        have hMissTop : ∃ y₂ ∈ L.y1Top, ¬ G.Adj x y₂ := by
          obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ :=
            Finset.one_lt_card.mp (by have := L.hY₁_top_card; omega : 1 < #L.y1Top)
          by_cases h1 : y₁ = e₀
          · refine ⟨y₂, hy₂, fun h ↦ hxHitOther ⟨y₂, hy₂, fun h2 ↦ hne (h1.trans h2.symm), h⟩⟩
          · refine ⟨y₁, hy₁, fun h ↦ hxHitOther ⟨y₁, hy₁, h1, h⟩⟩
        exact hxNotSame (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨hxX1, ⟨e₀, he₀Top, hxHitE0⟩, hMissTop⟩, hEq⟩)
      · right; intro q hqMix hxq
        have hqY1' : q ∈ Y₁' := (Finset.mem_filter.mp hqMix).1
        obtain ⟨x₀, hx₀Same, hnx₀q⟩ := (Finset.mem_filter.mp hqMix).2.2
        have hx₀e₀ : G.Adj x₀ e₀ := he₀Hit x₀ (hXsame_sub_mix hx₀Same)
        exact hxHitE0 (ladder_order_Y1'_on_X1 hbip hfree L (Finset.mem_filter.mp hqY1').1 hp_exR
          hxX1 (hXsame_sub_X1 hx₀Same) hx₂_ex' (L.hY₁_top_sub he₀Top) hx2p hxq hnx₀q hx₀e₀)
  refine ⟨X₁_same, Y₁'_mix, hXsame_sub_X1, hXsame_card, rfl, hY1_unif_same, hX1_rest_unif, ?_⟩
  by_contra hno
  push Not at hno
  let U := X₁_same ∪ Y₁'_mix
  have hU_ne : ∃ v : V, v ∉ U := by
    obtain ⟨b, hb⟩ := L.hB_prev_ne
    refine ⟨b, fun hbU ↦ ?_⟩
    rcases Finset.mem_union.mp hbU with hbX | hbY
    · exact Finset.disjoint_left.mp hAB (L.hX₁_sub (hXsame_sub_X1 hbX)) (L.hB_prev_sub hb)
    · exact Finset.disjoint_left.mp L.hB_disj_pr hb
        (Finset.mem_filter.mp (Finset.mem_filter.mp hbY).1).1
  have hAU : A ∩ U = X₁_same := by
    ext x; simp only [Finset.mem_inter, U, Finset.mem_union]
    refine ⟨fun ⟨hxA, hx⟩ ↦ hx.elim id fun hxY ↦
      False.elim (Finset.disjoint_left.mp hAB hxA
        (L.hB_rem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hxY).1).1)),
      fun hx ↦ ⟨L.hX₁_sub (hXsame_sub_X1 hx), Or.inl hx⟩⟩
  have hBU : B ∩ U = Y₁'_mix := by
    ext x; simp only [Finset.mem_inter, U, Finset.mem_union]
    refine ⟨fun ⟨hxB, hx⟩ ↦ hx.elim (fun hxX ↦
      False.elim (Finset.disjoint_left.mp hAB (L.hX₁_sub (hXsame_sub_X1 hxX)) hxB)) id,
      fun hx ↦ ⟨L.hB_rem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, Or.inr hx⟩⟩
  have hmod : G.IsBipartiteBiModule (A : Set V) (B : Set V) (U : Set V) := by
    refine exists_finset_biModule_of_finset (fun b hbB hbU ↦ ?_) (fun a haA haU ↦ ?_)
    · have hX : ∀ x, x ∈ A ∧ x ∈ U ↔ x ∈ X₁_same := fun x ↦ by rw [← Finset.mem_inter, hAU]
      rcases L.hB_cover b hbB with hbP | hbY1 | hbY2 | hbR
      · left; intro a haA haU
        exact L.hX₁_comp a (hXsame_sub_X1 ((hX a).mp ⟨haA, haU⟩)) b (Finset.mem_union_left _ hbP)
      · rcases hY1_unif_same b hbY1 with hall | hnone
        · left; intro a haA haU; exact hall a ((hX a).mp ⟨haA, haU⟩)
        · right; intro a haA haU; exact hnone a ((hX a).mp ⟨haA, haU⟩)
      · left; intro a haA haU
        exact L.hX₁_comp a (hXsame_sub_X1 ((hX a).mp ⟨haA, haU⟩)) b (Finset.mem_union_right _ hbY2)
      · by_cases hbY1' : b ∈ Y₁'
        · have hbNotMix : b ∉ Y₁'_mix := fun h ↦ hbU (Finset.mem_union_right _ h)
          by_cases hhit : ∃ x ∈ X₁_same, G.Adj x b
          · left; intro a haA haU; by_contra hmiss
            exact hbNotMix (Finset.mem_filter.mpr ⟨hbY1', hhit, ⟨a, (hX a).mp ⟨haA, haU⟩, hmiss⟩⟩)
          · right; intro a haA haU hadj; exact hhit ⟨a, (hX a).mp ⟨haA, haU⟩, hadj⟩
        · right; intro a haA haU hadj
          exact hbY1' (Finset.mem_filter.mpr ⟨hbR, ⟨a, hXsame_sub_X1 ((hX a).mp ⟨haA, haU⟩), hadj⟩⟩)
    · have hY : ∀ x, x ∈ B ∧ x ∈ U ↔ x ∈ Y₁'_mix := fun x ↦ by rw [← Finset.mem_inter, hBU]
      rcases L.hA_cover a haA with haD | haR | haZ1 | haZ2 | haX1 | haX2 | haArem
      · right; intro b hbB hbU
        exact L.hA_dead_anti a haD b (Finset.mem_union_right _
          (Finset.mem_filter.mp (Finset.mem_filter.mp ((hY b).mp ⟨hbB, hbU⟩)).1).1)
      · right; intro b hbB hbU hadj
        have hbY1' := (Finset.mem_filter.mp ((hY b).mp ⟨hbB, hbU⟩)).1
        obtain ⟨x₁, hx₁, hx1b⟩ := (Finset.mem_filter.mp hbY1').2
        exact ladder_RA_anti_Y1' hbip hfree L haR (Finset.mem_filter.mp hbY1').1 hx₁ hx1b hadj
      · right; intro b hbB hbU
        exact L.hZ₁_anti a haZ1 b (Finset.mem_union_right _
          (Finset.mem_filter.mp (Finset.mem_filter.mp ((hY b).mp ⟨hbB, hbU⟩)).1).1)
      · right; intro b hbB hbU
        exact L.hZ₂_anti a haZ2 b (Finset.mem_union_right _
          (Finset.mem_filter.mp (Finset.mem_filter.mp ((hY b).mp ⟨hbB, hbU⟩)).1).1)
      · have haNotSame : a ∉ X₁_same := fun h ↦ haU (Finset.mem_union_left _ h)
        rcases hX1_rest_unif a haX1 haNotSame with hall | hnone
        · left; intro b hbB hbU; exact hall b ((hY b).mp ⟨hbB, hbU⟩)
        · right; intro b hbB hbU; exact hnone b ((hY b).mp ⟨hbB, hbU⟩)
      · right; intro b hbB hbU hadj
        have hbY1' := (Finset.mem_filter.mp ((hY b).mp ⟨hbB, hbU⟩)).1
        obtain ⟨x₁, hx₁, hx1b⟩ := (Finset.mem_filter.mp hbY1').2
        exact ladder_Y1'_disjoint_Y2' hbip hfree L (Finset.mem_filter.mp hbY1').1 hx₁ haX2 hx1b hadj
      · by_cases haX1' : a ∈ X₁'
        · by_cases hhit : ∃ q ∈ Y₁'_mix, G.Adj a q
          · left; intro b hbB hbU; exact hno a haX1' hhit b ((hY b).mp ⟨hbB, hbU⟩)
          · right; intro b hbB hbU hadj; exact hhit ⟨b, (hY b).mp ⟨hbB, hbU⟩, hadj⟩
        · left; intro b hbB hbU
          by_contra hmiss
          exact haX1' (Finset.mem_filter.mpr
            ⟨haArem, ⟨b, (Finset.mem_filter.mp ((hY b).mp ⟨hbB, hbU⟩)).1, hmiss⟩⟩)
  have ⟨hA1, _⟩ := finset_card_le_one_of_isBipartitePrime hprime hU_ne hmod
  rw [hAU] at hA1
  dsimp [X₁_same, X₁_mix] at hA1
  omega

/-- Helper for one side of L7: builds `y1Top' ⊆ Y₁'` of size `≥ 2` satisfying the level `k + 1`
uniformity invariants, and shows `X₁'` is nonempty. -/
private lemma ladder_side_build_Y1_top' [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (L : LadderConfig G A B) :
    let Y₁' := L.bRem.filter fun b ↦ ∃ x ∈ L.X₁, G.Adj x b
    let X₁' := L.aRem.filter fun a ↦ ∃ q ∈ Y₁', ¬ G.Adj a q
    X₁'.Nonempty ∧
    ∃ y1Top' : Finset V, y1Top' ⊆ Y₁' ∧ 2 ≤ #y1Top' ∧
      (∀ a ∈ A, a ∉ X₁' →
        (∀ y ∈ y1Top', G.Adj a y) ∨ (∀ y ∈ y1Top', ¬ G.Adj a y)) ∧
      (∀ y ∈ Y₁', y ∉ y1Top' →
        (∀ x ∈ X₁', (∃ y₁ ∈ y1Top', G.Adj x y₁) → (∃ y₂ ∈ y1Top', ¬ G.Adj x y₂) → G.Adj x y) ∨
        (∀ x ∈ X₁', (∃ y₁ ∈ y1Top', G.Adj x y₁) → (∃ y₂ ∈ y1Top', ¬ G.Adj x y₂) → ¬ G.Adj x y))
    := by
  intro Y₁' X₁'
  obtain ⟨X₁_same, Y₁'_mix, hXsame_sub, _, hYmix_eq, hY1_unif_same, hX1_rest_unif,
    ⟨a_mix, ha_mix, ⟨q_h, hq_h, hahq⟩, ⟨q_m, hq_m, hnamq⟩⟩⟩ :=
    ladder_side_X1'_mixed hbip hprime hfree L
  obtain ⟨_, _, _, _, _, _, _, ⟨a₂_ex, ha₂_ex, _, _⟩⟩ :=
    ladder_side_X1'_mixed hbip hprime hfree L.swap
  have ha₂_Arem : a₂_ex ∈ L.aRem := (Finset.mem_filter.mp ha₂_ex).1
  obtain ⟨pm_ex, hpm_Y2', hna2pm⟩ := (Finset.mem_filter.mp ha₂_ex).2
  have hpm_Brem : pm_ex ∈ L.bRem := (Finset.mem_filter.mp hpm_Y2').1
  obtain ⟨x₂_ex, hx₂_ex, hx2pm⟩ := (Finset.mem_filter.mp hpm_Y2').2
  have hOrdAll : ∀ q₁ ∈ Y₁', ∀ q₂ ∈ Y₁', (∃ a ∈ X₁', G.Adj a q₂ ∧ ¬ G.Adj a q₁) →
      ∀ x ∈ L.X₁, G.Adj x q₁ → G.Adj x q₂ := by
    intro q₁ hq₁ q₂ hq₂ ⟨a, ha, haq₂, hnaq₁⟩ x hx hxq₁
    exact ladder_order_X1'_on_Y1' hbip hfree L (Finset.mem_filter.mp ha).1 ha₂_Arem
      (Finset.mem_filter.mp hq₂).1 (Finset.mem_filter.mp hq₁).1 hpm_Brem
      hx hx₂_ex (Finset.mem_filter.mp hq₂).2 hx2pm haq₂ hnaq₁ hna2pm hxq₁
  have hQR : Disjoint X₁_same X₁' :=
    Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
      have haArem : a ∈ L.aRem := (Finset.mem_filter.mp ha2).1
      obtain ⟨y₁, hy₁, hna⟩ := L.hX₁_miss a (hXsame_sub ha1)
      exact hna (L.hA_rem_comp a haArem y₁ (Finset.mem_union_left _ (Finset.mem_union_right _ hy₁)))
  have hUnifP : ∀ a ∈ A, a ∉ X₁_same → a ∉ X₁' →
      (∀ q ∈ Y₁'_mix, G.Adj q a) ∨ (∀ q ∈ Y₁'_mix, ¬ G.Adj q a) := by
    intro a haA haNotSame haNotX1'
    rcases L.hA_cover a haA with haD | haR | haZ1 | haZ2 | haX1 | haX2 | haArem
    · right; intro q hq hadj
      exact L.hA_dead_anti a haD q (Finset.mem_union_right _
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hYmix_eq ▸ hq)).1).1) hadj.symm
    · right; intro q hq hadj
      have hqY1' := (Finset.mem_filter.mp (hYmix_eq ▸ hq)).1
      obtain ⟨x₁, hx₁, hx1q⟩ := (Finset.mem_filter.mp hqY1').2
      exact ladder_RA_anti_Y1' hbip hfree L haR (Finset.mem_filter.mp hqY1').1 hx₁ hx1q hadj.symm
    · right; intro q hq hadj
      exact L.hZ₁_anti a haZ1 q (Finset.mem_union_right _
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hYmix_eq ▸ hq)).1).1) hadj.symm
    · right; intro q hq hadj
      exact L.hZ₂_anti a haZ2 q (Finset.mem_union_right _
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hYmix_eq ▸ hq)).1).1) hadj.symm
    · rcases hX1_rest_unif a haX1 haNotSame with hall | hnone
      · left; intro q hq; exact (hall q hq).symm
      · right; intro q hq hadj; exact hnone q hq hadj.symm
    · right; intro q hq hadj
      have hqY1' := (Finset.mem_filter.mp (hYmix_eq ▸ hq)).1
      obtain ⟨x₁, hx₁, hx1q⟩ := (Finset.mem_filter.mp hqY1').2
      exact ladder_Y1'_disjoint_Y2' hbip hfree L (Finset.mem_filter.mp hqY1').1 hx₁ haX2 hx1q
        hadj.symm
    · left; intro q hq
      by_contra hmiss
      exact haNotX1' (Finset.mem_filter.mpr
        ⟨haArem, ⟨q, (Finset.mem_filter.mp (hYmix_eq ▸ hq)).1, fun h ↦ hmiss h.symm⟩⟩)
  have hUnifQ : ∀ b ∈ B, b ∉ Y₁'_mix →
      (∀ x ∈ X₁_same, G.Adj b x) ∨ (∀ x ∈ X₁_same, ¬ G.Adj b x) := by
    intro b hbB hbNotMix
    rcases L.hB_cover b hbB with hbP | hbY1 | hbY2 | hbR
    · left; intro x hx; exact (L.hX₁_comp x (hXsame_sub hx) b (Finset.mem_union_left _ hbP)).symm
    · rcases hY1_unif_same b hbY1 with hall | hnone
      · left; intro x hx; exact (hall x hx).symm
      · right; intro x hx hadj; exact hnone x hx hadj.symm
    · left; intro x hx; exact (L.hX₁_comp x (hXsame_sub hx) b (Finset.mem_union_right _ hbY2)).symm
    · by_cases hbY1' : b ∈ Y₁'
      · by_cases hhit : ∃ x ∈ X₁_same, G.Adj x b
        · left; intro x hx; by_contra hmiss
          exact hbNotMix (hYmix_eq ▸ Finset.mem_filter.mpr
            ⟨hbY1', hhit, ⟨x, hx, fun h ↦ hmiss h.symm⟩⟩)
        · right; intro x hx hadj; exact hhit ⟨x, hx, hadj.symm⟩
      · right; intro x hx hadj
        exact hbY1' (Finset.mem_filter.mpr ⟨hbR, ⟨x, hXsame_sub hx, hadj.symm⟩⟩)
  have hYmix_sub_Y1' : Y₁'_mix ⊆ Y₁' := by rw [hYmix_eq]; exact Finset.filter_subset _ _
  have hOrd : ∀ p₁ ∈ Y₁'_mix, ∀ p₂ ∈ Y₁'_mix, (∃ r ∈ X₁', G.Adj p₂ r ∧ ¬ G.Adj p₁ r) →
      ∀ q ∈ X₁_same, G.Adj p₁ q → G.Adj p₂ q := by
    intro p₁ hp₁ p₂ hp₂ ⟨r, hr, hp2r, hnp1r⟩ x hx hp1x
    exact (hOrdAll p₁ (hYmix_sub_Y1' hp₁) p₂ (hYmix_sub_Y1' hp₂)
      ⟨r, hr, hp2r.symm, fun h ↦ hnp1r h.symm⟩ x (hXsame_sub hx) hp1x.symm).symm
  have hMissQ : ∀ q ∈ Y₁'_mix, ∃ x ∈ X₁_same, ¬ G.Adj q x := fun q hq ↦ by
    obtain ⟨x, hx, hnx⟩ := (Finset.mem_filter.mp (hYmix_eq ▸ hq)).2.2
    exact ⟨x, hx, fun h ↦ hnx h.symm⟩
  obtain ⟨Q_top, hQtop_ssub, hQtop_sup, hYtop_card⟩ :=
    exists_maxNbr_pair_of_order_law hbip.symm hprime.symm
      (hYmix_sub_Y1'.trans ((Finset.filter_subset _ _).trans L.hB_rem_sub))
      (hXsame_sub.trans L.hX₁_sub)
      ((Finset.filter_subset _ _).trans L.hA_rem_sub)
      hQR hUnifP hUnifQ hOrd
      ⟨a_mix, ha_mix, ⟨q_h, hq_h, hahq.symm⟩, ⟨q_m, hq_m, fun h ↦ hnamq h.symm⟩⟩ hMissQ
  let y1Top' := Y₁'_mix.filter fun q ↦ X₁_same.filter (G.Adj q) = Q_top
  have hYtop_sub_mix : y1Top' ⊆ Y₁'_mix := Finset.filter_subset _ _
  have hYtop_sub_Y1' : y1Top' ⊆ Y₁' := hYtop_sub_mix.trans hYmix_sub_Y1'
  refine ⟨⟨a_mix, ha_mix⟩, y1Top', hYtop_sub_Y1', hYtop_card, ?_, ?_⟩
  · intro a haA haNotX1'
    by_cases haSame : a ∈ X₁_same
    · by_cases haTop : a ∈ Q_top
      · left; intro y hy
        have ha_mem : a ∈ X₁_same.filter (G.Adj y) := by
          rw [(Finset.mem_filter.mp hy).2]; exact haTop
        exact (Finset.mem_filter.mp ha_mem).2.symm
      · right; intro y hy hadj
        have ha_mem : a ∈ X₁_same.filter (G.Adj y) := Finset.mem_filter.mpr ⟨haSame, hadj.symm⟩
        rw [(Finset.mem_filter.mp hy).2] at ha_mem
        exact haTop ha_mem
    · rcases hUnifP a haA haSame haNotX1' with hall | hnone
      · left; intro y hy; exact (hall y (hYtop_sub_mix hy)).symm
      · right; intro y hy hadj; exact hnone y (hYtop_sub_mix hy) hadj.symm
  · intro y hyY1' hyNotTop
    obtain ⟨y₀, hy₀Top⟩ := Finset.card_pos.mp (by dsimp [y1Top']; omega : 0 < #y1Top')
    have hy₀Mix : y₀ ∈ Y₁'_mix := hYtop_sub_mix hy₀Top
    have hQtop_ne : Q_top.Nonempty := by
      obtain ⟨x, hx, hxy₀⟩ := (Finset.mem_filter.mp (hYmix_eq ▸ hy₀Mix)).2.1
      rw [← (Finset.mem_filter.mp hy₀Top).2]
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy₀.symm⟩⟩
    by_cases hyComp : ∀ x ∈ X₁_same, G.Adj x y
    · left; intro a haX1' ⟨y₁, hy₁Top, hay₁⟩ _
      by_contra hnay
      obtain ⟨x_miss, hx_miss_same, hx_miss_not⟩ := Finset.exists_of_ssubset hQtop_ssub
      have hxy₁ : G.Adj x_miss y₁ :=
        hOrdAll y hyY1' y₁ (hYtop_sub_Y1' hy₁Top) ⟨a, haX1', hay₁, hnay⟩
          x_miss (hXsame_sub hx_miss_same) (hyComp x_miss hx_miss_same)
      have hx_in : x_miss ∈ X₁_same.filter (G.Adj y₁) :=
        Finset.mem_filter.mpr ⟨hx_miss_same, hxy₁.symm⟩
      rw [(Finset.mem_filter.mp hy₁Top).2] at hx_in
      exact hx_miss_not hx_in
    · right; intro a haX1' _ ⟨y₂, hy₂Top, hnay₂⟩ hay
      have hsub_y : X₁_same.filter (G.Adj y) ⊆ Q_top := by
        by_cases hyMix : y ∈ Y₁'_mix
        · exact hQtop_sup y hyMix
        · intro x hx
          have hxSame : x ∈ X₁_same := (Finset.mem_filter.mp hx).1
          have hxy : G.Adj x y := (Finset.mem_filter.mp hx).2.symm
          exfalso
          push Not at hyComp
          obtain ⟨x', hx', hnx'⟩ := hyComp
          exact hyMix (hYmix_eq ▸ Finset.mem_filter.mpr ⟨hyY1', ⟨x, hxSame, hxy⟩, ⟨x', hx', hnx'⟩⟩)
      have hne_y : X₁_same.filter (G.Adj y) ≠ Q_top := fun hEq ↦ by
        obtain ⟨x₁, hx₁Q⟩ := hQtop_ne
        have hx₁_in : x₁ ∈ X₁_same.filter (G.Adj y) := hEq.symm ▸ hx₁Q
        push Not at hyComp
        obtain ⟨x₂, hx₂Same, hnx₂⟩ := hyComp
        have hyMix : y ∈ Y₁'_mix := hYmix_eq ▸ Finset.mem_filter.mpr
          ⟨hyY1', ⟨x₁, (Finset.mem_filter.mp hx₁_in).1, (Finset.mem_filter.mp hx₁_in).2.symm⟩,
            ⟨x₂, hx₂Same, hnx₂⟩⟩
        exact hyNotTop (Finset.mem_filter.mpr ⟨hyMix, hEq⟩)
      have hssub : X₁_same.filter (G.Adj y) ⊂ Q_top :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_y, hne_y⟩
      obtain ⟨x₀, hx₀Q, hx₀Not⟩ := Finset.exists_of_ssubset hssub
      have hx₀_in : x₀ ∈ X₁_same.filter (G.Adj y₂) := by
        rw [(Finset.mem_filter.mp hy₂Top).2]; exact hx₀Q
      have hx₀y : G.Adj x₀ y :=
        hOrdAll y₂ (hYtop_sub_Y1' hy₂Top) y hyY1' ⟨a, haX1', hay, hnay₂⟩
          x₀ (hXsame_sub (Finset.mem_filter.mp hx₀_in).1) (Finset.mem_filter.mp hx₀_in).2.symm
      exact hx₀Not (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx₀_in).1, hx₀y.symm⟩)

/-- One full transition step of the universal ladder: given any `LadderConfig G A B` in a prime
$P_7$-free bipartite graph, produces a new `LadderConfig G A B` with strictly smaller `#bRem`. -/
private lemma ladder_step [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (L : LadderConfig G A B) :
    ∃ L' : LadderConfig G A B, #L'.bRem < #L.bRem := by
  classical
  let Y₁' := L.bRem.filter fun b ↦ ∃ x ∈ L.X₁, G.Adj x b
  let Y₂' := L.bRem.filter fun b ↦ ∃ x ∈ L.X₂, G.Adj x b
  let bRem' := (L.bRem \ Y₁') \ Y₂'
  let X₁' := L.aRem.filter fun a ↦ ∃ q ∈ Y₁', ¬ G.Adj a q
  let X₂' := L.aRem.filter fun a ↦ ∃ p ∈ Y₂', ¬ G.Adj a p
  let aRem' := (L.aRem \ X₁') \ X₂'
  obtain ⟨q₁, hq₁R, ⟨x₁_m, hx₁_m, hx1q1⟩, _⟩ := ladder_exists_mixed_B_rem hbip hprime L
  have hY₁'_ne : Y₁'.Nonempty :=
    ⟨q₁, Finset.mem_filter.mpr ⟨hq₁R, ⟨x₁_m, (Finset.mem_filter.mp hx₁_m).1, hx1q1⟩⟩⟩
  obtain ⟨q₂, hq₂R, ⟨x₂_m, hx₂_m, hx2q2⟩, _⟩ := ladder_exists_mixed_B_rem hbip hprime L.swap
  have hY₂'_ne : Y₂'.Nonempty :=
    ⟨q₂, Finset.mem_filter.mpr ⟨hq₂R, ⟨x₂_m, (Finset.mem_filter.mp hx₂_m).1, hx2q2⟩⟩⟩
  have hY12'_disj : Disjoint Y₁' Y₂' :=
    Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
      obtain ⟨x₁, hx₁, h1⟩ := (Finset.mem_filter.mp hb1).2
      obtain ⟨x₂, hx₂, h2⟩ := (Finset.mem_filter.mp hb2).2
      exact ladder_Y1'_disjoint_Y2' hbip hfree L (Finset.mem_filter.mp hb1).1 hx₁ hx₂ h1 h2
  obtain ⟨hX₁'_ne, y1Top', hY1t_sub, hY1t_card, hY1t_unifA, hY1r_unifX⟩ :=
    ladder_side_build_Y1_top' hbip hprime hfree L
  obtain ⟨hX₂'_ne, y2Top', hY2t_sub, hY2t_card, hY2t_unifA, hY2r_unifX⟩ :=
    ladder_side_build_Y1_top' hbip hprime hfree L.swap
  have hBrem'_lt : #bRem' < #L.bRem := by
    have hsub : bRem' ⊂ L.bRem := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset.trans Finset.sdiff_subset, fun hEq ↦ by
        obtain ⟨q, hq⟩ := hY₁'_ne
        have hqR : q ∈ bRem' := hEq.symm ▸ (Finset.mem_filter.mp hq).1
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hqR).1).2 hq⟩
    exact Finset.card_lt_card hsub
  refine ⟨{
    bPrev := L.bPrev ∪ L.Y₁ ∪ L.Y₂
    Y₁ := Y₁'
    Y₂ := Y₂'
    bRem := bRem'
    aDead := L.aDead ∪ L.Z₁ ∪ L.Z₂
    rA := L.rA
    Z₁ := L.X₁
    Z₂ := L.X₂
    X₁ := X₁'
    X₂ := X₂'
    aRem := aRem'
    y1Top := y1Top'
    y2Top := y2Top'
    hB_prev_sub := Finset.union_subset (Finset.union_subset L.hB_prev_sub L.hY₁_sub) L.hY₂_sub
    hY₁_sub := (Finset.filter_subset _ _).trans L.hB_rem_sub
    hY₂_sub := (Finset.filter_subset _ _).trans L.hB_rem_sub
    hB_rem_sub := (Finset.sdiff_subset.trans Finset.sdiff_subset).trans L.hB_rem_sub
    hB_cover := fun b hb ↦ by
      rcases L.hB_cover b hb with hP | h1 | h2 | hR
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hP))
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
      · exact Or.inl (Finset.mem_union_right _ h2)
      · by_cases hb1 : b ∈ Y₁'
        · exact Or.inr (Or.inl hb1)
        · by_cases hb2 : b ∈ Y₂'
          · exact Or.inr (Or.inr (Or.inl hb2))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hR, hb1⟩, hb2⟩)))
    hB_disj_p1 := Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
      have hbR : b ∈ L.bRem := (Finset.mem_filter.mp hb2).1
      rcases Finset.mem_union.mp hb1 with hb12 | hbY2
      · rcases Finset.mem_union.mp hb12 with hbP | hbY1
        · exact Finset.disjoint_left.mp L.hB_disj_pr hbP hbR
        · exact Finset.disjoint_left.mp L.hB_disj_1r hbY1 hbR
      · exact Finset.disjoint_left.mp L.hB_disj_2r hbY2 hbR
    hB_disj_p2 := Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
      have hbR : b ∈ L.bRem := (Finset.mem_filter.mp hb2).1
      rcases Finset.mem_union.mp hb1 with hb12 | hbY2
      · rcases Finset.mem_union.mp hb12 with hbP | hbY1
        · exact Finset.disjoint_left.mp L.hB_disj_pr hbP hbR
        · exact Finset.disjoint_left.mp L.hB_disj_1r hbY1 hbR
      · exact Finset.disjoint_left.mp L.hB_disj_2r hbY2 hbR
    hB_disj_pr := Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
      have hbR : b ∈ L.bRem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb2).1).1
      rcases Finset.mem_union.mp hb1 with hb12 | hbY2
      · rcases Finset.mem_union.mp hb12 with hbP | hbY1
        · exact Finset.disjoint_left.mp L.hB_disj_pr hbP hbR
        · exact Finset.disjoint_left.mp L.hB_disj_1r hbY1 hbR
      · exact Finset.disjoint_left.mp L.hB_disj_2r hbY2 hbR
    hB_disj_12 := hY12'_disj
    hB_disj_1r := Finset.disjoint_left.mpr fun b hb1 hb2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb2).1).2 hb1
    hB_disj_2r := Finset.disjoint_left.mpr fun b hb1 hb2 ↦ (Finset.mem_sdiff.mp hb2).2 hb1
    hB_prev_ne := L.hB_prev_ne.mono (Finset.subset_union_left.trans Finset.subset_union_left)
    hY₁_ne := hY₁'_ne
    hY₂_ne := hY₂'_ne
    hA_dead_sub := Finset.union_subset (Finset.union_subset L.hA_dead_sub L.hZ₁_sub) L.hZ₂_sub
    hR_A_sub := L.hR_A_sub
    hZ₁_sub := L.hX₁_sub
    hZ₂_sub := L.hX₂_sub
    hX₁_sub := (Finset.filter_subset _ _).trans L.hA_rem_sub
    hX₂_sub := (Finset.filter_subset _ _).trans L.hA_rem_sub
    hA_rem_sub := (Finset.sdiff_subset.trans Finset.sdiff_subset).trans L.hA_rem_sub
    hA_cover := fun a ha ↦ by
      rcases L.hA_cover a ha with hD | hR | hZ1 | hZ2 | hX1 | hX2 | hAr
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hD))
      · exact Or.inr (Or.inl hR)
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hZ1))
      · exact Or.inl (Finset.mem_union_right _ hZ2)
      · exact Or.inr (Or.inr (Or.inl hX1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hX2)))
      · by_cases ha1 : a ∈ X₁'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha1))))
        · by_cases ha2 : a ∈ X₂'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha2)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hAr, ha1⟩, ha2⟩))))))
    hX₁_ne := hX₁'_ne
    hX₂_ne := hX₂'_ne
    hA_dead_anti := fun a ha b hb ↦ by
      have hbR : b ∈ L.bRem := by
        rcases Finset.mem_union.mp hb with hb12 | hbRem'
        · rcases Finset.mem_union.mp hb12 with hb1 | hb2
          · exact (Finset.mem_filter.mp hb1).1
          · exact (Finset.mem_filter.mp hb2).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hbRem').1).1
      rcases Finset.mem_union.mp ha with ha12 | haZ2
      · rcases Finset.mem_union.mp ha12 with haD | haZ1
        · exact L.hA_dead_anti a haD b (Finset.mem_union_right _ hbR)
        · exact L.hZ₁_anti a haZ1 b (Finset.mem_union_right _ hbR)
      · exact L.hZ₂_anti a haZ2 b (Finset.mem_union_right _ hbR)
    hR_A_anti := fun a ha b hb ↦ by
      rcases Finset.mem_union.mp hb with hb1 | hbY2'
      · rcases Finset.mem_union.mp hb1 with hbPrev' | hbY1'
        · exact L.hR_A_anti a ha b hbPrev'
        · intro hadj
          obtain ⟨x₁, hx₁, hx1b⟩ := (Finset.mem_filter.mp hbY1').2
          exact ladder_RA_anti_Y1' hbip hfree L ha (Finset.mem_filter.mp hbY1').1 hx₁ hx1b hadj
      · intro hadj
        obtain ⟨x₂, hx₂, hx2b⟩ := (Finset.mem_filter.mp hbY2').2
        exact ladder_RA_anti_Y1' hbip hfree L.swap ha (Finset.mem_filter.mp hbY2').1 hx₂ hx2b hadj
    hZ₁_hit := fun y hy ↦ (Finset.mem_filter.mp hy).2
    hZ₁_anti := fun z hz b hb hadj ↦ by
      rcases Finset.mem_union.mp hb with hbY2' | hbRem'
      · obtain ⟨x₂, hx₂, hx2b⟩ := (Finset.mem_filter.mp hbY2').2
        exact ladder_Y1'_disjoint_Y2' hbip hfree L (Finset.mem_filter.mp hbY2').1 hz hx₂ hadj hx2b
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hbRem').1).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hbRem').1).1,
            ⟨z, hz, hadj⟩⟩)
    hZ₁_miss := fun z hz ↦ by
      obtain ⟨y₁, hy₁, hnz⟩ := L.hX₁_miss z hz
      exact ⟨y₁, Finset.mem_union_left _ (Finset.mem_union_right _ hy₁), hnz⟩
    hZ₂_hit := fun y hy ↦ (Finset.mem_filter.mp hy).2
    hZ₂_anti := fun z hz b hb hadj ↦ by
      rcases Finset.mem_union.mp hb with hbY1' | hbRem'
      · obtain ⟨x₁, hx₁, hx1b⟩ := (Finset.mem_filter.mp hbY1').2
        exact ladder_Y1'_disjoint_Y2' hbip hfree L (Finset.mem_filter.mp hbY1').1 hx₁ hz hx1b hadj
      · exact (Finset.mem_sdiff.mp hbRem').2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hbRem').1).1,
            ⟨z, hz, hadj⟩⟩)
    hZ₂_miss := fun z hz ↦ by
      obtain ⟨y₂, hy₂, hnz⟩ := L.hX₂_miss z hz
      exact ⟨y₂, Finset.mem_union_right _ hy₂, hnz⟩
    hX₁_comp := fun a ha b hb ↦ by
      have haArem : a ∈ L.aRem := (Finset.mem_filter.mp ha).1
      rcases Finset.mem_union.mp hb with hbPrev' | hbY2'
      · exact L.hA_rem_comp a haArem b hbPrev'
      · by_contra hnab
        obtain ⟨q, hqY1', hnaq⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨x₁, hx₁, hx1q⟩ := (Finset.mem_filter.mp hqY1').2
        obtain ⟨x₂, hx₂, hx2b⟩ := (Finset.mem_filter.mp hbY2').2
        exact ladder_Arem_no_double_miss hbip hfree L haArem (Finset.mem_filter.mp hqY1').1
          (Finset.mem_filter.mp hbY2').1 hx₁ hx₂ hx1q hx2b hnaq hnab
    hX₁_miss := fun a ha ↦ (Finset.mem_filter.mp ha).2
    hX₂_comp := fun a ha b hb ↦ by
      have haArem : a ∈ L.aRem := (Finset.mem_filter.mp ha).1
      rcases Finset.mem_union.mp hb with hbPrev' | hbY1'
      · exact L.hA_rem_comp a haArem b hbPrev'
      · by_contra hnab
        obtain ⟨p, hpY2', hnap⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨x₁, hx₁, hx1b⟩ := (Finset.mem_filter.mp hbY1').2
        obtain ⟨x₂, hx₂, hx2p⟩ := (Finset.mem_filter.mp hpY2').2
        exact ladder_Arem_no_double_miss hbip hfree L haArem (Finset.mem_filter.mp hbY1').1
          (Finset.mem_filter.mp hpY2').1 hx₁ hx₂ hx1b hx2p hnab hnap
    hX₂_miss := fun a ha ↦ (Finset.mem_filter.mp ha).2
    hA_rem_comp := fun a ha b hb ↦ by
      have ha1 := Finset.mem_sdiff.mp ha
      have ha2 := Finset.mem_sdiff.mp ha1.1
      rcases Finset.mem_union.mp hb with hb1 | hbY2'
      · rcases Finset.mem_union.mp hb1 with hbPrev' | hbY1'
        · exact L.hA_rem_comp a ha2.1 b hbPrev'
        · by_contra hmiss
          exact ha2.2 (Finset.mem_filter.mpr ⟨ha2.1, ⟨b, hbY1', hmiss⟩⟩)
      · by_contra hmiss
        exact ha1.2 (Finset.mem_filter.mpr ⟨ha2.1, ⟨b, hbY2', hmiss⟩⟩)
    hY₁_top_sub := hY1t_sub
    hY₁_top_card := hY1t_card
    hY₁_top_unifA := hY1t_unifA
    hY₁_rest_unifX := hY1r_unifX
    hY₂_top_sub := hY2t_sub
    hY₂_top_card := hY2t_card
    hY₂_top_unifA := hY2t_unifA
    hY₂_rest_unifX := hY2r_unifX
  }, hBrem'_lt⟩

/-- **Universal Ladder Termination Theorem**: no finite prime $P_7$-free bipartite graph admits a
`LadderConfig`. -/
theorem not_exists_ladderConfig [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (L : LadderConfig G A B) : False := by
  have haux : ∀ m : ℕ, ∀ L₀ : LadderConfig G A B, #L₀.bRem = m → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro L₀ hm
      obtain ⟨L₁, hlt⟩ := ladder_step hbip hprime hfree L₀
      exact ih #L₁.bRem (hm ▸ hlt) L₁ rfl
  exact haux #L.bRem L rfl

end Ladder

end PaperLib.SimpleGraph

