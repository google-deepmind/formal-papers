module

public import PaperLib.Combinatorics.HereditaryGraph.BipartiteBiModule

import PaperLib.Combinatorics.HereditaryGraph.SkewStarCycle
import PaperLib.Combinatorics.HereditaryGraph.SkewStarPath
import PaperLib.Combinatorics.HereditaryGraph.SkewStarShort

/-!
# Symmetric Difference and Factorial Speed of Skew-Star-Free Bipartite Graphs

This module combines the structural decomposition theorems for $S_{1,2,3}$-free bipartite graphs
(`SkewStarCycle`, `SkewStarPath`, and `SkewStarShort`) with strong induction on vertex cardinality
via bipartite bi-modules (`BipartiteBiModule`) to establish that every skew-star-free bipartite
graph has hereditary neighborhood symmetric difference at most `2`, and therefore that the class of
skew-star-free bipartite graphs has at most factorial speed of growth (Lozin, *Discrete
Mathematics* 257 (2002), 83–100; Allen, *Journal of Graph Theory* 60 (2009), 219–241).

## Main declarations

- `SimpleGraph.hasSameSideSymmDiffLE_two_of_skewStarFree`: every finite skew-star-free bipartite
  graph `(G, A, B)` with `A ∪ B = Set.univ` and at least `2` vertices on one side has two distinct
  vertices on the same side with neighborhood symmetric difference at most `2`.
- `SimpleGraph.hasSymmDiffLE_two_of_isBipartite_skewStarFree`: every skew-star-free bipartite graph
  satisfies `G.HasSymmDiffLE 2`.
- `SimpleGraph.hasAtMostFactorialSpeed_skewStarFree`: the hereditary class of skew-star-free
  bipartite graphs has at most factorial speed of growth.
-/

public section

namespace SimpleGraph

private lemma exists_pair_of_two_le_ncard {V : Type*} {X : Set V}
    (hX : 2 ≤ X.ncard) : ∃ x ∈ X, ∃ y ∈ X, x ≠ y := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : X.ncard ≠ 0)
  have hdiff : (X \ {x}).ncard = X.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hx
  obtain ⟨y, hyX, hyx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (X \ {x}).ncard ≠ 0)
  exact ⟨x, hx, y, hyX, fun h ↦ hyx (h ▸ rfl)⟩

private lemma ncard_preimage_coe_eq_inter {V : Type*} (S U : Set V) :
    (((↑) : U → V) ⁻¹' S).ncard = (S ∩ U).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.coe_injective]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ ⟨hu, u.property⟩, fun ⟨hvS, hvU⟩ ↦ ⟨⟨v, hvU⟩, hvS, rfl⟩⟩

private lemma hasSameSideSymmDiffLE_of_deg_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} (hbip : G.IsBipartiteWith A B) (hpart : 2 ≤ A.ncard ∨ 2 ≤ B.ncard)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 1) :
    G.HasSameSideSymmDiffLE A B 2 := by
  have hside : ∀ {X Y : Set V}, G.IsBipartiteWith X Y → 2 ≤ X.ncard →
      G.HasSameSideSymmDiffLE X Y 2 := fun {X Y} hXY hX ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_pair_of_two_le_ncard hX
    rw [hasSameSideSymmDiffLE_def]
    refine ⟨x, y, hxy, Or.inl ⟨hx, hy⟩, ?_⟩
    have hle := symmDiffPair_le_of_subset_left hXY
      (T := G.neighborSet x ∪ G.neighborSet y) (Set.toFinite _) hx hy (fun z _ hdiff ↦ by
        by_cases hxz : G.Adj x z
        · exact Or.inl hxz
        · exact Or.inr (of_not_not (mt hdiff.mpr hxz)))
    exact hle.trans ((Set.ncard_union_le _ _).trans (by have := hdeg x; have := hdeg y; omega))
  rcases hpart with hA | hB
  · exact hside hbip hA
  · exact (hside hbip.symm hB).symm

private lemma exists_proper_biModule_or_deg_le_one_of_not_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B : Set V} (hbip : G.IsBipartiteWith A B)
    (hdisconn : ¬ G.Connected) :
    (∃ U : Set V, U ≠ Set.univ ∧ G.IsBipartiteBiModule A B U ∧
        (2 ≤ (A ∩ U).ncard ∨ 2 ≤ (B ∩ U).ncard)) ∨
      (∀ v : V, (G.neighborSet v).ncard ≤ 1) := by
  by_cases hbig : ∃ v : V,
      2 ≤ (A ∩ {w : V | G.Reachable v w}).ncard ∨ 2 ≤ (B ∩ {w : V | G.Reachable v w}).ncard
  · left
    obtain ⟨v, hv⟩ := hbig
    let U : Set V := {w : V | G.Reachable v w}
    have hne : U ≠ Set.univ := by
      intro hunivU
      apply hdisconn
      have : Nonempty V := ⟨v⟩
      refine ⟨fun x y ↦ ?_⟩
      have hx : G.Reachable v x := by
        change x ∈ U; rw [hunivU]; trivial
      have hy : G.Reachable v y := by
        change y ∈ U; rw [hunivU]; trivial
      exact hx.symm.trans hy
    have hno : ∀ u ∈ U, ∀ w ∉ U, ¬ G.Adj u w :=
      fun u hu w hw hadj ↦ hw (hu.trans (Adj.reachable hadj))
    exact ⟨U, hne, isBipartiteBiModule_of_no_cross_edges hno, hv⟩
  · right
    push Not at hbig
    intro v
    let U : Set V := {w : V | G.Reachable v w}
    have ⟨hAU, hBU⟩ := hbig v
    by_cases hvA : v ∈ A
    · have hsub : G.neighborSet v ⊆ B ∩ U := fun w hw ↦
        ⟨hbip.mem_right_of_adj hvA hw, Adj.reachable hw⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      dsimp only [U] at hle
      omega
    · by_cases hvB : v ∈ B
      · have hsub : G.neighborSet v ⊆ A ∩ U := fun w hw ↦
          ⟨hbip.mem_left_of_adj hvB hw, Adj.reachable hw⟩
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        dsimp only [U] at hle
        omega
      · have hemp : G.neighborSet v = ∅ := by
          ext w
          simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
          intro hadj
          rcases hbip.mem_of_adj hadj with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvA h1
          · exact hvB h1
        rw [hemp, Set.ncard_empty]
        omega

private lemma hasSameSideSymmDiffLE_two_aux.{u} :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {A B : Set V},
      Nat.card V = n → G.IsBipartiteWith A B → A ∪ B = Set.univ → ¬ G.HasSkewStar →
      (2 ≤ A.ncard ∨ 2 ≤ B.ncard) → G.HasSameSideSymmDiffLE A B 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G A B hcard hbip huniv hno hpart
    by_cases hle4 : Nat.card V ≤ 4
    · exact HasSameSideSymmDiffLE.of_card_le_four hbip hle4 hpart
    have hcard5 : 5 ≤ Nat.card V := by omega
    have hreduce : ∀ {H : SimpleGraph V}, H.IsBipartiteWith A B → ¬ H.HasSkewStar →
        (∃ U : Set V, U ≠ Set.univ ∧ H.IsBipartiteBiModule A B U ∧
          (2 ≤ (A ∩ U).ncard ∨ 2 ≤ (B ∩ U).ncard)) →
        H.HasSameSideSymmDiffLE A B 2 := by
      rintro H hHbip hHno ⟨U, hneU, hmod, hpartU⟩
      have hcardU_lt : Nat.card U < n := by
        rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hneU) (Set.toFinite _)
      let AU : Set U := ((↑) : U → V) ⁻¹' A
      let BU : Set U := ((↑) : U → V) ⁻¹' B
      have hbipU : (H.induce U).IsBipartiteWith AU BU :=
        ⟨hHbip.disjoint.preimage Subtype.val, fun _ _ hadj ↦ hHbip.mem_of_adj hadj⟩
      have hunivU : AU ∪ BU = Set.univ := by
        rw [← Set.preimage_union, huniv, Set.preimage_univ]
      have hpartU' : 2 ≤ AU.ncard ∨ 2 ≤ BU.ncard := by
        rwa [ncard_preimage_coe_eq_inter, ncard_preimage_coe_eq_inter]
      exact (ih (Nat.card U) hcardU_lt rfl hbipU hunivU
        (not_hasSkewStar_induce hHno U) hpartU').of_isBipartiteBiModule hHbip hmod
    by_cases hconn : G.Connected
    · let H : SimpleGraph V := G.bipartiteComplOn A B
      have hHbip : H.IsBipartiteWith A B := isBipartiteWith_bipartiteComplOn G hbip.disjoint
      have hHno : ¬ H.HasSkewStar := not_hasSkewStar_bipartiteComplOn hbip hno
      by_cases hcoconn : H.Connected
      · by_cases hCG : ∃ k : ℕ, 4 ≤ k ∧ ¬ G.IsInducedSubgraphFree (cycleGraph (2 * k))
        · obtain ⟨k, hk, hCk⟩ := hCG
          exact hasSameSideSymmDiffLE_two_of_skewStarFree_of_evenCycle_ge_eight
            hbip huniv hno hk hCk
        push Not at hCG
        by_cases hCH : ∃ k : ℕ, 4 ≤ k ∧ ¬ H.IsInducedSubgraphFree (cycleGraph (2 * k))
        · obtain ⟨k, hk, hCk⟩ := hCH
          exact (hasSameSideSymmDiffLE_bipartiteComplOn_iff hbip).mp
            (hasSameSideSymmDiffLE_two_of_skewStarFree_of_evenCycle_ge_eight
              hHbip huniv hHno hk hCk)
        push Not at hCH
        by_cases hPG8 : ∃ m : ℕ, 8 ≤ m ∧ ¬ G.IsInducedSubgraphFree (pathGraph m)
        · obtain ⟨m, hm, hPm⟩ := hPG8
          exact hasSameSideSymmDiffLE_two_of_skewStarFree_of_path_ge_eight
            hbip huniv hno hCG hm hPm
        push Not at hPG8
        by_cases hPH8 : ∃ m : ℕ, 8 ≤ m ∧ ¬ H.IsInducedSubgraphFree (pathGraph m)
        · obtain ⟨m, hm, hPm⟩ := hPH8
          exact (hasSameSideSymmDiffLE_bipartiteComplOn_iff hbip).mp
            (hasSameSideSymmDiffLE_two_of_skewStarFree_of_path_ge_eight
              hHbip huniv hHno hCH hm hPm)
        push Not at hPH8
        by_cases hP7 : G.IsInducedSubgraphFree (pathGraph 7)
        · by_cases hP6 : G.IsInducedSubgraphFree (pathGraph 6)
          · by_cases hC6 : G.IsInducedSubgraphFree (cycleGraph 6)
            · exact hreduce hbip hno
                (exists_biModule_of_p6Free_c6Free hbip huniv hcard5 hconn hcoconn hP6 hC6)
            · exact hasSameSideSymmDiffLE_two_of_p6Free_of_c6 hbip hP6 hC6
          · have hHP7 : H.IsInducedSubgraphFree (pathGraph 7) :=
              isInducedSubgraphFree_pathSeven_bipartiteComplOn hbip hP7
            obtain ⟨x₁, x₂, u, y₁, y₂, w, hside, hxy₁, hx₂y₁, hx₂y₂, hnx₁y₂,
              huw, huy₁, huy₂, hx₁w, hx₂w⟩ :=
              exists_p4PlusP2_bipartiteComplOn_of_pathSix hbip hP6
            rcases hside with ⟨hx₁, hx₂, hu, hy₁, hy₂, hw⟩ | ⟨hx₁, hx₂, hu, hy₁, hy₂, hw⟩
            · exact (hasSameSideSymmDiffLE_bipartiteComplOn_iff hbip).mp
                (hreduce hHbip hHno (exists_biModule_of_p7Free_skewStarFree_of_p4PlusP2
                  hHbip hHP7 hHno hx₁ hx₂ hu hy₁ hy₂ hw
                  hxy₁ hx₂y₁ hx₂y₂ hnx₁y₂ huw huy₁ huy₂ hx₁w hx₂w))
            · obtain ⟨U, hneU, hmod, hpartU⟩ :=
                exists_biModule_of_p7Free_skewStarFree_of_p4PlusP2
                  hHbip.symm hHP7 hHno hx₁ hx₂ hu hy₁ hy₂ hw
                  hxy₁ hx₂y₁ hx₂y₂ hnx₁y₂ huw huy₁ huy₂ hx₁w hx₂w
              exact (hasSameSideSymmDiffLE_bipartiteComplOn_iff hbip).mp
                (hreduce hHbip hHno ⟨U, hneU, hmod.symm, hpartU.symm⟩)
        · exact hasSameSideSymmDiffLE_two_of_skewStarFree_of_pathSeven
            hbip huniv hno hCG (hPG8 8 le_rfl) (hPH8 8 le_rfl) hP7
      · rcases exists_proper_biModule_or_deg_le_one_of_not_connected hHbip hcoconn with
          hmod | hdeg
        · exact (hasSameSideSymmDiffLE_bipartiteComplOn_iff hbip).mp (hreduce hHbip hHno hmod)
        · exact (hasSameSideSymmDiffLE_bipartiteComplOn_iff hbip).mp
            (hasSameSideSymmDiffLE_of_deg_le_one hHbip hpart hdeg)
    · rcases exists_proper_biModule_or_deg_le_one_of_not_connected hbip hconn with hmod | hdeg
      · exact hreduce hbip hno hmod
      · exact hasSameSideSymmDiffLE_of_deg_le_one hbip hpart hdeg

/-- Every finite skew-star-free bipartite graph `(G, A, B)` with `A ∪ B = Set.univ` and at least
`2` vertices on one side contains two distinct vertices on the same side whose neighborhood
symmetric difference has cardinality at most `2`. -/
theorem hasSameSideSymmDiffLE_two_of_skewStarFree {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hno : ¬ G.HasSkewStar) (hpart : 2 ≤ A.ncard ∨ 2 ≤ B.ncard) :
    G.HasSameSideSymmDiffLE A B 2 :=
  hasSameSideSymmDiffLE_two_aux (Nat.card V) rfl hbip huniv hno hpart

/-- Every skew-star-free bipartite graph has hereditary neighborhood symmetric difference at most
`2`. -/
theorem hasSymmDiffLE_two_of_isBipartite_skewStarFree {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hno : ¬ G.HasSkewStar) :
    G.HasSymmDiffLE 2 := by
  rw [hasSymmDiffLE_iff]
  intro S hSfin hScard
  have : Finite S := hSfin.to_subtype
  obtain ⟨c⟩ := hbip
  let A : Set S := {x : S | c x.val = 0}
  let B : Set S := {x : S | c x.val = 1}
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hbipS : (G.induce S).IsBipartiteWith A B := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun x y hadj ↦ ?_⟩
    · change c x.val = 0 at hxA; change c x.val = 1 at hxB
      rw [hxA] at hxB; exact absurd hxB (by decide)
    · have hne : c x.val ≠ c y.val := c.valid hadj
      rcases hfin2 (c x.val) with hx0 | hx1 <;> rcases hfin2 (c y.val) with hy0 | hy1
      · exact False.elim (hne (hx0.trans hy0.symm))
      · exact Or.inl ⟨hx0, hy1⟩
      · exact Or.inr ⟨hx1, hy0⟩
      · exact False.elim (hne (hx1.trans hy1.symm))
  have hunivS : A ∪ B = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact hfin2 (c x.val)
  by_cases hpart : 2 ≤ A.ncard ∨ 2 ≤ B.ncard
  · have hsame := hasSameSideSymmDiffLE_two_of_skewStarFree hbipS hunivS
      (not_hasSkewStar_induce hno S) hpart
    rw [hasSameSideSymmDiffLE_def] at hsame
    obtain ⟨x, y, hxy, _, hsd⟩ := hsame
    exact ⟨x.val, x.property, y.val, y.property, fun h ↦ hxy (Subtype.ext h), hsd⟩
  · push Not at hpart
    have hcardS : Nat.card S ≤ 2 := by
      rw [← Set.ncard_univ, ← hunivS]
      exact (Set.ncard_union_le A B).trans (by omega)
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_pair_of_two_le_ncard hScard
    refine ⟨x, hx, y, hy, hxy, ?_⟩
    have hneS : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
    exact (symmDiffPair_le_natCard_sub_two (G.induce S) hneS).trans (by omega)

/-- The hereditary class of skew-star-free bipartite graphs has at most factorial speed of
growth. -/
theorem hasAtMostFactorialSpeed_skewStarFree :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsBipartite ∧ ¬ G.HasSkewStar) :=
  (hasAtMostFactorialSpeed_of_hasSymmDiffLE 2).mono fun _ _ h ↦
    hasSymmDiffLE_two_of_isBipartite_skewStarFree h.1 h.2

end SimpleGraph
