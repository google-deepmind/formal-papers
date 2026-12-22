module

public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteLadder
public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteLevel

/-!
# Structural Decomposition of Prime $P_7$-Free Bipartite Graphs

This file completes the structural theorem for finite prime (bi-module-free) $P_7$-free bipartite
graphs (`PaperLib.SimpleGraph.exists_deg_le_one_or_codeg_le_one_of_prime_p7Free`): every finite
prime $P_7$-free bipartite graph `(G, A, B)` on at least `5` vertices contains a vertex of degree
at most `1` or bipartite co-degree at most `1`.

Given a `Level0Pair G A B` (from `BipartiteLevel`), we use induced $P_7$ obstructions and
the three Chain-Block corollaries to construct a `LadderConfig G A B`, contradicting
`PaperLib.SimpleGraph.not_exists_ladderConfig`.

## Main declarations

- `PaperLib.SimpleGraph.exists_deg_le_one_or_codeg_le_one_of_prime_p7Free`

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

section Level0

/-! ### 4. Level-0 to Level-1 `LadderConfig` -/

/-- Order law of `M₁A` on `H₂B` with respect to `H₂A` (`a₂ - b₁ - w - b₂ - u - c₁ - a₁`). -/
private lemma level0_order_M1A_on_H2B [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (P : Level0Pair G A B) {b₁ b₂ u a₂ : V}
    (hb₁ : b₁ ∈ P.H₂B) (hb₂ : b₂ ∈ P.H₂B) (hu : u ∈ P.M₁A) (ha₂ : a₂ ∈ P.H₂A)
    (hub₂ : G.Adj u b₂) (hnub₁ : ¬ G.Adj u b₁) (ha₂b₁ : G.Adj a₂ b₁) : G.Adj a₂ b₂ := by
  by_contra hna₂b₂
  obtain ⟨w, hw⟩ := P.hM₂A_ne
  obtain ⟨c₁, hc₁, hnwc₁⟩ := P.hM₂A_miss_H₁B w hw
  obtain ⟨a₁, ha₁, ha₁c₁⟩ := P.hH₁B_hit_H₁A c₁ hc₁
  exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
    (P.hH₂A_sub ha₂) (P.hM₂A_sub hw) (P.hM₁A_sub hu) (P.hH₁A_sub ha₁)
    (P.hH₂B_sub hb₁) (P.hH₂B_sub hb₂) (P.hH₁B_sub hc₁)
    ha₂b₁ (P.hM₂A_comp_H₂B w hw b₁ hb₁) (P.hM₂A_comp_H₂B w hw b₂ hb₂)
    hub₂ (P.hM₁A_comp_H₁B u hu c₁ hc₁) ha₁c₁
    hna₂b₂ (P.hH₂A_anti a₂ ha₂ c₁ (Finset.mem_union_left _ hc₁))
    hnwc₁ hnub₁
    (P.hH₁A_anti a₁ ha₁ b₁ (Finset.mem_union_left _ hb₁))
    (P.hH₁A_anti a₁ ha₁ b₂ (Finset.mem_union_left _ hb₂)) hfree

/-- Step 2 + 3: `B₂_top` (vertices of `H₂B` complete to `H₂A`) has size `≥ 2`, `M₁_mix` is
anticomplete to `H₂B \ B₂_top`, and some vertex of `rB` is mixed on `M₁_mix`. -/
private lemma level0_exists_R1_mixed [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hdegA : ∀ a ∈ A, 2 ≤ #(B.filter (G.Adj a)))
    (P : Level0Pair G A B) :
    let B₂_top := P.H₂B.filter fun b ↦ P.H₂A.filter (G.Adj b) = P.H₂A
    let M₁_mix := P.M₁A.filter fun u ↦
      (∃ b ∈ B₂_top, G.Adj u b) ∧ (∃ b ∈ B₂_top, ¬ G.Adj u b)
    2 ≤ #B₂_top ∧
    (∀ b ∈ P.H₂B, b ∉ B₂_top → ∀ u ∈ M₁_mix, ¬ G.Adj u b) ∧
    (∃ r ∈ P.rB, (∃ u ∈ M₁_mix, G.Adj u r) ∧ (∃ u ∈ M₁_mix, ¬ G.Adj u r)) := by
  intro B₂_top M₁_mix
  have hAB : Disjoint A B := Finset.disjoint_coe.mp hbip.disjoint
  have hB₂_card : 2 ≤ #B₂_top := by
    refine exists_fullNbr_pair_of_order_law hbip.symm hprime.symm
      P.hH₂B_sub P.hH₂A_sub P.hM₁A_sub P.hH₂_disj_M₁ ?_ ?_ ?_ ?_ ?_
    · intro a haA haNotH2A haNotM1A
      rcases P.hA_cover a haA with ha1 | ha2 | haR | haM1 | haM2 | haM12
      · right; intro b hb; exact fun h ↦ P.hH₁A_anti a ha1 b (Finset.mem_union_left _ hb) h.symm
      · exact False.elim (haNotH2A ha2)
      · right; intro b hb; exact fun h ↦ P.hR_A_anti a haR b (Finset.mem_union_right _ hb) h.symm
      · exact False.elim (haNotM1A haM1)
      · left; intro b hb; exact (P.hM₂A_comp_H₂B a haM2 b hb).symm
      · left; intro b hb; exact (P.hM₁₂A_comp a haM12 b (Finset.mem_union_right _ hb)).symm
    · intro b hbB hbNotH2B
      rcases P.hB_cover b hbB with hb1 | hb2 | hbR
      · right; intro a ha2; exact fun h ↦ P.hH₂A_anti a ha2 b (Finset.mem_union_left _ hb1) h.symm
      · exact False.elim (hbNotH2B hb2)
      · right; intro a ha2; exact fun h ↦ P.hH₂A_anti a ha2 b (Finset.mem_union_right _ hbR) h.symm
    · intro b₁ hb₁ b₂ hb₂ ⟨u, huM1, hb2u, hnb1u⟩ a₂ ha₂ hb1a2
      exact (level0_order_M1A_on_H2B hbip hfree P hb₁ hb₂ huM1 ha₂ hb2u.symm
        (mt G.adj_symm hnb1u) hb1a2.symm).symm
    · obtain ⟨u, huM1⟩ := P.hM₁A_ne
      obtain ⟨b₁, hb₁, hub1⟩ := P.hM₁A_hit_H₂B u huM1
      obtain ⟨b₂, hb₂, hnub2⟩ := P.hM₁A_miss_H₂B u huM1
      exact ⟨u, huM1, ⟨b₁, hb₁, hub1.symm⟩, ⟨b₂, hb₂, mt G.adj_symm hnub2⟩⟩
    · intro a₂ ha₂
      have hsub : B.filter (G.Adj a₂) ⊆ P.H₂B.filter (fun b ↦ G.Adj b a₂) := by
        intro b hb
        have hbB := (Finset.mem_filter.mp hb).1
        have ha2b := (Finset.mem_filter.mp hb).2
        rcases P.hB_cover b hbB with hb1 | hb2 | hbR
        · exact False.elim (P.hH₂A_anti a₂ ha₂ b (Finset.mem_union_left _ hb1) ha2b)
        · exact Finset.mem_filter.mpr ⟨hb2, ha2b.symm⟩
        · exact False.elim (P.hH₂A_anti a₂ ha₂ b (Finset.mem_union_right _ hbR) ha2b)
      exact (hdegA a₂ (P.hH₂A_sub ha₂)).trans (Finset.card_le_card hsub)
  have hB₂_comp : ∀ b ∈ B₂_top, ∀ a ∈ P.H₂A, G.Adj a b := fun b hb a ha ↦ by
    have ha_in : a ∈ P.H₂A.filter (G.Adj b) := by
      rw [(Finset.mem_filter.mp hb).2]; exact ha
    exact (Finset.mem_filter.mp ha_in).2.symm
  have hbot_anti : ∀ b ∈ P.H₂B, b ∉ B₂_top → ∀ u ∈ M₁_mix, ¬ G.Adj u b := by
    intro b hbH2 hbNotTop u huMix hub
    have hnotAll : ∃ a₂ ∈ P.H₂A, ¬ G.Adj a₂ b := by
      by_contra hall
      push Not at hall
      refine hbNotTop (Finset.mem_filter.mpr ⟨hbH2, ?_⟩)
      ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun ha ↦ (hall a ha).symm
    obtain ⟨a₂, ha₂, hna₂b⟩ := hnotAll
    obtain ⟨bm, hbmTop, hnubm⟩ := (Finset.mem_filter.mp huMix).2.2
    exact hna₂b (level0_order_M1A_on_H2B hbip hfree P (Finset.mem_filter.mp hbmTop).1 hbH2
      (Finset.mem_filter.mp huMix).1 ha₂ hub hnubm (hB₂_comp bm hbmTop a₂ ha₂))
  refine ⟨hB₂_card, hbot_anti, ?_⟩
  by_contra hno
  push Not at hno
  let U := M₁_mix ∪ B₂_top
  have hU_ne : ∃ v : V, v ∉ U := by
    obtain ⟨a₁, ha₁⟩ := P.hH₁A_ne
    refine ⟨a₁, fun haU ↦ ?_⟩
    rcases Finset.mem_union.mp haU with haM | haB
    · exact Finset.disjoint_left.mp P.hH₁_disj_M₁ ha₁ (Finset.mem_filter.mp haM).1
    · exact Finset.disjoint_left.mp hAB (P.hH₁A_sub ha₁)
        (P.hH₂B_sub (Finset.mem_filter.mp haB).1)
  have hAU : A ∩ U = M₁_mix := by
    ext x; simp only [Finset.mem_inter, U, Finset.mem_union]
    refine ⟨fun ⟨hxA, hx⟩ ↦ hx.elim id fun hxB ↦
      False.elim (Finset.disjoint_left.mp hAB hxA (P.hH₂B_sub (Finset.mem_filter.mp hxB).1)),
      fun hx ↦ ⟨P.hM₁A_sub (Finset.mem_filter.mp hx).1, Or.inl hx⟩⟩
  have hBU : B ∩ U = B₂_top := by
    ext x; simp only [Finset.mem_inter, U, Finset.mem_union]
    refine ⟨fun ⟨hxB, hx⟩ ↦ hx.elim (fun hxM ↦
      False.elim (Finset.disjoint_left.mp hAB (P.hM₁A_sub (Finset.mem_filter.mp hxM).1) hxB)) id,
      fun hx ↦ ⟨P.hH₂B_sub (Finset.mem_filter.mp hx).1, Or.inr hx⟩⟩
  have hmod : G.IsBipartiteBiModule (A : Set V) (B : Set V) (U : Set V) := by
    refine exists_finset_biModule_of_finset (fun b hbB hbU ↦ ?_) (fun a haA haU ↦ ?_)
    · have hM : ∀ x, x ∈ A ∧ x ∈ U ↔ x ∈ M₁_mix := fun x ↦ by rw [← Finset.mem_inter, hAU]
      rcases P.hB_cover b hbB with hb1 | hb2 | hbR
      · left; intro a haA haU'
        exact P.hM₁A_comp_H₁B a (Finset.mem_filter.mp ((hM a).mp ⟨haA, haU'⟩)).1 b hb1
      · have hbNotTop : b ∉ B₂_top := fun h ↦ hbU (Finset.mem_union_right _ h)
        right; intro a haA haU'
        exact hbot_anti b hb2 hbNotTop a ((hM a).mp ⟨haA, haU'⟩)
      · by_cases hhit : ∃ u ∈ M₁_mix, G.Adj u b
        · left; intro a haA haU'; exact hno b hbR hhit a ((hM a).mp ⟨haA, haU'⟩)
        · right; intro a haA haU' hadj; exact hhit ⟨a, (hM a).mp ⟨haA, haU'⟩, hadj⟩
    · have hQ : ∀ x, x ∈ B ∧ x ∈ U ↔ x ∈ B₂_top := fun x ↦ by rw [← Finset.mem_inter, hBU]
      rcases P.hA_cover a haA with ha1 | ha2 | haR | haM1 | haM2 | haM12
      · right; intro b hbB hbU'
        exact P.hH₁A_anti a ha1 b (Finset.mem_union_left _
          (Finset.mem_filter.mp ((hQ b).mp ⟨hbB, hbU'⟩)).1)
      · left; intro b hbB hbU'; exact hB₂_comp b ((hQ b).mp ⟨hbB, hbU'⟩) a ha2
      · right; intro b hbB hbU'
        exact P.hR_A_anti a haR b (Finset.mem_union_right _
          (Finset.mem_filter.mp ((hQ b).mp ⟨hbB, hbU'⟩)).1)
      · have haNotMix : a ∉ M₁_mix := fun h ↦ haU (Finset.mem_union_left _ h)
        by_cases hhit : ∃ b ∈ B₂_top, G.Adj a b
        · left; intro b hbB hbU'
          by_contra hmiss
          exact haNotMix (Finset.mem_filter.mpr ⟨haM1, hhit, b, (hQ b).mp ⟨hbB, hbU'⟩, hmiss⟩)
        · right; intro b hbB hbU' hadj; exact hhit ⟨b, (hQ b).mp ⟨hbB, hbU'⟩, hadj⟩
      · left; intro b hbB hbU'
        exact P.hM₂A_comp_H₂B a haM2 b (Finset.mem_filter.mp ((hQ b).mp ⟨hbB, hbU'⟩)).1
      · left; intro b hbB hbU'
        exact P.hM₁₂A_comp a haM12 b (Finset.mem_union_right _
          (Finset.mem_filter.mp ((hQ b).mp ⟨hbB, hbU'⟩)).1)
  have ⟨_, hB1⟩ := finset_card_le_one_of_isBipartitePrime hprime hU_ne hmod
  rw [hBU] at hB1
  dsimp [B₂_top] at hB1 hB₂_card
  omega

/-- Disjointness of `R₁` and `R₂` (`a₁ - c₁⁻ - u - r - w - b₂⁻ - a₂`). -/
private lemma level0_R1_disjoint_R2 [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (P : Level0Pair G A B) {r u w : V}
    (hr : r ∈ P.rB) (hu : u ∈ P.M₁A) (hw : w ∈ P.M₂A)
    (hur : G.Adj u r) (hwr : G.Adj w r) : False := by
  obtain ⟨c₁, hc₁, hnwc₁⟩ := P.hM₂A_miss_H₁B w hw
  obtain ⟨a₁, ha₁, ha₁c₁⟩ := P.hH₁B_hit_H₁A c₁ hc₁
  obtain ⟨b₂, hb₂, hnub₂⟩ := P.hM₁A_miss_H₂B u hu
  obtain ⟨a₂, ha₂, ha₂b₂⟩ := P.hH₂B_hit_H₂A b₂ hb₂
  exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
    (P.hH₁A_sub ha₁) (P.hM₁A_sub hu) (P.hM₂A_sub hw) (P.hH₂A_sub ha₂)
    (P.hH₁B_sub hc₁) (P.hR_B_sub hr) (P.hH₂B_sub hb₂)
    ha₁c₁ (P.hM₁A_comp_H₁B u hu c₁ hc₁) hur hwr
    (P.hM₂A_comp_H₂B w hw b₂ hb₂) ha₂b₂
    (P.hH₁A_anti a₁ ha₁ r (Finset.mem_union_right _ hr))
    (P.hH₁A_anti a₁ ha₁ b₂ (Finset.mem_union_left _ hb₂))
    hnub₂ hnwc₁
    (P.hH₂A_anti a₂ ha₂ c₁ (Finset.mem_union_left _ hc₁))
    (P.hH₂A_anti a₂ ha₂ r (Finset.mem_union_right _ hr)) hfree

/-- `rA` is anticomplete to `R₁` (`x - r₁ - u - c₁⁺ - w - b₂⁻ - a₂`). -/
private lemma level0_RA_anti_R1 [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (P : Level0Pair G A B) {x r u : V}
    (hx : x ∈ P.rA) (hr : r ∈ P.rB) (hu : u ∈ P.M₁A)
    (hxr : G.Adj x r) (hur : G.Adj u r) : False := by
  obtain ⟨w, hw⟩ := P.hM₂A_ne
  obtain ⟨c₁, hc₁, hwc₁⟩ := P.hM₂A_hit_H₁B w hw
  obtain ⟨b₂, hb₂, hnub₂⟩ := P.hM₁A_miss_H₂B u hu
  obtain ⟨a₂, ha₂, ha₂b₂⟩ := P.hH₂B_hit_H₂A b₂ hb₂
  have hnwr : ¬ G.Adj w r := fun h ↦ level0_R1_disjoint_R2 hbip hfree P hr hu hw hur h
  exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
    (P.hR_A_sub hx) (P.hM₁A_sub hu) (P.hM₂A_sub hw) (P.hH₂A_sub ha₂)
    (P.hR_B_sub hr) (P.hH₁B_sub hc₁) (P.hH₂B_sub hb₂)
    hxr hur (P.hM₁A_comp_H₁B u hu c₁ hc₁) hwc₁
    (P.hM₂A_comp_H₂B w hw b₂ hb₂) ha₂b₂
    (P.hR_A_anti x hx c₁ (Finset.mem_union_left _ hc₁))
    (P.hR_A_anti x hx b₂ (Finset.mem_union_right _ hb₂))
    hnub₂ hnwr
    (P.hH₂A_anti a₂ ha₂ r (Finset.mem_union_right _ hr))
    (P.hH₂A_anti a₂ ha₂ c₁ (Finset.mem_union_left _ hc₁)) hfree

/-- Order law of `R₁` on `M₁A` with respect to `H₂B` (`r₁ - u₂ - c₁⁻ - u₁ - b₂ - w - r₂`). -/
private lemma level0_order_R1_on_M1A [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (P : Level0Pair G A B) {r₁ r₂ u₁ u₂ w b₂ : V}
    (hr₁ : r₁ ∈ P.rB) (hr₂ : r₂ ∈ P.rB) (hu₁ : u₁ ∈ P.M₁A) (hu₂ : u₂ ∈ P.M₁A)
    (hw : w ∈ P.M₂A) (hb₂ : b₂ ∈ P.H₂B)
    (hwr₂ : G.Adj w r₂) (hu₂r₁ : G.Adj u₂ r₁) (hnu₁r₁ : ¬ G.Adj u₁ r₁)
    (hu₁b₂ : G.Adj u₁ b₂) : G.Adj u₂ b₂ := by
  by_contra hnu₂b₂
  obtain ⟨c₁, hc₁, hnwc₁⟩ := P.hM₂A_miss_H₁B w hw
  have hnwr₁ : ¬ G.Adj w r₁ := fun h ↦ level0_R1_disjoint_R2 hbip hfree P hr₁ hu₂ hw hu₂r₁ h
  have hnu₂r₂ : ¬ G.Adj u₂ r₂ := fun h ↦ level0_R1_disjoint_R2 hbip hfree P hr₂ hu₂ hw h hwr₂
  have hnu₁r₂ : ¬ G.Adj u₁ r₂ := fun h ↦ level0_R1_disjoint_R2 hbip hfree P hr₂ hu₁ hw h hwr₂
  exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip.symm
    (P.hR_B_sub hr₁) (P.hH₁B_sub hc₁) (P.hH₂B_sub hb₂) (P.hR_B_sub hr₂)
    (P.hM₁A_sub hu₂) (P.hM₁A_sub hu₁) (P.hM₂A_sub hw)
    hu₂r₁.symm (P.hM₁A_comp_H₁B u₂ hu₂ c₁ hc₁).symm (P.hM₁A_comp_H₁B u₁ hu₁ c₁ hc₁).symm
    hu₁b₂.symm (P.hM₂A_comp_H₂B w hw b₂ hb₂).symm hwr₂.symm
    (mt G.adj_symm hnu₁r₁) (mt G.adj_symm hnwr₁) (mt G.adj_symm hnwc₁)
    (mt G.adj_symm hnu₂b₂) (mt G.adj_symm hnu₂r₂) (mt G.adj_symm hnu₁r₂) hfree

/-- No vertex of `M₁₂A` can miss both `r₁ ∈ R₁` and `r₂ ∈ R₂` (`r₁ - u - c₁⁻ - m - b₂⁻ - w - r₂`).
-/
private lemma level0_M12_no_double_miss [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (P : Level0Pair G A B) {m r₁ r₂ u w : V}
    (hm : m ∈ P.M₁₂A) (hr₁ : r₁ ∈ P.rB) (hr₂ : r₂ ∈ P.rB)
    (hu : u ∈ P.M₁A) (hw : w ∈ P.M₂A)
    (hur₁ : G.Adj u r₁) (hwr₂ : G.Adj w r₂)
    (hnmr₁ : ¬ G.Adj m r₁) (hnmr₂ : ¬ G.Adj m r₂) : False := by
  obtain ⟨c₁, hc₁, hnwc₁⟩ := P.hM₂A_miss_H₁B w hw
  obtain ⟨b₂, hb₂, hnub₂⟩ := P.hM₁A_miss_H₂B u hu
  have hnwr₁ : ¬ G.Adj w r₁ := fun h ↦ level0_R1_disjoint_R2 hbip hfree P hr₁ hu hw hur₁ h
  have hnur₂ : ¬ G.Adj u r₂ := fun h ↦ level0_R1_disjoint_R2 hbip hfree P hr₂ hu hw h hwr₂
  exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip.symm
    (P.hR_B_sub hr₁) (P.hH₁B_sub hc₁) (P.hH₂B_sub hb₂) (P.hR_B_sub hr₂)
    (P.hM₁A_sub hu) (P.hM₁₂A_sub hm) (P.hM₂A_sub hw)
    hur₁.symm (P.hM₁A_comp_H₁B u hu c₁ hc₁).symm
    (P.hM₁₂A_comp m hm c₁ (Finset.mem_union_left _ hc₁)).symm
    (P.hM₁₂A_comp m hm b₂ (Finset.mem_union_right _ hb₂)).symm
    (P.hM₂A_comp_H₂B w hw b₂ hb₂).symm hwr₂.symm
    (mt G.adj_symm hnmr₁) (mt G.adj_symm hnwr₁) (mt G.adj_symm hnwc₁)
    (mt G.adj_symm hnub₂) (mt G.adj_symm hnur₂) (mt G.adj_symm hnmr₂) hfree

/-- Order law of `X₁` on `R₁` with respect to `M₁A` (`u - r₁⁻ - m₂ - r₁⁺ - m₁ - r₂⁻ - w`). -/
private lemma level0_order_X1_on_R1 [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (P : Level0Pair G A B) {m₁ m₂ qp qm pm u w : V}
    (hm₁ : m₁ ∈ P.M₁₂A) (hm₂ : m₂ ∈ P.M₁₂A)
    (hqp : qp ∈ P.rB) (hqm : qm ∈ P.rB) (hpm : pm ∈ P.rB)
    (hu : u ∈ P.M₁A) (hw : w ∈ P.M₂A)
    (hqp_hit : ∃ u' ∈ P.M₁A, G.Adj u' qp) (hwpm : G.Adj w pm)
    (hm1qp : G.Adj m₁ qp) (hnm1qm : ¬ G.Adj m₁ qm) (hnm2pm : ¬ G.Adj m₂ pm)
    (huqm : G.Adj u qm) : G.Adj u qp := by
  by_contra hnuqp
  obtain ⟨u', hu', hu'qp⟩ := hqp_hit
  have hm1pm : G.Adj m₁ pm := by
    by_contra h
    exact level0_M12_no_double_miss hbip hfree P hm₁ hqm hpm hu hw huqm hwpm hnm1qm h
  have hm2qm : G.Adj m₂ qm := by
    by_contra h
    exact level0_M12_no_double_miss hbip hfree P hm₂ hqm hpm hu hw huqm hwpm h hnm2pm
  have hm2qp : G.Adj m₂ qp := by
    by_contra h
    exact level0_M12_no_double_miss hbip hfree P hm₂ hqp hpm hu' hw hu'qp hwpm h hnm2pm
  have hnupm : ¬ G.Adj u pm := fun h ↦ level0_R1_disjoint_R2 hbip hfree P hpm hu hw h hwpm
  have hnwqm : ¬ G.Adj w qm := fun h ↦ level0_R1_disjoint_R2 hbip hfree P hqm hu hw huqm h
  have hnwqp : ¬ G.Adj w qp := fun h ↦ level0_R1_disjoint_R2 hbip hfree P hqp hu' hw hu'qp h
  exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
    (P.hM₁A_sub hu) (P.hM₁₂A_sub hm₂) (P.hM₁₂A_sub hm₁) (P.hM₂A_sub hw)
    (P.hR_B_sub hqm) (P.hR_B_sub hqp) (P.hR_B_sub hpm)
    huqm hm2qm hm2qp hm1qp hm1pm hwpm
    hnuqp hnupm hnm2pm hnm1qm hnwqm hnwqp hfree

/-- One-side Step 5 + 6a: builds `M_same ⊆ M₁A` (`#M_same ≥ 2`) and proves that some vertex of
`X₁` is mixed on `R₁_mix` (so `X₁` is nonempty), and every vertex of `M₁A \ M_same` is uniform on
`R₁_mix`. -/
private lemma level0_side_X1_mixed [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hdegA : ∀ a ∈ A, 2 ≤ #(B.filter (G.Adj a)))
    (P : Level0Pair G A B) :
    let R₁ := P.rB.filter fun r ↦ ∃ u ∈ P.M₁A, G.Adj u r
    let X₁ := P.M₁₂A.filter fun m ↦ ∃ r ∈ R₁, ¬ G.Adj m r
    ∃ M_same R₁_mix : Finset V,
      M_same ⊆ P.M₁A ∧ 2 ≤ #M_same ∧
      R₁_mix = R₁.filter (fun r ↦ (∃ u ∈ M_same, G.Adj u r) ∧ (∃ u ∈ M_same, ¬ G.Adj u r)) ∧
      (∀ b ∈ B, b ∉ R₁_mix → (∀ u ∈ M_same, G.Adj u b) ∨ (∀ u ∈ M_same, ¬ G.Adj u b)) ∧
      (∀ u ∈ P.M₁A, u ∉ M_same →
        (∀ r ∈ R₁_mix, G.Adj u r) ∨ (∀ r ∈ R₁_mix, ¬ G.Adj u r)) ∧
      (∃ m ∈ X₁, (∃ r ∈ R₁_mix, G.Adj m r) ∧ (∃ r ∈ R₁_mix, ¬ G.Adj m r)) := by
  intro R₁ X₁
  have hAB : Disjoint A B := Finset.disjoint_coe.mp hbip.disjoint
  obtain ⟨hB₂_card, hbot_anti, hr₁_mix⟩ := level0_exists_R1_mixed hbip hfree hprime hdegA P
  obtain ⟨_, _, hr₂_mix⟩ := level0_exists_R1_mixed hbip hfree hprime hdegA P.swap
  obtain ⟨r₂_ex, hr₂_exRB, ⟨w_ex, hw_exMix, hwr₂_ex⟩, _⟩ := hr₂_mix
  have hw_ex : w_ex ∈ P.M₂A := (Finset.mem_filter.mp hw_exMix).1
  let B₂_top := P.H₂B.filter fun b ↦ P.H₂A.filter (G.Adj b) = P.H₂A
  let M₁_mix := P.M₁A.filter fun u ↦
    (∃ b ∈ B₂_top, G.Adj u b) ∧ (∃ b ∈ B₂_top, ¬ G.Adj u b)
  have hB₂_comp : ∀ b ∈ B₂_top, ∀ a ∈ P.H₂A, G.Adj a b := fun b hb a ha ↦ by
    have ha_in : a ∈ P.H₂A.filter (G.Adj b) := by
      rw [(Finset.mem_filter.mp hb).2]; exact ha
    exact (Finset.mem_filter.mp ha_in).2.symm
  have hR₁_sub_B : R₁ ⊆ B := (Finset.filter_subset _ _).trans P.hR_B_sub
  have hB₂_sub_B : B₂_top ⊆ B := (Finset.filter_subset _ _).trans P.hH₂B_sub
  have hM₁mix_sub_A : M₁_mix ⊆ A := (Finset.filter_subset _ _).trans P.hM₁A_sub
  have hDisj_BR : Disjoint B₂_top R₁ := Finset.disjoint_left.mpr fun x h1 h2 ↦
    Finset.disjoint_left.mp P.hB_disj_2r (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
  obtain ⟨c₀, hc₀Top, hM₁mix_hit_c₀, hMsame_card⟩ :=
    exists_minNbr_pair_of_order_law hbip hprime hM₁mix_sub_A hB₂_sub_B hR₁_sub_B hDisj_BR
      (fun b hbB hbNotTop hbNotR1 ↦ by
        rcases P.hB_cover b hbB with hb1 | hb2 | hbR
        · left; intro u hu; exact P.hM₁A_comp_H₁B u (Finset.mem_filter.mp hu).1 b hb1
        · right; intro u hu; exact hbot_anti b hb2 hbNotTop u hu
        · right; intro u hu hub
          exact hbNotR1 (Finset.mem_filter.mpr ⟨hbR, u, (Finset.mem_filter.mp hu).1, hub⟩))
      (fun a haA haNotMix ↦ by
        rcases P.hA_cover a haA with ha1 | ha2 | haR | haM1 | haM2 | haM12
        · right; intro b hb
          exact P.hH₁A_anti a ha1 b (Finset.mem_union_left _ (Finset.mem_filter.mp hb).1)
        · left; intro b hb; exact hB₂_comp b hb a ha2
        · right; intro b hb
          exact P.hR_A_anti a haR b (Finset.mem_union_right _ (Finset.mem_filter.mp hb).1)
        · by_cases hhit : ∃ b ∈ B₂_top, G.Adj a b
          · left; intro b hb
            by_contra hmiss
            exact haNotMix (Finset.mem_filter.mpr ⟨haM1, hhit, b, hb, hmiss⟩)
          · right; intro b hb hadj; exact hhit ⟨b, hb, hadj⟩
        · left; intro b hb; exact P.hM₂A_comp_H₂B a haM2 b (Finset.mem_filter.mp hb).1
        · left; intro b hb
          exact P.hM₁₂A_comp a haM12 b (Finset.mem_union_right _ (Finset.mem_filter.mp hb).1))
      (fun u₁ hu₁ u₂ hu₂ ⟨r₁, hr₁, hu2r1, hnu1r1⟩ b hbTop hu1b ↦
        level0_order_R1_on_M1A hbip hfree P (Finset.mem_filter.mp hr₁).1 hr₂_exRB
          (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 hw_ex
          (Finset.mem_filter.mp hbTop).1 hwr₂_ex hu2r1 hnu1r1 hu1b)
      (by
        obtain ⟨r, hrRB, ⟨u₁, hu₁, hu1r⟩, ⟨u₂, hu₂, hnu2r⟩⟩ := hr₁_mix
        exact ⟨r, Finset.mem_filter.mpr ⟨hrRB, u₁, (Finset.mem_filter.mp hu₁).1, hu1r⟩,
          ⟨u₁, hu₁, hu1r⟩, ⟨u₂, hu₂, hnu2r⟩⟩)
      (fun u hu ↦ (Finset.mem_filter.mp hu).2.1)
  let M_same := M₁_mix.filter fun u ↦ B₂_top.filter (G.Adj u) = {c₀}
  let R₁_mix := R₁.filter fun r ↦ (∃ u ∈ M_same, G.Adj u r) ∧ (∃ u ∈ M_same, ¬ G.Adj u r)
  have hMsame_sub_M1 : M_same ⊆ P.M₁A :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hB_unif_same : ∀ b ∈ B, b ∉ R₁_mix →
      (∀ u ∈ M_same, G.Adj u b) ∨ (∀ u ∈ M_same, ¬ G.Adj u b) := by
    intro b hbB hbNotMix
    by_cases hbTop : b ∈ B₂_top
    · by_cases hbc₀ : b = c₀
      · left; intro u hu; rw [hbc₀]; exact hM₁mix_hit_c₀ u (Finset.mem_filter.mp hu).1
      · right; intro u hu hub
        have hb_in : b ∈ B₂_top.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hbTop, hub⟩
        rw [(Finset.mem_filter.mp hu).2] at hb_in
        exact hbc₀ (Finset.mem_singleton.mp hb_in)
    · by_cases hbR1 : b ∈ R₁
      · by_cases hhit : ∃ u ∈ M_same, G.Adj u b
        · left; intro u hu
          by_contra hmiss
          exact hbNotMix (Finset.mem_filter.mpr ⟨hbR1, hhit, u, hu, hmiss⟩)
        · right; intro u hu hub; exact hhit ⟨u, hu, hub⟩
      · rcases P.hB_cover b hbB with hb1 | hb2 | hbR
        · left; intro u hu; exact P.hM₁A_comp_H₁B u (hMsame_sub_M1 hu) b hb1
        · right; intro u hu; exact hbot_anti b hb2 hbTop u (Finset.mem_filter.mp hu).1
        · right; intro u hu hub
          exact hbR1 (Finset.mem_filter.mpr ⟨hbR, u, hMsame_sub_M1 hu, hub⟩)
  have hM1_rest_unif : ∀ u ∈ P.M₁A, u ∉ M_same →
      (∀ r ∈ R₁_mix, G.Adj u r) ∨ (∀ r ∈ R₁_mix, ¬ G.Adj u r) := by
    intro u huM1 huNotSame
    by_cases huHitOther : ∃ b ∈ B₂_top, b ≠ c₀ ∧ G.Adj u b
    · left; intro r hrMix
      obtain ⟨b, hbTop, hbne, hub⟩ := huHitOther
      have hrR1 : r ∈ R₁ := (Finset.mem_filter.mp hrMix).1
      obtain ⟨u₀, hu₀Same, hu₀r⟩ := (Finset.mem_filter.mp hrMix).2.1
      by_contra hnur
      have hu₀b : G.Adj u₀ b := level0_order_R1_on_M1A hbip hfree P
        (Finset.mem_filter.mp hrR1).1 hr₂_exRB huM1 (hMsame_sub_M1 hu₀Same) hw_ex
        (Finset.mem_filter.mp hbTop).1 hwr₂_ex hu₀r hnur hub
      have hb_in : b ∈ B₂_top.filter (G.Adj u₀) := Finset.mem_filter.mpr ⟨hbTop, hu₀b⟩
      rw [(Finset.mem_filter.mp hu₀Same).2] at hb_in
      exact hbne (Finset.mem_singleton.mp hb_in)
    · by_cases huHitc₀ : G.Adj u c₀
      · exfalso
        have hEq : B₂_top.filter (G.Adj u) = {c₀} := by
          ext b; simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hbTop, hub⟩ ↦ ?_, fun h ↦ h ▸ ⟨hc₀Top, huHitc₀⟩⟩
          by_contra hbne
          exact huHitOther ⟨b, hbTop, hbne, hub⟩
        have hMissTop : ∃ b₂ ∈ B₂_top, ¬ G.Adj u b₂ := by
          obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ :=
            Finset.one_lt_card.mp (by dsimp [B₂_top] at hB₂_card ⊢; omega : 1 < #B₂_top)
          by_cases h1 : b₁ = c₀
          · exact ⟨b₂, hb₂, fun h ↦ huHitOther ⟨b₂, hb₂, fun h2 ↦ hne (h1.trans h2.symm), h⟩⟩
          · exact ⟨b₁, hb₁, fun h ↦ huHitOther ⟨b₁, hb₁, h1, h⟩⟩
        exact huNotSame (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨huM1, ⟨c₀, hc₀Top, huHitc₀⟩, hMissTop⟩, hEq⟩)
      · right; intro r hrMix hur
        have hrR1 : r ∈ R₁ := (Finset.mem_filter.mp hrMix).1
        obtain ⟨u₀, hu₀Same, hnu₀r⟩ := (Finset.mem_filter.mp hrMix).2.2
        have hu₀c₀ : G.Adj u₀ c₀ := hM₁mix_hit_c₀ u₀ (Finset.mem_filter.mp hu₀Same).1
        exact huHitc₀ (level0_order_R1_on_M1A hbip hfree P (Finset.mem_filter.mp hrR1).1
          hr₂_exRB (hMsame_sub_M1 hu₀Same) huM1 hw_ex (Finset.mem_filter.mp hc₀Top).1
          hwr₂_ex hur hnu₀r hu₀c₀)
  refine ⟨M_same, R₁_mix, hMsame_sub_M1, hMsame_card, rfl, hB_unif_same, hM1_rest_unif, ?_⟩
  by_contra hno
  push Not at hno
  let U := M_same ∪ R₁_mix
  have hU_ne : ∃ v : V, v ∉ U := by
    obtain ⟨a₁, ha₁⟩ := P.hH₁A_ne
    refine ⟨a₁, fun haU ↦ ?_⟩
    rcases Finset.mem_union.mp haU with haM | haR
    · exact Finset.disjoint_left.mp P.hH₁_disj_M₁ ha₁ (hMsame_sub_M1 haM)
    · exact Finset.disjoint_left.mp hAB (P.hH₁A_sub ha₁)
        (hR₁_sub_B (Finset.mem_filter.mp haR).1)
  have hAU : A ∩ U = M_same := by
    ext x; simp only [Finset.mem_inter, U, Finset.mem_union]
    refine ⟨fun ⟨hxA, hx⟩ ↦ hx.elim id fun hxR ↦
      False.elim (Finset.disjoint_left.mp hAB hxA (hR₁_sub_B (Finset.mem_filter.mp hxR).1)),
      fun hx ↦ ⟨P.hM₁A_sub (hMsame_sub_M1 hx), Or.inl hx⟩⟩
  have hBU : B ∩ U = R₁_mix := by
    ext x; simp only [Finset.mem_inter, U, Finset.mem_union]
    refine ⟨fun ⟨hxB, hx⟩ ↦ hx.elim (fun hxM ↦
      False.elim (Finset.disjoint_left.mp hAB (P.hM₁A_sub (hMsame_sub_M1 hxM)) hxB)) id,
      fun hx ↦ ⟨hR₁_sub_B (Finset.mem_filter.mp hx).1, Or.inr hx⟩⟩
  have hmod : G.IsBipartiteBiModule (A : Set V) (B : Set V) (U : Set V) := by
    refine exists_finset_biModule_of_finset (fun b hbB hbU ↦ ?_) (fun a haA haU ↦ ?_)
    · have hM : ∀ x, x ∈ A ∧ x ∈ U ↔ x ∈ M_same := fun x ↦ by rw [← Finset.mem_inter, hAU]
      have hbNotMix : b ∉ R₁_mix := fun h ↦ hbU (Finset.mem_union_right _ h)
      rcases hB_unif_same b hbB hbNotMix with hall | hnone
      · left; intro a haA haU'; exact hall a ((hM a).mp ⟨haA, haU'⟩)
      · right; intro a haA haU'; exact hnone a ((hM a).mp ⟨haA, haU'⟩)
    · have hR : ∀ x, x ∈ B ∧ x ∈ U ↔ x ∈ R₁_mix := fun x ↦ by rw [← Finset.mem_inter, hBU]
      rcases P.hA_cover a haA with ha1 | ha2 | haR | haM1 | haM2 | haM12
      · right; intro b hbB hbU'
        exact P.hH₁A_anti a ha1 b (Finset.mem_union_right _
          (Finset.mem_filter.mp (Finset.mem_filter.mp ((hR b).mp ⟨hbB, hbU'⟩)).1).1)
      · right; intro b hbB hbU'
        exact P.hH₂A_anti a ha2 b (Finset.mem_union_right _
          (Finset.mem_filter.mp (Finset.mem_filter.mp ((hR b).mp ⟨hbB, hbU'⟩)).1).1)
      · right; intro b hbB hbU' hab
        have hrR1 := (Finset.mem_filter.mp ((hR b).mp ⟨hbB, hbU'⟩)).1
        obtain ⟨u, huM1, hub⟩ := (Finset.mem_filter.mp hrR1).2
        exact level0_RA_anti_R1 hbip hfree P haR (Finset.mem_filter.mp hrR1).1 huM1 hab hub
      · have haNotSame : a ∉ M_same := fun h ↦ haU (Finset.mem_union_left _ h)
        rcases hM1_rest_unif a haM1 haNotSame with hall | hnone
        · left; intro b hbB hbU'; exact hall b ((hR b).mp ⟨hbB, hbU'⟩)
        · right; intro b hbB hbU'; exact hnone b ((hR b).mp ⟨hbB, hbU'⟩)
      · right; intro b hbB hbU' hab
        have hrR1 := (Finset.mem_filter.mp ((hR b).mp ⟨hbB, hbU'⟩)).1
        obtain ⟨u, huM1, hub⟩ := (Finset.mem_filter.mp hrR1).2
        exact level0_R1_disjoint_R2 hbip hfree P (Finset.mem_filter.mp hrR1).1 huM1 haM2 hub hab
      · by_cases haX1 : a ∈ X₁
        · by_cases hhit : ∃ r ∈ R₁_mix, G.Adj a r
          · left; intro b hbB hbU'; exact hno a haX1 hhit b ((hR b).mp ⟨hbB, hbU'⟩)
          · right; intro b hbB hbU' hab; exact hhit ⟨b, (hR b).mp ⟨hbB, hbU'⟩, hab⟩
        · left; intro b hbB hbU'
          by_contra hmiss
          exact haX1 (Finset.mem_filter.mpr
            ⟨haM12, b, (Finset.mem_filter.mp ((hR b).mp ⟨hbB, hbU'⟩)).1, hmiss⟩)
  have ⟨hA1, _⟩ := finset_card_le_one_of_isBipartitePrime hprime hU_ne hmod
  rw [hAU] at hA1
  dsimp [M_same, M₁_mix] at hA1 hMsame_card
  omega

/-- One-side Step 6b: builds `R₁_top ⊆ R₁` of size `≥ 2` satisfying the Level-1 uniformity
invariants, and shows `X₁` is nonempty. -/
private lemma level0_side_build_R1_top [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hdegA : ∀ a ∈ A, 2 ≤ #(B.filter (G.Adj a)))
    (P : Level0Pair G A B) :
    let R₁ := P.rB.filter fun r ↦ ∃ u ∈ P.M₁A, G.Adj u r
    let X₁ := P.M₁₂A.filter fun m ↦ ∃ r ∈ R₁, ¬ G.Adj m r
    X₁.Nonempty ∧
    ∃ R₁_top : Finset V, R₁_top ⊆ R₁ ∧ 2 ≤ #R₁_top ∧
      (∀ a ∈ A, a ∉ X₁ →
        (∀ r ∈ R₁_top, G.Adj a r) ∨ (∀ r ∈ R₁_top, ¬ G.Adj a r)) ∧
      (∀ r ∈ R₁, r ∉ R₁_top →
        (∀ m ∈ X₁, (∃ r₁ ∈ R₁_top, G.Adj m r₁) → (∃ r₂ ∈ R₁_top, ¬ G.Adj m r₂) → G.Adj m r) ∨
        (∀ m ∈ X₁, (∃ r₁ ∈ R₁_top, G.Adj m r₁) → (∃ r₂ ∈ R₁_top, ¬ G.Adj m r₂) → ¬ G.Adj m r)) := by
  intro R₁ X₁
  obtain ⟨M_same, R₁_mix, hMsame_sub_M1, hMsame_card, hRmix_eq, hB_unif_same,
    hM1_rest_unif, hm_mix⟩ := level0_side_X1_mixed hbip hfree hprime hdegA P
  obtain ⟨_, _, _, _, _, _, _, hm₂_mix⟩ := level0_side_X1_mixed hbip hfree hprime hdegA P.swap
  obtain ⟨m₂_ex, hm₂_ex_X2, _, _⟩ := hm₂_mix
  have hm₂_ex_M12 : m₂_ex ∈ P.M₁₂A := (Finset.mem_filter.mp hm₂_ex_X2).1
  obtain ⟨r₂_ex, hr₂_ex_R2, hnm₂r₂_ex⟩ := (Finset.mem_filter.mp hm₂_ex_X2).2
  have hr₂_ex_RB : r₂_ex ∈ P.rB := (Finset.mem_filter.mp hr₂_ex_R2).1
  obtain ⟨w_ex, hw_ex_M2, hwr₂_ex⟩ := (Finset.mem_filter.mp hr₂_ex_R2).2
  have hX₁_ne : X₁.Nonempty := by obtain ⟨m, hm, _⟩ := hm_mix; exact ⟨m, hm⟩
  have hRmix_sub_R1 : R₁_mix ⊆ R₁ := by rw [hRmix_eq]; exact Finset.filter_subset _ _
  have hR1_sub_B : R₁ ⊆ B := (Finset.filter_subset _ _).trans P.hR_B_sub
  have hRmix_sub_B : R₁_mix ⊆ B := hRmix_sub_R1.trans hR1_sub_B
  have hMsame_sub_A : M_same ⊆ A := hMsame_sub_M1.trans P.hM₁A_sub
  have hX₁_sub_A : X₁ ⊆ A := (Finset.filter_subset _ _).trans P.hM₁₂A_sub
  have hDisj_MX : Disjoint M_same X₁ := Finset.disjoint_left.mpr fun x hxM hxX ↦ by
    have hxM1 := hMsame_sub_M1 hxM
    have hxM12 := (Finset.mem_filter.mp hxX).1
    obtain ⟨b, hb2, hnxb⟩ := P.hM₁A_miss_H₂B x hxM1
    exact hnxb (P.hM₁₂A_comp x hxM12 b (Finset.mem_union_right _ hb2))
  have hUnifP : ∀ a ∈ A, a ∉ M_same → a ∉ X₁ →
      (∀ r ∈ R₁_mix, G.Adj r a) ∨ (∀ r ∈ R₁_mix, ¬ G.Adj r a) := by
    intro a haA haNotSame haNotX1
    rcases P.hA_cover a haA with ha1 | ha2 | haR | haM1 | haM2 | haM12
    · right; intro r hr hadj
      exact P.hH₁A_anti a ha1 r (Finset.mem_union_right _
        (Finset.mem_filter.mp (hRmix_sub_R1 hr)).1) hadj.symm
    · right; intro r hr hadj
      exact P.hH₂A_anti a ha2 r (Finset.mem_union_right _
        (Finset.mem_filter.mp (hRmix_sub_R1 hr)).1) hadj.symm
    · right; intro r hr hadj
      have hrR1 := hRmix_sub_R1 hr
      obtain ⟨u, huM1, hur⟩ := (Finset.mem_filter.mp hrR1).2
      exact level0_RA_anti_R1 hbip hfree P haR (Finset.mem_filter.mp hrR1).1 huM1 hadj.symm hur
    · rcases hM1_rest_unif a haM1 haNotSame with hall | hnone
      · left; intro r hr; exact (hall r hr).symm
      · right; intro r hr hadj; exact hnone r hr hadj.symm
    · right; intro r hr hadj
      have hrR1 := hRmix_sub_R1 hr
      obtain ⟨u, huM1, hur⟩ := (Finset.mem_filter.mp hrR1).2
      exact level0_R1_disjoint_R2 hbip hfree P (Finset.mem_filter.mp hrR1).1 huM1 haM2 hur hadj.symm
    · left; intro r hr
      by_contra hmiss
      exact haNotX1 (Finset.mem_filter.mpr ⟨haM12, r, hRmix_sub_R1 hr, mt G.adj_symm hmiss⟩)
  have hUnifQ : ∀ b ∈ B, b ∉ R₁_mix →
      (∀ u ∈ M_same, G.Adj b u) ∨ (∀ u ∈ M_same, ¬ G.Adj b u) := fun b hbB hbNotMix ↦ by
    rcases hB_unif_same b hbB hbNotMix with hall | hnone
    · left; intro u hu; exact (hall u hu).symm
    · right; intro u hu hadj; exact hnone u hu hadj.symm
  have hOrd : ∀ r₁ ∈ R₁_mix, ∀ r₂ ∈ R₁_mix,
      (∃ m ∈ X₁, G.Adj r₂ m ∧ ¬ G.Adj r₁ m) → ∀ u ∈ M_same, G.Adj r₁ u → G.Adj r₂ u := by
    intro r₁ hr₁ r₂ hr₂ ⟨m, hmX1, hr2m, hnr1m⟩ u huSame hr1u
    have hr1R1 := hRmix_sub_R1 hr₁
    have hr2R1 := hRmix_sub_R1 hr₂
    exact (level0_order_X1_on_R1 hbip hfree P (Finset.mem_filter.mp hmX1).1 hm₂_ex_M12
      (Finset.mem_filter.mp hr2R1).1 (Finset.mem_filter.mp hr1R1).1 hr₂_ex_RB
      (hMsame_sub_M1 huSame) hw_ex_M2 (Finset.mem_filter.mp hr2R1).2 hwr₂_ex
      hr2m.symm (mt G.adj_symm hnr1m) hnm₂r₂_ex hr1u.symm).symm
  have hMix : ∃ m ∈ X₁, (∃ r ∈ R₁_mix, G.Adj r m) ∧ (∃ r ∈ R₁_mix, ¬ G.Adj r m) := by
    obtain ⟨m, hmX1, ⟨r₁, hr₁, hmr1⟩, ⟨r₂, hr₂, hnmr2⟩⟩ := hm_mix
    exact ⟨m, hmX1, ⟨r₁, hr₁, hmr1.symm⟩, ⟨r₂, hr₂, mt G.adj_symm hnmr2⟩⟩
  have hMissQ : ∀ r ∈ R₁_mix, ∃ u ∈ M_same, ¬ G.Adj r u := fun r hr ↦ by
    rw [hRmix_eq] at hr
    obtain ⟨u, hu, hnur⟩ := (Finset.mem_filter.mp hr).2.2
    exact ⟨u, hu, mt G.adj_symm hnur⟩
  obtain ⟨Q_top, hQtop_ssub, hQtop_ub, hRtop_card⟩ :=
    exists_maxNbr_pair_of_order_law hbip.symm hprime.symm
      hRmix_sub_B hMsame_sub_A hX₁_sub_A hDisj_MX hUnifP hUnifQ hOrd hMix hMissQ
  let R₁_top := R₁_mix.filter fun r ↦ M_same.filter (G.Adj r) = Q_top
  have hRtop_sub_mix : R₁_top ⊆ R₁_mix := Finset.filter_subset _ _
  refine ⟨hX₁_ne, R₁_top, hRtop_sub_mix.trans hRmix_sub_R1, hRtop_card, ?_, ?_⟩
  · intro a haA haNotX1
    by_cases haSame : a ∈ M_same
    · by_cases haTop : a ∈ Q_top
      · left; intro r hr
        have ha_mem : a ∈ M_same.filter (G.Adj r) := by
          rw [(Finset.mem_filter.mp hr).2]; exact haTop
        exact (Finset.mem_filter.mp ha_mem).2.symm
      · right; intro r hr hadj
        have ha_mem : a ∈ M_same.filter (G.Adj r) := Finset.mem_filter.mpr ⟨haSame, hadj.symm⟩
        rw [(Finset.mem_filter.mp hr).2] at ha_mem
        exact haTop ha_mem
    · rcases hUnifP a haA haSame haNotX1 with hall | hnone
      · left; intro r hr; exact (hall r (hRtop_sub_mix hr)).symm
      · right; intro r hr hadj; exact hnone r (hRtop_sub_mix hr) hadj.symm
  · intro r hrR1 hrNotTop
    obtain ⟨r₀, hr₀Top⟩ := Finset.card_pos.mp (by dsimp [R₁_top]; omega : 0 < #R₁_top)
    have hr₀Mix : r₀ ∈ R₁_mix := hRtop_sub_mix hr₀Top
    have hQtop_ne : Q_top.Nonempty := by
      obtain ⟨u, hu, hur₀⟩ := (Finset.mem_filter.mp (hRmix_eq ▸ hr₀Mix)).2.1
      rw [← (Finset.mem_filter.mp hr₀Top).2]
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hur₀.symm⟩⟩
    by_cases hrComp : ∀ u ∈ M_same, G.Adj u r
    · left; intro m hmX1 ⟨r₁, hr₁Top, hmr₁⟩ _
      by_contra hnmr
      obtain ⟨u_miss, hu_miss_same, hu_miss_not⟩ := Finset.exists_of_ssubset hQtop_ssub
      have hur₁ : G.Adj u_miss r₁ :=
        level0_order_X1_on_R1 hbip hfree P (Finset.mem_filter.mp hmX1).1 hm₂_ex_M12
          (Finset.mem_filter.mp (hRmix_sub_R1 (hRtop_sub_mix hr₁Top))).1
          (Finset.mem_filter.mp hrR1).1 hr₂_ex_RB
          (hMsame_sub_M1 hu_miss_same) hw_ex_M2
          (Finset.mem_filter.mp (hRmix_sub_R1 (hRtop_sub_mix hr₁Top))).2
          hwr₂_ex hmr₁ hnmr hnm₂r₂_ex (hrComp u_miss hu_miss_same)
      have hu_mem : u_miss ∈ M_same.filter (G.Adj r₁) :=
        Finset.mem_filter.mpr ⟨hu_miss_same, hur₁.symm⟩
      rw [(Finset.mem_filter.mp hr₁Top).2] at hu_mem
      exact hu_miss_not hu_mem
    · right; intro m hmX1 _ ⟨r₂, hr₂Top, hnmr₂⟩ hmr
      push Not at hrComp
      obtain ⟨u₀, hu₀Same, hnu₀r⟩ := hrComp
      have hmiss_Qtop : ∃ u ∈ Q_top, ¬ G.Adj u r := by
        by_cases hrMix : r ∈ R₁_mix
        · have hsub := hQtop_ub r hrMix
          have hne : M_same.filter (G.Adj r) ≠ Q_top := fun hEq ↦
            hrNotTop (Finset.mem_filter.mpr ⟨hrMix, hEq⟩)
          obtain ⟨u, huTop, huNot⟩ :=
            Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
          exact ⟨u, huTop, fun hur ↦ huNot (Finset.mem_filter.mpr
            ⟨hQtop_ssub.1 huTop, hur.symm⟩)⟩
        · obtain ⟨u, huTop⟩ := hQtop_ne
          refine ⟨u, huTop, fun hur ↦ hrMix ?_⟩
          rw [hRmix_eq]
          exact Finset.mem_filter.mpr ⟨hrR1, ⟨u, hQtop_ssub.1 huTop, hur⟩, ⟨u₀, hu₀Same, hnu₀r⟩⟩
      obtain ⟨u_top, hu_top_Q, hnu_top_r⟩ := hmiss_Qtop
      have hu_top_same : u_top ∈ M_same := hQtop_ssub.1 hu_top_Q
      have hu_top_r₂ : G.Adj u_top r₂ := by
        have hmem : u_top ∈ M_same.filter (G.Adj r₂) := by
          rw [(Finset.mem_filter.mp hr₂Top).2]; exact hu_top_Q
        exact (Finset.mem_filter.mp hmem).2.symm
      exact hnu_top_r (level0_order_X1_on_R1 hbip hfree P (Finset.mem_filter.mp hmX1).1
        hm₂_ex_M12 (Finset.mem_filter.mp hrR1).1
        (Finset.mem_filter.mp (hRmix_sub_R1 (hRtop_sub_mix hr₂Top))).1 hr₂_ex_RB
        (hMsame_sub_M1 hu_top_same) hw_ex_M2 (Finset.mem_filter.mp hrR1).2
        hwr₂_ex hmr hnmr₂ hnm₂r₂_ex hu_top_r₂)

/-- Assembling a Level-1 `LadderConfig G A B` from a `Level0Pair G A B`. -/
private lemma level0_to_ladderConfig [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hdegA : ∀ a ∈ A, 2 ≤ #(B.filter (G.Adj a)))
    (P : Level0Pair G A B) : Nonempty (LadderConfig G A B) := by
  classical
  let R₁ := P.rB.filter fun r ↦ ∃ u ∈ P.M₁A, G.Adj u r
  let R₂ := P.rB.filter fun r ↦ ∃ w ∈ P.M₂A, G.Adj w r
  let X₁ := P.M₁₂A.filter fun m ↦ ∃ r ∈ R₁, ¬ G.Adj m r
  let X₂ := P.M₁₂A.filter fun m ↦ ∃ r ∈ R₂, ¬ G.Adj m r
  obtain ⟨hX₁_ne, R₁_top, hR₁_top_sub, hR₁_top_card, hR₁_top_unifA, hR₁_rest_unifX⟩ :=
    level0_side_build_R1_top hbip hfree hprime hdegA P
  obtain ⟨hX₂_ne, R₂_top, hR₂_top_sub, hR₂_top_card, hR₂_top_unifA, hR₂_rest_unifX⟩ :=
    level0_side_build_R1_top hbip hfree hprime hdegA P.swap
  have hR₁_disj_R₂ : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
    obtain ⟨u, hu, hur⟩ := (Finset.mem_filter.mp hr1).2
    obtain ⟨w, hw, hwr⟩ := (Finset.mem_filter.mp hr2).2
    exact level0_R1_disjoint_R2 hbip hfree P (Finset.mem_filter.mp hr1).1 hu hw hur hwr
  have hB_prev_ne : (P.H₁B ∪ P.H₂B).Nonempty := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := P.hH₁B_card; omega : 0 < #P.H₁B)
    exact ⟨b, Finset.mem_union_left _ hb⟩
  have hR₁_ne : R₁.Nonempty := by
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < #R₁_top)
    exact ⟨r, hR₁_top_sub hr⟩
  have hR₂_ne : R₂.Nonempty := by
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < #R₂_top)
    exact ⟨r, hR₂_top_sub hr⟩
  refine ⟨{
    bPrev := P.H₁B ∪ P.H₂B,
    Y₁ := R₁,
    Y₂ := R₂,
    bRem := P.rB \ (R₁ ∪ R₂),
    aDead := P.H₁A ∪ P.H₂A,
    rA := P.rA,
    Z₁ := P.M₁A,
    Z₂ := P.M₂A,
    X₁ := X₁,
    X₂ := X₂,
    aRem := P.M₁₂A \ (X₁ ∪ X₂),
    y1Top := R₁_top,
    y2Top := R₂_top,
    hB_prev_sub := Finset.union_subset P.hH₁B_sub P.hH₂B_sub,
    hY₁_sub := (Finset.filter_subset _ _).trans P.hR_B_sub,
    hY₂_sub := (Finset.filter_subset _ _).trans P.hR_B_sub,
    hB_rem_sub := Finset.sdiff_subset.trans P.hR_B_sub,
    hB_cover := fun b hbB ↦ by
      rcases P.hB_cover b hbB with hb1 | hb2 | hbR
      · exact Or.inl (Finset.mem_union_left _ hb1)
      · exact Or.inl (Finset.mem_union_right _ hb2)
      · by_cases h1 : b ∈ R₁
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : b ∈ R₂
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hbR, by simp [h1, h2]⟩))),
    hB_disj_p1 := Finset.disjoint_union_left.mpr
      ⟨P.hB_disj_1r.mono_right (Finset.filter_subset _ _),
       P.hB_disj_2r.mono_right (Finset.filter_subset _ _)⟩,
    hB_disj_p2 := Finset.disjoint_union_left.mpr
      ⟨P.hB_disj_1r.mono_right (Finset.filter_subset _ _),
       P.hB_disj_2r.mono_right (Finset.filter_subset _ _)⟩,
    hB_disj_pr := Finset.disjoint_union_left.mpr
      ⟨P.hB_disj_1r.mono_right Finset.sdiff_subset,
       P.hB_disj_2r.mono_right Finset.sdiff_subset⟩,
    hB_disj_12 := hR₁_disj_R₂,
    hB_disj_1r := Finset.disjoint_left.mpr fun x hx1 hxr ↦
      (Finset.mem_sdiff.mp hxr).2 (Finset.mem_union_left _ hx1),
    hB_disj_2r := Finset.disjoint_left.mpr fun x hx2 hxr ↦
      (Finset.mem_sdiff.mp hxr).2 (Finset.mem_union_right _ hx2),
    hB_prev_ne := hB_prev_ne,
    hY₁_ne := hR₁_ne,
    hY₂_ne := hR₂_ne,
    hA_dead_sub := Finset.union_subset P.hH₁A_sub P.hH₂A_sub,
    hR_A_sub := P.hR_A_sub,
    hZ₁_sub := P.hM₁A_sub,
    hZ₂_sub := P.hM₂A_sub,
    hX₁_sub := (Finset.filter_subset _ _).trans P.hM₁₂A_sub,
    hX₂_sub := (Finset.filter_subset _ _).trans P.hM₁₂A_sub,
    hA_rem_sub := Finset.sdiff_subset.trans P.hM₁₂A_sub,
    hA_cover := fun a haA ↦ by
      rcases P.hA_cover a haA with ha1 | ha2 | haR | haM1 | haM2 | haM12
      · exact Or.inl (Finset.mem_union_left _ ha1)
      · exact Or.inl (Finset.mem_union_right _ ha2)
      · exact Or.inr (Or.inl haR)
      · exact Or.inr (Or.inr (Or.inl haM1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl haM2)))
      · by_cases h1 : a ∈ X₁
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
        · by_cases h2 : a ∈ X₂
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Finset.mem_sdiff.mpr ⟨haM12, by simp [h1, h2]⟩)))))),
    hX₁_ne := hX₁_ne,
    hX₂_ne := hX₂_ne,
    hA_dead_anti := fun a ha b hb ↦ by
      have hbR : b ∈ P.rB := by
        rcases Finset.mem_union.mp hb with hb12 | hbRem
        · rcases Finset.mem_union.mp hb12 with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
        · exact (Finset.mem_sdiff.mp hbRem).1
      rcases Finset.mem_union.mp ha with ha1 | ha2
      · exact P.hH₁A_anti a ha1 b (Finset.mem_union_right _ hbR)
      · exact P.hH₂A_anti a ha2 b (Finset.mem_union_right _ hbR),
    hR_A_anti := fun a haR b hb ↦ by
      rcases Finset.mem_union.mp hb with hbP1 | hb2
      · rcases Finset.mem_union.mp hbP1 with hbPrev | hb1
        · exact P.hR_A_anti a haR b hbPrev
        · intro hab
          obtain ⟨u, hu, hub⟩ := (Finset.mem_filter.mp hb1).2
          exact level0_RA_anti_R1 hbip hfree P haR (Finset.mem_filter.mp hb1).1 hu hab hub
      · intro hab
        obtain ⟨w, hw, hwb⟩ := (Finset.mem_filter.mp hb2).2
        exact level0_RA_anti_R1 hbip hfree P.swap haR (Finset.mem_filter.mp hb2).1 hw hab hwb,
    hZ₁_hit := fun y hy ↦ (Finset.mem_filter.mp hy).2,
    hZ₁_anti := fun z hz b hb hzb ↦ by
      rcases Finset.mem_union.mp hb with hb2 | hbRem
      · obtain ⟨w, hw, hwb⟩ := (Finset.mem_filter.mp hb2).2
        exact level0_R1_disjoint_R2 hbip hfree P (Finset.mem_filter.mp hb2).1 hz hw hzb hwb
      · exact (Finset.mem_sdiff.mp hbRem).2 (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbRem).1, z, hz, hzb⟩)),
    hZ₁_miss := fun z hz ↦ by
      obtain ⟨b, hb2, hnzb⟩ := P.hM₁A_miss_H₂B z hz
      exact ⟨b, Finset.mem_union_right _ hb2, hnzb⟩,
    hZ₂_hit := fun y hy ↦ (Finset.mem_filter.mp hy).2,
    hZ₂_anti := fun z hz b hb hzb ↦ by
      rcases Finset.mem_union.mp hb with hb1 | hbRem
      · obtain ⟨u, hu, hub⟩ := (Finset.mem_filter.mp hb1).2
        exact level0_R1_disjoint_R2 hbip hfree P (Finset.mem_filter.mp hb1).1 hu hz hub hzb
      · exact (Finset.mem_sdiff.mp hbRem).2 (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbRem).1, z, hz, hzb⟩)),
    hZ₂_miss := fun z hz ↦ by
      obtain ⟨b, hb1, hnzb⟩ := P.hM₂A_miss_H₁B z hz
      exact ⟨b, Finset.mem_union_left _ hb1, hnzb⟩,
    hX₁_comp := fun x hx b hb ↦ by
      rcases Finset.mem_union.mp hb with hbPrev | hb2
      · exact P.hM₁₂A_comp x (Finset.mem_filter.mp hx).1 b hbPrev
      · by_contra hnxb
        obtain ⟨r₁, hr₁, hnxr₁⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨u, hu, hur₁⟩ := (Finset.mem_filter.mp hr₁).2
        obtain ⟨w, hw, hwb⟩ := (Finset.mem_filter.mp hb2).2
        exact level0_M12_no_double_miss hbip hfree P (Finset.mem_filter.mp hx).1
          (Finset.mem_filter.mp hr₁).1 (Finset.mem_filter.mp hb2).1 hu hw hur₁ hwb hnxr₁ hnxb,
    hX₁_miss := fun x hx ↦ (Finset.mem_filter.mp hx).2,
    hX₂_comp := fun x hx b hb ↦ by
      rcases Finset.mem_union.mp hb with hbPrev | hb1
      · exact P.hM₁₂A_comp x (Finset.mem_filter.mp hx).1 b hbPrev
      · by_contra hnxb
        obtain ⟨r₂, hr₂, hnxr₂⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨u, hu, hub⟩ := (Finset.mem_filter.mp hb1).2
        obtain ⟨w, hw, hwr₂⟩ := (Finset.mem_filter.mp hr₂).2
        exact level0_M12_no_double_miss hbip hfree P (Finset.mem_filter.mp hx).1
          (Finset.mem_filter.mp hb1).1 (Finset.mem_filter.mp hr₂).1 hu hw hub hwr₂ hnxb hnxr₂,
    hX₂_miss := fun x hx ↦ (Finset.mem_filter.mp hx).2,
    hA_rem_comp := fun a ha b hb ↦ by
      have ⟨haM12, haNot⟩ := Finset.mem_sdiff.mp ha
      rcases Finset.mem_union.mp hb with hbP1 | hb2
      · rcases Finset.mem_union.mp hbP1 with hbPrev | hb1
        · exact P.hM₁₂A_comp a haM12 b hbPrev
        · by_contra hnab
          exact haNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haM12, b, hb1, hnab⟩))
      · by_contra hnab
        exact haNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haM12, b, hb2, hnab⟩)),
    hY₁_top_sub := hR₁_top_sub,
    hY₁_top_card := hR₁_top_card,
    hY₁_top_unifA := hR₁_top_unifA,
    hY₁_rest_unifX := hR₁_rest_unifX,
    hY₂_top_sub := hR₂_top_sub,
    hY₂_top_card := hR₂_top_card,
    hY₂_top_unifA := hR₂_top_unifA,
    hY₂_rest_unifX := hR₂_rest_unifX }⟩

private lemma not_exists_disjoint_nbr_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hdegA : ∀ a ∈ A, 2 ≤ #(B.filter (G.Adj a)))
    {x₀ a₄ : V} (hx₀A : x₀ ∈ A) (ha₄A : a₄ ∈ A)
    (hdisj : ∀ b ∈ B, ¬ (G.Adj x₀ b ∧ G.Adj a₄ b)) : False := by
  classical
  obtain ⟨P⟩ := exists_level0Pair hbip hfree hprime hdegA hx₀A ha₄A hdisj
  obtain ⟨L⟩ := level0_to_ladderConfig hbip hfree hprime hdegA P
  exact not_exists_ladderConfig hbip hprime hfree L

end Level0

/-! ### 5. Main Structural Theorem for Prime $P_7$-Free Bipartite Graphs -/

/-- Every finite prime (bi-module-free) $P_7$-free bipartite graph `(G, A, B)` on at least `5`
vertices contains a vertex of degree at most `1` or bipartite co-degree at most `1`. -/
theorem exists_deg_le_one_or_codeg_le_one_of_prime_p7Free [Finite V] {G : SimpleGraph V}
    {A B : Set V}
    (hbip : G.IsBipartiteWith A B)
    (huniv : A ∪ B = Set.univ)
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (hprime : IsBipartitePrime G A B)
    (hcard : 5 ≤ Nat.card V) :
    ∃ v : V, (G.neighborSet v).ncard ≤ 1 ∨
      ((G.bipartiteComplOn A B).neighborSet v).ncard ≤ 1 := by
  classical
  have hfin := Fintype.ofFinite V
  by_contra hno
  push Not at hno
  let Af : Finset V := A.toFinset
  let Bf : Finset V := B.toFinset
  have hAf_coe : (Af : Set V) = A := Set.coe_toFinset A
  have hBf_coe : (Bf : Set V) = B := Set.coe_toFinset B
  have hbip_f : G.IsBipartiteWith (Af : Set V) (Bf : Set V) := by rwa [hAf_coe, hBf_coe]
  have hprime_f : IsBipartitePrime G (Af : Set V) (Bf : Set V) := by rwa [hAf_coe, hBf_coe]
  have hdegA : ∀ a ∈ Af, 2 ≤ #(Bf.filter (G.Adj a)) := fun a haA ↦ by
    have ha : a ∈ A := Set.mem_toFinset.mp haA
    have hEq : (Bf.filter (G.Adj a) : Set V) = G.neighborSet a := by
      ext b; simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_neighborSet,
        and_iff_right_iff_imp]
      intro hab
      rcases hbip.mem_of_adj hab with ⟨_, hb⟩ | ⟨hb, _⟩
      · exact Set.mem_toFinset.mpr hb
      · exact False.elim (Set.disjoint_left.mp hbip.disjoint ha hb)
    have h2 : 2 ≤ (G.neighborSet a).ncard := (hno a).1
    rwa [← hEq, Set.ncard_coe_finset] at h2
  have hAf_ne : Af.Nonempty := by
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    obtain ⟨v⟩ := hneV
    have hv : v ∈ A ∪ B := by rw [huniv]; trivial
    rcases hv with hvA | hvB
    · exact ⟨v, Set.mem_toFinset.mpr hvA⟩
    · have hpos : 0 < (G.neighborSet v).ncard := by have := (hno v).1; omega
      obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet v).ncard ≠ 0)
      rcases hbip.mem_of_adj ha with ⟨h, _⟩ | ⟨_, h⟩
      · exact False.elim (Set.disjoint_left.mp hbip.disjoint h hvB)
      · exact ⟨a, Set.mem_toFinset.mpr h⟩
  by_cases hcomm : ∀ a₁ ∈ Af, ∀ a₂ ∈ Af, ∃ b ∈ Bf, G.Adj a₁ b ∧ G.Adj a₂ b
  · obtain ⟨y₁, hy₁B, y₂, hy₂B, hdom⟩ :=
      exists_two_dominating_of_p7Free_of_commonNbr hbip_f hfree hAf_ne hcomm
    let G' := G.bipartiteComplOn A B
    have hbip' : G'.IsBipartiteWith A B := isBipartiteWith_bipartiteComplOn G hbip.disjoint
    have hbip'_f : G'.IsBipartiteWith (Bf : Set V) (Af : Set V) := by
      rw [hAf_coe, hBf_coe]; exact hbip'.symm
    have hfree' : G'.IsInducedSubgraphFree (pathGraph 7) :=
      isInducedSubgraphFree_pathSeven_bipartiteComplOn hbip hfree
    have hprime'_f : IsBipartitePrime G' (Bf : Set V) (Af : Set V) := by
      rw [hAf_coe, hBf_coe]; exact (hprime.bipartiteComplOn hbip).symm
    have hdegB' : ∀ b ∈ Bf, 2 ≤ #(Af.filter (G'.Adj b)) := fun b hbB ↦ by
      have hb : b ∈ B := Set.mem_toFinset.mp hbB
      have hEq : (Af.filter (G'.Adj b) : Set V) = G'.neighborSet b := by
        ext a; simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_neighborSet,
          and_iff_right_iff_imp]
        intro hba
        rcases hbip'.mem_of_adj hba with ⟨h, _⟩ | ⟨_, h⟩
        · exact False.elim (Set.disjoint_left.mp hbip.disjoint h hb)
        · exact Set.mem_toFinset.mpr h
      have h2 : 2 ≤ (G'.neighborSet b).ncard := (hno b).2
      rwa [← hEq, Set.ncard_coe_finset] at h2
    have hdisj' : ∀ a ∈ Af, ¬ (G'.Adj y₁ a ∧ G'.Adj y₂ a) := fun a haA ⟨h1, h2⟩ ↦
      (hdom a haA).elim
        (mt G.adj_symm ((bipartiteComplOn_adj G A B y₁ a).mp h1).2.2)
        (mt G.adj_symm ((bipartiteComplOn_adj G A B y₂ a).mp h2).2.2)
    exact not_exists_disjoint_nbr_pair hbip'_f hfree' hprime'_f hdegB' hy₁B hy₂B hdisj'
  · push Not at hcomm
    obtain ⟨x₀, hx₀A, a₄, ha₄A, hdisj⟩ := hcomm
    exact not_exists_disjoint_nbr_pair hbip_f hfree hprime_f hdegA hx₀A ha₄A
      (fun b hbB ⟨h1, h2⟩ ↦ hdisj b hbB h1 h2)

end PaperLib.SimpleGraph
