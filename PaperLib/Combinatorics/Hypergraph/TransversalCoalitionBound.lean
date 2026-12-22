module

public import PaperLib.Combinatorics.Hypergraph.TransversalCoalition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Sharp Upper Bounds on Transversal Coalition Numbers for Uniform Hypergraphs

Establishes the Henning–Yeo upper bounds $C_\tau(H) \le 4$ for $2$-uniform hypergraphs and
$C_\tau(H) \le 6$ for $3$-uniform hypergraphs (Henning and Yeo, *Transversal coalitions in
hypergraphs*, *Discrete Math.* 348(2), 2025), together with a sharp $3$-uniform linear $3$-cycle
witness attaining $C_\tau(H) = 6$.

## Main declarations

- `Hypergraph.transversalCoalitionNumber_le_four_of_two_uniform`: every nonempty-edge finite
  `2`-uniform hypergraph satisfies `H.transversalCoalitionNumber ≤ 4`.
- `Hypergraph.transversalCoalitionNumber_le_six_of_three_uniform`: every nonempty-edge finite
  `3`-uniform hypergraph satisfies `H.transversalCoalitionNumber ≤ 6`.
- `Hypergraph.witnessCycleThreeThreeUniform`,
  `Hypergraph.transversalCoalitionNumber_witnessCycleThreeThreeUniform`: explicit `3`-uniform
  linear `3`-cycle on `Fin 6` attaining `H.transversalCoalitionNumber = 6`.

## References

* Vrushali Shinde, Lata Kadam, *On the Transversal Coalition in r-Uniform Hypergraphs*,
  arXiv:2603.00664 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Hypergraph

section UniformBounds

variable {V : Type*}

private lemma exists_hittingParts_vc {H : Hypergraph V} [DecidableEq V] {s : Finset V}
    (π : Finpartition s) {e : Set V} (he : e ∈ E(H)) {r : ℕ}
    (he_fin : e.Finite) (he_card : e.ncard ≤ r) :
    ∃ S : Finset π.parts, S.card ≤ r ∧
      (∀ A : π.parts, A ∈ S ↔ ¬ Disjoint (A.val : Set V) e) ∧
      (H.transversalCoalitionGraph π).IsVertexCover (S : Set π.parts) := by
  classical
  let S := Finset.univ.filter fun A : π.parts ↦ ¬ Disjoint (A.val : Set V) e
  have hpick : ∀ A : S, ∃ v : V, v ∈ A.val.val ∧ v ∈ e := fun A ↦
    Set.not_disjoint_iff.mp (Finset.mem_filter.mp A.property).2
  let f : S → he_fin.toFinset := fun A ↦
    ⟨(hpick A).choose, he_fin.mem_toFinset.mpr (hpick A).choose_spec.2⟩
  have hfinj : Function.Injective f := by
    intro A₁ A₂ heq
    have hv₁ : (f A₁ : V) ∈ A₁.val.val := (hpick A₁).choose_spec.1
    have hv₂ : (f A₂ : V) ∈ A₂.val.val := (hpick A₂).choose_spec.1
    have hveq : (f A₁ : V) = (f A₂ : V) := congrArg Subtype.val heq
    by_contra hne
    have hdisj :=
      π.disjoint A₁.val.property A₂.val.property (fun h ↦ hne (Subtype.ext (Subtype.ext h)))
    exact Finset.disjoint_left.mp hdisj hv₁ (hveq ▸ hv₂)
  have hScard : S.card ≤ r := by
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card he_fin.toFinset := Fintype.card_le_of_injective f hfinj
      _ = he_fin.toFinset.card := Fintype.card_coe _
      _ = e.ncard := by rw [Set.ncard_eq_toFinset_card e he_fin]
      _ ≤ r := he_card
  refine ⟨S, hScard, fun A ↦ by simp [S], fun A B hadj ↦ ?_⟩
  rw [transversalCoalitionGraph_adj_iff] at hadj
  obtain ⟨x, hxe, hxAB⟩ := hadj.isVertexCover_union e he
  rcases hxAB with hxA | hxB
  · left
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Set.not_disjoint_iff.mpr ⟨x, hxA, hxe⟩⟩)
  · right
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Set.not_disjoint_iff.mpr ⟨x, hxB, hxe⟩⟩)

private lemma exists_vc_avoiding_of_no_vc_parts {H : Hypergraph V} [DecidableEq V]
    {s : Finset V} {π : Finpartition s} {r : ℕ} (hu : H.IsUniform r)
    (hno : ∀ A ∈ π.parts, ¬ H.IsVertexCover (A : Set V)) (A : π.parts) :
    ∃ S : Finset π.parts, S.card ≤ r ∧ A ∉ S ∧
      (H.transversalCoalitionGraph π).IsVertexCover (S : Set π.parts) := by
  have hncov := hno A.val A.property
  rw [isVertexCover_iff] at hncov
  push Not at hncov
  obtain ⟨e, he, hdisj⟩ := hncov
  have he_disj : Disjoint (A.val : Set V) e := by
    rw [Set.disjoint_left]
    intro x hxA hxe
    have hmem : x ∈ e ∩ (A.val : Set V) := ⟨hxe, hxA⟩
    rw [hdisj] at hmem
    exact hmem
  obtain ⟨S, hScard, hSmem, hSvc⟩ :=
    exists_hittingParts_vc π he (hu.finite_of_mem he) (hu.ncard_eq he).le
  exact ⟨S, hScard, fun hAS ↦ (hSmem A).mp hAS he_disj, hSvc⟩

private lemma exists_min_vc_graph {α : Type*} [Finite α]
    (G : SimpleGraph α) {r : ℕ} (hex : ∃ C : Finset α, C.card ≤ r ∧ G.IsVertexCover (C : Set α)) :
    ∃ C : Finset α, C.card ≤ r ∧ G.IsVertexCover (C : Set α) ∧
      ∀ C' : Finset α, G.IsVertexCover (C' : Set α) → C.card ≤ C'.card := by
  classical
  let _ := Fintype.ofFinite α
  let ℱ := Finset.univ.filter fun C : Finset α ↦ G.IsVertexCover (C : Set α)
  obtain ⟨C₀, hC₀r, hC₀vc⟩ := hex
  obtain ⟨C, hCF, hCmin⟩ := ℱ.exists_min_image Finset.card ⟨C₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hC₀vc⟩⟩
  have hCvc := (Finset.mem_filter.mp hCF).2
  exact ⟨C, (hCmin C₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₀vc⟩)).trans hC₀r, hCvc,
    fun C' hC' ↦ hCmin C' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'⟩)⟩

private lemma neighbor_subset_vc {α : Type*} [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {S : Finset α}
    (hS : G.IsVertexCover (S : Set α)) {x : α} (hxS : x ∉ S) :
    G.neighborFinset x ⊆ S := by
  intro y hy
  rcases hS ((SimpleGraph.mem_neighborFinset G x y).mp hy) with hx | hyS
  · exact absurd (Finset.mem_coe.mp hx) hxS
  · exact Finset.mem_coe.mp hyS

private lemma card_le_two_of_two_vc {α : Type*} [Fintype α]
    (G : SimpleGraph α)
    (hdeg : ∀ x : α, ∃ y : α, G.Adj x y)
    (havoid : ∀ x : α, ∃ S : Finset α, S.card ≤ 2 ∧ x ∉ S ∧ G.IsVertexCover (S : Set α))
    (hex : ∃ C : Finset α, C.card ≤ 2 ∧ G.IsVertexCover (C : Set α)) :
    Fintype.card α ≤ 4 := by
  classical
  obtain ⟨C, hC2, hCvc, _⟩ := exists_min_vc_graph G hex
  let I : Finset α := Finset.univ \ C
  have hCI : Fintype.card α = C.card + I.card := by
    rw [← Finset.card_univ, ← Finset.card_sdiff_add_card_inter Finset.univ C,
      Finset.univ_inter, add_comm]
  have hI_indep : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
    intro a ha b hb hadj
    rcases hCvc hadj with haC | hbC
    · exact (Finset.mem_sdiff.mp ha).2 haC
    · exact (Finset.mem_sdiff.mp hb).2 hbC
  have hI_cov : ∀ a ∈ I, ∃ c ∈ C, G.Adj c a := fun a ha ↦ by
    obtain ⟨c, hca⟩ := hdeg a
    have hcC : c ∈ C := by
      by_contra hcI
      exact hI_indep a ha c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcI⟩) hca
    exact ⟨c, hcC, hca.symm⟩
  rcases Nat.lt_trichotomy C.card 1 with h0 | h1 | hgt1
  · have hC0 : C = ∅ := Finset.card_eq_zero.mp (by omega)
    by_cases hne : Nonempty α
    · obtain ⟨x⟩ := hne
      obtain ⟨y, hxy⟩ := hdeg x
      rcases hCvc hxy with hmem | hmem <;> simp [hC0] at hmem
    · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]; omega
  · obtain ⟨u, hCu⟩ := Finset.card_eq_one.mp h1
    obtain ⟨Su, hSu2, huSu, hSuvc⟩ := havoid u
    have hISu : I ⊆ Su := fun a ha ↦ by
      obtain ⟨c, hc, hca⟩ := hI_cov a ha
      rw [hCu, Finset.mem_singleton] at hc
      rw [hc] at hca
      exact neighbor_subset_vc hSuvc huSu ((SimpleGraph.mem_neighborFinset G u a).mpr hca)
    have := Finset.card_le_card hISu
    omega
  · have hCeq2 : C.card = 2 := by omega
    obtain ⟨u, v, huv, hCuv⟩ := Finset.card_eq_two.mp hCeq2
    subst hCuv
    suffices hI2 : I.card ≤ 2 by omega
    have hIsub : I ⊆ (G.neighborFinset u ∩ I) ∪ (G.neighborFinset v ∩ I) := by
      intro a ha
      obtain ⟨c, hc, hca⟩ := hI_cov a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G c a).mpr hca, ha⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G c a).mpr hca, ha⟩)
    by_contra hIgt
    have hI3 : 3 ≤ I.card := by omega
    have hunion := (Finset.card_le_card hIsub).trans (Finset.card_union_le _ _)
    have key : ∀ {x y : α}, x ≠ y → ({x, y} : Finset α) = {u, v} →
        2 ≤ (G.neighborFinset x ∩ I).card → I.card ≤ 2 := by
      intro x y hxy hCeq hnx
      obtain ⟨Sx, hSx2, hxSx, hSxvc⟩ := havoid x
      have hsub : G.neighborFinset x ∩ I ⊆ Sx :=
        Finset.inter_subset_left.trans (neighbor_subset_vc hSxvc hxSx)
      have hSx_eq : G.neighborFinset x ∩ I = Sx :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hySx : y ∉ Sx := by
        rw [← hSx_eq, Finset.mem_inter, Finset.mem_sdiff]
        intro ⟨_, hyC⟩
        exact hyC.2 (hCeq ▸ by simp)
      have hny : G.neighborFinset y ∩ I ⊆ Sx := by
        intro a ha
        have hay : G.Adj y a := (SimpleGraph.mem_neighborFinset G y a).mp (Finset.mem_inter.mp ha).1
        rcases hSxvc hay with hy | haS
        · exact absurd (Finset.mem_coe.mp hy) hySx
        · exact Finset.mem_coe.mp haS
      have hIC : I ⊆ Sx := by
        intro a ha
        have haI := ha
        have hxym : ∀ c ∈ ({u, v} : Finset α), c = x ∨ c = y := fun c hc ↦ by
          rw [← hCeq, Finset.mem_insert, Finset.mem_singleton] at hc; exact hc
        obtain ⟨c, hc, hca⟩ := hI_cov a haI
        rcases hxym c hc with rfl | rfl
        · exact hsub (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G c a).mpr hca, haI⟩)
        · exact hny (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G c a).mpr hca, haI⟩)
      exact (Finset.card_le_card hIC).trans hSx2
    rcases le_or_gt 2 (G.neighborFinset u ∩ I).card with hu2 | hu1
    · exact absurd (key huv rfl hu2) (by omega)
    · have hv2 : 2 ≤ (G.neighborFinset v ∩ I).card := by omega
      exact absurd (key huv.symm (Finset.pair_comm v u) hv2) (by omega)

/-- **Henning–Yeo upper bound for `2`-uniform hypergraphs.** Every `2`-uniform hypergraph `H`
with `E(H).Nonempty` and `V(H).Finite` satisfies `H.transversalCoalitionNumber ≤ 4`. -/
theorem transversalCoalitionNumber_le_four_of_two_uniform {H : Hypergraph V}
    (hu : H.IsUniform 2) (hE : E(H).Nonempty) (hV : V(H).Finite) :
    H.transversalCoalitionNumber ≤ 4 := by
  classical
  by_cases hex : ∃ π : Finpartition hV.toFinset, H.IsTransversalCoalitionPartition π
  · obtain ⟨π, hπ, hcard⟩ := exists_isTransversalCoalitionPartition_card_eq hex
    rw [← hcard]
    by_cases hcov : ∃ A ∈ π.parts, H.IsVertexCover (A : Set V)
    · obtain ⟨A₀, hA₀, hA₀cov⟩ := hcov
      have hA₀card : A₀.card = 1 := hπ.card_eq_one_of_isVertexCover hA₀ hA₀cov
      obtain ⟨v₀, hv₀A⟩ := Finset.card_eq_one.mp hA₀card
      subst hv₀A
      have hv₀_all : ∀ e ∈ E(H), v₀ ∈ e := fun e he ↦ by
        obtain ⟨x, hxe, hx⟩ := hA₀cov e he
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
        exact hx ▸ hxe
      let S : Finset V := hV.toFinset.filter fun w : V ↦ ({v₀, w} : Set V) ∈ E(H)
      have hS_sub : ∀ e ∈ E(H), ∃ w ∈ S, e = ({v₀, w} : Set V) := fun e he ↦ by
        have hv₀e : v₀ ∈ e := hv₀_all e he
        have hcard_diff : (e \ {v₀}).ncard = 1 := by
          have h := Set.ncard_sdiff_singleton_of_mem hv₀e
          rw [hu.ncard_eq he] at h; omega
        obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hcard_diff
        have hwe : w ∈ e := Set.sdiff_subset (hw_eq ▸ Set.mem_singleton w)
        have he_eq : e = {v₀, w} := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · intro hxe
            by_cases hxv : x = v₀
            · exact Or.inl hxv
            · exact Or.inr (Set.mem_singleton_iff.mp (hw_eq ▸ ⟨hxe, hxv⟩))
          · rintro (rfl | rfl)
            · exact hv₀e
            · exact hwe
        have hwV : w ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hwe
        exact ⟨w, Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr hwV, he_eq ▸ he⟩, he_eq⟩
      have hSne : S.Nonempty := by
        obtain ⟨e, he⟩ := hE
        obtain ⟨w, hwS, _⟩ := hS_sub e he
        exact ⟨w, hwS⟩
      have hvc_iff : ∀ T : Set V, v₀ ∉ T → (H.IsVertexCover T ↔ (S : Set V) ⊆ T) := by
        intro T hv₀T
        constructor
        · intro hT w hwS
          have hwE : ({v₀, w} : Set V) ∈ E(H) := (Finset.mem_filter.mp (Finset.mem_coe.mp hwS)).2
          obtain ⟨x, hxe, hxT⟩ := hT {v₀, w} hwE
          rcases hxe with rfl | rfl
          · exact absurd hxT hv₀T
          · exact hxT
        · intro hST e he
          obtain ⟨w, hwS, rfl⟩ := hS_sub e he
          exact ⟨w, by simp, hST (Finset.mem_coe.mpr hwS)⟩
      rcases le_or_gt S.card 1 with hS1 | hS2
      · obtain ⟨w₀, hSw₀⟩ := Finset.card_eq_one.mp (le_antisymm hS1 (Finset.card_pos.mpr hSne))
        have hpart_le2 : ∀ A ∈ π.parts, (A : Set V) = {v₀} ∨ (A : Set V) = {w₀} := by
          intro A hA
          by_cases hAc : H.IsVertexCover (A : Set V)
          · have hAc1 := hπ.card_eq_one_of_isVertexCover hA hAc
            obtain ⟨x, hxA⟩ := Finset.card_eq_one.mp hAc1
            rw [hxA] at hAc ⊢
            by_cases hxv : x = v₀
            · left; simp [hxv]
            · right
              have hSsub := (hvc_iff ({x} : Set V) (by simp [Ne.symm hxv])).mp (by simpa using hAc)
              have hw₀x : w₀ ∈ ({x} : Set V) :=
                hSsub (Finset.mem_coe.mpr (hSw₀ ▸ Finset.mem_singleton_self w₀))
              simp at hw₀x; simp [hw₀x]
          · obtain ⟨B, hB, hAB⟩ := hπ.exists_isTransversalCoalition hA hAc
            exfalso
            have hv₀A : v₀ ∉ (A : Set V) := fun hv₀A ↦
              hAc (fun e he ↦ ⟨v₀, hv₀_all e he, hv₀A⟩)
            have hv₀B : v₀ ∉ (B : Set V) := fun hv₀B ↦
              hAB.not_isVertexCover_right (fun e he ↦ ⟨v₀, hv₀_all e he, hv₀B⟩)
            have hw₀S : w₀ ∈ S := hSw₀ ▸ Finset.mem_singleton_self w₀
            have hw₀E : ({v₀, w₀} : Set V) ∈ E(H) := (Finset.mem_filter.mp hw₀S).2
            obtain ⟨x, hxe, hxAB⟩ := hAB.isVertexCover_union {v₀, w₀} hw₀E
            have hx_eq : x = w₀ := by
              rcases hxe with rfl | rfl
              · rcases hxAB with hxA | hxB
                · exact absurd hxA hv₀A
                · exact absurd hxB hv₀B
              · rfl
            subst hx_eq
            rcases hxAB with hxA | hxB
            · exact hAc ((hvc_iff (A : Set V) hv₀A).mpr fun y hy ↦ by
                rw [Finset.mem_coe, hSw₀, Finset.mem_singleton] at hy; exact hy ▸ hxA)
            · exact hAB.not_isVertexCover_right ((hvc_iff (B : Set V) hv₀B).mpr fun y hy ↦ by
                rw [Finset.mem_coe, hSw₀, Finset.mem_singleton] at hy; exact hy ▸ hxB)
        have hsub : π.parts ⊆ {{v₀}, {w₀}} := fun A hA ↦ by
          rcases hpart_le2 A hA with h1 | h2
          · exact Finset.mem_insert_self _ _ |> fun hm ↦
              (Finset.coe_injective (by simpa using h1) : A = {v₀}) ▸ hm
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
              (Finset.coe_injective (by simpa using h2)))
        exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans (by norm_num)
      · have hno_other_vc : ∀ A ∈ π.parts, H.IsVertexCover (A : Set V) → A = {v₀} := by
          intro A hA hAc
          obtain ⟨x, hxA⟩ := Finset.card_eq_one.mp (hπ.card_eq_one_of_isVertexCover hA hAc)
          rw [hxA] at hAc ⊢
          by_cases hxv : x = v₀
          · simp [hxv]
          · exfalso
            have hSsub := (hvc_iff ({x} : Set V) (by simp [Ne.symm hxv])).mp (by simpa using hAc)
            have hcard := Finset.card_le_card
              (show S ⊆ {x} from fun y hy ↦ by simpa using hSsub (Finset.mem_coe.mpr hy))
            simp at hcard; omega
        have hrest_le2 : (π.parts.erase {v₀}).card ≤ 2 := by
          by_contra hgt
          have h3 : 3 ≤ (π.parts.erase {v₀}).card := by omega
          obtain ⟨P, hP⟩ := Finset.card_pos.mp (by omega : 0 < (π.parts.erase {v₀}).card)
          have hPπ : P ∈ π.parts := (Finset.mem_erase.mp hP).2
          have hPne : P ≠ {v₀} := (Finset.mem_erase.mp hP).1
          have hPnc : ¬ H.IsVertexCover (P : Set V) := fun hc ↦ hPne (hno_other_vc P hPπ hc)
          obtain ⟨Q, hQπ, hPQ⟩ := hπ.exists_isTransversalCoalition hPπ hPnc
          have hQne : Q ≠ {v₀} := fun heq ↦ hPQ.not_isVertexCover_right
            (by simpa [heq] using hA₀cov)
          have hSPQ : (S : Set V) ⊆ (P : Set V) ∪ (Q : Set V) := (hvc_iff _ (by
            rintro (hvP | hvQ)
            · exact Finset.disjoint_left.mp (π.disjoint hPπ hA₀ hPne) hvP
                (Finset.mem_singleton_self v₀)
            · exact Finset.disjoint_left.mp (π.disjoint hQπ hA₀ hQne) hvQ
                (Finset.mem_singleton_self v₀))).mp hPQ.isVertexCover_union
          have h3' : 1 ≤ (((π.parts.erase {v₀}).erase P).erase Q).card := by
            have hc1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hPne, hPπ⟩)
            have hQ' : Q ∈ (π.parts.erase {v₀}).erase P :=
              Finset.mem_erase.mpr ⟨fun h ↦ hPQ.ne (by rw [h]), Finset.mem_erase.mpr ⟨hQne, hQπ⟩⟩
            have hc2 := Finset.card_erase_add_one hQ'
            omega
          obtain ⟨R, hR⟩ := Finset.card_pos.mp h3'
          have hRQ : R ≠ Q := (Finset.mem_erase.mp hR).1
          have hR' := (Finset.mem_erase.mp hR).2
          have hRP : R ≠ P := (Finset.mem_erase.mp hR').1
          have hR'' := (Finset.mem_erase.mp hR').2
          have hRv₀ : R ≠ {v₀} := (Finset.mem_erase.mp hR'').1
          have hRπ : R ∈ π.parts := (Finset.mem_erase.mp hR'').2
          have hRnc : ¬ H.IsVertexCover (R : Set V) := fun hc ↦ hRv₀ (hno_other_vc R hRπ hc)
          obtain ⟨T, hTπ, hRT⟩ := hπ.exists_isTransversalCoalition hRπ hRnc
          have hTv₀ : T ≠ {v₀} := fun heq ↦ hRT.not_isVertexCover_right
            (by simpa [heq] using hA₀cov)
          have hST_disj : Disjoint (R : Set V) (S : Set V) := by
            rw [Set.disjoint_left]
            intro x hxR hxS
            rcases hSPQ hxS with hxP | hxQ
            · exact Finset.disjoint_left.mp (π.disjoint hRπ hPπ hRP) hxR hxP
            · exact Finset.disjoint_left.mp (π.disjoint hRπ hQπ hRQ) hxR hxQ
          have hv₀T : v₀ ∉ (T : Set V) := fun hvT ↦
            Finset.disjoint_left.mp (π.disjoint hTπ hA₀ hTv₀) hvT (Finset.mem_singleton_self v₀)
          have hv₀R : v₀ ∉ (R : Set V) := fun hvR ↦
            Finset.disjoint_left.mp (π.disjoint hRπ hA₀ hRv₀) hvR (Finset.mem_singleton_self v₀)
          have hSRT : (S : Set V) ⊆ (R : Set V) ∪ (T : Set V) :=
            (hvc_iff _ (by rintro (h | h) <;> [exact hv₀R h; exact hv₀T h])).mp
              hRT.isVertexCover_union
          have hST : (S : Set V) ⊆ (T : Set V) := fun x hxS ↦ by
            rcases hSRT hxS with hxR | hxT
            · exact absurd hxR (Set.disjoint_right.mp hST_disj hxS)
            · exact hxT
          exact hRT.not_isVertexCover_right ((hvc_iff _ hv₀T).mpr hST)
        have hc := Finset.card_erase_add_one hA₀
        omega
    · push Not at hcov
      obtain ⟨e₀, he₀⟩ := hE
      obtain ⟨C₀, hC₀le, _, hC₀vc⟩ :=
        exists_hittingParts_vc π he₀ (hu.finite_of_mem he₀) (hu.ncard_eq he₀).le
      have hexC : ∃ C : Finset π.parts, C.card ≤ 2 ∧
          (H.transversalCoalitionGraph π).IsVertexCover (C : Set π.parts) :=
        ⟨C₀, hC₀le, hC₀vc⟩
      have hdeg : ∀ A : π.parts, ∃ B : π.parts,
          (H.transversalCoalitionGraph π).Adj A B := fun A ↦ by
        obtain ⟨B, hB, hAB⟩ := hπ.exists_isTransversalCoalition A.property (hcov A.val A.property)
        exact ⟨⟨B, hB⟩, (transversalCoalitionGraph_adj_iff H π A ⟨B, hB⟩).mpr hAB⟩
      simpa [Fintype.card_coe] using
        card_le_two_of_two_vc (H.transversalCoalitionGraph π) hdeg
          (exists_vc_avoiding_of_no_vc_parts hu hcov) hexC
  · have hemp : {k : ℕ | ∃ (s : Finset V) (π : Finpartition s),
        H.IsTransversalCoalitionPartition π ∧ π.parts.card = k} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro s π hπ _
      have hs : s = hV.toFinset := Finset.coe_injective (hπ.vertexSet_eq.trans hV.coe_toFinset.symm)
      subst hs; exact hex ⟨π, hπ⟩
    rw [transversalCoalitionNumber_def, hemp, sSup_empty, Nat.bot_eq_zero]; omega

private lemma card_le_six_of_three_vc {α : Type*} [Fintype α]
    (G : SimpleGraph α)
    (hdeg : ∀ x : α, ∃ y : α, G.Adj x y)
    (havoid : ∀ x : α, ∃ S : Finset α, S.card ≤ 3 ∧ x ∉ S ∧ G.IsVertexCover (S : Set α))
    (hex : ∃ C : Finset α, C.card ≤ 3 ∧ G.IsVertexCover (C : Set α)) :
    Fintype.card α ≤ 6 := by
  classical
  obtain ⟨C, hC3, hCvc, _⟩ := exists_min_vc_graph G hex
  let I : Finset α := Finset.univ \ C
  have hCI : Fintype.card α = C.card + I.card := by
    rw [← Finset.card_univ, ← Finset.card_sdiff_add_card_inter Finset.univ C,
      Finset.univ_inter, add_comm]
  have hI_indep : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := fun a ha b hb hadj ↦ by
    rcases hCvc hadj with haC | hbC
    · exact (Finset.mem_sdiff.mp ha).2 haC
    · exact (Finset.mem_sdiff.mp hb).2 hbC
  have hI_cov : ∀ a ∈ I, ∃ c ∈ C, G.Adj c a := fun a ha ↦ by
    obtain ⟨c, hca⟩ := hdeg a
    have hcC : c ∈ C := by
      by_contra hcI
      exact hI_indep a ha c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcI⟩) hca
    exact ⟨c, hcC, hca.symm⟩
  rcases le_or_gt C.card 1 with hC1 | hCgt1
  · rcases Nat.eq_zero_or_pos C.card with h0 | h1
    · have hC0 : C = ∅ := Finset.card_eq_zero.mp h0
      by_cases hne : Nonempty α
      · obtain ⟨x⟩ := hne; obtain ⟨y, hxy⟩ := hdeg x
        rcases hCvc hxy with hmem | hmem <;> simp [hC0] at hmem
      · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]; omega
    · obtain ⟨u, hCu⟩ := Finset.card_eq_one.mp (by omega : C.card = 1)
      obtain ⟨Su, hSu3, huSu, hSuvc⟩ := havoid u
      have hISu : I ⊆ Su := fun a ha ↦ by
        obtain ⟨c, hc, hca⟩ := hI_cov a ha
        rw [hCu, Finset.mem_singleton] at hc
        rw [hc] at hca
        exact neighbor_subset_vc hSuvc huSu ((SimpleGraph.mem_neighborFinset G u a).mpr hca)
      have := Finset.card_le_card hISu
      omega
  · rcases eq_or_lt_of_le (by omega : C.card ≤ 3) with hC3' | hC2
    · obtain ⟨u, v, w, huv, huw, hvw, hCuvw⟩ := Finset.card_eq_three.mp hC3'
      subst hCuvw
      by_contra hgt6
      have hI4 : 4 ≤ I.card := by omega
      have hsub_all : I ⊆ (G.neighborFinset u ∩ I) ∪ (G.neighborFinset v ∩ I) ∪
          (G.neighborFinset w ∩ I) := fun a ha ↦ by
        obtain ⟨c, hc, hca⟩ := hI_cov a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G c a).mpr hca, ha⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G c a).mpr hca, ha⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G c a).mpr hca, ha⟩)
      have hA_lt_three : ∀ x : α, x ∈ ({u, v, w} : Finset α) →
          (G.neighborFinset x ∩ I).card < 3 := by
        intro x _
        obtain ⟨Sx, hSx3, hxSx, hSxvc⟩ := havoid x
        have hASx : G.neighborFinset x ∩ I ⊆ Sx :=
          Finset.inter_subset_left.trans (neighbor_subset_vc hSxvc hxSx)
        by_contra h3
        have hEq := Finset.eq_of_subset_of_card_le hASx (by omega)
        have hnot_in : ∀ c ∈ ({u, v, w} : Finset α), c ∉ Sx := fun c hc hcS ↦ by
          rw [← hEq, Finset.mem_inter, Finset.mem_sdiff] at hcS
          exact hcS.2.2 hc
        have hISx : I ⊆ Sx := fun a ha ↦ by
          obtain ⟨c, hc, hca⟩ := hI_cov a ha
          rcases hSxvc hca with hcS | haS
          · exact absurd (Finset.mem_coe.mp hcS) (hnot_in c hc)
          · exact Finset.mem_coe.mp haS
        have := Finset.card_le_card hISx; omega
      have hstep : ∀ {x y z : α}, x ≠ y → x ≠ z → y ≠ z →
          ({x, y, z} : Finset α) = {u, v, w} →
          2 ≤ (G.neighborFinset x ∩ I).card →
          ∃ (p q : α), (p = y ∧ q = z ∨ p = z ∧ q = y) ∧
            I \ (G.neighborFinset x ∩ I) ⊆ G.neighborFinset p ∩ I ∧
            (∀ a ∈ I \ (G.neighborFinset x ∩ I), ¬ G.Adj q a) ∧
            ¬ G.Adj x q := by
        intro x y z hxy hxz hyz hCeq hnx
        obtain ⟨Sx, hSx3, hxSx, hSxvc⟩ := havoid x
        let A := G.neighborFinset x ∩ I
        have hASx : A ⊆ Sx := Finset.inter_subset_left.trans (neighbor_subset_vc hSxvc hxSx)
        have hA_lt : A.card < 3 := hA_lt_three x (hCeq ▸ by simp)
        have hA2 : A.card = 2 := by
          have h1 : A.card < 3 := hA_lt
          have h2 : 2 ≤ A.card := hnx
          omega
        have hdiff_ge2 : 2 ≤ (I \ A).card := by
          have := Finset.card_sdiff_add_card_inter I A
          have hinter : I ∩ A = A := Finset.inter_eq_right.mpr Finset.inter_subset_right
          rw [hinter] at this; omega
        have hSdiff : (Sx \ A).card ≤ 1 := by
          have := Finset.card_sdiff_add_card_inter Sx A
          have hinter : Sx ∩ A = A := Finset.inter_eq_right.mpr hASx
          rw [hinter] at this; omega
        have hIa_not_Sx : ∀ t ∈ I \ A, ∀ r ∈ ({y, z} : Finset α), G.Adj r t →
            t ∈ Sx \ A ∨ r ∈ Sx \ A := fun t ht r hr hrt ↦ by
          rcases hSxvc hrt with hrS | htS
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hrS, fun hrA ↦ by
              have hrI := (Finset.mem_inter.mp hrA).2
              have hrC : r ∈ ({u, v, w} : Finset α) := hCeq ▸ (by
                rcases Finset.mem_insert.mp hr with rfl | hr'
                · simp
                · rw [Finset.mem_singleton] at hr'; subst hr'; simp)
              exact (Finset.mem_sdiff.mp hrI).2 hrC⟩)
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp htS, (Finset.mem_sdiff.mp ht).2⟩)
        have hdisj_IA : Disjoint (I \ A) Sx := by
          rw [Finset.disjoint_left]
          intro t ht htS
          have ht1 : t ∈ Sx \ A := Finset.mem_sdiff.mpr ⟨htS, (Finset.mem_sdiff.mp ht).2⟩
          obtain ⟨t', ht', htne⟩ := Finset.exists_mem_ne (by omega : 1 < (I \ A).card) t
          obtain ⟨c, hcC, hct'⟩ := hI_cov t' (Finset.mem_sdiff.mp ht').1
          have hc' : c ∈ ({x, y, z} : Finset α) := hCeq.symm ▸ hcC
          have hc_ne_x : c ≠ x := fun hcx ↦ (Finset.mem_sdiff.mp ht').2
            (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x t').mpr (hcx ▸ hct'),
              (Finset.mem_sdiff.mp ht').1⟩)
          have hc_yz : c ∈ ({y, z} : Finset α) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc' ⊢; tauto
          rcases hIa_not_Sx t' ht' c hc_yz hct' with ht'S | hcS
          · exact htne (Finset.card_le_one.mp hSdiff t' ht'S t ht1)
          · have : c = t := Finset.card_le_one.mp hSdiff c hcS t ht1
            have hcI : c ∈ I := this ▸ (Finset.mem_sdiff.mp ht).1
            exact (Finset.mem_sdiff.mp hcI).2 hcC
        obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < (I \ A).card)
        obtain ⟨p₀, hp₀C, hp₀t₀⟩ := hI_cov t₀ (Finset.mem_sdiff.mp ht₀).1
        have hp₀_ne_x : p₀ ≠ x := fun h ↦ (Finset.mem_sdiff.mp ht₀).2
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x t₀).mpr (h ▸ hp₀t₀),
            (Finset.mem_sdiff.mp ht₀).1⟩)
        have hp₀Sx : p₀ ∈ Sx \ A := by
          rcases hSxvc hp₀t₀ with hp | ht
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hp, fun hpA ↦
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hpA).2).2 hp₀C⟩
          · exact absurd (Finset.mem_coe.mp ht) (Finset.disjoint_left.mp hdisj_IA ht₀)
        have hSdiff_eq : Sx \ A = {p₀} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hp₀Sx, fun q hq ↦
            Finset.card_le_one.mp hSdiff q hq p₀ hp₀Sx⟩
        have hSx_eq : Sx = insert p₀ A := by
          ext q
          simp only [Finset.mem_insert]
          constructor
          · intro hq
            by_cases hqA : q ∈ A
            · exact Or.inr hqA
            · left; exact Finset.mem_singleton.mp (hSdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hq, hqA⟩)
          · rintro (hq | hqA)
            · rw [hq]
              exact (Finset.mem_sdiff.mp (hSdiff_eq ▸ Finset.mem_singleton_self p₀)).1
            · exact hASx hqA
        have hp₀_yz : p₀ = y ∨ p₀ = z := by
          have : p₀ ∈ ({x, y, z} : Finset α) := hCeq.symm ▸ hp₀C
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
        let q₀ := if p₀ = y then z else y
        have hpq : (p₀ = y ∧ q₀ = z) ∨ (p₀ = z ∧ q₀ = y) := by
          rcases hp₀_yz with hpy | hpz
          · exact Or.inl ⟨hpy, by simp [q₀, hpy]⟩
          · exact Or.inr ⟨hpz, by simp [q₀, hpz, hyz.symm]⟩
        have hq₀_ne_p₀ : q₀ ≠ p₀ := by
          rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · rw [hp, hq]; exact hyz.symm
          · rw [hp, hq]; exact hyz
        have hq₀_not_Sx : q₀ ∉ Sx := by
          rw [hSx_eq, Finset.mem_insert]
          rintro (hq | hq)
          · exact hq₀_ne_p₀ hq
          · have hqC : q₀ ∈ ({u, v, w} : Finset α) := hCeq ▸ (by
              rcases hpq with ⟨_, hq'⟩ | ⟨_, hq'⟩ <;> simp [hq'])
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq).2).2 hqC
        refine ⟨p₀, q₀, hpq, fun t ht ↦ ?_, fun t ht hqt ↦ ?_, fun hxq ↦ ?_⟩
        · obtain ⟨c, hcC, hct⟩ := hI_cov t (Finset.mem_sdiff.mp ht).1
          have hc_eq : c = p₀ := by
            rcases hSxvc hct with hcS | htS
            · rw [Finset.mem_coe, hSx_eq, Finset.mem_insert] at hcS
              rcases hcS with hcp | hcA
              · exact hcp
              · exact absurd hcC (Finset.mem_sdiff.mp (Finset.mem_inter.mp hcA).2).2
            · exact absurd (Finset.mem_coe.mp htS) (Finset.disjoint_left.mp hdisj_IA ht)
          exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G p₀ t).mpr (hc_eq ▸ hct), (Finset.mem_sdiff.mp ht).1⟩
        · rcases hSxvc hqt with hqS | htS
          · exact hq₀_not_Sx (Finset.mem_coe.mp hqS)
          · exact Finset.disjoint_left.mp hdisj_IA ht (Finset.mem_coe.mp htS)
        · have hqx : q₀ ∈ Sx :=
            neighbor_subset_vc hSxvc hxSx ((SimpleGraph.mem_neighborFinset G x q₀).mpr hxq)
          exact hq₀_not_Sx hqx
      have hex_ge2 : (G.neighborFinset u ∩ I).card ≥ 2 ∨ (G.neighborFinset v ∩ I).card ≥ 2 ∨
          (G.neighborFinset w ∩ I).card ≥ 2 := by
        have := (Finset.card_le_card hsub_all).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        omega
      have hbad : ∀ {x y z : α}, x ≠ y → x ≠ z → y ≠ z →
          ({x, y, z} : Finset α) = {u, v, w} →
          2 ≤ (G.neighborFinset x ∩ I).card → False := by
        intro x y z hxy hxz hyz hCeq hnx
        obtain ⟨p, q, hpq, hIsub, hq_no_IA, hxq⟩ := hstep hxy hxz hyz hCeq hnx
        have hpx : p ≠ x := by
          rcases hpq with ⟨hp, _⟩ | ⟨hp, _⟩ <;> [exact hp ▸ hxy.symm; exact hp ▸ hxz.symm]
        have hqx : x ≠ q := by
          rcases hpq with ⟨_, hq⟩ | ⟨_, hq⟩ <;> [exact hq ▸ hxz; exact hq ▸ hxy]
        have hpq_ne : p ≠ q := by
          rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> [exact hp ▸ hq ▸ hyz; exact hp ▸ hq ▸ hyz.symm]
        have hCeq_p : ({p, x, q} : Finset α) = {u, v, w} := by
          rw [← hCeq]
          rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · rw [hp, hq]; ext t; simp [or_left_comm]
          · rw [hp, hq]; ext t; simp [or_comm, or_left_comm]
        have hdiff_ge2 : 2 ≤ (I \ (G.neighborFinset x ∩ I)).card := by
          have hAlt : (G.neighborFinset x ∩ I).card < 3 := hA_lt_three x (hCeq ▸ by simp)
          have := Finset.card_sdiff_add_card_inter I (G.neighborFinset x ∩ I)
          rw [Finset.inter_eq_right.mpr Finset.inter_subset_right] at this; omega
        have hnp : 2 ≤ (G.neighborFinset p ∩ I).card := hdiff_ge2.trans (Finset.card_le_card hIsub)
        obtain ⟨p', q', hp'q', _, hq'_no_IB, hpq'⟩ := hstep hpx hpq_ne hqx hCeq_p hnp
        have hq_not_in_nx : ∃ t ∈ G.neighborFinset x ∩ I, t ∉ G.neighborFinset p ∩ I := by
          by_contra hall; push Not at hall
          have hsubB : G.neighborFinset x ∩ I ⊆ G.neighborFinset p ∩ I := hall
          have hI_eq : I ⊆ G.neighborFinset p ∩ I := fun t ht ↦ by
            by_cases htx : t ∈ G.neighborFinset x ∩ I
            · exact hsubB htx
            · exact hIsub (Finset.mem_sdiff.mpr ⟨ht, htx⟩)
          obtain ⟨Sp, hSp3, hpSp, hSpvc⟩ := havoid p
          have := (Finset.card_le_card (hI_eq.trans
            (Finset.inter_subset_left.trans (neighbor_subset_vc hSpvc hpSp)))).trans hSp3
          omega
        obtain ⟨t₁, ht₁A, ht₁B⟩ := hq_not_in_nx
        have ht₁I : t₁ ∈ I := (Finset.mem_inter.mp ht₁A).2
        have hxt₁ : G.Adj x t₁ :=
          (SimpleGraph.mem_neighborFinset G x t₁).mp (Finset.mem_inter.mp ht₁A).1
        rcases hp'q' with ⟨_, hq'q⟩ | ⟨_, hq'x⟩
        · obtain ⟨r, hqr⟩ := hdeg q
          by_cases hrI : r ∈ I
          · by_cases hrA : r ∈ G.neighborFinset x ∩ I
            · by_cases hrB : r ∈ G.neighborFinset p ∩ I
              · have hlt_x : (G.neighborFinset x ∩ I).card < 3 :=
                  hA_lt_three x (hCeq ▸ by simp)
                have hlt_p : (G.neighborFinset p ∩ I).card < 3 :=
                  hA_lt_three p (hCeq_p ▸ by simp)
                have hAB_card := Finset.card_union_add_card_inter
                  (G.neighborFinset x ∩ I) (G.neighborFinset p ∩ I)
                have hI_sub_union : I ⊆ (G.neighborFinset x ∩ I) ∪ (G.neighborFinset p ∩ I) :=
                  fun a ha ↦ by
                    by_cases haA : a ∈ G.neighborFinset x ∩ I
                    · exact Finset.mem_union_left _ haA
                    · exact Finset.mem_union_right _ (hIsub (Finset.mem_sdiff.mpr ⟨ha, haA⟩))
                have hcI := Finset.card_le_card hI_sub_union
                have hinter_ne : 1 ≤ ((G.neighborFinset x ∩ I) ∩ (G.neighborFinset p ∩ I)).card :=
                  Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr ⟨hrA, hrB⟩⟩
                omega
              · exact hq'_no_IB r (Finset.mem_sdiff.mpr ⟨hrI, hrB⟩) (hq'q ▸ hqr)
            · exact hq_no_IA r (Finset.mem_sdiff.mpr ⟨hrI, hrA⟩) hqr
          · have hrC : r ∈ ({u, v, w} : Finset α) := by
              by_contra hrI'; exact hrI (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrI'⟩)
            rw [← hCeq] at hrC
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrC
            rcases hrC with rfl | hr_yz
            · exact hxq hqr.symm
            · have hr_p : r = p := by
                rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
                · rw [hp]
                  rcases hr_yz with rfl | rfl
                  · rfl
                  · rw [hq] at hqr; exact absurd hqr (G.loopless.irrefl _)
                · rw [hp]
                  rcases hr_yz with rfl | rfl
                  · rw [hq] at hqr; exact absurd hqr (G.loopless.irrefl _)
                  · rfl
              exact hpq' (hq'q ▸ hr_p ▸ hqr.symm)
        · exact hq'_no_IB t₁ (Finset.mem_sdiff.mpr ⟨ht₁I, ht₁B⟩) (hq'x ▸ hxt₁)
      rcases hex_ge2 with hu2 | hv2 | hw2
      · exact hbad huv huw hvw rfl hu2
      · exact hbad hvw huv.symm huw.symm (by ext t; simp [or_comm, or_left_comm]) hv2
      · exact hbad huw.symm hvw.symm huv (by ext t; simp [or_comm, or_left_comm]) hw2
    · obtain ⟨u, v, huv, hCuv⟩ := Finset.card_eq_two.mp (by omega : C.card = 2)
      subst hCuv
      suffices hI4 : I.card ≤ 4 by omega
      have hIsub : I ⊆ (G.neighborFinset u ∩ I) ∪ (G.neighborFinset v ∩ I) := fun a ha ↦ by
        obtain ⟨c, hc, hca⟩ := hI_cov a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G c a).mpr hca, ha⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G c a).mpr hca, ha⟩)
      have key3 : ∀ {x y : α}, x ≠ y → ({x, y} : Finset α) = {u, v} →
          3 ≤ (G.neighborFinset x ∩ I).card → I.card ≤ 3 := by
        intro x y _ hCeq hnx
        obtain ⟨Sx, hSx3, hxSx, hSxvc⟩ := havoid x
        have hsub : G.neighborFinset x ∩ I ⊆ Sx :=
          Finset.inter_subset_left.trans (neighbor_subset_vc hSxvc hxSx)
        have hSx_eq : G.neighborFinset x ∩ I = Sx := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hySx : y ∉ Sx := by
          rw [← hSx_eq, Finset.mem_inter, Finset.mem_sdiff]
          intro ⟨_, hyC⟩; exact hyC.2 (hCeq ▸ by simp)
        have hISx : I ⊆ Sx := fun a ha ↦ by
          obtain ⟨c, hc, hca⟩ := hI_cov a ha
          have hc' : c ∈ ({x, y} : Finset α) := hCeq.symm ▸ hc
          rcases hSxvc hca with hcS | haS
          · rcases Finset.mem_insert.mp hc' with rfl | hc''
            · exact absurd (Finset.mem_coe.mp hcS) hxSx
            · rw [Finset.mem_singleton] at hc''; subst hc''
              exact absurd (Finset.mem_coe.mp hcS) hySx
          · exact Finset.mem_coe.mp haS
        exact (Finset.card_le_card hISx).trans hSx3
      obtain ⟨Su, hSu3, huSu, hSuvc⟩ := havoid u
      obtain ⟨Sv, hSv3, hvSv, hSvvc⟩ := havoid v
      have hnu3 : (G.neighborFinset u ∩ I).card ≤ 3 :=
        (Finset.card_le_card (Finset.inter_subset_left.trans
          (neighbor_subset_vc hSuvc huSu))).trans hSu3
      have hnv3 : (G.neighborFinset v ∩ I).card ≤ 3 :=
        (Finset.card_le_card (Finset.inter_subset_left.trans
          (neighbor_subset_vc hSvvc hvSv))).trans hSv3
      rcases le_or_gt 3 (G.neighborFinset u ∩ I).card with hu3 | hu2
      · exact (key3 huv rfl hu3).trans (by omega)
      · rcases le_or_gt 3 (G.neighborFinset v ∩ I).card with hv3 | hv2
        · exact (key3 huv.symm (Finset.pair_comm v u) hv3).trans (by omega)
        · exact (Finset.card_le_card hIsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **Henning–Yeo upper bound for `3`-uniform hypergraphs.** Every `3`-uniform hypergraph `H`
with `E(H).Nonempty` and `V(H).Finite` satisfies `H.transversalCoalitionNumber ≤ 6`. -/
theorem transversalCoalitionNumber_le_six_of_three_uniform {H : Hypergraph V}
    (hu : H.IsUniform 3) (hE : E(H).Nonempty) (hV : V(H).Finite) :
    H.transversalCoalitionNumber ≤ 6 := by
  classical
  by_cases hex : ∃ π : Finpartition hV.toFinset, H.IsTransversalCoalitionPartition π
  · obtain ⟨π, hπ, hcard⟩ := exists_isTransversalCoalitionPartition_card_eq hex
    rw [← hcard]
    by_cases hcov : ∃ A ∈ π.parts, H.IsVertexCover (A : Set V)
    · obtain ⟨A₀, hA₀, hA₀cov⟩ := hcov
      have hA₀card : A₀.card = 1 := hπ.card_eq_one_of_isVertexCover hA₀ hA₀cov
      obtain ⟨v₀, hv₀A⟩ := Finset.card_eq_one.mp hA₀card
      subst hv₀A
      have hv₀_all : ∀ e ∈ E(H), v₀ ∈ e := fun e he ↦ by
        obtain ⟨x, hxe, hx⟩ := hA₀cov e he
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx; exact hx ▸ hxe
      let H' : Hypergraph V :=
        { vertexSet := V(H) \ {v₀}
          edgeSet := (fun e : Set V ↦ e \ {v₀}) '' E(H)
          subset_vertexSet_of_mem_edgeSet' := by
            rintro _ ⟨e, he, rfl⟩
            exact Set.sdiff_subset_sdiff_left (H.subset_vertexSet_of_mem_edgeSet he) }
      have hu' : H'.IsUniform 2 := by
        rintro _ ⟨e, he, rfl⟩
        refine ⟨(hu.finite_of_mem he).subset Set.sdiff_subset, ?_⟩
        have h := Set.ncard_sdiff_singleton_of_mem (hv₀_all e he)
        rw [hu.ncard_eq he] at h; omega
      have hE' : E(H').Nonempty := by
        obtain ⟨e, he⟩ := hE; exact ⟨e \ {v₀}, e, he, rfl⟩
      have hV' : V(H').Finite := hV.subset Set.sdiff_subset
      have hs' : ((hV.toFinset.erase v₀ : Finset V) : Set V) = V(H') := by
        ext x; simp [H']
      have hcov_iff : ∀ T : Set V, v₀ ∉ T → (H'.IsVertexCover T ↔ H.IsVertexCover T) := by
        intro T hv₀T
        constructor
        · intro hT e he
          obtain ⟨x, hx, hxT⟩ := hT (e \ {v₀}) ⟨e, he, rfl⟩
          exact ⟨x, hx.1, hxT⟩
        · rintro hT _ ⟨e, he, rfl⟩
          obtain ⟨x, hxe, hxT⟩ := hT e he
          exact ⟨x, ⟨hxe, fun h ↦ hv₀T (h ▸ hxT)⟩, hxT⟩
      let π' : Finpartition (hV.toFinset.erase v₀) :=
        { parts := π.parts.erase {v₀}
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            exact (Finset.supIndep_iff_pairwiseDisjoint.mp π.supIndep).subset
              (Finset.erase_subset _ _)
          sup_parts := by
            ext x
            rw [Finset.mem_sup, Finset.mem_erase]
            constructor
            · rintro ⟨A, hA, hxA⟩
              rw [Finset.mem_erase] at hA
              refine ⟨fun hxv ↦ ?_, π.le hA.2 hxA⟩
              exact Finset.disjoint_left.mp (π.disjoint hA.2 hA₀ hA.1)
                (hxv ▸ hxA) (Finset.mem_singleton_self v₀)
            · rintro ⟨hxv, hx⟩
              obtain ⟨A, hA, hxA⟩ := π.exists_mem hx
              refine ⟨A, Finset.mem_erase.mpr ⟨fun h ↦ ?_, hA⟩, hxA⟩
              rw [h, Finset.mem_singleton] at hxA; exact hxv hxA
          bot_notMem := fun h ↦ π.bot_notMem (Finset.erase_subset _ _ h) }
      have hv₀_notMem : ∀ A ∈ π'.parts, v₀ ∉ (A : Set V) := fun A hA hvA ↦ by
        rw [Finset.mem_erase] at hA
        exact Finset.disjoint_left.mp (π.disjoint hA.2 hA₀ hA.1) hvA (Finset.mem_singleton_self v₀)
      have hπ' : H'.IsTransversalCoalitionPartition π' := by
        rw [isTransversalCoalitionPartition_iff]
        refine ⟨hs', fun A hA hcov' ↦ ?_, fun A hA hncov' ↦ ?_⟩
        · have hAπ := (Finset.mem_erase.mp hA).2
          exact hπ.card_eq_one_of_isVertexCover hAπ ((hcov_iff _ (hv₀_notMem A hA)).mp hcov')
        · have hAπ := (Finset.mem_erase.mp hA).2
          have hncov : ¬ H.IsVertexCover (A : Set V) := fun hc ↦
            hncov' ((hcov_iff _ (hv₀_notMem A hA)).mpr hc)
          obtain ⟨B, hBπ, hAB⟩ := hπ.exists_isTransversalCoalition hAπ hncov
          have hBne : B ≠ {v₀} := fun h ↦ hAB.not_isVertexCover_right (by simpa [h] using hA₀cov)
          have hB' : B ∈ π'.parts := Finset.mem_erase.mpr ⟨hBne, hBπ⟩
          refine ⟨B, hB', ?_⟩
          rw [isTransversalCoalition_iff]
          refine ⟨hAB.disjoint_sets, fun h ↦ hncov' h,
            fun h ↦ hAB.not_isVertexCover_right ((hcov_iff _ (hv₀_notMem B hB')).mp h), ?_⟩
          refine (hcov_iff _ ?_).mpr hAB.isVertexCover_union
          rintro (h | h)
          · exact hv₀_notMem A hA h
          · exact hv₀_notMem B hB' h
      have hle4 := (card_le_transversalCoalitionNumber hπ').trans
        (transversalCoalitionNumber_le_four_of_two_uniform hu' hE' hV')
      have hc := Finset.card_erase_add_one hA₀
      change (π.parts.erase {v₀}).card ≤ 4 at hle4
      omega
    · push Not at hcov
      obtain ⟨e₀, he₀⟩ := hE
      obtain ⟨C₀, hC₀le, _, hC₀vc⟩ :=
        exists_hittingParts_vc π he₀ (hu.finite_of_mem he₀) (hu.ncard_eq he₀).le
      have hexC : ∃ C : Finset π.parts, C.card ≤ 3 ∧
          (H.transversalCoalitionGraph π).IsVertexCover (C : Set π.parts) :=
        ⟨C₀, hC₀le, hC₀vc⟩
      have hdeg : ∀ A : π.parts, ∃ B : π.parts,
          (H.transversalCoalitionGraph π).Adj A B := fun A ↦ by
        obtain ⟨B, hB, hAB⟩ := hπ.exists_isTransversalCoalition A.property (hcov A.val A.property)
        exact ⟨⟨B, hB⟩, (transversalCoalitionGraph_adj_iff H π A ⟨B, hB⟩).mpr hAB⟩
      have hle6 := card_le_six_of_three_vc (H.transversalCoalitionGraph π) hdeg
        (exists_vc_avoiding_of_no_vc_parts hu hcov) hexC
      simpa [Fintype.card_coe] using hle6
  · have hemp : {k : ℕ | ∃ (s : Finset V) (π : Finpartition s),
        H.IsTransversalCoalitionPartition π ∧ π.parts.card = k} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro s π hπ _
      have hs : s = hV.toFinset := Finset.coe_injective (hπ.vertexSet_eq.trans hV.coe_toFinset.symm)
      subst hs; exact hex ⟨π, hπ⟩
    rw [transversalCoalitionNumber_def, hemp, sSup_empty, Nat.bot_eq_zero]; omega

end UniformBounds

section Witness

/-- Positive `3`-uniform linear `3`-cycle witness on `Fin 6` with hyperedges `{0, 1, 2}`,
`{1, 3, 4}`, and `{3, 0, 5}`. -/
def witnessCycleThreeThreeUniform : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {1, 3, 4}, {3, 0, 5}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem witnessCycleThreeThreeUniform_vertexSet :
    V(witnessCycleThreeThreeUniform) = Set.univ := by
  unfold witnessCycleThreeThreeUniform; rfl

@[simp]
theorem witnessCycleThreeThreeUniform_edgeSet :
    E(witnessCycleThreeThreeUniform) = {{0, 1, 2}, {1, 3, 4}, {3, 0, 5}} := by
  unfold witnessCycleThreeThreeUniform; rfl

/-- The `3`-uniform linear `3`-cycle witness on `Fin 6` has transversal coalition number `6`. -/
theorem transversalCoalitionNumber_witnessCycleThreeThreeUniform :
    witnessCycleThreeThreeUniform.transversalCoalitionNumber = 6 := by
  have hu : witnessCycleThreeThreeUniform.IsUniform 3 := by
    rintro e (rfl | rfl | rfl) <;> refine ⟨Set.toFinite _, ?_⟩ <;>
      simp [Set.ncard_insert_of_notMem]
  have hE : E(witnessCycleThreeThreeUniform).Nonempty := ⟨{0, 1, 2}, Or.inl rfl⟩
  refine le_antisymm
    (transversalCoalitionNumber_le_six_of_three_uniform hu hE (Set.toFinite _)) ?_
  have hnot_vc :
      ∀ x : Fin 6, ¬ witnessCycleThreeThreeUniform.IsVertexCover ({x} : Set (Fin 6)) := by
    intro x hvc
    fin_cases x
    · obtain ⟨y, hy1, hy2⟩ := hvc {1, 3, 4} (Or.inr (Or.inl rfl)); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {3, 0, 5} (Or.inr (Or.inr rfl)); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {1, 3, 4} (Or.inr (Or.inl rfl)); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {0, 1, 2} (Or.inl rfl); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {0, 1, 2} (Or.inl rfl); simp_all
    · obtain ⟨y, hy1, hy2⟩ := hvc {0, 1, 2} (Or.inl rfl); simp_all
  have hpair : ∀ x : Fin 6, ∃ y : Fin 6,
      witnessCycleThreeThreeUniform.IsTransversalCoalition ({x} : Set (Fin 6))
        ({y} : Set (Fin 6)) := by
    have hcov_pair : ∀ a b : Fin 6,
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨
        (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1) →
        witnessCycleThreeThreeUniform.IsVertexCover (({a} : Set (Fin 6)) ∪ {b}) := by
      intro a b h e he
      rcases he with rfl | rfl | rfl
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, by simp, by simp⟩
        · exact ⟨1, by simp, by simp⟩
        · exact ⟨0, by simp, by simp⟩
        · exact ⟨2, by simp, by simp⟩
        · exact ⟨0, by simp, by simp⟩
        · exact ⟨1, by simp, by simp⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1, by simp, by simp⟩
        · exact ⟨1, by simp, by simp⟩
        · exact ⟨3, by simp, by simp⟩
        · exact ⟨3, by simp, by simp⟩
        · exact ⟨4, by simp, by simp⟩
        · exact ⟨1, by simp, by simp⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, by simp, by simp⟩
        · exact ⟨3, by simp, by simp⟩
        · exact ⟨3, by simp, by simp⟩
        · exact ⟨3, by simp, by simp⟩
        · exact ⟨0, by simp, by simp⟩
        · exact ⟨5, by simp, by simp⟩
    intro x
    fin_cases x
    · refine ⟨1, ?_⟩
      rw [isTransversalCoalition_iff]
      exact ⟨by simp, hnot_vc 0, hnot_vc 1, hcov_pair 0 1 (Or.inl ⟨rfl, rfl⟩)⟩
    · refine ⟨3, ?_⟩
      rw [isTransversalCoalition_iff]
      exact ⟨by simp, hnot_vc 1, hnot_vc 3, hcov_pair 1 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · refine ⟨3, ?_⟩
      rw [isTransversalCoalition_iff]
      exact ⟨by simp, hnot_vc 2, hnot_vc 3,
        hcov_pair 2 3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · refine ⟨0, ?_⟩
      rw [isTransversalCoalition_iff]
      exact ⟨by simp, hnot_vc 3, hnot_vc 0,
        hcov_pair 3 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · refine ⟨0, ?_⟩
      rw [isTransversalCoalition_iff]
      exact ⟨by simp, hnot_vc 4, hnot_vc 0,
        hcov_pair 4 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
    · refine ⟨1, ?_⟩
      rw [isTransversalCoalition_iff]
      exact ⟨by simp, hnot_vc 5, hnot_vc 1,
        hcov_pair 5 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩
  have hbot : witnessCycleThreeThreeUniform.IsTransversalCoalitionPartition
      (⊥ : Finpartition (Finset.univ : Finset (Fin 6))) := by
    rw [isTransversalCoalitionPartition_iff]
    refine ⟨Finset.coe_univ, fun A hA _ ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
    · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      obtain ⟨y, hy⟩ := hpair x
      exact ⟨{y}, Finpartition.mem_bot_iff.mpr ⟨y, Finset.mem_univ _, rfl⟩, by simpa using hy⟩
  simpa [Finpartition.card_bot] using card_le_transversalCoalitionNumber hbot

end Witness

end Hypergraph
