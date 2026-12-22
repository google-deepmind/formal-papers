module

public import PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Structural Decomposition Lemmas for Local Adjacency Resolving Sets

This module provides reusable graph-decomposition infrastructure for constructing small local
adjacency resolving sets in `K₄`-free and related graphs:

1. **Three-element induced triangle components (`SimpleGraph.IsTriComp`)**: `3`-element cliques
   disjoint from a separator `U` that are closed under adjacency outside `U`, together with their
   characterization as `3`-clique connected components of `G - U`
   (`SimpleGraph.isTriComp_of_component`) and external-edge existence upon vertex insertion
   (`SimpleGraph.exists_edge_of_isTriComp_insert`).
2. **Component gluing (`SimpleGraph.component_gluing`)**: an inductive gluing lemma combining a
   partial local adjacency resolving set `SU ⊆ U` with optimal local adjacency resolving sets on
   each connected component of `G - U` whenever every `K₃`-component of `G - U` has a neighbor in
   `SU` and the surplus budget `2 * |SU| - |U|` does not exceed the number of odd-order components
   of `G - U`.
3. **Triangle-component elimination (`SimpleGraph.exists_localAdjGen_of_badTri_with_unique_nbr`,
   `SimpleGraph.exists_localAdjGen_of_diamond_badTri_case1`)**: reductions eliminating isolated
   triangle components of `G - U` adjacent to a `4`-vertex configuration via `P₃` and diamond-free
   neighborhood arguments.

## Main declarations

* `SimpleGraph.IsTriComp`, `SimpleGraph.isTriComp_of_component`,
  `SimpleGraph.exists_edge_of_isTriComp_insert`.
* `SimpleGraph.component_gluing`.
* `SimpleGraph.exists_localAdjGen_of_badTri_with_unique_nbr`,
  `SimpleGraph.exists_localAdjGen_of_diamond_badTri_case1`.
* `SimpleGraph.not_adj_three_of_cliqueFree_four`,
  `SimpleGraph.exists_adj_of_connected_of_nonempty`.

## References

* Ali Ghalavand, Sandi Klavžar, Xueliang Li, *Intertwining local (adjacency) metric dimension
  with the clique number of a graph*, arXiv:2507.13777 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section Lemmas

/-- A `3`-element vertex subset `T` disjoint from `U` forming a triangle that is closed under
adjacency outside `U` (i.e., a `K₃` connected component of `G - U`). -/
@[ext] structure IsTriComp {V : Type*} (G : SimpleGraph V) (U T : Finset V) : Prop where
  /-- `T` has cardinality `3`. -/
  card_eq : T.card = 3
  /-- `T` is disjoint from `U`. -/
  disjoint : ∀ x ∈ T, x ∉ U
  /-- `T` induces a triangle in `G`. -/
  isClique : G.IsClique (T : Set V)
  /-- Every neighbor of `T` outside `U` belongs to `T`. -/
  closed : ∀ x ∈ T, ∀ y ∉ U, G.Adj x y → y ∈ T

/-- In a `K₄`-free graph, no vertex is simultaneously adjacent to all three vertices of a
triangle. -/
theorem not_adj_three_of_cliqueFree_four {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 4)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (w : V) :
    ¬ (G.Adj w a ∧ G.Adj w b ∧ G.Adj w c) := by
  classical
  rintro ⟨hwa, hwb, hwc⟩
  have h4 : G.IsNClique 4 ({w, a, b, c} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hwa
      · exact hwb
      · exact hwc
      · exact hwa.symm
      · exact (hxy rfl).elim
      · exact hab
      · exact hac
      · exact hwb.symm
      · exact hab.symm
      · exact (hxy rfl).elim
      · exact hbc
      · exact hwc.symm
      · exact hac.symm
      · exact hbc.symm
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp [hwa.ne, hwb.ne, hwc.ne]),
        Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
        Finset.card_insert_of_notMem (by simp [hbc.ne]), Finset.card_singleton]
  exact hcf _ h4

private lemma eq_triple_of_card_eq_three {V : Type*} [DecidableEq V] {s : Finset V}
    (hs : s.card = 3) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : s = {a, b, c} := by
  refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton, hs]

/-- In a connected graph, any nonempty proper finset `A` (`b₀ ∉ A`) has an edge leaving `A`. -/
theorem exists_adj_of_connected_of_nonempty {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) {A : Finset V} (hA : A.Nonempty) {b₀ : V} (hb₀ : b₀ ∉ A) :
    ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨p⟩ := hconn a₀ b₀
  have hwalk : ∀ {x y : V}, G.Walk x y → x ∈ A → y ∉ A → ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
    intro x y q
    induction q with
    | nil => exact fun hx hy ↦ (hy hx).elim
    | @cons x z y hadj _ ih =>
      intro hx hy
      by_cases hz : z ∈ A
      · exact ih hz hy
      · exact ⟨x, hx, z, hz, hadj⟩
  exact hwalk p ha₀ hb₀

private lemma exists_distinct_adj_of_isClique_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 3) (hcl : G.IsClique (Set.univ : Set V)) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hlt : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair hab, Finset.card_univ, hcard]
    omega
  obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hac : a ≠ c := fun h ↦ hc.2 (by simp [h])
  have hbc : b ≠ c := fun h ↦ hc.2 (by simp [h])
  exact ⟨a, b, c, hab, hac, hbc, hcl (Set.mem_univ a) (Set.mem_univ b) hab,
    hcl (Set.mem_univ a) (Set.mem_univ c) hac, hcl (Set.mem_univ b) (Set.mem_univ c) hbc⟩

private lemma exists_pair_not_adj_of_not_isClique {V : Type*} {G : SimpleGraph V}
    (hncl : ¬ G.IsClique (Set.univ : Set V)) :
    ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
  by_contra hnot
  push Not at hnot
  exact hncl fun x _ y _ hxy ↦ hnot x y hxy

private lemma card_subtype_compl_finset {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    Fintype.card V = U.card + Fintype.card {v : V // v ∉ U} := by
  have h := Fintype.card_congr (Equiv.sumCompl (· ∈ U)).symm
  simp only [Fintype.card_sum, Fintype.card_coe] at h
  exact h

private lemma card_eq_sum_connectedComponent {V : Type*} [Fintype V] (H : SimpleGraph V) :
    Fintype.card V = ∑ c : H.ConnectedComponent, Nat.card c := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv H.connectedComponentMk).symm
  rw [Fintype.card_sigma] at h
  exact h.trans (Finset.sum_congr rfl fun c _ ↦ (@Nat.card_eq_fintype_card c _).symm)

private lemma sum_two_mul_le_of_odd_le {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, 2 * f i ≤ g i)
    (hodd : ∀ i ∈ s, g i % 2 = 1 → 2 * f i + 1 ≤ g i) :
    (∀ k : ℕ, (s.filter fun i ↦ g i % 2 = 1).card ≥ k →
      2 * (∑ i ∈ s, f i) + k ≤ ∑ i ∈ s, g i) := by
  classical
  intro k hk
  have hsplit : ∑ i ∈ s, g i =
      (∑ i ∈ s.filter fun i ↦ g i % 2 = 1, g i) +
        (∑ i ∈ s.filter fun i ↦ ¬ (g i % 2 = 1), g i) :=
    (Finset.sum_filter_add_sum_filter_not s (fun i ↦ g i % 2 = 1) g).symm
  have hsplit_f : ∑ i ∈ s, f i =
      (∑ i ∈ s.filter fun i ↦ g i % 2 = 1, f i) +
        (∑ i ∈ s.filter fun i ↦ ¬ (g i % 2 = 1), f i) :=
    (Finset.sum_filter_add_sum_filter_not s (fun i ↦ g i % 2 = 1) f).symm
  have h1 : ∑ i ∈ s.filter (fun i ↦ g i % 2 = 1), (2 * f i + 1) ≤
      ∑ i ∈ s.filter (fun i ↦ g i % 2 = 1), g i :=
    Finset.sum_le_sum fun i hi ↦
      hodd i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have h2 : ∑ i ∈ s.filter (fun i ↦ ¬ (g i % 2 = 1)), (2 * f i) ≤
      ∑ i ∈ s.filter (fun i ↦ ¬ (g i % 2 = 1)), g i :=
    Finset.sum_le_sum fun i hi ↦ hle i (Finset.mem_filter.mp hi).1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
  rw [← Finset.mul_sum] at h1 h2
  rw [hsplit, hsplit_f]
  omega

private lemma eq_or_eq_of_notMem_erase_erase {V : Type*} [Fintype V] [DecidableEq V]
    {p q x : V} (hx : x ∉ (Finset.univ.erase p).erase q) : x = p ∨ x = q := by
  by_contra hnot
  push Not at hnot
  exact hx (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ x⟩⟩)

/-- Inductive component-gluing lemma for constructing small local adjacency resolving sets in
`K₄`-free graphs from a partial separator `SU ⊆ U`. -/
theorem component_gluing.{u} {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hcf : G.CliqueFree 4)
    (ih : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.Connected → 4 ≤ Fintype.card W → H.CliqueFree 4 →
      ∃ S : Finset W, H.IsLocalAdjMetricGenerator (S : Set W) ∧ 2 * S.card ≤ Fintype.card W)
    (U SU : Finset V) (hU : U.Nonempty)
    (h_int : ∀ u ∈ U, u ∉ SU → ∀ v ∈ U, v ∉ SU → G.Adj u v →
      ∃ w ∈ SU, (G.Adj w u ↔ ¬ G.Adj w v))
    (h_cross : ∀ u ∈ U, u ∉ SU → ∀ v ∉ U, G.Adj u v →
      ∃ w ∈ SU, (G.Adj w u ↔ ¬ G.Adj w v))
    (h_tri : ∀ c : (G.induce {v : V | v ∉ U}).ConnectedComponent,
      Nat.card c = 3 → c.toSimpleGraph.IsClique Set.univ →
      ∃ w ∈ SU, ∃ x : c, G.Adj w x.val.val)
    (h_budget : 2 * SU.card - U.card ≤
      Nat.card {c : (G.induce {v : V | v ∉ U}).ConnectedComponent // Nat.card c % 2 = 1}) :
    ∃ S : Finset V,
      SU ⊆ S ∧ G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
  classical
  let V' := {v : V // v ∉ U}
  let H : SimpleGraph V' := G.induce {v : V | v ∉ U}
  have hcomp_prop : ∀ c : H.ConnectedComponent,
      ∃ Sc : Finset c, 2 * Sc.card ≤ Fintype.card c ∧
        (Fintype.card c % 2 = 1 → 2 * Sc.card + 1 ≤ Fintype.card c) ∧
        (∀ x y : c, x ∉ Sc → y ∉ Sc → c.toSimpleGraph.Adj x y →
          (∃ w ∈ Sc, (c.toSimpleGraph.Adj w x ↔ ¬ c.toSimpleGraph.Adj w y)) ∨
          (∃ w ∈ SU, (G.Adj w x.val.val ↔ ¬ G.Adj w y.val.val))) := by
    intro c
    by_cases h1 : Fintype.card c = 1
    · refine ⟨∅, by simp, fun _ ↦ by simp [h1], fun x y _ _ hxy ↦ ?_⟩
      have : Subsingleton c := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact (hxy.ne (Subsingleton.elim x y)).elim
    · by_cases h2 : Fintype.card c = 2
      · obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
        let x₁ : c := ⟨x₀, hx₀⟩
        refine ⟨{x₁}, by simp [h2], fun hodd ↦ by simp [h2] at hodd, fun x y hx hy hxy ↦ ?_⟩
        have hle1 : (Finset.univ.erase x₁).card ≤ 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, h2]
        exact (hxy.ne (Finset.card_le_one.mp hle1 x
          (Finset.mem_erase.mpr ⟨by simpa using hx, Finset.mem_univ x⟩) y
          (Finset.mem_erase.mpr ⟨by simpa using hy, Finset.mem_univ y⟩))).elim
      · by_cases h3 : Fintype.card c = 3
        · by_cases hcl : c.toSimpleGraph.IsClique Set.univ
          · obtain ⟨a, b, d, hab, had, hbd, adj_ab, adj_ad, adj_bd⟩ :=
              exists_distinct_adj_of_isClique_three h3 hcl
            obtain ⟨w, hwSU, x₀, hwx₀⟩ := h_tri c (Nat.card_eq_fintype_card.trans h3) hcl
            have hnot_all := not_adj_three_of_cliqueFree_four hcf
              (show G.Adj a.val.val b.val.val from adj_ab)
              (show G.Adj a.val.val d.val.val from adj_ad)
              (show G.Adj b.val.val d.val.val from adj_bd) w
            have huniv3 : (Finset.univ : Finset c) = {a, b, d} :=
              eq_triple_of_card_eq_three (by rw [Finset.card_univ, h3]) hab had hbd
                (Finset.mem_univ a) (Finset.mem_univ b) (Finset.mem_univ d)
            have hmem_x₀ : x₀ = a ∨ x₀ = b ∨ x₀ = d := by
              have hux₀ := Finset.mem_univ x₀
              rw [huniv3] at hux₀
              simpa using hux₀
            have hex_pair : ∃ p q : c, p ≠ q ∧ G.Adj w p.val.val ∧ ¬ G.Adj w q.val.val := by
              rcases hmem_x₀ with hxa | hxb | hxd
              · rw [hxa] at hwx₀
                by_cases hwb : G.Adj w b.val.val
                · exact ⟨a, d, had, hwx₀, fun hwd ↦ hnot_all ⟨hwx₀, hwb, hwd⟩⟩
                · exact ⟨a, b, hab, hwx₀, hwb⟩
              · rw [hxb] at hwx₀
                by_cases hwa : G.Adj w a.val.val
                · exact ⟨b, d, hbd, hwx₀, fun hwd ↦ hnot_all ⟨hwa, hwx₀, hwd⟩⟩
                · exact ⟨b, a, hab.symm, hwx₀, hwa⟩
              · rw [hxd] at hwx₀
                by_cases hwa : G.Adj w a.val.val
                · exact ⟨d, b, hbd.symm, hwx₀, fun hwb ↦ hnot_all ⟨hwa, hwb, hwx₀⟩⟩
                · exact ⟨d, a, had.symm, hwx₀, hwa⟩
            obtain ⟨p, q, hpq, hwp, hwq⟩ := hex_pair
            let Sc : Finset c := (Finset.univ.erase p).erase q
            have hSc_card : Sc.card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
                Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, h3]
            refine ⟨Sc, by omega, fun _ ↦ by omega, fun x y hx hy hxy ↦ Or.inr ?_⟩
            rcases eq_or_eq_of_notMem_erase_erase hx with rfl | rfl <;>
              rcases eq_or_eq_of_notMem_erase_erase hy with rfl | rfl
            · exact (hxy.ne rfl).elim
            · exact ⟨w, hwSU, iff_of_true hwp hwq⟩
            · exact ⟨w, hwSU, iff_of_false hwq (not_not.mpr hwp)⟩
            · exact (hxy.ne rfl).elim
          · obtain ⟨p, q, hpq, hnpq⟩ := exists_pair_not_adj_of_not_isClique hcl
            let Sc : Finset c := (Finset.univ.erase p).erase q
            have hSc_card : Sc.card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
                Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, h3]
            refine ⟨Sc, by omega, fun _ ↦ by omega, fun x y hx hy hxy ↦ ?_⟩
            rcases eq_or_eq_of_notMem_erase_erase hx with rfl | rfl <;>
              rcases eq_or_eq_of_notMem_erase_erase hy with rfl | rfl
            · exact (hxy.ne rfl).elim
            · exact (hnpq hxy).elim
            · exact (hnpq hxy.symm).elim
            · exact (hxy.ne rfl).elim
        · have hc_pos : 0 < Fintype.card c := Fintype.card_pos_iff.mpr ⟨⟨c.out, c.out_eq⟩⟩
          have hc4 : 4 ≤ Fintype.card c := by omega
          have hlt_V : Fintype.card c < Fintype.card V := by
            have h1' := card_subtype_compl_finset U
            rw [card_eq_sum_connectedComponent H] at h1'
            have hle_sum : Nat.card c ≤ ∑ d : H.ConnectedComponent, Nat.card d :=
              Finset.single_le_sum (f := fun d : H.ConnectedComponent ↦ Nat.card d)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
            rw [Nat.card_eq_fintype_card] at hle_sum
            have hU_pos : 0 < U.card := hU.card_pos
            omega
          have hcf_c : c.toSimpleGraph.CliqueFree 4 :=
            hcf.comap ⟨⟨⟨fun z ↦ z.val.val, fun h ↦ h⟩, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩⟩
          obtain ⟨Sc, hSc_gen, hSc_card⟩ :=
            ih c.toSimpleGraph hlt_V c.connected_toSimpleGraph hc4 hcf_c
          refine ⟨Sc, hSc_card, fun hodd ↦ by omega, fun x y hx hy hxy ↦ ?_⟩
          exact Or.inl (hSc_gen hx hy hxy)
  choose Sc hSc_card hSc_odd hSc_gen using hcomp_prop
  let liftComp : ∀ c : H.ConnectedComponent, c ↪ V :=
    fun c ↦ ⟨fun x ↦ x.val.val, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
  let S : Finset V :=
    SU ∪ Finset.univ.biUnion fun c : H.ConnectedComponent ↦ (Sc c).map (liftComp c)
  refine ⟨S, Finset.subset_union_left, ?_, ?_⟩
  · intro u v hu hv huv
    have huS : u ∉ SU := fun h ↦ hu (Finset.mem_union_left _ h)
    have hvS : v ∉ SU := fun h ↦ hv (Finset.mem_union_left _ h)
    by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
    · obtain ⟨w, hw, hdiff⟩ := h_int u huU huS v hvU hvS huv
      exact ⟨w, Finset.mem_union_left _ hw, hdiff⟩
    · obtain ⟨w, hw, hdiff⟩ := h_cross u huU huS v hvU huv
      exact ⟨w, Finset.mem_union_left _ hw, hdiff⟩
    · obtain ⟨w, hw, hdiff⟩ := h_cross v hvU hvS u huU huv.symm
      exact ⟨w, Finset.mem_union_left _ hw, by tauto⟩
    · let u' : V' := ⟨u, huU⟩
      let v' : V' := ⟨v, hvU⟩
      have huv' : H.Adj u' v' := huv
      let c := H.connectedComponentMk u'
      have hcv' : H.connectedComponentMk v' = c := (ConnectedComponent.sound huv'.reachable).symm
      let u'' : c := ⟨u', rfl⟩
      let v'' : c := ⟨v', hcv'⟩
      have hu'' : u'' ∉ Sc c := fun h ↦ hu (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_map.mpr ⟨u'', h, rfl⟩⟩))
      have hv'' : v'' ∉ Sc c := fun h ↦ hv (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_map.mpr ⟨v'', h, rfl⟩⟩))
      rcases hSc_gen c u'' v'' hu'' hv'' huv' with ⟨w, hw, hdiff⟩ | ⟨w, hw, hdiff⟩
      · exact ⟨w.val.val, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩), hdiff⟩
      · exact ⟨w, Finset.mem_union_left _ hw, hdiff⟩
  · have hS_le : S.card ≤ SU.card + ∑ c : H.ConnectedComponent, (Sc c).card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (Finset.card_biUnion_le).trans ?_
      exact Finset.sum_le_sum fun c _ ↦ (Finset.card_map (liftComp c)).le
    have hV_eq : Fintype.card V = U.card + ∑ c : H.ConnectedComponent, Fintype.card c := by
      rw [card_subtype_compl_finset U, card_eq_sum_connectedComponent H]
      exact congrArg (U.card + ·) (Finset.sum_congr rfl fun c _ ↦ Nat.card_eq_fintype_card)
    by_cases h0 : 2 * SU.card ≤ U.card
    · have hsum_le : 2 * ∑ c : H.ConnectedComponent, (Sc c).card ≤
          ∑ c : H.ConnectedComponent, Fintype.card c := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun c _ ↦ hSc_card c
      omega
    · have hk_ge : 2 * SU.card - U.card ≤
          Nat.card {c : H.ConnectedComponent // Nat.card c % 2 = 1} := h_budget
      have hcard_filt :
          (Finset.univ.filter fun c : H.ConnectedComponent ↦ Fintype.card c % 2 = 1).card ≥
            2 * SU.card - U.card := by
        have heq : ∀ c : H.ConnectedComponent, (Nat.card c % 2 = 1) ↔ (Fintype.card c % 2 = 1) :=
          fun c ↦ by rw [@Nat.card_eq_fintype_card c _]
        have hcongr := Fintype.card_congr (Equiv.subtypeEquivRight heq)
        rw [← Fintype.card_subtype]
        rw [@Nat.card_eq_fintype_card {c : H.ConnectedComponent // Nat.card c % 2 = 1} _] at hk_ge
        omega
      have hsum_odd := sum_two_mul_le_of_odd_le Finset.univ (fun c ↦ (Sc c).card)
        (fun c ↦ Fintype.card c) (fun c _ ↦ hSc_card c) (fun c _ ↦ hSc_odd c)
        (2 * SU.card - U.card) hcard_filt
      omega

/-- Lifting a `3`-clique connected component of `G - U` to `IsTriComp G U T` together with the
equivalence of adjacency to `SU`. -/
theorem isTriComp_of_component {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V)
    (c : (G.induce {v : V | v ∉ U}).ConnectedComponent) [Fintype c]
    (hcard : Nat.card c = 3) (hcl : c.toSimpleGraph.IsClique Set.univ) :
    let T : Finset V := Finset.univ.image (fun z : c ↦ z.val.val)
    IsTriComp G U T ∧ ∀ SU : Finset V,
      ((∃ w ∈ SU, ∃ x ∈ T, G.Adj w x) ↔ (∃ w ∈ SU, ∃ x : c, G.Adj w x.val.val)) := by
  intro T
  have hinj : Function.Injective (fun z : c ↦ z.val.val) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hTcard : T.card = 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  refine ⟨⟨hTcard, ?_, ?_, ?_⟩, fun SU ↦ ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨z, _, rfl⟩ := hx
    exact z.val.property
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨zx, _, rfl⟩ := hx
    obtain ⟨zy, _, rfl⟩ := hy
    exact hcl (Set.mem_univ zx) (Set.mem_univ zy) (fun h ↦ hxy (congrArg (fun z : c ↦ z.val.val) h))
  · intro x hx y hyU hxy
    rw [Finset.mem_image] at hx
    obtain ⟨zx, _, rfl⟩ := hx
    have hadjH : (G.induce {v : V | v ∉ U}).Adj zx.val ⟨y, hyU⟩ := hxy
    have hcomp : (G.induce {v : V | v ∉ U}).connectedComponentMk ⟨y, hyU⟩ = c :=
      (ConnectedComponent.sound hadjH.reachable).symm.trans zx.property
    exact Finset.mem_image.mpr ⟨⟨⟨y, hyU⟩, hcomp⟩, Finset.mem_univ _, rfl⟩
  · constructor
    · rintro ⟨w, hw, x, hx, hwx⟩
      rw [Finset.mem_image] at hx
      obtain ⟨zx, _, rfl⟩ := hx
      exact ⟨w, hw, zx, hwx⟩
    · rintro ⟨w, hw, zx, hwx⟩
      exact ⟨w, hw, zx.val.val, Finset.mem_image.mpr ⟨zx, Finset.mem_univ _, rfl⟩, hwx⟩

/-- In a connected graph, any `K₃`-component `T'` of `G - (insert u T₀)` where `T₀` is a
`K₃`-component of `G - W` has a neighbor of `u` provided every vertex of `(W \ {u}) ∩ T'` is
adjacent to `u`. -/
theorem exists_edge_of_isTriComp_insert {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) {W T₀ T' : Finset V} {u : V}
    (hT₀ : IsTriComp G W T₀) (hT' : IsTriComp G (insert u T₀) T')
    (h1 : ∀ y ∈ W, y ≠ u → y ∈ T' → G.Adj u y) :
    ∃ x ∈ T', G.Adj u x := by
  by_cases hex : ∃ y ∈ W, y ≠ u ∧ y ∈ T'
  · obtain ⟨y, hyW, hyu, hyT'⟩ := hex
    exact ⟨y, hyT', h1 y hyW hyu hyT'⟩
  · push Not at hex
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by have h3 := hT'.card_eq; omega : 0 < T'.card)
    have huT' : u ∉ T' := fun hu ↦ hT'.disjoint u hu (Finset.mem_insert_self u T₀)
    obtain ⟨x, hxT', z, hzT', hxz⟩ := exists_adj_of_connected_of_nonempty G hconn ⟨x₀, hx₀⟩ huT'
    have hz_ins : z ∈ insert u T₀ := by
      by_contra hz_not
      exact hzT' (hT'.closed x hxT' z hz_not hxz)
    rcases Finset.mem_insert.mp hz_ins with rfl | hzT₀
    · exact ⟨x, hxT', hxz.symm⟩
    · have hxu : x ≠ u := fun h ↦ hT'.disjoint x hxT' (h ▸ Finset.mem_insert_self u T₀)
      have hxW : x ∉ W := fun hxW' ↦ hex x hxW' hxu hxT'
      exact (hT'.disjoint x hxT'
        (Finset.mem_insert_of_mem (hT₀.closed z hzT₀ x hxW hxz.symm))).elim

/-- Elimination of a `4`-vertex configuration `{v, x₁, x₂, x₃}` where `{x₁, x₂, x₃}` is a triangle,
`v` is adjacent to `x₁` and not `x₃`, and `x₂` absorbs all external edges from `{x₁, x₃}`. -/
theorem exists_localAdjGen_of_badTri_with_unique_nbr.{u} {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (hcf : G.CliqueFree 4)
    (ih : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.Connected → 4 ≤ Fintype.card W → H.CliqueFree 4 →
      ∃ S : Finset W, H.IsLocalAdjMetricGenerator (S : Set W) ∧ 2 * S.card ≤ Fintype.card W)
    {x₁ x₂ x₃ v : V} (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃)
    (hvx₁ : v ≠ x₁) (hvx₂ : v ≠ x₂) (hvx₃ : v ≠ x₃)
    (hx₁₂_adj : G.Adj x₁ x₂) (hx₂₃_adj : G.Adj x₂ x₃)
    (hvx₁_adj : G.Adj v x₁) (hvx₃_not : ¬ G.Adj v x₃)
    (h_ext : ∀ w : V, w ∉ ({v, x₁, x₂, x₃} : Finset V) → (G.Adj w x₁ ∨ G.Adj w x₃) → ¬ G.Adj w x₂)
    (h_tri : ∀ T' : Finset V, IsTriComp G ({v, x₁, x₂, x₃} : Finset V) T' →
      ∃ w ∈ ({v, x₂} : Finset V), ∃ x ∈ T', G.Adj w x) :
    ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
  let U : Finset V := {v, x₁, x₂, x₃}
  let SU : Finset V := {v, x₂}
  have hUcard : U.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hvx₁, hvx₂, hvx₃]),
      Finset.card_insert_of_notMem (by simp [hx₁₂, hx₁₃]),
      Finset.card_insert_of_notMem (by simp [hx₂₃]), Finset.card_singleton]
  have hSUcard : SU.card = 2 := Finset.card_pair hvx₂
  obtain ⟨S, _, hgen, hle⟩ := component_gluing G hcf ih U SU ⟨v, Finset.mem_insert_self v _⟩
    (fun a haU haSU b hbU hbSU hab ↦ by
      have ha' : a = x₁ ∨ a = x₃ := by
        simp only [U, SU, Finset.mem_insert, Finset.mem_singleton] at haU haSU
        tauto
      have hb' : b = x₁ ∨ b = x₃ := by
        simp only [U, SU, Finset.mem_insert, Finset.mem_singleton] at hbU hbSU
        tauto
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact (hab.ne rfl).elim
      · exact ⟨v, Finset.mem_insert_self v _, iff_of_true hvx₁_adj hvx₃_not⟩
      · exact ⟨v, Finset.mem_insert_self v _, iff_of_false hvx₃_not (not_not.mpr hvx₁_adj)⟩
      · exact (hab.ne rfl).elim)
    (fun a haU haSU w hwU haw ↦ by
      have ha' : a = x₁ ∨ a = x₃ := by
        simp only [U, SU, Finset.mem_insert, Finset.mem_singleton] at haU haSU
        tauto
      rcases ha' with rfl | rfl
      · exact ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂),
          iff_of_true hx₁₂_adj.symm fun h ↦ h_ext w hwU (Or.inl haw.symm) h.symm⟩
      · exact ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂),
          iff_of_true hx₂₃_adj fun h ↦ h_ext w hwU (Or.inr haw.symm) h.symm⟩)
    (fun c hc hcl ↦ by
      have : Fintype c := Fintype.ofFinite c
      obtain ⟨hT', hiff⟩ := isTriComp_of_component G U c hc hcl
      exact (hiff SU).mp (h_tri _ hT'))
    (by omega)
  exact ⟨S, hgen, hle⟩

/-- Reduction for a `4`-vertex configuration `{a, b, c, d}` adjacent to a triangle component
`T₀` of `G - {a, b, c, d}` where neither `a` nor `b` has neighbors in `T₀` and each of `c, d`
has at most one neighbor in `T₀`. -/
theorem exists_localAdjGen_of_diamond_badTri_case1.{u} {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (hconn : G.Connected) (hcf : G.CliqueFree 4)
    (ih : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.Connected → 4 ≤ Fintype.card W → H.CliqueFree 4 →
      ∃ S : Finset W, H.IsLocalAdjMetricGenerator (S : Set W) ∧ 2 * S.card ≤ Fintype.card W)
    {a b c d : V} (hcd : c ≠ d) (hab_adj : G.Adj a b) (hac_adj : G.Adj a c)
    (had_adj : G.Adj a d) {T₀ : Finset V} (hT₀ : IsTriComp G {a, b, c, d} T₀)
    (hno_ab : ∀ x ∈ T₀, ¬ G.Adj a x ∧ ¬ G.Adj b x)
    (hc_le1 : ¬ ∃ x y : V, x ≠ y ∧ x ∈ T₀ ∧ y ∈ T₀ ∧ G.Adj c x ∧ G.Adj c y)
    (hd_le1 : ¬ ∃ x y : V, x ≠ y ∧ x ∈ T₀ ∧ y ∈ T₀ ∧ G.Adj d x ∧ G.Adj d y) :
    ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
  obtain ⟨x₁, x₂, x₃, hx₁₂, hx₁₃, hx₂₃, hT₀_eq⟩ :=
    Finset.card_eq_three.mp hT₀.card_eq
  have hx₁T₀ : x₁ ∈ T₀ := hT₀_eq ▸ Finset.mem_insert_self x₁ _
  have hx₂T₀ : x₂ ∈ T₀ := hT₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self x₂ _)
  have hx₃T₀ : x₃ ∈ T₀ :=
    hT₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₃))
  have solve_for : ∀ (u w : V), u ≠ w → G.Adj a u → G.Adj a w →
      IsTriComp G {a, b, u, w} T₀ → (∃ x ∈ T₀, G.Adj u x) →
      (¬ ∃ x y : V, x ≠ y ∧ x ∈ T₀ ∧ y ∈ T₀ ∧ G.Adj u x ∧ G.Adj u y) →
      (¬ ∃ x y : V, x ≠ y ∧ x ∈ T₀ ∧ y ∈ T₀ ∧ G.Adj w x ∧ G.Adj w y) →
      ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
    intro u w huw hau haw hT₀uw ⟨x, hxT₀, hux⟩ hu_le1 hw_le1
    have run_perm : ∀ (p₁ p₂ p₃ : V), p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
        p₁ ∈ T₀ → p₂ ∈ T₀ → p₃ ∈ T₀ → G.Adj u p₁ → ¬ G.Adj w p₂ →
        ∃ S : Finset V,
          G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
      intro p₁ p₂ p₃ hp₁₂ hp₁₃ hp₂₃ hp₁T₀ hp₂T₀ hp₃T₀ hup₁ hwp₂
      have hup₂ : ¬ G.Adj u p₂ := fun h ↦ hu_le1 ⟨p₁, p₂, hp₁₂, hp₁T₀, hp₂T₀, hup₁, h⟩
      have hup₃ : ¬ G.Adj u p₃ := fun h ↦ hu_le1 ⟨p₁, p₃, hp₁₃, hp₁T₀, hp₃T₀, hup₁, h⟩
      have hup₁_ne : u ≠ p₁ := hup₁.ne
      have hup₂_ne : u ≠ p₂ := fun h ↦ hT₀uw.disjoint p₂ hp₂T₀ (by simp [h])
      have hup₃_ne : u ≠ p₃ := fun h ↦ hT₀uw.disjoint p₃ hp₃T₀ (by simp [h])
      have hT₀_perm : T₀ = {p₁, p₂, p₃} :=
        eq_triple_of_card_eq_three hT₀.card_eq hp₁₂ hp₁₃ hp₂₃ hp₁T₀ hp₂T₀ hp₃T₀
      refine exists_localAdjGen_of_badTri_with_unique_nbr G hcf ih hp₁₂ hp₁₃ hp₂₃
        hup₁_ne hup₂_ne hup₃_ne (hT₀.isClique hp₁T₀ hp₂T₀ hp₁₂) (hT₀.isClique hp₂T₀ hp₃T₀ hp₂₃)
        hup₁ hup₃ (fun y hy hy13 ↦ ?_) (fun T' hT' ↦ ?_)
      · by_cases hyT₀ : y ∈ T₀
        · rw [hT₀_perm] at hyT₀
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyT₀
          rcases hyT₀ with rfl | rfl | rfl <;> simp at hy
        · have hyU : y ∈ ({a, b, u, w} : Finset V) := by
            by_contra hyU'
            rcases hy13 with hyp₁ | hyp₃
            · exact hyT₀ (hT₀uw.closed p₁ hp₁T₀ y hyU' hyp₁.symm)
            · exact hyT₀ (hT₀uw.closed p₃ hp₃T₀ y hyU' hyp₃.symm)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyU
          rcases hyU with hya | hyb | hyu | hyw
          · rw [hya]
            exact (hno_ab p₂ hp₂T₀).1
          · rw [hyb]
            exact (hno_ab p₂ hp₂T₀).2
          · exact absurd hyu (fun h ↦ hy (by simp [h]))
          · rw [hyw]
            exact hwp₂
      · have hT'_ins : IsTriComp G (insert u T₀) T' := hT₀_perm ▸ hT'
        have ha_not : a ∉ insert u T₀ := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hau.ne, fun h ↦ hT₀.disjoint a h (by simp)⟩
        by_cases hwT' : w ∈ T'
        · exact ⟨u, Finset.mem_insert_self u _, a,
            hT'_ins.closed w hwT' a ha_not haw.symm, hau.symm⟩
        · by_cases hbT' : b ∈ T'
          · exact ⟨u, Finset.mem_insert_self u _, a,
              hT'_ins.closed b hbT' a ha_not hab_adj.symm, hau.symm⟩
          · obtain ⟨x', hx'T', hux'⟩ := exists_edge_of_isTriComp_insert G hconn hT₀uw hT'_ins
              (fun y hyW hyu hyT' ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hyW
                rcases hyW with rfl | rfl | rfl | rfl
                · exact hau.symm
                · exact (hbT' hyT').elim
                · exact (hyu rfl).elim
                · exact (hwT' hyT').elim)
            exact ⟨u, Finset.mem_insert_self u _, x', hx'T', hux'⟩
    have hx_mem : x = x₁ ∨ x = x₂ ∨ x = x₃ := by
      rw [hT₀_eq] at hxT₀
      simpa using hxT₀
    rcases hx_mem with hx1 | hx2 | hx3
    · rw [hx1] at hux
      by_cases hwx₂ : G.Adj w x₂
      · exact run_perm x₁ x₃ x₂ hx₁₃ hx₁₂ hx₂₃.symm hx₁T₀ hx₃T₀ hx₂T₀ hux
          fun hwx₃ ↦ hw_le1 ⟨x₂, x₃, hx₂₃, hx₂T₀, hx₃T₀, hwx₂, hwx₃⟩
      · exact run_perm x₁ x₂ x₃ hx₁₂ hx₁₃ hx₂₃ hx₁T₀ hx₂T₀ hx₃T₀ hux hwx₂
    · rw [hx2] at hux
      by_cases hwx₁ : G.Adj w x₁
      · exact run_perm x₂ x₃ x₁ hx₂₃ hx₁₂.symm hx₁₃.symm hx₂T₀ hx₃T₀ hx₁T₀ hux
          fun hwx₃ ↦ hw_le1 ⟨x₁, x₃, hx₁₃, hx₁T₀, hx₃T₀, hwx₁, hwx₃⟩
      · exact run_perm x₂ x₁ x₃ hx₁₂.symm hx₂₃ hx₁₃ hx₂T₀ hx₁T₀ hx₃T₀ hux hwx₁
    · rw [hx3] at hux
      by_cases hwx₁ : G.Adj w x₁
      · exact run_perm x₃ x₂ x₁ hx₂₃.symm hx₁₃.symm hx₁₂.symm hx₃T₀ hx₂T₀ hx₁T₀ hux
          fun hwx₂ ↦ hw_le1 ⟨x₁, x₂, hx₁₂, hx₁T₀, hx₂T₀, hwx₁, hwx₂⟩
      · exact run_perm x₃ x₁ x₂ hx₁₃.symm hx₂₃.symm hx₁₂ hx₃T₀ hx₁T₀ hx₂T₀ hux hwx₁
  have ha_not_T₀ : a ∉ T₀ := fun h ↦ hT₀.disjoint a h (by simp)
  obtain ⟨x, hxT₀, z, hzT₀, hxz⟩ :=
    exists_adj_of_connected_of_nonempty G hconn ⟨x₁, hx₁T₀⟩ ha_not_T₀
  have hzU : z ∈ ({a, b, c, d} : Finset V) := by
    by_contra hzU'
    exact hzT₀ (hT₀.closed x hxT₀ z hzU' hxz)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
  rcases hzU with hza | hzb | hzc | hzd
  · rw [hza] at hxz
    exact ((hno_ab x hxT₀).1 hxz.symm).elim
  · rw [hzb] at hxz
    exact ((hno_ab x hxT₀).2 hxz.symm).elim
  · rw [hzc] at hxz
    exact solve_for c d hcd hac_adj had_adj hT₀ ⟨x, hxT₀, hxz.symm⟩ hc_le1 hd_le1
  · rw [hzd] at hxz
    have hT₀dc : IsTriComp G {a, b, d, c} T₀ := by
      convert hT₀ using 2
      ext y
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact solve_for d c hcd.symm had_adj hac_adj hT₀dc ⟨x, hxT₀, hxz.symm⟩ hd_le1 hc_le1

end Lemmas

end SimpleGraph
