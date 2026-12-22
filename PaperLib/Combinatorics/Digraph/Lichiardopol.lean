module

public import PaperLib.Combinatorics.Digraph.Independence
public import PaperLib.Combinatorics.Digraph.RobustExpander

/-!
# Lichiardopol's Theorem on Directed Girth for Digraphs of Independence Number at Most Two

This module proves Lichiardopol's theorem (2013) under standard Lean axioms for finite directed
graphs `D` satisfying `D.indepNum ≤ 2` and positive minimum outdegree `1 ≤ d ≤ D.minOutDegree`:

1. **Structural decomposition under `4 ≤ D.egirth`**:
   for a vertex `v` minimizing outdegree (`D.outDegree v = D.minOutDegree`), the non-adjacent
   complement `C:= (insert v (D.outNeighborSet v ∪ D.inNeighborSet v))ᶜ` is nonempty, induces an
   acyclic transitive tournament, and its sink `v₁` sends all its out-neighbors into
   `D.inNeighborSet v`.
2. **Lichiardopol's `3d` and `4d` digirth bounds**:
    - `Digraph.IsOriented.egirth_le_three_of_indepNum_le_two` and
      `Digraph.egirth_le_three_of_indepNum_le_two`: if `Fintype.card V ≤ 3 * d`, then
      `D.egirth ≤ 3`.
    - `Digraph.IsOriented.egirth_le_four_of_indepNum_le_two` and
      `Digraph.egirth_le_four_of_indepNum_le_two`: if `Fintype.card V ≤ 4 * d`, then
      `D.egirth ≤ 4`.
    - Caccetta–Häggkvist degree-ratio corollaries
      `Digraph.hasDirectedCycleOfLengthLe_three_of_indepNum_le_two`,
      `Digraph.hasDirectedCycleOfLengthLe_four_of_indepNum_le_two`,
      `Digraph.caccettaHaggkvist_three_of_indepNum_le_two`, and
      `Digraph.caccettaHaggkvist_four_of_indepNum_le_two`.
3. **Non-vacuity and sharpness witnesses**:
   explicit calculations on the directed `4`-cycle on `Fin 4` (tightness of `4 * d` and sharpness
   of `Fintype.card V ≤ 3 * d`), the directed `5`-cycle on `Fin 5` (sharpness of `Fintype.card V ≤
   4 * d`), and a non-oriented loopless witness on `Fin 3` (`egirth = 2`).

### Boundary regimes
Whenever `D` is not oriented—whether due to a self-loop (`egirth = 1`) or a symmetric pair of
arcs (`egirth ≤ 2`)—its extended digirth already satisfies `D.egirth ≤ 2 ≤ 3 ≤ 4`, so
Lichiardopol's bounds extend unconditionally to all finite digraphs without assuming looplessness.
On empty vertex types `D.minOutDegree = 0`, so requiring `1 ≤ d ≤ D.minOutDegree` forces
`Nonempty V` automatically, whereas the `HasMinOutDegreeRatio` corollaries require `[Nonempty V]`
(matching the `1 ≤ n` hypothesis of `Digraph.CaccettaHaggkvistConjectureAt`).

## Main declarations

- `Digraph.IsOriented.egirth_le_three_of_indepNum_le_two`,
  `Digraph.egirth_le_three_of_indepNum_le_two`
- `Digraph.IsOriented.egirth_le_four_of_indepNum_le_two`,
  `Digraph.egirth_le_four_of_indepNum_le_two`
- `Digraph.hasDirectedCycleOfLengthLe_three_of_indepNum_le_two`,
  `Digraph.hasDirectedCycleOfLengthLe_four_of_indepNum_le_two`,
  `Digraph.caccettaHaggkvist_three_of_indepNum_le_two`,
  `Digraph.caccettaHaggkvist_four_of_indepNum_le_two`
- `Digraph.exists_fin_four_isOriented_indepNum_two_minOutDegree_one_egirth_four`,
  `Digraph.exists_fin_five_isOriented_indepNum_two_minOutDegree_one_egirth_five`,
  `Digraph.exists_fin_three_not_isOriented_egirth_two`

## References

* Patrick Hompe, *Proof of the Caccetta–Häggkvist conjecture for digraphs with small
  independence number*, arXiv:1908.02902 (2019) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation

namespace Digraph

section Helpers
variable {V : Type*}

private lemma egirth_le_two_of_not_isOriented {D : Digraph V} (hnor : ¬ D.IsOriented) :
    D.egirth ≤ 2 := by
  by_contra hlt
  apply hnor
  intro u v huv hvu
  have hle : D.egirth ≤ 1 + D.edist v u := egirth_le_one_add_edist_of_adj huv
  have hvu_le : D.edist v u ≤ 1 := edist_le_of_adj hvu
  have h2 : D.egirth ≤ 2 := hle.trans ((add_le_add_right hvu_le 1).trans_eq (by decide))
  exact hlt h2

private lemma egirth_le_three_of_cycle3 {D : Digraph V} {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hca : D.Adj c a) : D.egirth ≤ 3 := by
  have hac : D.edist a c ≤ 2 :=
    (D.edist_triangle a b c).trans
      ((add_le_add (edist_le_of_adj hab) (edist_le_of_adj hbc)).trans_eq (by decide))
  exact (egirth_le_one_add_edist_of_adj hca).trans
    ((add_le_add_right hac 1).trans_eq (by decide))

private lemma egirth_le_four_of_cycle4 {D : Digraph V} {a b c d : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d) (hda : D.Adj d a) : D.egirth ≤ 4 := by
  have hbd : D.edist b d ≤ 2 :=
    (D.edist_triangle b c d).trans
      ((add_le_add (edist_le_of_adj hbc) (edist_le_of_adj hcd)).trans_eq (by decide))
  have had : D.edist a d ≤ 3 :=
    (D.edist_triangle a b d).trans
      ((add_le_add (edist_le_of_adj hab) hbd).trans_eq (by decide))
  exact (egirth_le_one_add_edist_of_adj hda).trans
    ((add_le_add_right had 1).trans_eq (by decide))

private lemma nonempty_of_one_le_minOutDegree [Fintype V] {D : Digraph V}
    (hd : 1 ≤ D.minOutDegree) : Nonempty V := by
  by_contra hne
  have hemp : IsEmpty V := not_nonempty_iff.mp hne
  have h0 : D.minOutDegree = 0 := by
    rw [minOutDegree_def, Set.range_eq_empty_iff.mpr hemp, Nat.sInf_empty]
  omega

private lemma exists_outDegree_eq_minOutDegree [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ v : V, D.outDegree v = D.minOutDegree := by
  rw [minOutDegree_def]
  exact Nat.sInf_mem (Set.range_nonempty D.outDegree)

private lemma exists_isSink_induce_of_isTournament_of_four_le_egirth [Finite V] {D : Digraph V}
    (hor : D.IsOriented) (hα : D.indepNum ≤ 2) (hg4 : 4 ≤ D.egirth)
    {u₀ : V} {S : Set V} (hS_ne : S.Nonempty) (hstab : D.IsStableBetween {u₀} S) :
    (D.induce S).IsTournament ∧ (D.induce S).IsAcyclic ∧
      ∃ s ∈ S, (∀ x ∈ S, ¬ D.Adj s x) ∧ (∀ x ∈ S, x ≠ s → D.Adj x s) := by
  classical
  have hind : (D.induce S).indepNum ≤ 1 := by
    have hle := hstab.indepNum_induce_le_sub (D.isSimpleIndepSet_singleton u₀)
    rw [Set.ncard_singleton] at hle
    omega
  have hT : (D.induce S).IsTournament := hor.isTournament_induce_of_indepNum_le_one hind
  have hgS : 4 ≤ (D.induce S).egirth := hg4.trans (D.egirth_le_egirth_induce S)
  have hacyc : (D.induce S).IsAcyclic := hT.isAcyclic_of_four_le_egirth hgS
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨⟨s, hs⟩, hsink⟩ := hacyc.exists_isSink
  refine ⟨hT, hacyc, s, hs, fun x hx hsx ↦ hsink ⟨x, hx⟩ (induce_adj.mpr hsx), fun x hx hne ↦ ?_⟩
  have hneS : (⟨x, hx⟩ : S) ≠ ⟨s, hs⟩ := fun heq ↦ hne (congrArg Subtype.val heq)
  exact induce_adj.mp ((hT.adj_or_adj hneS).resolve_right (hsink ⟨x, hx⟩))

private lemma baseLayer_structure [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) (hα : D.indepNum ≤ 2) (hg4 : 4 ≤ D.egirth)
    (hd : 1 ≤ D.minOutDegree) {v : V} (hv : D.outDegree v = D.minOutDegree) :
    let A := D.outNeighborSet v
    let B := D.inNeighborSet v
    let C := (insert v (A ∪ B))ᶜ
    C.Nonempty ∧ (D.induce C).IsTournament ∧ (D.induce C).IsAcyclic ∧
      (∀ a ∈ A, D.outNeighborSet a ⊆ A ∪ C) ∧
      ∃ v₁ ∈ C, (∀ c ∈ C, ¬ D.Adj v₁ c) ∧ (∀ c ∈ C, c ≠ v₁ → D.Adj c v₁) ∧
        D.outNeighborSet v₁ ⊆ B := by
  classical
  let d := D.minOutDegree
  let A := D.outNeighborSet v
  let B := D.inNeighborSet v
  let C := (insert v (A ∪ B))ᶜ
  have hA_card : A.ncard = d := by rw [← D.outDegree_eq_ncard v]; exact hv
  have hno_AB : ∀ a ∈ A, D.outNeighborSet a ⊆ A ∪ C := by
    intro a ha x hax
    change D.Adj a x at hax
    change D.Adj v a at ha
    by_contra hxAC
    have hx_mem : x ∈ insert v (A ∪ B) := by
      by_contra hnc
      exact hxAC (.inr hnc)
    rcases Set.mem_insert_iff.mp hx_mem with rfl | hxAB
    · exact hor.not_adj_symm ha hax
    · rcases hxAB with hxA | hxB
      · exact hxAC (.inl hxA)
      · change D.Adj x v at hxB
        exact absurd (hg4.trans (egirth_le_three_of_cycle3 ha hax hxB)) (by decide)
  have hC_ne : C.Nonempty := by
    by_contra hCe
    rw [Set.not_nonempty_iff_eq_empty] at hCe
    have hmem : ∀ a ∈ A, D.outNeighborSet a ⊆ A \ {a} := by
      intro a ha x hax
      have hsub := hno_AB a ha hax
      rw [hCe, Set.union_empty] at hsub
      exact ⟨hsub, fun heq ↦ by subst heq; exact hor.isLoopless _ hax⟩
    have ha0 : A.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro hAe
      rw [hAe, Set.ncard_empty] at hA_card
      omega
    obtain ⟨a, ha⟩ := ha0
    have hle : d ≤ (A \ {a}).ncard := by
      calc
        d ≤ D.outDegree a := D.minOutDegree_le a
        _ = (D.outNeighborSet a).ncard := D.outDegree_eq_ncard a
        _ ≤ (A \ {a}).ncard := Set.ncard_le_ncard (hmem a ha) (Set.toFinite _)
    have hsub1 : (A \ {a}).ncard + 1 = A.ncard :=
      Set.ncard_sdiff_singleton_add_one ha (Set.toFinite A)
    omega
  have hstab_vC : D.IsStableBetween {v} C := by
    refine ⟨Set.disjoint_left.mpr fun x hxv hxC ↦ hxC (by simp [Set.mem_singleton_iff.mp hxv]), ?_⟩
    intro x hxv y hyC
    obtain rfl := Set.mem_singleton_iff.mp hxv
    refine ⟨fun hvy ↦ hyC (Set.mem_insert_of_mem _ (.inl hvy)),
      fun hyv ↦ hyC (Set.mem_insert_of_mem _ (.inr hyv))⟩
  obtain ⟨hTC, hacycC, v₁, hv₁C, hv₁_sink, hv₁_in⟩ :=
    exists_isSink_induce_of_isTournament_of_four_le_egirth hor hα hg4 hC_ne hstab_vC
  have hv₁_out : D.outNeighborSet v₁ ⊆ B := by
    intro w hw
    change D.Adj v₁ w at hw
    by_cases hwC : w ∈ C
    · exact (hv₁_sink w hwC hw).elim
    · have hw_ins : w ∈ insert v (A ∪ B) := by
        by_contra hnc; exact hwC hnc
      rcases Set.mem_insert_iff.mp hw_ins with rfl | hwAB
      · exact (hv₁C (Set.mem_insert_of_mem _ (.inr hw))).elim
      · rcases hwAB with hwA | hwB
        · have hsub : D.outNeighborSet w ⊆ A ∪ C := hno_AB w hwA
          have hnot_sub : ¬ D.outNeighborSet w ⊆ A := by
            intro hle
            have hle' : D.outNeighborSet w ⊆ A \ {w} :=
              fun z hz ↦ ⟨hle hz, fun heq ↦ by subst heq; exact hor.isLoopless _ hz⟩
            have hcard : d ≤ (A \ {w}).ncard := by
              calc
                d ≤ D.outDegree w := D.minOutDegree_le w
                _ = (D.outNeighborSet w).ncard := D.outDegree_eq_ncard w
                _ ≤ (A \ {w}).ncard := Set.ncard_le_ncard hle' (Set.toFinite _)
            have hcard' := Set.ncard_sdiff_singleton_add_one hwA (Set.toFinite A)
            omega
          rw [Set.not_subset] at hnot_sub
          obtain ⟨w₂, hw₂_out, hw₂A⟩ := hnot_sub
          have hw₂C : w₂ ∈ C := (hsub hw₂_out).resolve_left hw₂A
          by_cases hw₂_eq : w₂ = v₁
          · subst hw₂_eq
            exact (hor.not_adj_symm hw hw₂_out).elim
          · exact absurd (hg4.trans (egirth_le_three_of_cycle3 hw hw₂_out (hv₁_in w₂ hw₂C hw₂_eq)))
              (by decide)
        · exact hwB
  exact ⟨hC_ne, hTC, hacycC, hno_AB, v₁, hv₁C, hv₁_sink, hv₁_in, hv₁_out⟩

private lemma baseLayer_ncard_partition [Fintype V] {D : Digraph V} (hor : D.IsOriented)
    (v : V) :
    1 + (D.outNeighborSet v).ncard + (D.inNeighborSet v).ncard +
      ((insert v (D.outNeighborSet v ∪ D.inNeighborSet v))ᶜ).ncard = Fintype.card V := by
  let A := D.outNeighborSet v
  let B := D.inNeighborSet v
  let C := (insert v (A ∪ B))ᶜ
  have hdisj_AB : Disjoint A B :=
    Set.disjoint_left.mpr fun _ hxa hxb ↦ hor.not_adj_symm hxa hxb
  have hv_nmem_AB : v ∉ A ∪ B := by
    rintro (h | h) <;> exact hor.isLoopless v h
  have h1 : (insert v (A ∪ B)).ncard + C.ncard = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl (insert v (A ∪ B))
  have h2 : (insert v (A ∪ B)).ncard = 1 + (A ∪ B).ncard := by
    rw [Set.ncard_insert_of_notMem hv_nmem_AB (Set.toFinite _), add_comm]
  have h3 : (A ∪ B).ncard = A.ncard + B.ncard :=
    Set.ncard_union_eq hdisj_AB (Set.toFinite A) (Set.toFinite B)
  dsimp only [A, B, C] at h1 h2 h3
  omega

private lemma baseLayer_inter_inNeighbor_nonempty [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) (hα : D.indepNum ≤ 2) (hg4 : 4 ≤ D.egirth) {v v₁ : V}
    (hv₁C : v₁ ∈ (insert v (D.outNeighborSet v ∪ D.inNeighborSet v))ᶜ)
    (hno_AB : ∀ a ∈ D.outNeighborSet v, D.outNeighborSet a ⊆
      D.outNeighborSet v ∪ (insert v (D.outNeighborSet v ∪ D.inNeighborSet v))ᶜ)
    (hA_card : (D.outNeighborSet v).ncard = D.minOutDegree)
    (hC_lt : ((insert v (D.outNeighborSet v ∪ D.inNeighborSet v))ᶜ).ncard < D.minOutDegree)
    (hA₀_stab : D.IsStableBetween {v₁} (D.outNeighborSet v \ D.inNeighborSet v₁)) :
    (D.outNeighborSet v ∩ D.inNeighborSet v₁).Nonempty := by
  classical
  let A := D.outNeighborSet v
  let C := (insert v (A ∪ D.inNeighborSet v))ᶜ
  let A₁ : Set V := A ∩ D.inNeighborSet v₁
  let A₀ : Set V := A \ D.inNeighborSet v₁
  by_contra hA₁e
  rw [Set.not_nonempty_iff_eq_empty] at hA₁e
  have hA₀_eq : A₀ = A := by
    ext x
    refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun hxv₁ ↦ ?_⟩⟩
    have hxA₁ : x ∈ A₁ := ⟨hx, hxv₁⟩
    dsimp only [A₁, A] at hxA₁
    rw [hA₁e] at hxA₁
    exact hxA₁
  have hA_ne : A.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hAe
    have hA_card' : A.ncard = D.minOutDegree := hA_card
    rw [hAe, Set.ncard_empty] at hA_card'
    have hC_lt' : C.ncard < D.minOutDegree := hC_lt
    omega
  have hA₀_stab' : D.IsStableBetween {v₁} A₀ := hA₀_stab
  obtain ⟨-, -, a_sink, ha_mem, ha_sink, -⟩ :=
    exists_isSink_induce_of_isTournament_of_four_le_egirth hor hα hg4 hA_ne
      (hA₀_eq ▸ hA₀_stab')
  have ha_out : D.outNeighborSet a_sink ⊆ C \ {v₁} := by
    intro w hw
    have hwC : w ∈ C := (hno_AB a_sink ha_mem hw).resolve_left fun hwA ↦ ha_sink w hwA hw
    refine ⟨hwC, fun heq ↦ ?_⟩
    have ha_nmem : a_sink ∉ A₁ := by
      dsimp only [A₁, A]
      rw [hA₁e]
      exact Set.notMem_empty _
    exact ha_nmem ⟨ha_mem, mem_inNeighborSet_iff.mpr (heq ▸ mem_outNeighborSet_iff.mp hw)⟩
  have hle : D.minOutDegree ≤ (C \ {v₁}).ncard := by
    calc
      D.minOutDegree ≤ D.outDegree a_sink := D.minOutDegree_le a_sink
      _ = (D.outNeighborSet a_sink).ncard := D.outDegree_eq_ncard a_sink
      _ ≤ (C \ {v₁}).ncard := Set.ncard_le_ncard ha_out (Set.toFinite _)
  have hC_sub1 : (C \ {v₁}).ncard + 1 = C.ncard :=
    Set.ncard_sdiff_singleton_add_one hv₁C (Set.toFinite C)
  have hC_lt' : C.ncard < D.minOutDegree := hC_lt
  omega

private lemma exists_large_index_outNeighbor_of_chain [Fintype V] {D : Digraph V} {C : Set V}
    (l : List C) (hl_mem : ∀ x : C, x ∈ l) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {u_d : V}
    (hu_deg : d₀ ≤ D.outDegree u_d) (hu_out : D.outNeighborSet u_d ⊆ C) :
    ∃ k : Fin l.length, d₀ ≤ k.val + 1 ∧ D.Adj u_d (l[k.val]).val := by
  classical
  by_contra hno
  push Not at hno
  let I : Finset (Fin l.length) := Finset.univ.filter fun i ↦ i.val + 1 < d₀
  have hI_card : #I ≤ d₀ - 1 := by
    let f : I ↪ Fin (d₀ - 1) :=
      ⟨fun i ↦ ⟨i.val.val, by have := (Finset.mem_filter.mp i.property).2; omega⟩,
        fun a b hab ↦ by
          have hval := congrArg Fin.val hab
          dsimp only at hval
          exact Subtype.ext (Fin.ext hval)⟩
    simpa using Fintype.card_le_of_injective f f.injective
  have hsub : D.outNeighborSet u_d ⊆ ((I.image fun i ↦ (l[i.val]).val : Finset V) : Set V) := by
    intro w hw
    obtain ⟨k_nat, hk_lt, hk_eq⟩ := List.getElem_of_mem (hl_mem ⟨w, hu_out hw⟩)
    have hk_lt_d₀ : k_nat + 1 < d₀ :=
      Nat.lt_of_not_ge fun hge ↦ hno ⟨k_nat, hk_lt⟩ hge ((congrArg Subtype.val hk_eq).symm ▸ hw)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨k_nat, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt_d₀⟩,
        congrArg Subtype.val hk_eq⟩)
  have hle : d₀ ≤ ((I.image fun i ↦ (l[i.val]).val : Finset V) : Set V).ncard := by
    calc
      d₀ ≤ D.outDegree u_d := hu_deg
      _ = (D.outNeighborSet u_d).ncard := D.outDegree_eq_ncard u_d
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcard_img : ((I.image fun i ↦ (l[i.val]).val : Finset V) : Set V).ncard ≤ d₀ - 1 := by
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans hI_card
  omega

private lemma exists_outNeighbor_notMem_of_chain [Fintype V] {D : Digraph V} (hor : D.IsOriented)
    {C : Set V} (l : List C) (hl_mem : ∀ x : C, x ∈ l)
    (hl_get_adj : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i < j → D.Adj (l[i]).val (l[j]).val)
    {d₀ : ℕ} (hl_le : l.length ≤ 2 * d₀ - 1) (k : Fin l.length) (hk_ge : d₀ ≤ k.val + 1)
    (hw_deg : d₀ ≤ D.outDegree (l[k.val]).val) :
    ∃ z : V, D.Adj (l[k.val]).val z ∧ z ∉ C := by
  classical
  let w_k := (l[k.val]).val
  let J : Finset (Fin l.length) := Finset.univ.filter fun j ↦ k.val < j.val
  have hJ_card : #J ≤ d₀ - 1 := by
    let f : J ↪ Fin (d₀ - 1) :=
      ⟨fun j ↦ ⟨j.val.val - (k.val + 1), by
          have hj : k.val < j.val.val := (Finset.mem_filter.mp j.property).2
          have hjlt : j.val.val < l.length := j.val.isLt
          omega⟩,
        fun a b hab ↦ by
          have ha : k.val < a.val.val := (Finset.mem_filter.mp a.property).2
          have hb : k.val < b.val.val := (Finset.mem_filter.mp b.property).2
          have hval := congrArg Fin.val hab
          dsimp only at hval
          exact Subtype.ext (Fin.ext (by omega))⟩
    simpa using Fintype.card_le_of_injective f f.injective
  have hsub : D.outNeighborSet w_k ∩ C ⊆
      ((J.image fun j ↦ (l[j.val]).val : Finset V) : Set V) := by
    intro z ⟨hz_out, hzC⟩
    obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.getElem_of_mem (hl_mem ⟨z, hzC⟩)
    have hz_adj : D.Adj (l[k.val]).val (l[j_nat]).val := (congrArg Subtype.val hj_eq).symm ▸ hz_out
    have hkj : k.val < j_nat := by
      rcases lt_trichotomy k.val j_nat with hlt | heq | hgt
      · exact hlt
      · have hz_eq : (l[j_nat]).val = (l[k.val]).val := by congr 2; exact heq.symm
        exact (hor.isLoopless (l[k.val]).val (hz_eq ▸ hz_adj)).elim
      · exact (hor.not_adj_symm (hl_get_adj hj_lt k.isLt hgt) hz_adj).elim
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨j_nat, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩,
        congrArg Subtype.val hj_eq⟩)
  have hw_k_out_C : (D.outNeighborSet w_k ∩ C).ncard < d₀ := by
    calc
      (D.outNeighborSet w_k ∩ C).ncard ≤
          ((J.image fun j ↦ (l[j.val]).val : Finset V) : Set V).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ #J := by rw [Set.ncard_coe_finset]; exact Finset.card_image_le
      _ ≤ d₀ - 1 := hJ_card
      _ < d₀ := Nat.sub_lt (by omega) zero_lt_one
  by_contra hno
  push Not at hno
  have hinter : D.outNeighborSet w_k ∩ C = D.outNeighborSet w_k := Set.inter_eq_left.mpr hno
  have hle : d₀ ≤ (D.outNeighborSet w_k ∩ C).ncard := by
    rw [hinter, ← D.outDegree_eq_ncard w_k]
    exact hw_deg
  omega

end Helpers

section Lichiardopol
variable {V : Type*}

/-- **Lichiardopol's theorem (`3d` bound, oriented case)**: every finite oriented digraph `D`
satisfying `D.indepNum ≤ 2` and `Fintype.card V ≤ 3 * d` for some `1 ≤ d ≤ D.minOutDegree` has
extended digirth at most `3`. -/
theorem IsOriented.egirth_le_three_of_indepNum_le_two [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) (hα : D.indepNum ≤ 2) {d : ℕ} (hd : 1 ≤ d)
    (hd_min : d ≤ D.minOutDegree) (hcard : Fintype.card V ≤ 3 * d) : D.egirth ≤ 3 := by
  classical
  by_contra hlt
  have hg4 : 4 ≤ D.egirth := Order.succ_le_of_lt (lt_of_not_ge hlt)
  have hd_pos : 1 ≤ D.minOutDegree := hd.trans hd_min
  have : Nonempty V := nonempty_of_one_le_minOutDegree hd_pos
  obtain ⟨v, hv⟩ := exists_outDegree_eq_minOutDegree D
  set d₀ : ℕ := D.minOutDegree
  have hcard₀ : Fintype.card V ≤ 3 * d₀ := hcard.trans (Nat.mul_le_mul_left 3 hd_min)
  let A : Set V := D.outNeighborSet v
  let B : Set V := D.inNeighborSet v
  let C : Set V := (insert v (A ∪ B))ᶜ
  obtain ⟨hC_ne, -, -, hno_AB, v₁, hv₁C, -, hv₁_in, hv₁_out⟩ :=
    baseLayer_structure hor hα hg4 hd_pos hv
  have hv₁C' : v₁ ∈ C := hv₁C
  have hA_card : A.ncard = d₀ := by rw [← D.outDegree_eq_ncard v]; exact hv
  have hdisj_AB : Disjoint A B :=
    Set.disjoint_left.mpr fun _ hxa hxb ↦ hor.not_adj_symm hxa hxb
  have huniv_card : 1 + A.ncard + B.ncard + C.ncard = Fintype.card V :=
    baseLayer_ncard_partition hor v
  have hBC_le : B.ncard + C.ncard + 1 ≤ 2 * d₀ := by omega
  let B₁ : Set V := D.outNeighborSet v₁
  have hB₁_card : d₀ ≤ B₁.ncard := by
    rw [← D.outDegree_eq_ncard v₁]; exact D.minOutDegree_le v₁
  have hB₁_ne : B₁.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hB₁e
    rw [hB₁e, Set.ncard_empty] at hB₁_card
    omega
  have hB_ge : d₀ ≤ B.ncard := hB₁_card.trans (Set.ncard_le_ncard hv₁_out (Set.toFinite B))
  have hC_pos : 1 ≤ C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr hC_ne
  have hC_lt : C.ncard < d₀ := by omega
  have hB₁_no_C : ∀ b ∈ B₁, ∀ c ∈ C, ¬ D.Adj b c := by
    intro b hb c hc hbc
    by_cases hcv : c = v₁
    · subst hcv; exact hor.not_adj_symm hb hbc
    · exact absurd (hg4.trans (egirth_le_three_of_cycle3 (hv₁_in c hc hcv) hb hbc)) (by decide)
  let A₁ : Set V := A ∩ D.inNeighborSet v₁
  let A₀ : Set V := A \ D.inNeighborSet v₁
  have hA₁_sub : A₁ ⊆ A := Set.inter_subset_left
  have hA₀_sub : A₀ ⊆ A := Set.sdiff_subset
  have hA_split : A₁.ncard + A₀.ncard = d₀ :=
    (Set.ncard_inter_add_ncard_sdiff_eq_ncard A (D.inNeighborSet v₁) (Set.toFinite A)).trans
      hA_card
  have hA₀_stab : D.IsStableBetween {v₁} A₀ := by
    refine ⟨Set.disjoint_left.mpr fun x hxv hxA₀ ↦ ?_, fun x hxv a haA₀ ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hxv] at hxA₀
      exact hv₁C' (Set.mem_insert_of_mem _ (.inl (hA₀_sub hxA₀)))
    · obtain rfl := Set.mem_singleton_iff.mp hxv
      refine ⟨fun hva ↦ absurd (hv₁_out hva) fun haB ↦
        Set.disjoint_left.mp hdisj_AB (hA₀_sub haA₀) haB, fun hav ↦ haA₀.2 hav⟩
  have hstab_A₁B₁ : D.IsStableBetween A₁ B₁ := by
    refine ⟨hdisj_AB.mono hA₁_sub hv₁_out, fun a ha b hb ↦ ⟨fun hab ↦ ?_, fun hba ↦ ?_⟩⟩
    · exact absurd (hg4.trans (egirth_le_three_of_cycle3 ha.1 hab (hv₁_out hb))) (by decide)
    · exact absurd (hg4.trans (egirth_le_three_of_cycle3 ha.2 hb hba)) (by decide)
  have hA₁_ne : A₁.Nonempty :=
    baseLayer_inter_inNeighbor_nonempty hor hα hg4 hv₁C' hno_AB hA_card hC_lt hA₀_stab
  obtain ⟨a₁, ha₁⟩ := hA₁_ne
  have hstab_a₁B₁ : D.IsStableBetween {a₁} B₁ :=
    hstab_A₁B₁.subset_left (Set.singleton_subset_iff.mpr ha₁)
  obtain ⟨-, -, b_sink, hb_mem, hb_sink, -⟩ :=
    exists_isSink_induce_of_isTournament_of_four_le_egirth hor hα hg4 hB₁_ne hstab_a₁B₁
  have hb_out : D.outNeighborSet b_sink ⊆ insert v (A₀ ∪ (B \ B₁)) := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv]; exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ?_
      by_cases hwA : w ∈ A
      · refine .inl ⟨hwA, fun hwv₁ ↦ ?_⟩
        exact (hstab_A₁B₁.2 w ⟨hwA, hwv₁⟩ b_sink hb_mem).2 (mem_outNeighborSet_iff.mp hw)
      · have hw_nC : w ∉ C := fun hwC ↦ hB₁_no_C b_sink hb_mem w hwC hw
        have hw_ins : w ∈ insert v (A ∪ B) := by
          by_contra hnc; exact hw_nC hnc
        have hwB : w ∈ B := by
          rcases Set.mem_insert_iff.mp hw_ins with rfl | hwAB
          · exact (hwv rfl).elim
          · exact hwAB.resolve_left hwA
        exact .inr ⟨hwB, fun hwB₁ ↦ hb_sink w hwB₁ hw⟩
  have hb_card : d₀ ≤ 1 + A₀.ncard + (B \ B₁).ncard := by
    calc
      d₀ ≤ D.outDegree b_sink := D.minOutDegree_le b_sink
      _ = (D.outNeighborSet b_sink).ncard := D.outDegree_eq_ncard b_sink
      _ ≤ (insert v (A₀ ∪ (B \ B₁))).ncard := Set.ncard_le_ncard hb_out (Set.toFinite _)
      _ ≤ 1 + (A₀ ∪ (B \ B₁)).ncard := by
        rw [add_comm]
        exact Set.ncard_insert_le _ _
      _ ≤ 1 + (A₀.ncard + (B \ B₁).ncard) :=
        Nat.add_le_add_left (Set.ncard_union_le _ _) 1
      _ = 1 + A₀.ncard + (B \ B₁).ncard := by omega
  have hB_split : B₁.ncard + (B \ B₁).ncard = B.ncard := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard B B₁ (Set.toFinite B)
    have hinter : B ∩ B₁ = B₁ := Set.inter_eq_right.mpr hv₁_out
    rwa [hinter] at h
  have hA₁C_le : A₁.ncard + C.ncard ≤ d₀ := by omega
  by_cases hA₀_ne : A₀.Nonempty
  · obtain ⟨-, -, a₀_sink, ha₀_mem, ha₀_sink, -⟩ :=
      exists_isSink_induce_of_isTournament_of_four_le_egirth hor hα hg4 hA₀_ne hA₀_stab
    have ha₀_out : D.outNeighborSet a₀_sink ⊆ A₁ ∪ (C \ {v₁}) := by
      intro w hw
      have hsub := hno_AB a₀_sink (hA₀_sub ha₀_mem) hw
      rcases hsub with hwA | hwC
      · by_cases hwA₁ : w ∈ A₁
        · exact .inl hwA₁
        · have hwA₀ : w ∈ A₀ := ⟨hwA, fun hwv₁ ↦ hwA₁ ⟨hwA, hwv₁⟩⟩
          exact (ha₀_sink w hwA₀ hw).elim
      · refine .inr ⟨hwC, fun heq ↦ ?_⟩
        exact ha₀_mem.2 (mem_inNeighborSet_iff.mpr (heq ▸ mem_outNeighborSet_iff.mp hw))
    have ha₀_card : d₀ ≤ A₁.ncard + (C \ {v₁}).ncard := by
      calc
        d₀ ≤ D.outDegree a₀_sink := D.minOutDegree_le a₀_sink
        _ = (D.outNeighborSet a₀_sink).ncard := D.outDegree_eq_ncard a₀_sink
        _ ≤ (A₁ ∪ (C \ {v₁})).ncard := Set.ncard_le_ncard ha₀_out (Set.toFinite _)
        _ ≤ A₁.ncard + (C \ {v₁}).ncard := Set.ncard_union_le _ _
    have hC_sub1 : (C \ {v₁}).ncard + 1 = C.ncard :=
      Set.ncard_sdiff_singleton_add_one hv₁C' (Set.toFinite C)
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hA₀_ne
    rw [hA₀_ne, Set.ncard_empty, add_zero] at hA_split
    omega

/-- **Lichiardopol's theorem (`3d` bound, general finite digraphs)**: every finite digraph `D`
satisfying `D.indepNum ≤ 2` and `Fintype.card V ≤ 3 * d` for some `1 ≤ d ≤ D.minOutDegree` has
extended digirth at most `3`. -/
theorem egirth_le_three_of_indepNum_le_two [Fintype V] {D : Digraph V} (hα : D.indepNum ≤ 2)
    {d : ℕ} (hd : 1 ≤ d) (hd_min : d ≤ D.minOutDegree) (hcard : Fintype.card V ≤ 3 * d) :
    D.egirth ≤ 3 := by
  by_cases hor : D.IsOriented
  · exact hor.egirth_le_three_of_indepNum_le_two hα hd hd_min hcard
  · exact (egirth_le_two_of_not_isOriented hor).trans (by decide)

/-- **Lichiardopol's theorem (`4d` bound, oriented case)**: every finite oriented digraph `D`
satisfying `D.indepNum ≤ 2` and `Fintype.card V ≤ 4 * d` for some `1 ≤ d ≤ D.minOutDegree` has
extended digirth at most `4`. -/
theorem IsOriented.egirth_le_four_of_indepNum_le_two [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) (hα : D.indepNum ≤ 2) {d : ℕ} (hd : 1 ≤ d)
    (hd_min : d ≤ D.minOutDegree) (hcard : Fintype.card V ≤ 4 * d) : D.egirth ≤ 4 := by
  classical
  by_contra hlt
  have hg5 : 5 ≤ D.egirth := Order.succ_le_of_lt (lt_of_not_ge hlt)
  have hg4 : 4 ≤ D.egirth := (by decide : (4 : ℕ∞) ≤ 5).trans hg5
  have hd_pos : 1 ≤ D.minOutDegree := hd.trans hd_min
  have : Nonempty V := nonempty_of_one_le_minOutDegree hd_pos
  obtain ⟨v, hv⟩ := exists_outDegree_eq_minOutDegree D
  set d₀ : ℕ := D.minOutDegree
  have hcard₀ : Fintype.card V ≤ 4 * d₀ := hcard.trans (Nat.mul_le_mul_left 4 hd_min)
  let A : Set V := D.outNeighborSet v
  let B : Set V := D.inNeighborSet v
  let C : Set V := (insert v (A ∪ B))ᶜ
  obtain ⟨hC_ne, hTC, -, hno_AB, v₁, hv₁C, -, -, hv₁_out⟩ :=
    baseLayer_structure hor hα hg4 hd_pos hv
  have hv₁C' : v₁ ∈ C := hv₁C
  have hA_card : A.ncard = d₀ := by rw [← D.outDegree_eq_ncard v]; exact hv
  have hdisj_AB : Disjoint A B :=
    Set.disjoint_left.mpr fun _ hxa hxb ↦ hor.not_adj_symm hxa hxb
  have huniv_card : 1 + A.ncard + B.ncard + C.ncard = Fintype.card V :=
    baseLayer_ncard_partition hor v
  have hB_ge : d₀ ≤ B.ncard := by
    calc
      d₀ ≤ D.outDegree v₁ := D.minOutDegree_le v₁
      _ = (D.outNeighborSet v₁).ncard := D.outDegree_eq_ncard v₁
      _ ≤ B.ncard := Set.ncard_le_ncard hv₁_out (Set.toFinite B)
  have hC_le : C.ncard + 1 ≤ 2 * d₀ := by omega
  have hv₁_out_pos : 0 < D.outDegree v₁ := lt_of_lt_of_le (by omega) (D.minOutDegree_le v₁)
  obtain ⟨b₀, hb₀⟩ := D.outDegree_pos_iff.mp hv₁_out_pos
  have hstab_v₁A : D.IsStableBetween {v₁} A := by
    refine ⟨Set.disjoint_left.mpr fun x hxv hxA ↦ ?_, fun x hxv a ha ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hxv] at hxA
      exact hv₁C' (Set.mem_insert_of_mem _ (.inl hxA))
    · rw [Set.mem_singleton_iff.mp hxv]
      refine ⟨fun hva ↦ Set.disjoint_left.mp hdisj_AB ha (hv₁_out hva), fun hav ↦ ?_⟩
      exact absurd (hg5.trans (egirth_le_four_of_cycle4 ha hav hb₀ (hv₁_out hb₀))) (by decide)
  have hA_ne : A.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hAe
    rw [hAe, Set.ncard_empty] at hA_card
    omega
  obtain ⟨-, -, u_d, hu_dA, hu_d_sink, hu_d_in⟩ :=
    exists_isSink_induce_of_isTournament_of_four_le_egirth hor hα hg4 hA_ne hstab_v₁A
  have hu_d_out : D.outNeighborSet u_d ⊆ C := fun w hw ↦
    (hno_AB u_d hu_dA hw).resolve_left fun hwA ↦ hu_d_sink w hwA hw
  have htransC : IsTrans C (D.induce C).Adj :=
    isTrans_of_isTournament_of_four_le_egirth hTC (hg4.trans (D.egirth_le_egirth_induce C))
  obtain ⟨l, -, hl_mem, hl_len, hl_chain⟩ := hTC.exists_hamiltonian_chain
  have hl_get_adj : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i < j → D.Adj (l[i]).val (l[j]).val := fun {i j} hi hj hij ↦
    induce_adj.mp ((List.pairwise_iff_getElem.mp hl_chain.pairwise) i j hi hj hij)
  have hl_len_le : l.length ≤ 2 * d₀ - 1 := by
    have hl_len_eq : l.length = C.ncard := by
      rw [hl_len, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  obtain ⟨k, hk_ge, h_ud_wk⟩ :=
    exists_large_index_outNeighbor_of_chain l hl_mem hd_pos (D.minOutDegree_le u_d) hu_d_out
  obtain ⟨z, hwz, hzC⟩ := exists_outNeighbor_notMem_of_chain hor l hl_mem hl_get_adj hl_len_le
    k hk_ge (D.minOutDegree_le (l[k.val]).val)
  have hz_ins : z ∈ insert v (A ∪ B) := by
    by_contra hnc; exact hzC hnc
  rcases Set.mem_insert_iff.mp hz_ins with rfl | hzAB
  · exact absurd (hg5.trans (egirth_le_three_of_cycle3 hu_dA h_ud_wk hwz)) (by decide)
  · rcases hzAB with hzA | hzB
    · by_cases hzu : z = u_d
      · subst hzu; exact hor.not_adj_symm h_ud_wk hwz
      · exact absurd (hg5.trans (egirth_le_three_of_cycle3 h_ud_wk hwz (hu_d_in z hzA hzu)))
          (by decide)
    · exact absurd (hg5.trans (egirth_le_four_of_cycle4 hu_dA h_ud_wk hwz hzB)) (by decide)

/-- **Lichiardopol's theorem (`4d` bound, general finite digraphs)**: every finite digraph `D`
satisfying `D.indepNum ≤ 2` and `Fintype.card V ≤ 4 * d` for some `1 ≤ d ≤ D.minOutDegree` has
extended digirth at most `4`. -/
theorem egirth_le_four_of_indepNum_le_two [Fintype V] {D : Digraph V} (hα : D.indepNum ≤ 2)
    {d : ℕ} (hd : 1 ≤ d) (hd_min : d ≤ D.minOutDegree) (hcard : Fintype.card V ≤ 4 * d) :
    D.egirth ≤ 4 := by
  by_cases hor : D.IsOriented
  · exact hor.egirth_le_four_of_indepNum_le_two hα hd hd_min hcard
  · exact (egirth_le_two_of_not_isOriented hor).trans (by decide)

/-- **Lichiardopol's degree-ratio corollary (`l = 3`)**: every nonempty finite digraph `D` with
`D.indepNum ≤ 2` and `D.HasMinOutDegreeRatio 3` contains a directed cycle of length at most `3`.
-/
theorem hasDirectedCycleOfLengthLe_three_of_indepNum_le_two [Fintype V] [Nonempty V]
    {D : Digraph V} (hα : D.indepNum ≤ 2) (hdeg : D.HasMinOutDegreeRatio 3) :
    D.HasDirectedCycleOfLengthLe 3 := by
  obtain ⟨v, hv⟩ := exists_outDegree_eq_minOutDegree D
  have hcard : Fintype.card V ≤ 3 * D.minOutDegree := hv ▸ hdeg v
  have hpos : 1 ≤ D.minOutDegree := by
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
    by_contra h0
    have hzero : D.minOutDegree = 0 := by omega
    rw [hzero, mul_zero] at hcard
    omega
  exact egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mp
    (egirth_le_three_of_indepNum_le_two hα hpos le_rfl hcard)

/-- **Lichiardopol's degree-ratio corollary (`l = 4`)**: every nonempty finite digraph `D` with
`D.indepNum ≤ 2` and `D.HasMinOutDegreeRatio 4` contains a directed cycle of length at most `4`.
-/
theorem hasDirectedCycleOfLengthLe_four_of_indepNum_le_two [Fintype V] [Nonempty V]
    {D : Digraph V} (hα : D.indepNum ≤ 2) (hdeg : D.HasMinOutDegreeRatio 4) :
    D.HasDirectedCycleOfLengthLe 4 := by
  obtain ⟨v, hv⟩ := exists_outDegree_eq_minOutDegree D
  have hcard : Fintype.card V ≤ 4 * D.minOutDegree := hv ▸ hdeg v
  have hpos : 1 ≤ D.minOutDegree := by
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
    by_contra h0
    have hzero : D.minOutDegree = 0 := by omega
    rw [hzero, mul_zero] at hcard
    omega
  exact egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mp
    (egirth_le_four_of_indepNum_le_two hα hpos le_rfl hcard)

/-- **Lichiardopol's Caccetta–Häggkvist corollary (`l = 3`)** on `Fin n` (`1 ≤ n`). -/
theorem caccettaHaggkvist_three_of_indepNum_le_two {n : ℕ} (hn : 1 ≤ n)
    (D : Digraph (Fin n)) (hα : D.indepNum ≤ 2) (hdeg : D.HasMinOutDegreeRatio 3) :
    D.HasDirectedCycleOfLengthLe 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact hasDirectedCycleOfLengthLe_three_of_indepNum_le_two hα hdeg

/-- **Lichiardopol's Caccetta–Häggkvist corollary (`l = 4`)** on `Fin n` (`1 ≤ n`). -/
theorem caccettaHaggkvist_four_of_indepNum_le_two {n : ℕ} (hn : 1 ≤ n)
    (D : Digraph (Fin n)) (hα : D.indepNum ≤ 2) (hdeg : D.HasMinOutDegreeRatio 4) :
    D.HasDirectedCycleOfLengthLe 4 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact hasDirectedCycleOfLengthLe_four_of_indepNum_le_two hα hdeg

end Lichiardopol

section Witnesses

private lemma succCycle_walk_mod {n : ℕ} [NeZero n] (h2 : 2 ≤ n)
    {u w : Fin n} (p : TauCeti.ArrowWalk (⟨fun a b : Fin n ↦ b = a + 1⟩ : Digraph (Fin n)).AdjHom
      u w) :
    w.val = (u.val + p.length) % n := by
  induction p with
  | nil => exact (Nat.mod_eq_of_lt u.isLt).symm
  | @cons x y q e ih =>
    have hy : y = x + 1 := e.down
    have h1 : (1 : Fin n).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hy_val : y.val = (x.val + 1) % n := by
      rw [hy, Fin.val_add, h1]
    change y.val = (u.val + (TauCeti.ArrowWalk.length q + 1)) % n
    rw [hy_val, ih, Nat.mod_add_mod, Nat.add_assoc]

private lemma succCycle_indepNum_two {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) (hn5 : n ≤ 5) :
    (⟨fun u v : Fin n ↦ v = u + 1⟩ : Digraph (Fin n)).indepNum = 2 := by
  let D : Digraph (Fin n) := ⟨fun u v ↦ v = u + 1⟩
  refine le_antisymm (indepNum_le_iff.mpr fun s hs ↦ ?_) ?_
  · rw [isSimpleIndepSet_iff] at hs
    have hstep : ∀ i : Fin n,
        (if i ∈ s then 1 else 0) + (if i + 1 ∈ s then 1 else 0) ≤ 1 := by
      intro i
      by_cases hi : i ∈ s <;> by_cases hi1 : i + 1 ∈ s
      · have hne : i ≠ i + 1 := fun heq ↦ by
          have h1 : (i : Fin n).val = (i + 1 : Fin n).val := congrArg Fin.val heq
          have hv1 : (1 : Fin n).val = 1 := by
            rw [Fin.val_one']
            exact Nat.mod_eq_of_lt (by omega)
          rw [Fin.val_add, hv1] at h1
          have := i.isLt
          by_cases hlt : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · rw [show i.val + 1 = n by omega, Nat.mod_self] at h1; omega
        exact (hs hi hi1 hne (rfl : D.Adj i (i + 1))).elim
      · simp [hi, hi1]
      · simp [hi, hi1]
      · simp [hi, hi1]
    have hsum : ∑ i : Fin n, ((if i ∈ s then 1 else 0) + (if i + 1 ∈ s then 1 else 0)) ≤ n :=
      (Finset.sum_le_sum fun i _ ↦ hstep i).trans_eq (by simp)
    have htwice :
        ∑ i : Fin n, ((if i ∈ s then 1 else 0) + (if i + 1 ∈ s then 1 else 0)) = 2 * #s := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i : Fin n, if i ∈ s then 1 else 0) = #s := by simp
      have h2 : (∑ i : Fin n, if i + 1 ∈ s then 1 else 0) = #s :=
        (Fintype.sum_equiv (Equiv.addRight (1 : Fin n))
          (fun i ↦ if i + 1 ∈ s then 1 else 0)
          (fun i ↦ if i ∈ s then 1 else 0) fun _ ↦ rfl).trans h1
      rw [h1, h2, two_mul]
    omega
  · have h1 : (1 : Fin n).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have h2v : (2 : Fin n).val = 2 := by
      change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
    have h02_ne : (0 : Fin n) ≠ 2 := fun heq ↦ by
      have hv := congrArg Fin.val heq
      rw [Fin.val_zero, h2v] at hv
      omega
    have h02 : D.IsSimpleIndepSet (({0, (2 : Fin n)} : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isSimpleIndepSet_pair]
      intro _
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have hv := congrArg Fin.val heq
        rw [Fin.val_add, Fin.val_zero, Nat.zero_add, h1, h2v, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · have hv := congrArg Fin.val heq
        rw [Fin.val_add, Fin.val_zero, h1, h2v, Nat.mod_eq_of_lt (by omega)] at hv
        omega
    have hle := h02.card_le_indepNum
    rwa [Finset.card_pair h02_ne] at hle

/-- Positive realization and `3d`-sharpness witness on `Fin 4`: the directed `4`-cycle
`0 → 1 → 2 → 3 → 0` is oriented, has `indepNum = 2`, `minOutDegree = 1`, `Fintype.card (Fin 4) =
4 ≤ 4 * 1`, and `egirth = 4`, witnessing exact realization of
`IsOriented.egirth_le_four_of_indepNum_le_two` and strictness of `Fintype.card V ≤ 3 * d` in
`IsOriented.egirth_le_three_of_indepNum_le_two`. -/
theorem exists_fin_four_isOriented_indepNum_two_minOutDegree_one_egirth_four :
    ∃ D : Digraph (Fin 4), D.IsOriented ∧ D.indepNum = 2 ∧ D.minOutDegree = 1 ∧
      D.egirth = 4 := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦ v = u + 1⟩
  have hor : D.IsOriented := by
    rw [isOriented_iff]
    intro u v
    change v = u + 1 → ¬ u = v + 1
    fin_cases u <;> fin_cases v <;> decide
  have hind : D.indepNum = 2 := succCycle_indepNum_two le_rfl (by omega)
  have hd : D.minOutDegree = 1 := by
    have hall : ∀ v : Fin 4, D.outDegree v = 1 := fun v ↦ by
      rw [outDegree_eq_card_filter]
      fin_cases v <;> decide
    refine le_antisymm ((D.minOutDegree_le 0).trans_eq (hall 0))
      (le_minOutDegree_iff.mpr fun v ↦ (hall v).ge)
  have heg : D.egirth = 4 := by
    refine le_antisymm (hor.egirth_le_four_of_indepNum_le_two hind.le le_rfl hd.symm.le
      (by simp)) (le_egirth_iff.mpr fun v c hc ↦ ?_)
    have hpos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
    have hv_lt := v.isLt
    have hmod := succCycle_walk_mod (n := 4) (by omega) c
    exact_mod_cast show 4 ≤ c.length by omega
  exact ⟨D, hor, hind, hd, heg⟩

/-- Sharpness witness for `Fintype.card V ≤ 4 * d` on `Fin 5`: the directed `5`-cycle is
oriented, has `indepNum = 2`, `minOutDegree = 1`, `Fintype.card (Fin 5) = 5`, and `egirth = 5 > 4`.
-/
theorem exists_fin_five_isOriented_indepNum_two_minOutDegree_one_egirth_five :
    ∃ D : Digraph (Fin 5), D.IsOriented ∧ D.indepNum = 2 ∧ D.minOutDegree = 1 ∧
      D.egirth = 5 := by
  let D : Digraph (Fin 5) := ⟨fun u v ↦ v = u + 1⟩
  have hor : D.IsOriented := by
    rw [isOriented_iff]
    intro u v
    change v = u + 1 → ¬ u = v + 1
    fin_cases u <;> fin_cases v <;> decide
  have hind : D.indepNum = 2 := succCycle_indepNum_two (by omega) le_rfl
  have hd : D.minOutDegree = 1 := by
    have hall : ∀ v : Fin 5, D.outDegree v = 1 := fun v ↦ by
      rw [outDegree_eq_card_filter]
      fin_cases v <;> decide
    refine le_antisymm ((D.minOutDegree_le 0).trans_eq (hall 0))
      (le_minOutDegree_iff.mpr fun v ↦ (hall v).ge)
  have heg : D.egirth = 5 := by
    refine le_antisymm ?_ (le_egirth_iff.mpr fun v c hc ↦ ?_)
    · have hnot : ¬ D.IsAcyclic := fun h ↦
        h 0 (((((TransGen.single (by decide : D.Adj 0 1)).tail (by decide : D.Adj 1 2)).tail
          (by decide : D.Adj 2 3)).tail (by decide : D.Adj 3 4)).tail (by decide : D.Adj 4 0))
      have hle := egirth_le_two_mul_indepNum_add_one hnot
      rwa [hind] at hle
    · have hpos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
      have hv_lt := v.isLt
      have hmod := succCycle_walk_mod (n := 5) (by omega) c
      exact_mod_cast show 5 ≤ c.length by omega
  exact ⟨D, hor, hind, hd, heg⟩

/-- Non-oriented loopless witness on `Fin 3`: adding the tail arc `2 → 0` to a `2`-cycle `0 ↔ 1`
gives a loopless non-oriented digraph with `indepNum = 2`, `minOutDegree = 1`, `Fintype.card (Fin 3)
= 3 ≤ 3 * 1`, and `egirth = 2`. -/
theorem exists_fin_three_not_isOriented_egirth_two :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ ¬ D.IsOriented ∧ D.indepNum = 2 ∧
      D.minOutDegree = 1 ∧ D.egirth = 2 := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0)⟩
  have hloop : D.IsLoopless := fun v ↦ by fin_cases v <;> decide
  have hnor : ¬ D.IsOriented := fun h ↦ h (by decide : D.Adj 0 1) (by decide : D.Adj 1 0)
  have hind : D.indepNum = 2 := by
    refine le_antisymm (indepNum_le_iff.mpr fun s hs ↦ ?_) ?_
    · rw [isSimpleIndepSet_iff] at hs
      by_contra hlt
      have h3 : #s = 3 := by
        have := Finset.card_le_univ s
        rw [Fintype.card_fin] at this
        omega
      have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s h3
      subst hs_univ
      exact hs (by simp) (by simp) (by decide) (by decide : D.Adj 0 1)
    · have h12 : D.IsSimpleIndepSet (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
        rw [Finset.coe_insert, Finset.coe_singleton, isSimpleIndepSet_pair]
        intro _
        exact ⟨by decide, by decide⟩
      simpa using h12.card_le_indepNum
  have hd : D.minOutDegree = 1 := by
    have hall : ∀ v : Fin 3, D.outDegree v = 1 := fun v ↦ by
      rw [outDegree_eq_card_filter]
      fin_cases v <;> decide
    refine le_antisymm ((D.minOutDegree_le 0).trans_eq (hall 0))
      (le_minOutDegree_iff.mpr fun v ↦ (hall v).ge)
  have heg : D.egirth = 2 :=
    le_antisymm (egirth_le_two_of_not_isOriented hnor) hloop.two_le_egirth
  exact ⟨D, hloop, hnor, hind, hd, heg⟩

end Witnesses

end Digraph
