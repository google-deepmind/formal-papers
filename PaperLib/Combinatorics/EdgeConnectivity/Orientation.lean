/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.EdgeConnectivity.SplittingOff
public import TauCeti.Combinatorics.Graph.Connectivity.CutCapacity
public import TauCeti.Combinatorics.Graph.Orientation.StronglyConnected
public import TauCeti.Combinatorics.Network.Connectivity.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Strong Orientations of Graphs and Nash–Williams's Theorem

This module proves Nash–Williams's strong orientation theorem (1960) for finite multigraphs and
simple graphs: a finite graph admits a `k`-arc-strong orientation if and only if it is
`(2 * k)`-edge-connected.

The development proceeds in four parts:
1. **Converse direction (arbitrary multigraphs, no finiteness)**: if an orientation `o` of a
   multigraph `G` is `k`-arc-strong, then `G` is `(2 * k)`-edge-connected.
2. **Finite cut characterization of `k`-arc-strength**: on a finite multigraph, `o.Hom` is
   `k`-arc-strong if and only if every proper nonempty vertex subset `S` has at least `k` oriented
   edges leaving `S`.
3. **Weight-level Nash–Williams decomposition**: combining Mader's lemma, minimal-weight
   extraction, and Lovász's even-degree splitting-off from
   `PaperLib.Combinatorics.EdgeConnectivity.SplittingOff` with directed back-lifting, every
   `(2 * k)`-cut-connected weight `w : Sym2 V → ℕ` decomposes into directed arc weights
   `a : V → V → ℕ` with all proper nonempty out-cuts at least `k`.
4. **Nash–Williams orientation theorems and concrete witnesses**: lifting the directed weight
   decomposition to `Graph.Orientation` yields Nash–Williams's theorem for finite multigraphs and,
   via `Graph.ofSimpleGraph` and `DoubledQuiver.OrientedQuiver`, for finite simple graphs
   (recovering Robbins' theorem at `k = 1`), accompanied by non-vacuity and sharpness witnesses on
   `K_5`, `K_4`, `C_4`, `P_3`, `⊥` on `Fin 2`, and a `4`-edge-connected banana multigraph.

## Main declarations

* `Graph.Orientation.isEdgeReachable_two_mul_of_isArcReachable`: local `(2 * k)`-edge-reachability
  from mutual `k`-arc-reachability, without finiteness hypotheses.
* `Graph.Orientation.isEdgeConnected_two_mul_of_isArcStrong`: converse direction of Nash–Williams's
  theorem without finiteness hypotheses.
* `Graph.Orientation.isArcStrong_iff_forall_cut`,
  `Graph.Orientation.isArcStrong_iff_forall_finset_cut`,
  `Graph.Orientation.isArcStrong_iff_forall_cut_out_in`: cut characterizations of `k`-arc-strength
  for orientations of finite multigraphs.
* `Sym2.exists_directedWeight_of_le_pairCutCapacity`: weight-level Nash–Williams decomposition.
* `Graph.IsEdgeConnected.le_pairCutCapacity_pairCapacity`,
  `Graph.exists_isArcStrong_orientation_of_isEdgeConnected`,
  `Graph.exists_isArcStrong_orientation_iff`: **Nash–Williams's orientation theorem** for finite
  multigraphs, and `Graph.exists_stronglyConnected_orientation_of_isEdgeConnected_two` at `k = 1`.
* `Graph.Orientation.isArcReachable_orientedQuiver_iff`,
  `Graph.Orientation.isArcStrong_orientedQuiver_iff`: transport of `k`-arc-reachability and
  `k`-arc-strength to `TauCeti.DoubledQuiver.OrientedQuiver`.
* `SimpleGraph.exists_isArcStrong_graphOrientation_iff`,
  `SimpleGraph.exists_isArcStrong_orientation_of_isEdgeConnected`,
  `SimpleGraph.exists_isArcStrong_orientation_iff`,
  `SimpleGraph.exists_stronglyConnected_orientation_of_isEdgeConnected_two`: **Nash–Williams's
  orientation theorem** for finite simple graphs.
* Non-vacuity and sharpness witnesses: `SimpleGraph.exists_isArcStrong_orientation_top_fin_five`,
  `SimpleGraph.exists_isArcStrong_orientation_top_fin_four`,
  `SimpleGraph.not_exists_isArcStrong_two_orientation_top_fin_four`,
  `SimpleGraph.exists_isArcStrong_orientation_cycleGraph_four`,
  `SimpleGraph.not_exists_isArcStrong_two_orientation_cycleGraph_four`,
  `SimpleGraph.not_exists_isArcStrong_one_orientation_pathGraph_three`,
  `SimpleGraph.exists_isArcStrong_zero_and_not_one_bot_fin_two`,
  `Graph.exists_isArcStrong_two_and_not_three_banana_four`.

## References

* János Barát, Zoltán L. Blázsik, *Improved upper bound on the Frank number of
  $3$-edge-connected graphs*, arXiv:2305.19050 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset TauCeti

universe u v

/-! ### Converse direction and finite cut characterization for multigraph orientations -/

namespace Graph.Orientation

section Converse

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Two actual vertices that are mutually `k`-arc-reachable in an orientation `o` are
`(2 * k)`-edge-reachable in the underlying multigraph `G`. No finiteness is needed. -/
theorem isEdgeReachable_two_mul_of_isArcReachable (o : G.Orientation) {k : ℕ} {x y : V(G)}
    (hxy : TauCeti.IsArcReachable o.Hom k x y) (hyx : TauCeti.IsArcReachable o.Hom k y x) :
    G.IsEdgeReachable (2 * k) x.val y.val := by
  classical
  rw [Graph.isEdgeReachable_def]
  intro F hF
  by_contra hnot
  have hFfin : F.Finite := Set.encard_lt_top_iff.mp (hF.trans (ENat.natCast_lt_top (2 * k)))
  let F_fin : Finset β := hFfin.toFinset
  have hFcard : #F_fin < 2 * k := by
    rw [← Nat.cast_lt (α := ℕ∞), ← hFfin.encard_eq_coe_toFinset_card]
    exact hF
  let T : Set α := {z | (G.deleteEdges F).Reachable x.val z}
  have hxT : x.val ∈ T := Graph.Reachable.refl (by simp)
  have hyT : y.val ∉ T := hnot
  have hTF : G.edgeCut T ⊆ F := G.edgeCut_setOf_reachable_deleteEdges_subset F x.val
  let emb : o.TotalHom ↪ β := ⟨fun a ↦ a.2.2.edge.val, o.totalHom_edge_val_injective⟩
  let A : Finset o.TotalHom := F_fin.preimage emb emb.injective.injOn
  have hAcard : #A ≤ #F_fin := by
    rw [← Finset.card_image_of_injective A emb.injective]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr fun a ha ↦ Finset.mem_preimage.mp ha)
  let S : Set V(G) := {z : V(G) | z.val ∈ T}
  let A_out : Finset o.TotalHom := A.filter fun a ↦ a.1 ∈ S ∧ a.2.1 ∉ S
  let A_in : Finset o.TotalHom := A.filter fun a ↦ a.1 ∉ S ∧ a.2.1 ∈ S
  have hdisj : Disjoint A_out A_in := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [A_out, A_in, Finset.mem_filter] at ha1 ha2
    exact ha2.2.1 ha1.2.1
  have hsum : #A_out + #A_in ≤ #A := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  have hout : k ≤ #A_out := by
    refine hxy.le_card (C := S) hxT hyT fun v w a hv hw ↦ ?_
    have haF : a.edge.val ∈ F := hTF (Graph.mem_edgeCut_iff.mpr ⟨v.val, w.val, a.isLink, hv, hw⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr (hFfin.mem_toFinset.mpr haF), hv, hw⟩
  have hin : k ≤ #A_in := by
    refine hyx.le_card (C := Sᶜ) hyT (by simpa [S] using hxT) fun v w a hv hw ↦ ?_
    have hwS : w ∈ S := by simpa [S] using hw
    have hvS : v ∉ S := by simpa [S] using hv
    have haF : a.edge.val ∈ F :=
      hTF (Graph.mem_edgeCut_iff.mpr ⟨w.val, v.val, a.isLink.symm, hwS, hvS⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr (hFfin.mem_toFinset.mpr haF), hvS, hwS⟩
  omega

/-- **Converse of Nash–Williams's theorem**: if a multigraph `G` admits a `k`-arc-strong
orientation, then `G` is `(2 * k)`-edge-connected. No finiteness assumption is needed. -/
theorem isEdgeConnected_two_mul_of_isArcStrong (o : G.Orientation) {k : ℕ}
    (ho : TauCeti.IsArcStrong o.Hom k) : G.IsEdgeConnected (2 * k) := by
  rw [Graph.isEdgeConnected_def]
  intro x hx y hy
  exact o.isEdgeReachable_two_mul_of_isArcReachable
    (ho.isArcReachable ⟨x, hx⟩ ⟨y, hy⟩) (ho.isArcReachable ⟨y, hy⟩ ⟨x, hx⟩)

end Converse

section CutCharacterization

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Finite cut characterization of `k`-arc-strength**: an orientation `o` of a finite
multigraph `G` is `k`-arc-strong if and only if every proper nonempty vertex subset `S` has at
least `k` actual edges oriented out of `S`. -/
theorem isArcStrong_iff_forall_cut [Finite V(G)] [Finite E(G)] (o : G.Orientation) (k : ℕ) :
    TauCeti.IsArcStrong o.Hom k ↔
      ∀ S : Finset V(G), S.Nonempty → (∃ v, v ∉ S) →
        k ≤ ({e : E(G) | o.tail e ∈ S ∧ o.head e ∉ S} : Set E(G)).ncard := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite _
  let _ : Fintype E(G) := Fintype.ofFinite _
  rw [TauCeti.isArcStrong_def]
  constructor
  · intro ho S ⟨s, hs⟩ ⟨t, ht⟩
    let C_edges : Finset E(G) := Finset.univ.filter fun e ↦ o.tail e ∈ S ∧ o.head e ∉ S
    let F : Finset o.TotalHom := C_edges.map o.totalHomEquiv.symm.toEmbedding
    have hle : k ≤ #F := by
      refine (ho s t).le_card (C := (S : Set V(G))) hs ht fun v w a hv hw ↦ ?_
      refine Finset.mem_map.mpr ⟨a.edge, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa only [a.tail_eq] using Finset.mem_coe.mp hv,
        by simpa only [a.head_eq] using Finset.mem_coe.not.mp hw⟩, ?_⟩
      exact o.totalHomEquiv.symm_apply_eq.mpr (o.totalHomEquiv_apply ⟨v, w, a⟩).symm
    have hcard : #F = ({e : E(G) | o.tail e ∈ S ∧ o.head e ∉ S} : Set E(G)).ncard := by
      rw [Finset.card_map, ← Set.ncard_coe_finset]
      congr 1; ext e; simp [C_edges]
    rwa [← hcard]
  · intro hcut s t
    rw [TauCeti.isArcReachable_def]
    intro F hF
    by_contra hnot
    let S : Finset V(G) := Finset.univ.filter fun v ↦
      TauCeti.ReachableWithout (F : Set o.TotalHom) s v
    have hs : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, TauCeti.ReachableWithout.refl _ _⟩
    have ht : t ∉ S := fun htS ↦ hnot (Finset.mem_filter.mp htS).2
    have hsub : {e : E(G) | o.tail e ∈ S ∧ o.head e ∉ S} ⊆
        o.totalHomEquiv '' (F : Set o.TotalHom) := by
      rintro e ⟨he_tail, he_head⟩
      refine ⟨o.totalHomEquiv.symm e, ?_, o.totalHomEquiv.apply_symm_apply e⟩
      by_contra heF
      rw [Finset.mem_coe, o.totalHomEquiv_symm_apply] at heF
      exact he_head (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp he_tail).2.tail (o.arrow e) (Finset.mem_coe.not.mpr heF)⟩)
    have hle := hcut S ⟨s, hs⟩ ⟨t, ht⟩
    have hcard : ({e : E(G) | o.tail e ∈ S ∧ o.head e ∉ S} : Set E(G)).ncard ≤ #F := by
      calc ({e : E(G) | o.tail e ∈ S ∧ o.head e ∉ S} : Set E(G)).ncard
          ≤ (o.totalHomEquiv '' (F : Set o.TotalHom)).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = #F := by
            rw [Set.ncard_image_of_injective _ o.totalHomEquiv.injective, Set.ncard_coe_finset]
    omega

/-- Finite `Finset`-card form of `Graph.Orientation.isArcStrong_iff_forall_cut`. -/
theorem isArcStrong_iff_forall_finset_cut [Fintype V(G)] [Fintype E(G)] [DecidableEq V(G)]
    (o : G.Orientation) (k : ℕ) :
    TauCeti.IsArcStrong o.Hom k ↔
      ∀ S : Finset V(G), S.Nonempty → Sᶜ.Nonempty →
        k ≤ #{e : E(G) | o.tail e ∈ S ∧ o.head e ∉ S} := by
  rw [o.isArcStrong_iff_forall_cut]
  refine forall_congr' fun S ↦ forall_congr' fun _ ↦ ?_
  have hne : (∃ v, v ∉ S) ↔ Sᶜ.Nonempty := by simp [Finset.Nonempty]
  have hcard : ({e : E(G) | o.tail e ∈ S ∧ o.head e ∉ S} : Set E(G)).ncard =
      #{e : E(G) | o.tail e ∈ S ∧ o.head e ∉ S} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  rw [hne, hcard]

/-- Equivalent out-and-in cut characterization of `k`-arc-strength on a finite multigraph. -/
theorem isArcStrong_iff_forall_cut_out_in [Fintype V(G)] [Fintype E(G)] [DecidableEq V(G)]
    (o : G.Orientation) (k : ℕ) :
    TauCeti.IsArcStrong o.Hom k ↔
      ∀ S : Finset V(G), S.Nonempty → Sᶜ.Nonempty →
        k ≤ #{e : E(G) | o.tail e ∈ S ∧ o.head e ∉ S} ∧
          k ≤ #{e : E(G) | o.head e ∈ S ∧ o.tail e ∉ S} := by
  rw [o.isArcStrong_iff_forall_finset_cut]
  constructor
  · intro h S hS hSc
    refine ⟨h S hS hSc, ?_⟩
    convert h Sᶜ hSc (by simpa using hS) using 2
    ext e; simp [and_comm]
  · intro h S hS hSc
    exact (h S hS hSc).1

end CutCharacterization

end Graph.Orientation

/-! ### Weight-level Nash–Williams decomposition -/

namespace Sym2

section WeightDecomposition

variable {V : Type u}

private lemma backlift_arc_step [Fintype V] [DecidableEq V]
    (a₁ : V → V → ℕ) {s p q : V} (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s)
    (hpq_pos : 1 ≤ a₁ p q) :
    let a : V → V → ℕ := fun x y ↦
      (if x = p ∧ y = q then a₁ p q - 1 else a₁ x y) +
        (if x = p ∧ y = s then 1 else 0) + (if x = s ∧ y = q then 1 else 0)
    (∀ x, a₁ x x = 0 → a x x = 0) ∧
    (∀ x y, x ≠ y → a x y + a y x + (if s(x, y) = s(p, q) then 1 else 0) =
      (a₁ x y + a₁ y x) + (if s(x, y) = s(s, p) then 1 else 0) +
        (if s(x, y) = s(s, q) then 1 else 0)) ∧
    ((∑ x ∈ ({s}ᶜ : Finset V), a s x) = (∑ x ∈ ({s}ᶜ : Finset V), a₁ s x) + 1) ∧
    ((∑ x ∈ ({s}ᶜ : Finset V), a x s) = (∑ x ∈ ({s}ᶜ : Finset V), a₁ x s) + 1) ∧
    (∀ X : Finset V, s ∉ X →
      ∑ x ∈ X, ∑ y ∈ Xᶜ, a₁ x y ≤ ∑ x ∈ X, ∑ y ∈ Xᶜ, a x y ∧
      ∑ x ∈ Xᶜ, ∑ y ∈ X, a₁ x y ≤ ∑ x ∈ Xᶜ, ∑ y ∈ X, a x y) := by
  intro a
  refine ⟨fun x hxx ↦ ?_, fun x y _ ↦ ?_, ?_, ?_, fun X hsX ↦ ?_⟩
  · by_cases hxp : x = p <;> by_cases hxq : x = q <;> by_cases hxs : x = s <;> simp_all [a]
  · have h1 : (if x = p ∧ y = q then a₁ p q - 1 else a₁ x y) +
        (if y = p ∧ x = q then a₁ p q - 1 else a₁ y x) +
        (if s(x, y) = s(p, q) then 1 else 0) = a₁ x y + a₁ y x := by
      by_cases hxy1 : x = p ∧ y = q
      · rcases hxy1 with ⟨rfl, rfl⟩
        have h2 : ¬ (y = x ∧ x = y) := fun h ↦ hpq h.2
        simp [h2]; omega
      · by_cases hxy2 : y = p ∧ x = q
        · rcases hxy2 with ⟨rfl, rfl⟩
          simp [hxy1, Sym2.eq_swap]; omega
        · have hne : s(x, y) ≠ s(p, q) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxy1 ⟨rfl, rfl⟩
            · exact hxy2 ⟨rfl, rfl⟩
          simp [hxy1, hxy2, hne]
    have h2 : (if x = p ∧ y = s then 1 else 0) + (if y = p ∧ x = s then 1 else 0) =
        (if s(x, y) = s(s, p) then 1 else 0) := by
      by_cases hxy1 : x = p ∧ y = s
      · rcases hxy1 with ⟨rfl, rfl⟩
        have : ¬ (y = x ∧ x = y) := fun h ↦ hps h.2
        simp [this, Sym2.eq_swap]
      · by_cases hxy2 : y = p ∧ x = s
        · rcases hxy2 with ⟨rfl, rfl⟩; simp [hxy1]
        · have hne : s(x, y) ≠ s(s, p) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxy2 ⟨rfl, rfl⟩
            · exact hxy1 ⟨rfl, rfl⟩
          simp [hxy1, hxy2, hne]
    have h3 : (if x = s ∧ y = q then 1 else 0) + (if y = s ∧ x = q then 1 else 0) =
        (if s(x, y) = s(s, q) then 1 else 0) := by
      by_cases hxy1 : x = s ∧ y = q
      · rcases hxy1 with ⟨rfl, rfl⟩
        have : ¬ (y = x ∧ x = y) := fun h ↦ hqs h.1
        simp [this]
      · by_cases hxy2 : y = s ∧ x = q
        · rcases hxy2 with ⟨rfl, rfl⟩; simp [hxy1, Sym2.eq_swap]
        · have hne : s(x, y) ≠ s(s, q) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxy1 ⟨rfl, rfl⟩
            · exact hxy2 ⟨rfl, rfl⟩
          simp [hxy1, hxy2, hne]
    dsimp only [a]; omega
  · have hadd : ∀ x ∈ ({s}ᶜ : Finset V), a s x = a₁ s x + (if x = q then 1 else 0) := by
      intro x hx
      have hxs : x ≠ s := by simpa using hx
      simp [a, hps.symm]
    rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [hqs]
  · have hadd : ∀ x ∈ ({s}ᶜ : Finset V), a x s = a₁ x s + (if x = p then 1 else 0) := by
      intro x hx
      have hxs : x ≠ s := by simpa using hx
      simp [a, hqs.symm, hxs]
    rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [hps]
  · have hstep : ∀ (A B : Finset V) (u₀ v₀ : V), u₀ ∈ A → v₀ ∈ B →
        (∑ x ∈ A, ∑ y ∈ B, if x = p ∧ y = q then a₁ p q - 1 else a₁ x y) +
          (∑ x ∈ A, ∑ y ∈ B, if x = u₀ ∧ y = v₀ then 1 else 0) ≥
        ∑ x ∈ A, ∑ y ∈ B, a₁ x y := by
      intro A B u₀ v₀ hu₀ hv₀
      have hite : (∑ x ∈ A, ∑ y ∈ B, if x = u₀ ∧ y = v₀ then 1 else 0) = 1 := by
        have hrow : ∀ x ∈ A, (∑ y ∈ B, if x = u₀ ∧ y = v₀ then 1 else 0) =
            if x = u₀ then 1 else 0 := by
          intro x _; by_cases hx : x = u₀ <;> simp [hx, Finset.sum_ite_eq', hv₀]
        rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq']; simp [hu₀]
      by_cases hpA : p ∈ A <;> by_cases hqB : q ∈ B
      · have hpq_mem : (p, q) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨hpA, hqB⟩
        rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product',
          ← Finset.add_sum_erase (A ×ˢ B) _ hpq_mem,
          ← Finset.add_sum_erase (A ×ˢ B) (fun z ↦ a₁ z.1 z.2) hpq_mem]
        have hrest : ∑ z ∈ (A ×ˢ B).erase (p, q),
            (if z.1 = p ∧ z.2 = q then a₁ p q - 1 else a₁ z.1 z.2) =
            ∑ z ∈ (A ×ˢ B).erase (p, q), a₁ z.1 z.2 := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hne : z ≠ (p, q) := (Finset.mem_erase.mp hz).1
          have hne' : ¬ (z.1 = p ∧ z.2 = q) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
          simp [hne']
        rw [← Finset.sum_product'] at hite
        rw [hrest, hite]; simp only [true_and, ↓reduceIte]; omega
      · have hle : ∑ x ∈ A, ∑ y ∈ B, a₁ x y ≤
            ∑ x ∈ A, ∑ y ∈ B, (if x = p ∧ y = q then a₁ p q - 1 else a₁ x y) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦ by
            have : ¬ (x = p ∧ y = q) := by rintro ⟨rfl, rfl⟩; exact hqB hy
            simp [this]
        omega
      · have hle : ∑ x ∈ A, ∑ y ∈ B, a₁ x y ≤
            ∑ x ∈ A, ∑ y ∈ B, (if x = p ∧ y = q then a₁ p q - 1 else a₁ x y) :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y _ ↦ by
            have : ¬ (x = p ∧ y = q) := by rintro ⟨rfl, rfl⟩; exact hpA hx
            simp [this]
        omega
      · have hle : ∑ x ∈ A, ∑ y ∈ B, a₁ x y ≤
            ∑ x ∈ A, ∑ y ∈ B, (if x = p ∧ y = q then a₁ p q - 1 else a₁ x y) :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y _ ↦ by
            have : ¬ (x = p ∧ y = q) := by rintro ⟨rfl, rfl⟩; exact hpA hx
            simp [this]
        omega
    have hsXc : s ∈ Xᶜ := Finset.mem_compl.mpr hsX
    refine ⟨?_, ?_⟩
    · by_cases hpX : p ∈ X
      · have h1 := hstep X Xᶜ p s hpX hsXc
        have hsum_a : (∑ x ∈ X, ∑ y ∈ Xᶜ, (if x = p ∧ y = q then a₁ p q - 1 else a₁ x y)) +
            (∑ x ∈ X, ∑ y ∈ Xᶜ, if x = p ∧ y = s then 1 else 0) ≤
            ∑ x ∈ X, ∑ y ∈ Xᶜ, a x y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y _ ↦ by dsimp only [a]; omega
        omega
      · refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y _ ↦ ?_
        have hne : ¬ (x = p ∧ y = q) := by rintro ⟨rfl, rfl⟩; exact hpX hx
        dsimp only [a]; simp [hne]; omega
    · by_cases hqX : q ∈ X
      · have h1 := hstep Xᶜ X s q hsXc hqX
        have hsum_a : (∑ x ∈ Xᶜ, ∑ y ∈ X, (if x = p ∧ y = q then a₁ p q - 1 else a₁ x y)) +
            (∑ x ∈ Xᶜ, ∑ y ∈ X, if x = s ∧ y = q then 1 else 0) ≤
            ∑ x ∈ Xᶜ, ∑ y ∈ X, a x y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y _ ↦ by dsimp only [a]; omega
        omega
      · refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦ ?_
        have hne : ¬ (x = p ∧ y = q) := by rintro ⟨rfl, rfl⟩; exact hqX hy
        dsimp only [a]; simp [hne]; omega

private theorem exists_directedWeight_zero_at_vertex [Fintype V] [DecidableEq V]
    {k : ℕ} (s : V)
    (ih_sub : ∀ (w' : Sym2 {x : V // x ≠ s} → ℕ),
      (∀ X' : Finset {x : V // x ≠ s}, X'.Nonempty → X'ᶜ.Nonempty →
        2 * k ≤ pairCutCapacity w' X') →
      ∃ a' : {x : V // x ≠ s} → {x : V // x ≠ s} → ℕ,
        (∀ x, a' x x = 0) ∧ (∀ x y, x ≠ y → a' x y + a' y x = w' s(x, y)) ∧
        ∀ X' : Finset {x : V // x ≠ s}, X'.Nonempty → X'ᶜ.Nonempty →
          k ≤ ∑ u ∈ X', ∑ v ∈ X'ᶜ, a' u v)
    (w : Sym2 V → ℕ) (hwdiag : ∀ x, w s(x, x) = 0) (hdeg : pairCutCapacity w {s} = 2 * 0)
    (hcut : ∀ X : Finset V, s ∉ X → X.Nonempty → (Xᶜ.erase s).Nonempty →
      2 * k ≤ pairCutCapacity w X) :
    ∃ a : V → V → ℕ,
      (∀ x, a x x = 0) ∧ (∀ x y, x ≠ y → a x y + a y x = w s(x, y)) ∧
      (∑ v ∈ ({s}ᶜ : Finset V), a s v = 0) ∧
      (∑ u ∈ ({s}ᶜ : Finset V), a u s = 0) ∧
      ∀ X : Finset V, s ∉ X → X.Nonempty → (Xᶜ.erase s).Nonempty →
        k ≤ ∑ u ∈ X, ∑ v ∈ Xᶜ, a u v ∧ k ≤ ∑ u ∈ Xᶜ, ∑ v ∈ X, a u v := by
  have hws_zero : ∀ v : V, w s(s, v) = 0 := by
    intro v
    by_cases hvs : v = s
    · subst hvs; exact hwdiag v
    · have hsum := pairCutCapacity_singleton_eq w s
      rw [hdeg, Nat.mul_zero, eq_comm, Finset.sum_eq_zero_iff] at hsum
      exact hsum v (Finset.mem_compl.mpr (by simpa using hvs))
  let V' := {x : V // x ≠ s}
  let w' : Sym2 V' → ℕ := fun p ↦ w (Sym2.map Subtype.val p)
  have hcut' : ∀ X' : Finset V', X'.Nonempty → X'ᶜ.Nonempty → 2 * k ≤ pairCutCapacity w' X' := by
    intro X' hX'ne hX'cne
    let X : Finset V := X'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hsX : s ∉ X := by
      simp only [X, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hxs; exact x.property hxs
    have hXce : (Xᶜ.erase s).Nonempty := by
      obtain ⟨y, hy⟩ := hX'cne
      refine ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_compl.mpr ?_⟩⟩
      simp only [X, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x hx hxy; exact (Finset.mem_compl.mp hy) (Subtype.ext hxy ▸ hx)
    have hle := hcut X hsX (hX'ne.map : X.Nonempty) hXce
    have heq : pairCutCapacity w X = pairCutCapacity w' X' := by
      classical
      rw [pairCutCapacity_def, pairCutCapacity_def]
      let ι : Sym2 V' ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
      let S₀ : Finset (Sym2 V') := Finset.univ.filter fun q ↦ q.Crosses (X' : Set V')
      let S₁ : Finset (Sym2 V) := Finset.univ.filter fun p ↦ p.Crosses (X : Set V) ∧ s ∉ p
      have him : S₀.map ι = S₁ := by
        ext p
        induction p using Sym2.inductionOn with
        | _ x y =>
          simp only [S₀, S₁, ι, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Sym2.crosses_mk_iff, Finset.mem_coe, Sym2.mem_iff,
            not_or]
          constructor
          · rintro ⟨q, hq, hqm⟩
            induction q using Sym2.inductionOn with
            | _ a b =>
              change s(a.val, b.val) = s(x, y) at hqm
              simp only [Sym2.crosses_mk_iff, Finset.mem_coe] at hq
              rw [Sym2.eq_iff] at hqm
              rcases hqm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases hq with ⟨ha, hb⟩ | ⟨hb, ha⟩
                · exact ⟨Or.inl ⟨Finset.mem_map.mpr ⟨a, ha, rfl⟩, fun h ↦ by
                    obtain ⟨c, hc, hca⟩ := Finset.mem_map.mp h
                    exact hb (Subtype.ext hca ▸ hc)⟩, ⟨a.property.symm, b.property.symm⟩⟩
                · exact ⟨Or.inr ⟨Finset.mem_map.mpr ⟨b, hb, rfl⟩, fun h ↦ by
                    obtain ⟨c, hc, hca⟩ := Finset.mem_map.mp h
                    exact ha (Subtype.ext hca ▸ hc)⟩, ⟨a.property.symm, b.property.symm⟩⟩
              · rcases hq with ⟨ha, hb⟩ | ⟨hb, ha⟩
                · exact ⟨Or.inr ⟨Finset.mem_map.mpr ⟨a, ha, rfl⟩, fun h ↦ by
                    obtain ⟨c, hc, hca⟩ := Finset.mem_map.mp h
                    exact hb (Subtype.ext hca ▸ hc)⟩, ⟨b.property.symm, a.property.symm⟩⟩
                · exact ⟨Or.inl ⟨Finset.mem_map.mpr ⟨b, hb, rfl⟩, fun h ↦ by
                    obtain ⟨c, hc, hca⟩ := Finset.mem_map.mp h
                    exact ha (Subtype.ext hca ▸ hc)⟩, ⟨b.property.symm, a.property.symm⟩⟩
          · rintro ⟨hcr, hxs, hys⟩
            refine ⟨s(⟨x, fun h ↦ hxs h.symm⟩, ⟨y, fun h ↦ hys h.symm⟩), ?_, rfl⟩
            rw [Sym2.crosses_mk_iff, Finset.mem_coe, Finset.mem_coe]
            dsimp only [X] at hcr
            rcases hcr with ⟨hx, hy⟩ | ⟨hy, hx⟩
            · obtain ⟨⟨a, ha_ne⟩, ha, hax⟩ := Finset.mem_map.mp hx
              dsimp only [Function.Embedding.coeFn_mk] at hax
              subst hax
              exact Or.inl ⟨ha, fun hb ↦
                hy (Finset.mem_map_of_mem (⟨Subtype.val, Subtype.val_injective⟩ : V' ↪ V) hb)⟩
            · obtain ⟨⟨b, hb_ne⟩, hb, hby⟩ := Finset.mem_map.mp hy
              dsimp only [Function.Embedding.coeFn_mk] at hby
              subst hby
              exact Or.inr ⟨hb, fun ha ↦
                hx (Finset.mem_map_of_mem (⟨Subtype.val, Subtype.val_injective⟩ : V' ↪ V) ha)⟩
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hsub : S₁ ⊆ Finset.univ.filter fun p : Sym2 V ↦ p.Crosses (X : Set V) :=
        fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
      have hzero : ∀ p ∈ Finset.univ.filter (fun p : Sym2 V ↦ p.Crosses (X : Set V)),
          p ∉ S₁ → w p = 0 := by
        intro p hp hp1
        have hsp : s ∈ p := by
          by_contra hns
          exact hp1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2, hns⟩)
        have heq_p : p = s(s, Sym2.Mem.other hsp) := (Sym2.other_spec hsp).symm
        rw [heq_p]; exact hws_zero _
      rw [← Finset.sum_subset hsub hzero, ← him, Finset.sum_map]
      rfl
    omega
  obtain ⟨a', ha'diag, ha'sum, ha'cut⟩ := ih_sub w' hcut'
  let a : V → V → ℕ := fun x y ↦
    if hx : x = s then 0 else if hy : y = s then 0 else a' ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨a, fun x ↦ ?_, fun x y hxy ↦ ?_, ?_, ?_, fun X hsX hXne hXce ↦ ?_⟩
  · by_cases hx : x = s <;> simp [a, hx, ha'diag]
  · by_cases hx : x = s
    · subst hx; simp [a, hxy.symm, hws_zero y]
    · by_cases hy : y = s
      · subst hy; rw [Sym2.eq_swap, hws_zero x]; simp [a, hx]
      · simpa [a, hx, hy, w'] using
          ha'sum ⟨x, hx⟩ ⟨y, hy⟩ (fun h ↦ hxy (congrArg Subtype.val h))
  · refine Finset.sum_eq_zero fun v _ ↦ by simp [a]
  · refine Finset.sum_eq_zero fun u _ ↦ by simp [a]
  · let X' : Finset V' := Finset.univ.filter fun x : V' ↦ x.val ∈ X
    have hX'ne : X'.Nonempty := by
      obtain ⟨u, hu⟩ := hXne
      exact ⟨⟨u, fun h ↦ hsX (h ▸ hu)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    have hX'cne : X'ᶜ.Nonempty := by
      obtain ⟨v, hv⟩ := hXce
      exact ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_compl.mpr fun h ↦
        (Finset.mem_compl.mp (Finset.mem_erase.mp hv).2) (Finset.mem_filter.mp h).2⟩
    have hX_map : X = X'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext z
      simp only [X', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun hz ↦ ⟨z, fun h ↦ hsX (h ▸ hz), hz, rfl⟩, fun ⟨_, _, hz, hzx⟩ ↦ hzx ▸ hz⟩
    have hXc_map : Xᶜ = insert s (X'ᶜ.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      ext z
      simp only [X', Finset.mem_compl, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Subtype.exists]
      by_cases hzs : z = s
      · subst hzs; simp [hsX]
      · simp [hzs]
    have hs_not_map : s ∉ X'ᶜ.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hxs; exact x.property hxs
    have hout_eq : (∑ u ∈ X, ∑ v ∈ Xᶜ, a u v) = ∑ u ∈ X', ∑ v ∈ X'ᶜ, a' u v := by
      rw [hXc_map, hX_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_insert hs_not_map, Finset.sum_map]
      dsimp only [Function.Embedding.coeFn_mk]
      rw [show a u.val s = 0 by simp [a, u.property], zero_add]
      refine Finset.sum_congr rfl fun v _ ↦ by simp [a, u.property, v.property]
    have hin_eq : (∑ u ∈ Xᶜ, ∑ v ∈ X, a u v) = ∑ u ∈ X'ᶜ, ∑ v ∈ X', a' u v := by
      rw [hXc_map, Finset.sum_insert hs_not_map, hX_map]
      have hsz : ∑ v ∈ X'.map ⟨Subtype.val, Subtype.val_injective⟩, a s v = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [a]
      rw [hsz, zero_add, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ ↦ by simp [a, u.property, v.property]
    have hcut_in : k ≤ ∑ u ∈ X'ᶜ, ∑ v ∈ X', a' u v := by
      simpa only [compl_compl] using ha'cut X'ᶜ hX'cne (by simpa only [compl_compl] using hX'ne)
    exact ⟨hout_eq ▸ ha'cut X' hX'ne hX'cne, hin_eq ▸ hcut_in⟩

private theorem exists_directedWeight_of_le_pairCutCapacity_at_vertex [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (s : V)
    (ih_sub : ∀ (w' : Sym2 {x : V // x ≠ s} → ℕ),
      (∀ X' : Finset {x : V // x ≠ s}, X'.Nonempty → X'ᶜ.Nonempty →
        2 * k ≤ pairCutCapacity w' X') →
      ∃ a' : {x : V // x ≠ s} → {x : V // x ≠ s} → ℕ,
        (∀ x, a' x x = 0) ∧ (∀ x y, x ≠ y → a' x y + a' y x = w' s(x, y)) ∧
        ∀ X' : Finset {x : V // x ≠ s}, X'.Nonempty → X'ᶜ.Nonempty →
          k ≤ ∑ u ∈ X', ∑ v ∈ X'ᶜ, a' u v) :
    ∀ (m : ℕ) (w : Sym2 V → ℕ),
      (∀ x, w s(x, x) = 0) → pairCutCapacity w {s} = 2 * m →
      (∀ X : Finset V, s ∉ X → X.Nonempty → (Xᶜ.erase s).Nonempty →
        2 * k ≤ pairCutCapacity w X) →
      ∃ a : V → V → ℕ,
        (∀ x, a x x = 0) ∧ (∀ x y, x ≠ y → a x y + a y x = w s(x, y)) ∧
        (∑ v ∈ ({s}ᶜ : Finset V), a s v = m) ∧
        (∑ u ∈ ({s}ᶜ : Finset V), a u s = m) ∧
        ∀ X : Finset V, s ∉ X → X.Nonempty → (Xᶜ.erase s).Nonempty →
          k ≤ ∑ u ∈ X, ∑ v ∈ Xᶜ, a u v ∧ k ≤ ∑ u ∈ Xᶜ, ∑ v ∈ X, a u v := by
  intro m
  induction m with
  | zero => exact exists_directedWeight_zero_at_vertex s ih_sub
  | succ m ih =>
    intro w hwdiag hdeg hcut
    have hdeg_ge : 2 ≤ pairCutCapacity w {s} := by omega
    have hu₀_ex : ∃ u₀ ∈ ({s}ᶜ : Finset V), 1 ≤ w s(s, u₀) := by
      rw [pairCutCapacity_singleton_eq] at hdeg_ge
      by_contra! hall
      have hz : ∑ v ∈ ({s}ᶜ : Finset V), w s(s, v) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ Nat.lt_one_iff.mp (hall v hv)
      omega
    obtain ⟨u₀, hu₀c, hu₀_pos⟩ := hu₀_ex
    have hu₀_ne : u₀ ≠ s := by simpa using hu₀c
    have heven : Even (pairCutCapacity w {s}) := by rw [hdeg]; exact even_two_mul (m + 1)
    obtain ⟨v, hvs, hv_valid, hcut_split⟩ :=
      exists_pairSplitOff_le_pairCutCapacity hk hu₀_ne hu₀_pos heven hdeg_ge hcut
    let w₁ := pairSplitOff w s u₀ v
    have hw₁diag : ∀ x, w₁ s(x, x) = 0 := fun x ↦ by
      dsimp only [w₁]; rw [pairSplitOff_apply_mk_self w hu₀_ne hvs x, hwdiag x]
    have hvalid' : if u₀ = v then 2 ≤ w s(s, u₀) else 1 ≤ w s(s, u₀) ∧ 1 ≤ w s(s, v) := by
      by_cases huv : u₀ = v
      · subst huv; simpa using hv_valid
      · simp [huv, hu₀_pos]
        simpa [Ne.symm huv] using hv_valid
    have hdeg₁ : pairCutCapacity w₁ {s} = 2 * m := by
      rw [pairCutCapacity_singleton_pairSplitOff w hu₀_ne hvs hvalid', hdeg]; omega
    obtain ⟨a₁, ha₁diag, ha₁sum, ha₁out, ha₁in, ha₁cut⟩ := ih w₁ hw₁diag hdeg₁ hcut_split
    by_cases huv : u₀ = v
    · subst huv
      let a : V → V → ℕ := fun x y ↦
        a₁ x y + (if x = s ∧ y = u₀ then 1 else 0) + (if x = u₀ ∧ y = s then 1 else 0)
      refine ⟨a, fun x ↦ ?_, fun x y hxy ↦ ?_, ?_, ?_, fun X hsX hXne hXce ↦ ?_⟩
      · by_cases hxs : x = s <;> by_cases hxu : x = u₀
        · exact absurd (hxs.symm.trans hxu) hu₀_ne.symm
        · subst hxs; simp [a, ha₁diag x, hu₀_ne.symm]
        · subst hxu; simp [a, ha₁diag x, hu₀_ne]
        · simp [a, hxs, hxu, ha₁diag x]
      · have hpair : a x y + a y x =
            (a₁ x y + a₁ y x) + (if s(x, y) = s(s, u₀) then 2 else 0) := by
          by_cases hxs : x = s <;> by_cases hxu : x = u₀ <;>
            by_cases hys : y = s <;> by_cases hyu : y = u₀ <;>
            simp [a, hxs, hxu, hys, hyu, hu₀_ne, hu₀_ne.symm] <;> omega
        rw [hpair, ha₁sum x y hxy]
        simpa [w₁] using pairSplitOff_pointwise_same w (by simpa using hv_valid) s(x, y)
      · have hadd : ∀ x ∈ ({s}ᶜ : Finset V), a s x = a₁ s x + (if x = u₀ then 1 else 0) := by
          intro x _; simp [a, hu₀_ne.symm]
        rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [hu₀_ne, ha₁out]
      · have hadd : ∀ x ∈ ({s}ᶜ : Finset V), a x s = a₁ x s + (if x = u₀ then 1 else 0) := by
          intro x _; simp [a, hu₀_ne.symm]
        rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [hu₀_ne, ha₁in]
      · have hle : ∀ x y, a₁ x y ≤ a x y := fun x y ↦ by simp only [a]; omega
        exact ⟨(ha₁cut X hsX hXne hXce).1.trans (Finset.sum_le_sum fun x _ ↦
          Finset.sum_le_sum fun y _ ↦ hle x y),
          (ha₁cut X hsX hXne hXce).2.trans (Finset.sum_le_sum fun x _ ↦
          Finset.sum_le_sum fun y _ ↦ hle x y)⟩
    · have hvalid_ne : 1 ≤ w s(s, v) := by simpa [Ne.symm huv] using hv_valid
      have hw₁_uv : a₁ u₀ v + a₁ v u₀ = w s(u₀, v) + 1 := by
        rw [ha₁sum u₀ v huv]
        have hp := pairSplitOff_pointwise_ne w hu₀_ne hvs huv hu₀_pos hvalid_ne s(u₀, v)
        have h1 : s(u₀, v) ≠ s(s, u₀) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu₀_ne h1
          · exact hvs h2
        have h2 : s(u₀, v) ≠ s(s, v) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu₀_ne h1
          · exact hvs h2
        simp only [h1, h2, ↓reduceIte, add_zero] at hp
        exact hp
      have huv_pos : 1 ≤ a₁ u₀ v ∨ 1 ≤ a₁ v u₀ := by omega
      rcases huv_pos with h_uv | h_vu
      · let a : V → V → ℕ := fun x y ↦
          (if x = u₀ ∧ y = v then a₁ u₀ v - 1 else a₁ x y) +
            (if x = u₀ ∧ y = s then 1 else 0) + (if x = s ∧ y = v then 1 else 0)
        obtain ⟨hdiag, hpair, hout, hin, hcut_step⟩ :=
          backlift_arc_step a₁ huv hu₀_ne hvs h_uv
        refine ⟨a, fun x ↦ hdiag x (ha₁diag x), fun x y hxy ↦ ?_, by rw [hout, ha₁out],
          by rw [hin, ha₁in], fun X hsX hXne hXce ↦ ?_⟩
        · have h1 := hpair x y hxy
          change (a x y + a y x) + (if s(x, y) = s(u₀, v) then 1 else 0) =
            (a₁ x y + a₁ y x) + (if s(x, y) = s(s, u₀) then 1 else 0) +
              (if s(x, y) = s(s, v) then 1 else 0) at h1
          rw [ha₁sum x y hxy] at h1
          have hp := pairSplitOff_pointwise_ne w hu₀_ne hvs huv hu₀_pos hvalid_ne s(x, y)
          change w₁ s(x, y) + _ + _ = _ at hp
          omega
        · exact ⟨(ha₁cut X hsX hXne hXce).1.trans (hcut_step X hsX).1,
            (ha₁cut X hsX hXne hXce).2.trans (hcut_step X hsX).2⟩
      · let a : V → V → ℕ := fun x y ↦
          (if x = v ∧ y = u₀ then a₁ v u₀ - 1 else a₁ x y) +
            (if x = v ∧ y = s then 1 else 0) + (if x = s ∧ y = u₀ then 1 else 0)
        obtain ⟨hdiag, hpair, hout, hin, hcut_step⟩ :=
          backlift_arc_step a₁ (Ne.symm huv) hvs hu₀_ne h_vu
        refine ⟨a, fun x ↦ hdiag x (ha₁diag x), fun x y hxy ↦ ?_, by rw [hout, ha₁out],
          by rw [hin, ha₁in], fun X hsX hXne hXce ↦ ?_⟩
        · have h1 := hpair x y hxy
          change (a x y + a y x) + (if s(x, y) = s(v, u₀) then 1 else 0) =
            (a₁ x y + a₁ y x) + (if s(x, y) = s(s, v) then 1 else 0) +
              (if s(x, y) = s(s, u₀) then 1 else 0) at h1
          rw [ha₁sum x y hxy, Sym2.eq_swap (a := v) (b := u₀)] at h1
          have hp := pairSplitOff_pointwise_ne w hu₀_ne hvs huv hu₀_pos hvalid_ne s(x, y)
          change w₁ s(x, y) + _ + _ = _ at hp
          omega
        · exact ⟨(ha₁cut X hsX hXne hXce).1.trans (hcut_step X hsX).1,
            (ha₁cut X hsX hXne hXce).2.trans (hcut_step X hsX).2⟩

/-- **Weight-level Nash–Williams decomposition**: any symmetric weight `w : Sym2 V → ℕ` whose
proper nonempty cuts all have capacity at least `2 * k` decomposes into directed arc weights
`a : V → V → ℕ` whose proper nonempty out-cuts all have capacity at least `k`. -/
theorem exists_directedWeight_of_le_pairCutCapacity [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℕ) (k : ℕ)
    (hcut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 2 * k ≤ pairCutCapacity w S) :
    ∃ a : V → V → ℕ, (∀ x, a x x = 0) ∧ (∀ x y, x ≠ y → a x y + a y x = w s(x, y)) ∧
      ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → k ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, a u v := by
  classical
  have hmain : ∀ (n : ℕ) {W : Type u} [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ (w : Sym2 W → ℕ),
      (∀ S : Finset W, S.Nonempty → Sᶜ.Nonempty → 2 * k ≤ pairCutCapacity w S) →
      ∃ a : W → W → ℕ, (∀ x, a x x = 0) ∧ (∀ x y, x ≠ y → a x y + a y x = w s(x, y)) ∧
        ∀ S : Finset W, S.Nonempty → Sᶜ.Nonempty → k ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, a u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ hWcard w hwcut
      by_cases hle1 : n ≤ 1
      · refine ⟨fun _ _ ↦ 0, fun _ ↦ rfl, fun x y hxy ↦ ?_, fun S hS hSc ↦ ?_⟩
        · exfalso; have h2 : 2 ≤ Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩; omega
        · exfalso; obtain ⟨x, hx⟩ := hS; obtain ⟨y, hy⟩ := hSc
          have h2 : 2 ≤ Fintype.card W :=
            Fintype.one_lt_card_iff.mpr ⟨x, y, fun h ↦ (Finset.mem_compl.mp hy) (h ▸ hx)⟩
          omega
      · have hW2 : 2 ≤ Fintype.card W := by omega
        by_cases hk0 : k = 0
        · subst hk0
          let e := Fintype.equivFin W
          refine ⟨fun x y ↦ if e x < e y then w s(x, y) else 0,
            fun x ↦ by simp, fun x y hxy ↦ ?_, fun _ _ _ ↦ Nat.zero_le _⟩
          have hne : e x ≠ e y := fun h ↦ hxy (e.injective h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [hlt, lt_asymm hlt]
          · simp [hgt, lt_asymm hgt, Sym2.eq_swap]
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          obtain ⟨w', hw'le, hw'diag, hw'cut, hmader_min⟩ :=
            exists_minimal_pairCutCapacity w (2 * k) hwcut
          obtain ⟨s, hsdeg⟩ := exists_pairCutCapacity_singleton_eq_of_minimal
            (m := 2 * k) (by omega) hW2 hw'cut hmader_min
          have hih_sub : ∀ (wsub : Sym2 {x : W // x ≠ s} → ℕ),
              (∀ X' : Finset {x : W // x ≠ s}, X'.Nonempty → X'ᶜ.Nonempty →
                2 * k ≤ pairCutCapacity wsub X') →
              ∃ a' : {x : W // x ≠ s} → {x : W // x ≠ s} → ℕ,
                (∀ x, a' x x = 0) ∧ (∀ x y, x ≠ y → a' x y + a' y x = wsub s(x, y)) ∧
                ∀ X' : Finset {x : W // x ≠ s}, X'.Nonempty → X'ᶜ.Nonempty →
                  k ≤ ∑ u ∈ X', ∑ v ∈ X'ᶜ, a' u v := by
            have hcard_sub : Fintype.card {x : W // x ≠ s} = n - 1 := by
              rw [Fintype.card_subtype_compl, hWcard, Fintype.card_subtype_eq]
            exact ih (n - 1) (by omega) hcard_sub
          obtain ⟨a', ha'diag, ha'sum, ha'out, ha'in, ha'cut⟩ :=
            exists_directedWeight_of_le_pairCutCapacity_at_vertex hk1 s hih_sub k w' hw'diag hsdeg
              (fun X hsX hXne _ ↦ hw'cut X hXne ⟨s, Finset.mem_compl.mpr hsX⟩)
          have ha'_all : ∀ S : Finset W, S.Nonempty → Sᶜ.Nonempty →
              k ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, a' u v := by
            intro S hSne hScne
            by_cases hsS : s ∈ S
            · by_cases hSe : (S.erase s).Nonempty
              · simpa only [compl_compl] using
                  (ha'cut Sᶜ (Finset.notMem_compl.mpr hsS) hScne
                    (by simpa only [compl_compl] using hSe)).2
              · rw [Finset.not_nonempty_iff_eq_empty] at hSe
                have hSeq : S = {s} := by
                  ext x; simp only [Finset.mem_singleton]
                  refine ⟨fun hx ↦ by_contra fun hxs ↦ ?_, fun h ↦ h ▸ hsS⟩
                  have : x ∈ S.erase s := Finset.mem_erase.mpr ⟨hxs, hx⟩
                  rw [hSe] at this; simp at this
                rw [hSeq, Finset.sum_singleton]; exact ha'out.ge
            · by_cases hSce : (Sᶜ.erase s).Nonempty
              · exact (ha'cut S hsS hSne hSce).1
              · rw [Finset.not_nonempty_iff_eq_empty] at hSce
                have hSceq : Sᶜ = {s} := by
                  ext x; simp only [Finset.mem_singleton]
                  refine ⟨fun hx ↦ by_contra fun hxs ↦ ?_, fun h ↦ h ▸ Finset.mem_compl.mpr hsS⟩
                  have : x ∈ Sᶜ.erase s := Finset.mem_erase.mpr ⟨hxs, hx⟩
                  rw [hSce] at this; simp at this
                rw [hSceq, show S = ({s}ᶜ : Finset W) by rw [← compl_compl S, hSceq]]
                simp only [Finset.sum_singleton]; exact ha'in.ge
          let e := Fintype.equivFin W
          let a : W → W → ℕ := fun x y ↦
            if x = y then 0
            else a' x y + (if e x < e y then w s(x, y) - w' s(x, y) else 0)
          refine ⟨a, fun x ↦ by simp [a], fun x y hxy ↦ ?_, fun S hS hSc ↦ ?_⟩
          · have hne : e x ≠ e y := fun h ↦ hxy (e.injective h)
            have hle_xy : w' s(x, y) ≤ w s(x, y) := hw'le s(x, y)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · simp only [a, hxy, hxy.symm, ↓reduceIte, hlt, lt_asymm hlt, add_zero]
              have := ha'sum x y hxy; omega
            · simp only [a, hxy, hxy.symm, ↓reduceIte, hgt, lt_asymm hgt, add_zero, Sym2.eq_swap]
              have := ha'sum x y hxy; omega
          · have hle : ∀ x y, a' x y ≤ a x y := fun x y ↦ by
              by_cases hxy : x = y
              · subst hxy; simp [a, ha'diag]
              · simp only [a, hxy, ↓reduceIte]; omega
            exact (ha'_all S hS hSc).trans (Finset.sum_le_sum fun x _ ↦
              Finset.sum_le_sum fun y _ ↦ hle x y)
  exact hmain (Fintype.card V) rfl w hcut

end WeightDecomposition

end Sym2

/-! ### Nash–Williams's theorem for multigraphs and simple graphs -/

namespace Graph

section NashWilliams

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Every proper nonempty cut of a `k`-edge-connected finite multigraph has unit-capacity
pair cut capacity at least `k`. -/
theorem IsEdgeConnected.le_pairCutCapacity_pairCapacity [Fintype V(G)] [Fintype E(G)]
    [DecidableEq V(G)] {k : ℕ} (hG : G.IsEdgeConnected k) (S : Finset V(G))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    k ≤ TauCeti.pairCutCapacity (G.pairCapacity fun _ ↦ (1 : ℕ)) S := by
  rw [G.pairCutCapacity_pairCapacity, G.edgeCutCapacity_one]
  by_contra! hlt
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := hSc
  have hfin : (G.edgeCut (Subtype.val '' (S : Set V(G)))).Finite :=
    (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  have henc : (G.edgeCut (Subtype.val '' (S : Set V(G)))).encard < k := by
    rw [← hfin.cast_ncard_eq, Nat.cast_lt]; exact hlt
  have hreach := (Graph.isEdgeReachable_def.mp (hG.isEdgeReachable s.property t.property)) henc
  have hs' : s.val ∈ Subtype.val '' (S : Set V(G)) := ⟨s, hs, rfl⟩
  have ht' : t.val ∉ Subtype.val '' (S : Set V(G)) := by
    rintro ⟨w, hw, hwt⟩
    exact (Finset.mem_compl.mp ht) (Subtype.ext hwt ▸ hw)
  exact G.not_reachable_deleteEdges_edgeCut hs' ht' hreach

/-- **Nash–Williams's orientation theorem** (sufficient direction for multigraphs): every
`(2 * k)`-edge-connected finite multigraph admits a `k`-arc-strong orientation. -/
theorem exists_isArcStrong_orientation_of_isEdgeConnected [Finite V(G)] [Finite E(G)]
    {k : ℕ} (hG : G.IsEdgeConnected (2 * k)) :
    ∃ o : G.Orientation, TauCeti.IsArcStrong o.Hom k := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite _
  let _ : Fintype E(G) := Fintype.ofFinite _
  let w : Sym2 V(G) → ℕ := G.pairCapacity fun _ ↦ (1 : ℕ)
  have hcut : ∀ S : Finset V(G), S.Nonempty → Sᶜ.Nonempty → 2 * k ≤ TauCeti.pairCutCapacity w S :=
    fun S hS hSc ↦ hG.le_pairCutCapacity_pairCapacity S hS hSc
  obtain ⟨a, _, hasum, hacut⟩ := Sym2.exists_directedWeight_of_le_pairCutCapacity w k hcut
  let edgesOf (p : Sym2 V(G)) : Finset E(G) := Finset.univ.filter fun e ↦ G.edgeEnds e = p
  let idx (e : E(G)) : ℕ := ((edgesOf (G.edgeEnds e)).equivFin ⟨e, by simp [edgesOf]⟩).val
  let tailFn (e : E(G)) : V(G) :=
    let p := G.edgeEnds e
    if p.IsDiag then p.out.1
    else if idx e < a p.out.1 p.out.2 then p.out.1 else p.out.2
  let headFn (e : E(G)) : V(G) :=
    let p := G.edgeEnds e
    if p.IsDiag then p.out.2
    else if idx e < a p.out.1 p.out.2 then p.out.2 else p.out.1
  have hlink : ∀ e : E(G), G.IsLink e.val (tailFn e).val (headFn e).val := by
    intro e
    dsimp only [tailFn, headFn]
    have hpe : G.IsLink e.val (G.edgeEnds e).out.1 (G.edgeEnds e).out.2 :=
      (G.edgeEnds_eq_iff_isLink e _ _).mp (Sym2.mk_fst_out_snd_out (G.edgeEnds e)).symm
    split_ifs <;> [exact hpe; exact hpe; exact hpe.symm]
  let o : G.Orientation := ⟨tailFn, headFn, hlink⟩
  refine ⟨o, (o.isArcStrong_iff_forall_finset_cut k).2 fun S hS hSc ↦ ?_⟩
  have hcard_pair : ∀ x y : V(G), x ≠ y →
      #{e : E(G) | o.tail e = x ∧ o.head e = y} = a x y := by
    intro x y hxy
    let p : Sym2 V(G) := s(x, y)
    let u : V(G) := p.out.1
    let v : V(G) := p.out.2
    have hp_out : s(u, v) = s(x, y) := Sym2.mk_fst_out_snd_out p
    have hdiag : ¬ p.IsDiag := by simpa [p] using hxy
    have huv : u ≠ v := by
      intro h; apply hdiag; dsimp only [p]; rw [← hp_out, h]; simp
    have hcard_Ep : #(edgesOf p) = a u v + a v u := by
      have hw : w s(u, v) = #(edgesOf p) := by
        dsimp only [w]
        rw [G.pairCapacity_mk_of_ne (fun _ ↦ 1) huv, Finset.card_filter]
        refine Finset.sum_congr rfl fun e _ ↦ by
          simp [p, ← hp_out, G.edgeEnds_eq_iff_isLink]
      rw [hasum u v huv, hw]
    have hset_eq : (Finset.univ.filter fun e : E(G) ↦ o.tail e = x ∧ o.head e = y) =
        (edgesOf p).filter fun e : E(G) ↦
          if x = u ∧ y = v then idx e < a u v else a u v ≤ idx e := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgesOf, o]
      constructor
      · rintro ⟨htail, hhead⟩
        have hpe : G.edgeEnds e = p :=
          (G.edgeEnds_eq_iff_isLink e x y).mpr (htail ▸ hhead ▸ hlink e)
        refine ⟨hpe, ?_⟩
        dsimp only [tailFn, headFn] at htail hhead
        simp only [hpe, hdiag, ↓reduceIte] at htail hhead
        change (if idx e < a u v then u else v) = x at htail
        change (if idx e < a u v then v else u) = y at hhead
        by_cases hlt : idx e < a u v
        · simp only [hlt, ↓reduceIte] at htail hhead
          rw [← htail, ← hhead]; simp [hlt]
        · simp only [hlt, ↓reduceIte] at htail hhead
          rw [← htail, ← hhead]
          have hnot : ¬ (v = u ∧ u = v) := fun h ↦ huv h.1.symm
          simp [hnot, Nat.le_of_not_lt hlt]
      · rintro ⟨hpe, hcond⟩
        dsimp only [tailFn, headFn]; simp only [hpe, hdiag, ↓reduceIte]
        change (if idx e < a u v then u else v) = x ∧ (if idx e < a u v then v else u) = y
        rcases Sym2.eq_iff.mp hp_out with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
        · rw [← hux, ← hvy] at hcond ⊢
          simp only [and_self, ↓reduceIte] at hcond
          simp [hcond]
        · rw [← huy, ← hvx] at hcond ⊢
          have hnot : ¬ (v = u ∧ u = v) := fun ⟨h1, _⟩ ↦ huv h1.symm
          simp only [hnot, ↓reduceIte] at hcond
          simp [Nat.not_lt_of_le hcond]
    rw [hset_eq]
    have hbij : ((edgesOf p).filter fun e : E(G) ↦
          if x = u ∧ y = v then idx e < a u v else a u v ≤ idx e).card =
        (Finset.univ.filter fun i : Fin #(edgesOf p) ↦
          if x = u ∧ y = v then (i : ℕ) < a u v else a u v ≤ (i : ℕ)).card := by
      have hidx_eq : ∀ e (he : e ∈ edgesOf p),
          ((edgesOf p).equivFin ⟨e, he⟩).val = idx e := fun e he ↦ by
        have hpe : G.edgeEnds e = p := (Finset.mem_filter.mp he).2
        have hfin_congr : ∀ {S T : Finset E(G)} (hST : S = T) (x : E(G)) (hx : x ∈ S),
            (S.equivFin ⟨x, hx⟩).val = (T.equivFin ⟨x, hST ▸ hx⟩).val := by
          rintro S _ rfl _ _; rfl
        exact hfin_congr (congrArg edgesOf hpe.symm) e he
      refine Finset.card_bij (fun e he ↦ (edgesOf p).equivFin ⟨e, (Finset.mem_filter.mp he).1⟩)
        (fun e he ↦ ?_)
        (fun e₁ _ e₂ _ heq ↦ congrArg Subtype.val (((edgesOf p).equivFin).injective heq))
        (fun i hi ↦ ?_)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [hidx_eq e (Finset.mem_filter.mp he).1] using (Finset.mem_filter.mp he).2
      · obtain ⟨⟨e, he⟩, rfl⟩ := ((edgesOf p).equivFin).surjective i
        exact ⟨e, Finset.mem_filter.mpr
          ⟨he, by simpa [hidx_eq e he] using (Finset.mem_filter.mp hi).2⟩, rfl⟩
    rw [hbij]
    have hcard_lt : #{i : Fin #(edgesOf p) | (i : ℕ) < a u v} = a u v := by
      have him : Finset.univ.filter (fun i : Fin #(edgesOf p) ↦ (i : ℕ) < a u v) =
          Finset.univ.map ⟨Fin.castLE (by omega : a u v ≤ #(edgesOf p)),
            Fin.castLE_injective _⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [him, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rcases Sym2.eq_iff.mp hp_out with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
    · simpa [hux, hvy] using hcard_lt
    · have hnot : ¬ (x = u ∧ y = v) := fun ⟨_, h2⟩ ↦ huv (huy.trans h2)
      simp only [hnot, ↓reduceIte]
      have hpart : #{i : Fin #(edgesOf p) | (i : ℕ) < a u v} +
          #{i : Fin #(edgesOf p) | a u v ≤ (i : ℕ)} = #(edgesOf p) := by
        have h := Finset.card_filter_add_card_filter_not
          (p := fun i : Fin #(edgesOf p) ↦ (i : ℕ) < a u v) (s := Finset.univ)
        simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h
        exact h
      have ha_eq : a x y = a v u := by rw [← hvx, ← huy]
      omega
  have hcut_eq : #{e : E(G) | o.tail e ∈ S ∧ o.head e ∉ S} = ∑ x ∈ S, ∑ y ∈ Sᶜ, a x y := by
    have hdisj : (Finset.univ.filter fun e : E(G) ↦ o.tail e ∈ S ∧ o.head e ∉ S) =
        (S ×ˢ Sᶜ).biUnion fun p ↦
          Finset.univ.filter fun e : E(G) ↦ o.tail e = p.1 ∧ o.head e = p.2 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, Finset.mem_compl, Prod.exists]
      exact ⟨fun ⟨ht, hh⟩ ↦ ⟨o.tail e, o.head e, ⟨ht, hh⟩, rfl, rfl⟩,
        fun ⟨x, y, ⟨hx, hy⟩, h1, h2⟩ ↦ ⟨h1 ▸ hx, h2 ▸ hy⟩⟩
    rw [hdisj, Finset.card_biUnion]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
        hcard_pair x y (fun h ↦ (Finset.mem_compl.mp hy) (h ▸ hx))
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      exact hne (Prod.ext (he1.1.symm.trans he2.1) (he1.2.symm.trans he2.2))
  rw [hcut_eq]
  exact hacut S hS hSc

/-- **Nash–Williams's orientation theorem** for finite multigraphs: a finite multigraph admits a
`k`-arc-strong orientation if and only if it is `(2 * k)`-edge-connected. -/
theorem exists_isArcStrong_orientation_iff [Finite V(G)] [Finite E(G)] (k : ℕ) :
    (∃ o : G.Orientation, TauCeti.IsArcStrong o.Hom k) ↔ G.IsEdgeConnected (2 * k) :=
  ⟨fun ⟨o, ho⟩ ↦ o.isEdgeConnected_two_mul_of_isArcStrong ho,
    exists_isArcStrong_orientation_of_isEdgeConnected⟩

/-- Specialization of Nash–Williams's theorem at `k = 1` recovering the finite-vertex form of
Robbins' theorem (`2`-edge-connectedness gives a strongly connected orientation). -/
theorem exists_stronglyConnected_orientation_of_isEdgeConnected_two [Finite V(G)] [Finite E(G)]
    (hG : G.IsEdgeConnected 2) :
    ∃ o : G.Orientation, @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩ := by
  obtain ⟨o, ho⟩ := exists_isArcStrong_orientation_of_isEdgeConnected (k := 1) (by simpa using hG)
  exact ⟨o, TauCeti.isArcStrong_one.mp ho⟩

end NashWilliams

end Graph

/-! ### Bridge to `SimpleGraph` and `DoubledQuiver.Orientation` -/

namespace Graph.Orientation

section SimpleGraphBridge

variable {V : Type u} {H : SimpleGraph V}

private theorem isArcReachable_of_equiv_emb {V₁ V₂ : Type*} {Q : V₁ → V₁ → Type*}
    {R : V₂ → V₂ → Type*} (eV : V₁ ≃ V₂) (eH : ∀ x y, Q x y ↪ R (eV x) (eV y))
    {k : ℕ} {s t : V₁} (h : TauCeti.IsArcReachable Q k s t) :
    TauCeti.IsArcReachable R k (eV s) (eV t) := by
  classical
  let φ : @Prefunctor V₁ ⟨Q⟩ V₂ ⟨R⟩ :=
    @Prefunctor.mk V₁ ⟨Q⟩ V₂ ⟨R⟩ eV (fun {x y} a ↦ eH x y a)
  let emb : (Σ x y, Q x y) ↪ (Σ x y, R x y) :=
    ⟨fun ⟨x, y, a⟩ ↦ ⟨eV x, eV y, eH x y a⟩, by
      rintro ⟨x₁, y₁, a₁⟩ ⟨x₂, y₂, a₂⟩ heq
      have hx : x₁ = x₂ := eV.injective (congrArg Sigma.fst heq)
      subst hx
      have hy : y₁ = y₂ := eV.injective (congrArg (fun z : Σ x y, R x y ↦ z.2.1) heq)
      subst hy
      have ha : eH x₁ y₁ a₁ = eH x₁ y₁ a₂ := by simpa using heq
      rw [(eH x₁ y₁).injective ha]⟩
  have harrows : ∀ {x y : V₁} (p : ArrowWalk Q x y),
      ArrowWalk.arrows (Q := R) (@Prefunctor.mapPath V₁ ⟨Q⟩ V₂ ⟨R⟩ φ x y p) =
        p.arrows.map emb := by
    intro x y p
    induction p with
    | nil =>
      rw [@Prefunctor.mapPath_nil V₁ ⟨Q⟩ V₂ ⟨R⟩ φ x]
      simp [ArrowWalk.arrows_nil]
    | @cons z w p a ih =>
      rw [@Prefunctor.mapPath_cons V₁ ⟨Q⟩ V₂ ⟨R⟩ φ x z w p a]
      simp only [ArrowWalk.arrows_cons, List.map_append, List.map_singleton, ← ih]
      rfl
  rw [TauCeti.isArcReachable_def] at h ⊢
  intro G hG
  let F : Finset (Σ x y, Q x y) := G.preimage emb emb.injective.injOn
  have hF : #F < k := by
    have hle : #F ≤ #G := by
      rw [← Finset.card_image_of_injective F emb.injective]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr fun a ha ↦ Finset.mem_preimage.mp ha)
    exact hle.trans_lt hG
  obtain ⟨p, hp⟩ := TauCeti.reachableWithout_def.mp (h F hF)
  refine TauCeti.reachableWithout_def.mpr
    ⟨@Prefunctor.mapPath V₁ ⟨Q⟩ V₂ ⟨R⟩ φ s t p, fun a ha ↦ ?_⟩
  rw [harrows p, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  intro hbG
  exact hp b hb (Finset.mem_coe.mpr (Finset.mem_preimage.mpr (Finset.mem_coe.mp hbG)))

/-- Local `k`-arc-reachability agrees between `(Graph.ofSimpleGraph H).Orientation` and its
associated `DoubledQuiver.OrientedQuiver`. -/
theorem isArcReachable_orientedQuiver_iff (o : (Graph.ofSimpleGraph H).Orientation)
    (k : ℕ) (x y : (Graph.ofSimpleGraph H).vertexSet) :
    TauCeti.IsArcReachable (fun a b : DoubledQuiver.OrientedQuiver H o.toDartOrientation ↦ (a ⟶ b))
        k (o.orientedVertexEquiv x) (o.orientedVertexEquiv y) ↔
      TauCeti.IsArcReachable o.Hom k x y := by
  constructor
  · intro h
    have hinj : ∀ {a₁ a₂ b₁ b₂ : DoubledQuiver.OrientedQuiver H o.toDartOrientation}
        (ha : a₁ = a₂) (hb : b₁ = b₂) {f₁ f₂ : a₁ ⟶ b₁},
        Quiver.homOfEq f₁ ha hb = Quiver.homOfEq f₂ ha hb → f₁ = f₂ := by
      rintro _ _ _ _ rfl rfl f₁ f₂ heq; exact heq
    have hback := isArcReachable_of_equiv_emb o.orientedVertexEquiv.symm
      (fun a b ↦ ⟨fun e ↦ (o.orientedHomEquiv _ _).symm
        (Quiver.homOfEq e (o.orientedVertexEquiv.apply_symm_apply a).symm
          (o.orientedVertexEquiv.apply_symm_apply b).symm),
        fun e₁ e₂ heq ↦ hinj _ _ ((o.orientedHomEquiv _ _).symm.injective heq)⟩) h
    simpa only [Equiv.symm_apply_apply] using hback
  · intro h
    exact isArcReachable_of_equiv_emb o.orientedVertexEquiv
      (fun a b ↦ (o.orientedHomEquiv a b).toEmbedding) h

/-- Global `k`-arc-strength agrees between `(Graph.ofSimpleGraph H).Orientation` and its
associated `DoubledQuiver.OrientedQuiver`. -/
theorem isArcStrong_orientedQuiver_iff (o : (Graph.ofSimpleGraph H).Orientation) (k : ℕ) :
    TauCeti.IsArcStrong (fun a b : DoubledQuiver.OrientedQuiver H o.toDartOrientation ↦ (a ⟶ b)) k ↔
      TauCeti.IsArcStrong o.Hom k := by
  rw [TauCeti.isArcStrong_def, TauCeti.isArcStrong_def]
  constructor
  · intro h x y; exact (o.isArcReachable_orientedQuiver_iff k x y).mp (h _ _)
  · intro h a b
    obtain ⟨x, rfl⟩ := o.orientedVertexEquiv.surjective a
    obtain ⟨y, rfl⟩ := o.orientedVertexEquiv.surjective b
    exact (o.isArcReachable_orientedQuiver_iff k x y).mpr (h x y)

end SimpleGraphBridge

end Graph.Orientation

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

/-- **Nash–Williams's orientation theorem for simple graphs** (multigraph-orientation form): a
finite simple graph `G` admits a `k`-arc-strong orientation of `Graph.ofSimpleGraph G` if and only
if `G` is `(2 * k)`-edge-connected. -/
theorem exists_isArcStrong_graphOrientation_iff [Finite V] (k : ℕ) :
    (∃ o : (Graph.ofSimpleGraph G).Orientation, TauCeti.IsArcStrong o.Hom k) ↔
      G.IsEdgeConnected (2 * k) := by
  have hV : Finite (Graph.ofSimpleGraph G).vertexSet := inferInstance
  have hE : Finite (Graph.ofSimpleGraph G).edgeSet := inferInstance
  have hcast : (2 : ℕ∞) * (k : ℕ∞) = ((2 * k : ℕ) : ℕ∞) := by norm_cast
  rw [Graph.exists_isArcStrong_orientation_iff k, Graph.isEdgeConnected_ofSimpleGraph_iff G (2 * k),
    hcast]

/-- **Nash–Williams's orientation theorem for simple graphs** (sufficient direction, dart
orientation form): every `(2 * k)`-edge-connected finite simple graph admits a `k`-arc-strong dart
orientation. -/
theorem exists_isArcStrong_orientation_of_isEdgeConnected [Finite V] {k : ℕ}
    (hG : G.IsEdgeConnected (2 * k)) :
    ∃ o : TauCeti.DoubledQuiver.Orientation G,
      TauCeti.IsArcStrong (fun x y : TauCeti.DoubledQuiver.OrientedQuiver G o ↦ (x ⟶ y)) k := by
  obtain ⟨o, ho⟩ := (exists_isArcStrong_graphOrientation_iff (G := G) k).mpr hG
  exact ⟨o.toDartOrientation, (o.isArcStrong_orientedQuiver_iff k).mpr ho⟩

/-- **Nash–Williams's orientation theorem for simple graphs** (dart orientation form): a finite
simple graph `G` admits a `k`-arc-strong dart orientation if and only if `G` is
`(2 * k)`-edge-connected. -/
theorem exists_isArcStrong_orientation_iff [Finite V] (k : ℕ) :
    (∃ o : TauCeti.DoubledQuiver.Orientation G,
      TauCeti.IsArcStrong (fun x y : TauCeti.DoubledQuiver.OrientedQuiver G o ↦ (x ⟶ y)) k) ↔
      G.IsEdgeConnected (2 * k) := by
  constructor
  · rintro ⟨o, ho⟩
    let o' : (Graph.ofSimpleGraph G).Orientation := G.graphOrientationEquiv.symm o
    have ho_eq : o'.toDartOrientation = o := by
      rw [← G.graphOrientationEquiv_apply]; exact G.graphOrientationEquiv.apply_symm_apply o
    have ho' : TauCeti.IsArcStrong o'.Hom k := by
      apply (o'.isArcStrong_orientedQuiver_iff k).mp; rw [ho_eq]; exact ho
    exact (exists_isArcStrong_graphOrientation_iff (G := G) k).mp ⟨o', ho'⟩
  · exact exists_isArcStrong_orientation_of_isEdgeConnected

/-- Specialization of Nash–Williams's theorem for simple graphs at `k = 1`, recovering Robbins'
theorem on finite vertex types. -/
theorem exists_stronglyConnected_orientation_of_isEdgeConnected_two [Finite V]
    (hG : G.IsEdgeConnected 2) :
    ∃ o : TauCeti.DoubledQuiver.Orientation G,
      Quiver.IsStronglyConnected (TauCeti.DoubledQuiver.OrientedQuiver G o) := by
  obtain ⟨o, ho⟩ := exists_isArcStrong_orientation_of_isEdgeConnected (G := G) (k := 1)
    (by simpa using hG)
  exact ⟨o, TauCeti.isArcStrong_one.mp ho⟩

end SimpleGraph

/-! ### Non-vacuity and sharpness witnesses -/

namespace SimpleGraph

private theorem isEdgeConnected_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).IsEdgeConnected ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  classical
  intro u v s hs
  by_cases huv : u = v
  · subst huv; exact .rfl
  by_cases hs_uv : s(u, v) ∉ s
  · exact Walk.reachable (Walk.cons (deleteEdges_adj.mpr ⟨huv, hs_uv⟩) Walk.nil)
  · have h_not_all : ∃ w : V, w ≠ u ∧ w ≠ v ∧ s(u, w) ∉ s ∧ s(w, v) ∉ s := by
      by_contra! hall
      let T : Finset V := Finset.univ.filter fun w ↦ w ≠ u ∧ w ≠ v
      have hTcard : #T = Fintype.card V - 2 := by
        have : T = (Finset.univ.erase u).erase v := by ext w; simp [T, and_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega
      let f : V → Sym2 V := fun w ↦ if s(u, w) ∈ s then s(u, w) else s(w, v)
      have hf_mem : ∀ w ∈ T, f w ∈ s \ {s(u, v)} := by
        intro w hw
        obtain ⟨hwu, hwv⟩ := (Finset.mem_filter.mp hw).2
        dsimp only [f]
        split_ifs with h1
        · refine ⟨h1, fun h ↦ ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hwv rfl; exact huv rfl]
        · refine ⟨hall w hwu hwv h1, fun h ↦ ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hwu rfl; exact huv rfl]
      have hf_inj : Set.InjOn f ↑T := by
        intro w₁ hw₁ w₂ hw₂ heq
        obtain ⟨hw₁u, hw₁v⟩ := (Finset.mem_filter.mp hw₁).2
        obtain ⟨hw₂u, hw₂v⟩ := (Finset.mem_filter.mp hw₂).2
        dsimp only [f] at heq
        split_ifs at heq with h1 h2
        · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact absurd rfl hw₁u]
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hw₂u
          · exact absurd rfl huv
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hw₁u
          · exact absurd rfl huv
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact absurd rfl hw₁v]
      have henc : (↑T : Set V).encard ≤ (s \ {s(u, v)}).encard := by
        rw [← hf_inj.encard_image]
        exact Set.encard_le_encard (Set.image_subset_iff.mpr hf_mem)
      rw [Set.encard_coe_eq_coe_finsetCard, hTcard] at henc
      have hs_fin : s.Finite := Set.encard_lt_top_iff.mp (hs.trans (ENat.natCast_lt_top _))
      have hs_sdiff : (s \ {s(u, v)}).encard + 1 = s.encard := by
        rw [← Set.encard_singleton s(u, v)]
        exact Set.encard_sdiff_add_encard_of_subset
          (Set.singleton_subset_iff.mpr (not_not.mp hs_uv))
      have hcard_lt : Fintype.card V - 1 ≤ s.ncard := by
        rw [← Nat.cast_le (α := ℕ∞), hs_fin.cast_ncard_eq, ← hs_sdiff]
        have : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
        have hcast : ((Fintype.card V - 2 : ℕ) : ℕ∞) + 1 = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
          norm_cast; omega
        rw [← hcast]
        exact add_le_add henc le_rfl
      rw [← hs_fin.cast_ncard_eq, Nat.cast_lt] at hs; omega
    obtain ⟨w, hwu, hwv, hsw1, hsw2⟩ := h_not_all
    exact Walk.reachable (Walk.cons (deleteEdges_adj.mpr ⟨hwu.symm, hsw1⟩)
      (Walk.cons (deleteEdges_adj.mpr ⟨hwv, hsw2⟩) Walk.nil))

/-- Positive witness: `K₅` (`⊤ : SimpleGraph (Fin 5)`) is `4`-edge-connected and admits a
`2`-arc-strong orientation. -/
theorem exists_isArcStrong_orientation_top_fin_five :
    (⊤ : SimpleGraph (Fin 5)).IsEdgeConnected 4 ∧
      ∃ o : TauCeti.DoubledQuiver.Orientation (⊤ : SimpleGraph (Fin 5)),
        TauCeti.IsArcStrong (fun x y : TauCeti.DoubledQuiver.OrientedQuiver _ o ↦ (x ⟶ y)) 2 := by
  have h4 : (⊤ : SimpleGraph (Fin 5)).IsEdgeConnected 4 := by
    convert isEdgeConnected_top (V := Fin 5)
    simp
  exact ⟨h4, exists_isArcStrong_orientation_of_isEdgeConnected (k := 2) h4⟩

/-- Positive witness: `K₄` (`⊤ : SimpleGraph (Fin 4)`) admits a `1`-arc-strong (strongly
connected) orientation. -/
theorem exists_isArcStrong_orientation_top_fin_four :
    ∃ o : TauCeti.DoubledQuiver.Orientation (⊤ : SimpleGraph (Fin 4)),
      TauCeti.IsArcStrong (fun x y : TauCeti.DoubledQuiver.OrientedQuiver _ o ↦ (x ⟶ y)) 1 := by
  have h3 : (⊤ : SimpleGraph (Fin 4)).IsEdgeConnected 3 := by
    convert isEdgeConnected_top (V := Fin 4)
    simp
  exact exists_isArcStrong_orientation_of_isEdgeConnected (k := 1)
    (fun u v ↦ (h3 u v).anti (by norm_num))

/-- Sharpness witness: `K₄` has degree `3 < 4`, so it is not `4`-edge-connected and admits no
`2`-arc-strong orientation. -/
theorem not_exists_isArcStrong_two_orientation_top_fin_four :
    ¬ ∃ o : TauCeti.DoubledQuiver.Orientation (⊤ : SimpleGraph (Fin 4)),
      TauCeti.IsArcStrong (fun x y : TauCeti.DoubledQuiver.OrientedQuiver _ o ↦ (x ⟶ y)) 2 := by
  rw [exists_isArcStrong_orientation_iff 2]
  intro h4
  have hdeg := h4.le_degree (u := (0 : Fin 4))
  have hval : (⊤ : SimpleGraph (Fin 4)).degree 0 = 3 := by decide
  rw [hval] at hdeg
  norm_num at hdeg

private theorem isEdgeConnected_two_cycleGraph_four :
    (cycleGraph 4).IsEdgeConnected 2 := by
  rw [isEdgeConnected_two_iff_forall_preconnected]
  intro e u v
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  have h30 : (cycleGraph 4).Adj 3 0 := by decide
  have r01 : e ≠ s(0, 1) → ((cycleGraph 4).deleteEdges {e}).Reachable 0 1 := fun h ↦
    Walk.reachable (Walk.cons (deleteEdges_adj.mpr ⟨h01, by simpa [ne_comm] using h⟩) Walk.nil)
  have r12 : e ≠ s(1, 2) → ((cycleGraph 4).deleteEdges {e}).Reachable 1 2 := fun h ↦
    Walk.reachable (Walk.cons (deleteEdges_adj.mpr ⟨h12, by simpa [ne_comm] using h⟩) Walk.nil)
  have r23 : e ≠ s(2, 3) → ((cycleGraph 4).deleteEdges {e}).Reachable 2 3 := fun h ↦
    Walk.reachable (Walk.cons (deleteEdges_adj.mpr ⟨h23, by simpa [ne_comm] using h⟩) Walk.nil)
  have r30 : e ≠ s(3, 0) → ((cycleGraph 4).deleteEdges {e}).Reachable 3 0 := fun h ↦
    Walk.reachable (Walk.cons (deleteEdges_adj.mpr ⟨h30, by simpa [ne_comm] using h⟩) Walk.nil)
  have hcycle : ∀ a : Fin 4, ((cycleGraph 4).deleteEdges {e}).Reachable 0 a := by
    by_cases he01 : e = s(0, 1)
    · have h03 := (r30 (by subst he01; decide)).symm
      have h32 := (r23 (by subst he01; decide)).symm
      have h21 := (r12 (by subst he01; decide)).symm
      intro a; fin_cases a
      · exact .refl _
      · exact h03.trans (h32.trans h21)
      · exact h03.trans h32
      · exact h03
    · have h01' := r01 he01
      by_cases he12 : e = s(1, 2)
      · have h03 := (r30 (by subst he12; decide)).symm
        have h32 := (r23 (by subst he12; decide)).symm
        intro a; fin_cases a
        · exact .refl _
        · exact h01'
        · exact h03.trans h32
        · exact h03
      · have h02' := h01'.trans (r12 he12)
        by_cases he23 : e = s(2, 3)
        · have h03 := (r30 (by subst he23; decide)).symm
          intro a; fin_cases a
          · exact .refl _
          · exact h01'
          · exact h02'
          · exact h03
        · have h03' := h02'.trans (r23 he23)
          intro a; fin_cases a
          · exact .refl _
          · exact h01'
          · exact h02'
          · exact h03'
  exact (hcycle u).symm.trans (hcycle v)

/-- Positive witness: `C₄` (`cycleGraph 4`) admits a `1`-arc-strong orientation. -/
theorem exists_isArcStrong_orientation_cycleGraph_four :
    ∃ o : TauCeti.DoubledQuiver.Orientation (cycleGraph 4),
      TauCeti.IsArcStrong (fun x y : TauCeti.DoubledQuiver.OrientedQuiver _ o ↦ (x ⟶ y)) 1 :=
  exists_isArcStrong_orientation_of_isEdgeConnected (k := 1) isEdgeConnected_two_cycleGraph_four

/-- Negative witness: `C₄` (`cycleGraph 4`) is `2`-regular, so it admits no `2`-arc-strong
orientation. -/
theorem not_exists_isArcStrong_two_orientation_cycleGraph_four :
    ¬ ∃ o : TauCeti.DoubledQuiver.Orientation (cycleGraph 4),
      TauCeti.IsArcStrong (fun x y : TauCeti.DoubledQuiver.OrientedQuiver _ o ↦ (x ⟶ y)) 2 := by
  rw [exists_isArcStrong_orientation_iff 2]
  intro h4
  have hdeg := h4.le_degree (u := (0 : Fin 4))
  have hval : (cycleGraph 4).degree 0 = 2 := by decide
  rw [hval] at hdeg
  norm_num at hdeg

/-- Sharpness witness: `P₃` (`pathGraph 3`) is `1`-edge-connected yet admits no `1`-arc-strong
(strongly connected) orientation. -/
theorem not_exists_isArcStrong_one_orientation_pathGraph_three :
    (pathGraph 3).IsEdgeConnected 1 ∧
      ¬ ∃ o : TauCeti.DoubledQuiver.Orientation (pathGraph 3),
        TauCeti.IsArcStrong (fun x y : TauCeti.DoubledQuiver.OrientedQuiver _ o ↦ (x ⟶ y)) 1 := by
  refine ⟨isEdgeConnected_one.mpr (preconnected_pathGraph 3), ?_⟩
  rw [exists_isArcStrong_orientation_iff 1]
  intro h2
  have hdeg := h2.le_degree (u := (0 : Fin 3))
  have hval : (pathGraph 3).degree 0 = 1 := by decide
  rw [hval] at hdeg
  norm_num at hdeg

/-- Degenerate-threshold witness: `⊥ : SimpleGraph (Fin 2)` admits a `0`-arc-strong orientation
yet admits no `1`-arc-strong orientation. -/
theorem exists_isArcStrong_zero_and_not_one_bot_fin_two :
    (∃ o : TauCeti.DoubledQuiver.Orientation (⊥ : SimpleGraph (Fin 2)),
        TauCeti.IsArcStrong (fun x y : TauCeti.DoubledQuiver.OrientedQuiver _ o ↦ (x ⟶ y)) 0) ∧
      ¬ ∃ o : TauCeti.DoubledQuiver.Orientation (⊥ : SimpleGraph (Fin 2)),
        TauCeti.IsArcStrong (fun x y : TauCeti.DoubledQuiver.OrientedQuiver _ o ↦ (x ⟶ y)) 1 := by
  refine ⟨(exists_isArcStrong_orientation_iff 0).mpr IsEdgeConnected.zero, ?_⟩
  rw [exists_isArcStrong_orientation_iff 1]
  intro h2
  have hdeg := h2.le_degree (u := (0 : Fin 2))
  have hval : (⊥ : SimpleGraph (Fin 2)).degree 0 = 0 := by simp
  rw [hval] at hdeg
  norm_num at hdeg

end SimpleGraph

namespace Graph

/-- Multigraph witness: the `4`-edge banana multigraph on `Fin 2` admits a `2`-arc-strong
orientation and admits no `3`-arc-strong orientation. -/
theorem exists_isArcStrong_two_and_not_three_banana_four :
    (∃ o : (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 4))).Orientation,
        TauCeti.IsArcStrong o.Hom 2) ∧
      ¬ ∃ o : (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 4))).Orientation,
        TauCeti.IsArcStrong o.Hom 3 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hV : Finite (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 4))).vertexSet :=
    inferInstance
  have hE : Finite (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 4))).edgeSet :=
    inferInstance
  refine ⟨(exists_isArcStrong_orientation_iff 2).mpr ?_, ?_⟩
  · rw [isEdgeConnected_banana_iff h01]; simp
  · rw [exists_isArcStrong_orientation_iff 3, isEdgeConnected_banana_iff h01]; simp; norm_num

end Graph
