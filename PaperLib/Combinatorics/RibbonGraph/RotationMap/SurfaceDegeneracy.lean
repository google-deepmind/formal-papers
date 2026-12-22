module

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.TriangleFreeGenus
public import PaperLib.Combinatorics.SimpleGraph.DegeneracyRatio
public import PaperLib.Combinatorics.SpectralGraph.SurfaceCrossing

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Degree, Surface Induced-Degeneracy Bounds, and Induced Forest Genus Conjecture

This module connects combinatorial surface genus (`SimpleGraph.graphGenus`) with induced subgraph
degeneracy (`SimpleGraph.inducedDegenerateNum`) on finite simple graphs:

1. **Minimum-degree order bounds and bounded-genus $6$-degenerate cores**: Euler's edge bound
   implies `k * |V| + 12 ≤ 12 * G.graphGenus` whenever `1 ≤ k` and `k + 6 ≤ G.minDegree`
   (`SimpleGraph.mul_card_add_twelve_le_twelve_mul_graphGenus`), yielding `< 12g / k` vertex
   bounds and a large induced `6`-subgraph-degenerate subset of size at least `|V| - (12g - 1)`
   when `1 ≤ g` (`SimpleGraph.exists_finset_isSubgraphDegenerate_six_of_graphGenus_le`).
2. **Induced degeneracy bounds on bounded-genus surfaces**: bipartite crossing extraction combined
   with the triangle-free Euler edge bound yields the general inequality
   `(d - 1) * |V| - 4g + 4 ≤ (d + 1) * a_d(G)` for all `1 ≤ d` when `2 ≤ |V| ∨ 1 ≤ g`
   (`SimpleGraph.sub_one_mul_card_le_add_one_mul_inducedDegenerateNum_of_graphGenus`), while planar
   `5`-degeneracy, Alon--Kahn--Seymour tangent bounds (`eleven_...`, `fortyfive_...`, and
   `(12 - x) / 21`), and Euler's formula yield sharp surface bounds for `1 ≤ d ≤ 5`:
   - `d = 1`: `2 * |V| - 4g + 4 ≤ 7 * a₁(G)` (and `2 * |V| - 24g + 2 ≤ 7 * a₁(G)`) for
     `1 ≤ |V| ∨ 1 ≤ g`;
   - `d = 2`: `|V| - 2g + 4 ≤ 3 * a₂(G)` for `2 ≤ |V| + g`;
   - `d = 3`: `|V| - 2g + 2 ≤ 2 * a₃(G)` for `2 ≤ |V| ∨ 1 ≤ g`;
   - `d = 4`: `3 * |V| - 4g + 4 ≤ 5 * a₄(G)` for `2 ≤ |V| ∨ 1 ≤ g`;
   - `d = 5`: `2 * |V| - 2g + 2 ≤ 3 * a₅(G)` for `2 ≤ |V| ∨ 1 ≤ g`.
3. **Induced forest genus conjecture and $K_{12}$ genus-`6` witness**: formalizes the canonical
   open conjecture `SimpleGraph.InducedForestGenusHalfConjecture`
   (`∀ g, ∃ C, ∀ G with genus g, |V|/2 - C ≤ a₁(G)`), proves equivalence across universes, `Fin n`,
   and `graphGenus ≤ g` vs `graphGenus = g`, proves the unconditional `C = 0` theorem for
   triangle-free planar graphs, computes `graphGenus K₁₂ = 6` via an explicit $A_4$-equivariant
   triangular rotation system, extracts lower bounds `3/2 ≤ C` (at `g = 1` via $K_7$) and `4 ≤ C`
   (at `g = 6` via $K_{12}$), and exhibits counterexamples showing sharpness of small-order guards
   and repaired genus coefficients.

## Main declarations

* `SimpleGraph.mul_card_add_twelve_le_twelve_mul_graphGenus`,
  `SimpleGraph.card_lt_twelve_mul_div_of_add_six_le_minDegree`,
  `SimpleGraph.card_lt_twelve_mul_div_of_add_six_le_minDegree_int`,
  `SimpleGraph.exists_finset_isSubgraphDegenerate_six_of_graphGenus_le`,
  `SimpleGraph.card_sub_twelve_mul_graphGenus_le_inducedDegenerateNum_six`.
* `SimpleGraph.sub_one_mul_card_le_add_one_mul_inducedDegenerateNum_of_graphGenus`,
  `SimpleGraph.isSubgraphDegenerate_five_of_graphGenus_eq_zero`,
  `SimpleGraph.twelve_mul_card_sub_two_mul_edges_le_twentyone_a1`,
  `SimpleGraph.two_card_sub_four_genus_add_four_le_seven_inducedDegenerateNum_one`,
  `SimpleGraph.two_card_sub_twentyfour_genus_add_two_le_seven_inducedDegenerateNum_one`,
  `SimpleGraph.card_sub_two_mul_genus_add_four_le_three_mul_inducedDegenerateNum_two`,
  `SimpleGraph.card_sub_two_mul_genus_add_two_le_two_mul_inducedDegenerateNum_three`,
  `SimpleGraph.three_card_sub_four_genus_add_four_le_five_inducedDegenerateNum_four`,
  `SimpleGraph.two_card_sub_two_genus_add_two_le_three_inducedDegenerateNum_five`,
  and real division corollaries for `d = 1..5`.
* `SimpleGraph.InducedForestGenusHalfConjectureFor`,
  `SimpleGraph.InducedForestGenusHalfConjecture`,
  `SimpleGraph.inducedForestGenusHalfConjectureFor_def`,
  `SimpleGraph.inducedForestGenusHalfConjectureFor_iff`,
  `SimpleGraph.inducedForestGenusHalfConjecture_def`,
  `SimpleGraph.inducedForestGenusHalfConjecture_iff`,
  `SimpleGraph.inducedForestGenusHalfConjectureFor_iff_forall_fin`,
  `SimpleGraph.inducedForestGenusHalfConjecture_iff_forall_fin`,
  `SimpleGraph.inducedForestGenusHalfConjecture_iff_forall_le`,
  `SimpleGraph.card_le_two_mul_inducedDegenerateNum_one_of_graphGenus_eq_zero_of_cliqueFree`.
* `SimpleGraph.graphGenus_top_fin_twelve`,
  `SimpleGraph.three_halves_le_of_inducedForestGenusHalf_one`,
  `SimpleGraph.four_le_of_inducedForestGenusHalf_six`,
  `SimpleGraph.not_inducedForestGenusHalf_one_zero`,
  `SimpleGraph.not_surface_d1_bound_empty_genus_zero`,
  `SimpleGraph.not_surface_d2_bound_sub_two`,
  `SimpleGraph.not_surface_d345_bound_singleton_genus_zero`,
  `SimpleGraph.not_printed_d4_bound_top_fin_twelve`,
  `SimpleGraph.not_printed_d5_bound_top_fin_twelve`.

## References

* Alexander Clow, Sean Kim, Ladislav Stacho, *A Note on Large Degenerate Induced Subgraphs in
  Sparse Graphs*, arXiv:2511.13693 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 1. Minimum-Degree Order Bounds and $6$-Degenerate Cores on Bounded-Genus Graphs -/

section MinDegreeAndSixCore

/-- **Euler minimum-degree order bound (cleared integer form)**: for `k ≥ 1`, any finite simple
graph `G` with `k + 6 ≤ G.minDegree` satisfies `k * Fintype.card V + 12 ≤ 12 * G.graphGenus`. -/
theorem mul_card_add_twelve_le_twelve_mul_graphGenus {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hmin : k + 6 ≤ G.minDegree) :
    k * Fintype.card V + 12 ≤ 12 * G.graphGenus := by
  have hne : Nonempty V := by
    by_contra hempty
    have hempty' : IsEmpty V := not_nonempty_iff.mp hempty
    let _ : Subsingleton V := hempty'.subsingleton
    have hm0 : G.minDegree = 0 := minDegree_of_subsingleton G
    omega
  obtain ⟨v₀⟩ := hne
  have hv_lt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
  have hdv : k + 6 ≤ G.degree v₀ := hmin.trans (G.minDegree_le_degree v₀)
  have hV8 : 8 ≤ Fintype.card V := by omega
  have heuler := card_edgeFinset_add_six_le_of_graphGenus G (by omega)
  have hsum : (k + 6) * Fintype.card V ≤ 2 * G.edgeFinset.card := by
    calc (k + 6) * Fintype.card V
        ≤ G.minDegree * Fintype.card V := Nat.mul_le_mul_right _ hmin
      _ = ∑ _v : V, G.minDegree := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hmul : (k + 6) * Fintype.card V = k * Fintype.card V + 6 * Fintype.card V :=
    Nat.add_mul k 6 _
  omega

/-- **Euler minimum-degree order bound (real division form)**: for `k ≥ 1`, any finite simple
graph `G` with `G.graphGenus ≤ g` and `k + 6 ≤ G.minDegree` has fewer than `12g / k` vertices. -/
theorem card_lt_twelve_mul_div_of_add_six_le_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k g : ℕ} (hk : 1 ≤ k)
    (hg : G.graphGenus ≤ g) (hmin : k + 6 ≤ G.minDegree) :
    (Fintype.card V : ℝ) < 12 * (g : ℝ) / (k : ℝ) := by
  have hnat := mul_card_add_twelve_le_twelve_mul_graphGenus G hk hmin
  have hle : k * Fintype.card V + 12 ≤ 12 * g := hnat.trans (Nat.mul_le_mul_left 12 hg)
  have hcast : (k : ℝ) * (Fintype.card V : ℝ) + 12 ≤ 12 * (g : ℝ) := by exact_mod_cast hle
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [lt_div_iff₀ hk_pos]
  linarith

/-- **Integer-genus form of the Euler minimum-degree order bound**: valid for any integer `g : ℤ`
satisfying `(G.graphGenus : ℤ) ≤ g` (which forces `0 < g`). -/
theorem card_lt_twelve_mul_div_of_add_six_le_minDegree_int {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {g : ℤ} (hk : 1 ≤ k)
    (hg : (G.graphGenus : ℤ) ≤ g) (hmin : k + 6 ≤ G.minDegree) :
    (Fintype.card V : ℝ) < 12 * (g : ℝ) / (k : ℝ) := by
  have hg_nat : 0 ≤ g := (Int.natCast_nonneg G.graphGenus).trans hg
  have hg' : G.graphGenus ≤ g.toNat := by omega
  have hreal := card_lt_twelve_mul_div_of_add_six_le_minDegree G hk hg' hmin
  rwa [show ((g.toNat : ℕ) : ℝ) = (g : ℝ) by exact_mod_cast Int.toNat_of_nonneg hg_nat] at hreal

private lemma exists_finset_isSubgraphDegenerate_six_aux :
    ∀ n : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      ∀ g : ℕ, 1 ≤ g → G.graphGenus ≤ g →
      ∃ S : Finset V, Fintype.card V - (12 * g - 1) ≤ S.card ∧
        (G.induce (S : Set V)).IsSubgraphDegenerate 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard g hg1 hg
    classical
    by_cases hlt : Fintype.card V < 12 * g
    · refine ⟨∅, ?_, ?_⟩
      · have hzero : Fintype.card V - (12 * g - 1) = 0 := by omega
        rw [hzero]; exact Nat.zero_le _
      · rw [Finset.coe_empty]; exact IsSubgraphDegenerate.of_subsingleton 6
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hmin_le : G.minDegree ≤ 6 := by
        by_contra! hgt
        have h7 : 1 + 6 ≤ G.minDegree := by omega
        have hbad := mul_card_add_twelve_le_twelve_mul_graphGenus G (k := 1) le_rfl h7
        omega
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have hdv : G.degree v ≤ 6 := by rw [← hv]; exact hmin_le
      let V' := {x : V // x ≠ v}
      let G' : SimpleGraph V' := G.induce {x : V | x ≠ v}
      have hcard' : Fintype.card V' = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hg' : G'.graphGenus ≤ g := (graphGenus_induce_le G {x : V | x ≠ v}).trans hg
      obtain ⟨S', hScard', hSdeg'⟩ := ih (Fintype.card V') (by omega) V' G' rfl g hg1 hg'
      let emb : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let S : Finset V := insert v (S'.map emb)
      have hv_not : v ∉ S'.map emb := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro x _ hx
        exact x.property hx
      have hScard : S.card = S'.card + 1 := by
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_map]
      refine ⟨S, by omega, ?_⟩
      have hvS : v ∈ (S : Set V) := Finset.mem_coe.mpr (Finset.mem_insert_self v (S'.map emb))
      intro T hTfin hTne
      by_cases hvT : (⟨v, hvS⟩ : ↥(S : Set V)) ∈ T
      · refine ⟨⟨v, hvS⟩, hvT, ?_⟩
        have himg : Subtype.val ''
            {w ∈ T | (G.induce (S : Set V)).Adj ⟨v, hvS⟩ w} ⊆ G.neighborSet v := by
          rintro _ ⟨w, ⟨_, hadj⟩, rfl⟩
          exact hadj
        calc {w ∈ T | (G.induce (S : Set V)).Adj ⟨v, hvS⟩ w}.ncard
            = (Subtype.val ''
                {w ∈ T | (G.induce (S : Set V)).Adj ⟨v, hvS⟩ w}).ncard :=
              (Set.ncard_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (G.neighborSet v).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
          _ = G.degree v := G.ncard_neighborSet v
          _ ≤ 6 := hdv
      · let f : ↥(S' : Set V') → ↥(S : Set V) := fun y ↦
          ⟨y.val.val, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_map_of_mem emb y.property))⟩
        have hf_inj : Function.Injective f := fun y₁ y₂ heq ↦
          Subtype.ext (Subtype.ext (congrArg (fun z : ↥(S : Set V) ↦ z.val) heq))
        let T' : Set ↥(S' : Set V') := f ⁻¹' T
        have hT'fin : T'.Finite := hTfin.preimage hf_inj.injOn
        have hT'ne : T'.Nonempty := by
          obtain ⟨⟨x, hxS⟩, hxT⟩ := hTne
          have hxne : x ≠ v := fun hxeq ↦ hvT (by subst hxeq; exact hxT)
          obtain ⟨y, hyS', hyx⟩ :=
            Finset.mem_map.mp (Finset.mem_insert.mp hxS |>.resolve_left hxne)
          have hfx : f ⟨y, hyS'⟩ = ⟨x, hxS⟩ := Subtype.ext hyx
          exact ⟨⟨y, hyS'⟩, by change f ⟨y, hyS'⟩ ∈ T; rw [hfx]; exact hxT⟩
        obtain ⟨y₀, hy₀T', hy₀deg⟩ := hSdeg' T' hT'fin hT'ne
        refine ⟨f y₀, hy₀T', ?_⟩
        have himg : f '' {w ∈ T' | (G'.induce (S' : Set V')).Adj y₀ w} =
            {u ∈ T | (G.induce (S : Set V)).Adj (f y₀) u} := by
          ext u
          constructor
          · rintro ⟨w, ⟨hwT', hadj⟩, rfl⟩
            exact ⟨hwT', hadj⟩
          · rintro ⟨huT, hadj⟩
            have hune : u.val ≠ v := fun hueq ↦
              hvT ((Subtype.ext hueq.symm : (⟨v, hvS⟩ : ↥(S : Set V)) = u) ▸ huT)
            obtain ⟨y, hyS', hyu⟩ :=
              Finset.mem_map.mp (Finset.mem_insert.mp u.property |>.resolve_left hune)
            have hfy : f ⟨y, hyS'⟩ = u := Subtype.ext hyu
            refine ⟨⟨y, hyS'⟩, ⟨by change f ⟨y, hyS'⟩ ∈ T; rwa [hfy], ?_⟩, hfy⟩
            change G.Adj y₀.val.val y.val
            rw [show y.val = u.val from hyu]
            exact hadj
        rw [← himg, Set.ncard_image_of_injective _ hf_inj]
        exact hy₀deg

/-- **Bounded-genus `6`-degenerate core**: for `1 ≤ g`, every finite simple graph `G` with
`G.graphGenus ≤ g` has an induced `6`-subgraph-degenerate subgraph on at least
`|V| - (12g - 1)` vertices. -/
theorem exists_finset_isSubgraphDegenerate_six_of_graphGenus_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {g : ℕ} (hg1 : 1 ≤ g) (hg : G.graphGenus ≤ g) :
    ∃ S : Finset V, Fintype.card V - (12 * g - 1) ≤ S.card ∧
      (G.induce (S : Set V)).IsSubgraphDegenerate 6 :=
  exists_finset_isSubgraphDegenerate_six_aux (Fintype.card V) V G rfl g hg1 hg

/-- Consequently, every finite simple graph `G` with `G.graphGenus ≤ g` satisfies
`(Fintype.card V : ℤ) - 12 * (g : ℤ) + 1 ≤ G.inducedDegenerateNum 6`. -/
theorem card_sub_twelve_mul_graphGenus_le_inducedDegenerateNum_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) {g : ℕ} (hg1 : 1 ≤ g) (hg : G.graphGenus ≤ g) :
    (Fintype.card V : ℤ) - 12 * (g : ℤ) + 1 ≤ G.inducedDegenerateNum 6 := by
  obtain ⟨S, hScard, hS⟩ := exists_finset_isSubgraphDegenerate_six_of_graphGenus_le G hg1 hg
  have hle : S.card ≤ G.inducedDegenerateNum 6 := hS.card_le_inducedDegenerateNum
  omega

end MinDegreeAndSixCore

/-! ### 2. Induced Degeneracy Bounds on Bounded-Genus Surfaces -/

section SurfaceInducedDegeneracy

/-- **General surface bipartite-crossing bound**: for `1 ≤ d`, every finite simple graph `G`
with `G.graphGenus ≤ g` and `(2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g` satisfies
`((d : ℤ) - 1) * Fintype.card V - 4 * (g : ℤ) + 4 ≤ ((d : ℤ) + 1) * G.inducedDegenerateNum d`. -/
theorem sub_one_mul_card_le_add_one_mul_inducedDegenerateNum_of_graphGenus {V : Type*}
    [Fintype V] (G : SimpleGraph V) {d g : ℕ} (hd : 1 ≤ d)
    (hVg : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) (hg : G.graphGenus ≤ g) :
    ((d : ℤ) - 1) * Fintype.card V - 4 * (g : ℤ) + 4 ≤
      ((d : ℤ) + 1) * G.inducedDegenerateNum d := by
  classical
  by_cases hVg3 : (3 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g
  · let ord : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    obtain ⟨B, H, hHG, hHbip, hBdeg, _, hHedge, _, _⟩ :=
      exists_partition_bipartite_crossing_of_equiv G d ord
    have heul := card_edgeFinset_le_int_of_graphGenus_of_cliqueFree H
      (hHbip.cliqueFree (by decide)) hVg3 ((graphGenus_le_of_le hHG).trans hg)
    have hred : (Finset.univ \ B).card = Fintype.card V - B.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hBleV : B.card ≤ Fintype.card V := B.card_le_univ
    have hBleA : B.card ≤ G.inducedDegenerateNum d := hBdeg.card_le_inducedDegenerateNum
    have hcrossZ : ((d : ℤ) + 1) * ((Fintype.card V : ℤ) - (B.card : ℤ)) ≤
        (H.edgeFinset.card : ℤ) := by
      have h1 : (d + 1) * (Finset.univ \ B).card ≤ H.edgeFinset.card := hHedge
      have h1Z : ((d : ℤ) + 1) * ((Finset.univ \ B).card : ℤ) ≤ (H.edgeFinset.card : ℤ) := by
        exact_mod_cast h1
      rw [hred] at h1Z
      rwa [show ((Fintype.card V - B.card : ℕ) : ℤ) = (Fintype.card V : ℤ) - (B.card : ℤ) by
        omega] at h1Z
    have hBleZ : (B.card : ℤ) ≤ (G.inducedDegenerateNum d : ℤ) := by exact_mod_cast hBleA
    have hmul : ((d : ℤ) + 1) * (B.card : ℤ) ≤ ((d : ℤ) + 1) * (G.inducedDegenerateNum d : ℤ) :=
      mul_le_mul_of_nonneg_left hBleZ (by omega)
    linarith
  · have hV2 : Fintype.card V = 2 := by omega
    have hg0 : g = 0 := by omega
    have hGdeg : G.IsSubgraphDegenerate d :=
      (isSubgraphDegenerate_card_sub_one_of_finite G).mono
        (by rw [Nat.card_eq_fintype_card, hV2]; omega)
    rw [hGdeg.inducedDegenerateNum_eq_card, hV2, hg0]
    ring_nf
    exact le_rfl

/-- Every finite planar simple graph (`graphGenus = 0`) is `5`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_five_of_graphGenus_eq_zero {V : Type*} [Finite V]
    (G : SimpleGraph V) (hg : G.graphGenus = 0) : G.IsSubgraphDegenerate 5 := by
  classical
  intro T hTfin hTne
  have : Fintype V := Fintype.ofFinite V
  let S : Finset V := hTfin.toFinset
  let H : SimpleGraph S := G.induce (S : Set V)
  have hSne : Nonempty S := by
    obtain ⟨x, hx⟩ := hTne
    exact ⟨⟨x, hTfin.mem_toFinset.mpr hx⟩⟩
  obtain ⟨u, hu⟩ := H.exists_minimal_degree_vertex
  have hmin5 : H.minDegree ≤ 5 := by
    by_cases hS3 : Fintype.card S ≤ 6
    · have hlt : H.degree u < Fintype.card S := H.degree_lt_card_verts u
      omega
    · have heul := card_edgeFinset_add_six_le_of_graphGenus H (by omega)
      have hgen : H.graphGenus = 0 :=
        Nat.eq_zero_of_le_zero ((graphGenus_induce_le G (S : Set V)).trans hg.le)
      rw [hgen, mul_zero, add_zero] at heul
      have hsum : H.minDegree * Fintype.card S ≤ 2 * H.edgeFinset.card := by
        calc H.minDegree * Fintype.card S
            = ∑ _v : S, H.minDegree := by simp [mul_comm]
          _ ≤ ∑ v : S, H.degree v := Finset.sum_le_sum fun v _ ↦ H.minDegree_le_degree v
          _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
      nlinarith
  have hdu : H.degree u ≤ 5 := hu ▸ hmin5
  refine ⟨u.val, hTfin.mem_toFinset.mp u.property, ?_⟩
  have hsub : Subtype.val '' (H.neighborSet u) = {w ∈ T | G.Adj u.val w} := by
    ext w
    constructor
    · rintro ⟨⟨x, hx⟩, hxu, rfl⟩
      exact ⟨hTfin.mem_toFinset.mp hx, hxu⟩
    · rintro ⟨hwT, hadj⟩
      exact ⟨⟨w, hTfin.mem_toFinset.mpr hwT⟩, hadj, rfl⟩
  rw [← hsub, Set.ncard_image_of_injective _ Subtype.val_injective, H.ncard_neighborSet]
  exact hdu

/-- Alon--Kahn--Seymour tangent bound at `x ∈ {5, 6}` for `d = 1`:
`12 * |V| - 2 * |E(G)| ≤ 21 * a₁(G)`. -/
theorem twelve_mul_card_sub_two_mul_edges_le_twentyone_a1 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (12 : ℤ) * Fintype.card V - 2 * (G.edgeFinset.card : ℤ) ≤
      21 * G.inducedDegenerateNum 1 := by
  have hpoint : ∀ x : ℕ,
      (12 - (x : ℝ)) / 21 ≤ min (1 : ℝ) ((((1 : ℕ) : ℝ) + 1) / ((x : ℝ) + 1)) := fun x ↦ by
    simp only [Nat.cast_one]
    refine le_min (by have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x; linarith) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hquad : 0 ≤ ((x : ℝ) - 5) * ((x : ℝ) - 6) := by
      rcases le_or_gt x 5 with hx | hx
      · have hx5 : (x : ℝ) ≤ 5 := by exact_mod_cast hx
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hx6 : (6 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 6 ≤ x)
        exact mul_nonneg (by linarith) (by linarith)
    linarith
  have hsum : ∑ v : V, ((12 - (G.degree v : ℝ)) / 21) ≤ (G.inducedDegenerateNum 1 : ℝ) :=
    (Finset.sum_le_sum fun v _ ↦ hpoint (G.degree v)).trans
      (sum_min_one_div_degree_add_one_le_inducedDegenerateNum G 1)
  have hdeg : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsum' : ((12 * Fintype.card V : ℝ) - 2 * (G.edgeFinset.card : ℝ)) / 21 ≤
      (G.inducedDegenerateNum 1 : ℝ) := by
    calc ((12 * Fintype.card V : ℝ) - 2 * (G.edgeFinset.card : ℝ)) / 21
        = ∑ v : V, ((12 - (G.degree v : ℝ)) / 21) := by
          simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, hdeg]
          ring
      _ ≤ (G.inducedDegenerateNum 1 : ℝ) := hsum
  exact_mod_cast show (12 : ℝ) * (Fintype.card V : ℝ) - 2 * (G.edgeFinset.card : ℝ) ≤
      21 * (G.inducedDegenerateNum 1 : ℝ) by linarith

/-- **Strengthened surface induced-forest bound (`d = 1`, cleared integer form)**: whenever
`(1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g` and `G.graphGenus ≤ g`,
`2 * Fintype.card V - 4 * g + 4 ≤ 7 * G.inducedDegenerateNum 1`. -/
theorem two_card_sub_four_genus_add_four_le_seven_inducedDegenerateNum_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) {g : ℕ} (hVg : (1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g)
    (hg : G.graphGenus ≤ g) :
    2 * (Fintype.card V : ℤ) - 4 * (g : ℤ) + 4 ≤ 7 * G.inducedDegenerateNum 1 := by
  classical
  by_cases hV3 : 3 ≤ Fintype.card V
  · have haks := twelve_mul_card_sub_two_mul_edges_le_twentyone_a1 G
    have heul := card_edgeFinset_add_six_le_of_graphGenus G hV3
    have hE_le : (G.edgeFinset.card : ℤ) + 6 ≤ 3 * (Fintype.card V : ℤ) + 6 * (g : ℤ) := by
      have : G.edgeFinset.card + 6 ≤ 3 * Fintype.card V + 6 * g :=
        heul.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 6 hg) _)
      exact_mod_cast this
    omega
  · have hGdeg : G.IsSubgraphDegenerate 1 :=
      (isSubgraphDegenerate_card_sub_one_of_finite G).mono (by rw [Nat.card_eq_fintype_card]; omega)
    rw [hGdeg.inducedDegenerateNum_eq_card]
    omega

/-- **Surface induced-forest bound (`d = 1`, cleared integer form matching Clow--Kim--Stacho)**:
whenever `(1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g` and `G.graphGenus ≤ g`,
`2 * Fintype.card V - 24 * g + 2 ≤ 7 * G.inducedDegenerateNum 1`. -/
theorem two_card_sub_twentyfour_genus_add_two_le_seven_inducedDegenerateNum_one {V : Type*}
    [Fintype V] (G : SimpleGraph V) {g : ℕ} (hVg : (1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g)
    (hg : G.graphGenus ≤ g) :
    2 * (Fintype.card V : ℤ) - 24 * (g : ℤ) + 2 ≤ 7 * G.inducedDegenerateNum 1 := by
  have h := two_card_sub_four_genus_add_four_le_seven_inducedDegenerateNum_one G hVg hg
  omega

/-- **Surface `2`-degenerate induced subgraph bound (`d = 2`, cleared integer form)**:
whenever `(2 : ℤ) ≤ Fintype.card V + g` and `G.graphGenus ≤ g`,
`Fintype.card V - 2 * g + 4 ≤ 3 * G.inducedDegenerateNum 2`. -/
theorem card_sub_two_mul_genus_add_four_le_three_mul_inducedDegenerateNum_two {V : Type*}
    [Fintype V] (G : SimpleGraph V) {g : ℕ} (hVg : (2 : ℤ) ≤ Fintype.card V + g)
    (hg : G.graphGenus ≤ g) :
    (Fintype.card V : ℤ) - 2 * (g : ℤ) + 4 ≤ 3 * G.inducedDegenerateNum 2 := by
  classical
  by_cases hV3 : 3 ≤ Fintype.card V
  · have heul := card_edgeFinset_add_six_le_of_graphGenus G hV3
    have hE_le : (G.edgeFinset.card : ℤ) + 6 ≤ 3 * (Fintype.card V : ℤ) + 6 * (g : ℤ) := by
      have : G.edgeFinset.card + 6 ≤ 3 * Fintype.card V + 6 * g :=
        heul.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 6 hg) _)
      exact_mod_cast this
    have h11 := eleven_card_sub_two_edges_le_twelve_inducedDegenerateNum_two G
    have h45 := fortyfive_card_sub_six_edges_le_sixtyfour_inducedDegenerateNum_two G
    have ha3 : 3 ≤ G.inducedDegenerateNum 2 := by
      obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hV3
      have hSdeg : (G.induce (S : Set V)).IsSubgraphDegenerate 2 :=
        (isSubgraphDegenerate_card_sub_one_of_finite _).mono
          (by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hScard])
      exact hScard ▸ hSdeg.card_le_inducedDegenerateNum
    omega
  · have hGdeg : G.IsSubgraphDegenerate 2 :=
      (isSubgraphDegenerate_card_sub_one_of_finite G).mono (by rw [Nat.card_eq_fintype_card]; omega)
    rw [hGdeg.inducedDegenerateNum_eq_card]
    omega

/-- **Surface `3`-degenerate induced subgraph bound (`d = 3`, cleared integer form)**:
whenever `(2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g` and `G.graphGenus ≤ g`,
`Fintype.card V - 2 * g + 2 ≤ 2 * G.inducedDegenerateNum 3`. -/
theorem card_sub_two_mul_genus_add_two_le_two_mul_inducedDegenerateNum_three {V : Type*}
    [Fintype V] (G : SimpleGraph V) {g : ℕ} (hVg : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g)
    (hg : G.graphGenus ≤ g) :
    (Fintype.card V : ℤ) - 2 * (g : ℤ) + 2 ≤ 2 * G.inducedDegenerateNum 3 := by
  have h := sub_one_mul_card_le_add_one_mul_inducedDegenerateNum_of_graphGenus G (d := 3)
    (by omega) hVg hg
  omega

/-- **Surface `4`-degenerate induced subgraph bound (`d = 4`, sharp cleared integer form)**:
whenever `(2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g` and `G.graphGenus ≤ g`,
`3 * Fintype.card V - 4 * g + 4 ≤ 5 * G.inducedDegenerateNum 4`. -/
theorem three_card_sub_four_genus_add_four_le_five_inducedDegenerateNum_four {V : Type*}
    [Fintype V] (G : SimpleGraph V) {g : ℕ} (hVg : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g)
    (hg : G.graphGenus ≤ g) :
    3 * (Fintype.card V : ℤ) - 4 * (g : ℤ) + 4 ≤ 5 * G.inducedDegenerateNum 4 := by
  have h := sub_one_mul_card_le_add_one_mul_inducedDegenerateNum_of_graphGenus G (d := 4)
    (by omega) hVg hg
  omega

/-- **Surface `5`-degenerate induced subgraph bound (`d = 5`, sharp cleared integer form)**:
whenever `(2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g` and `G.graphGenus ≤ g`,
`2 * Fintype.card V - 2 * g + 2 ≤ 3 * G.inducedDegenerateNum 5`. -/
theorem two_card_sub_two_genus_add_two_le_three_inducedDegenerateNum_five {V : Type*}
    [Fintype V] (G : SimpleGraph V) {g : ℕ} (hVg : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g)
    (hg : G.graphGenus ≤ g) :
    2 * (Fintype.card V : ℤ) - 2 * (g : ℤ) + 2 ≤ 3 * G.inducedDegenerateNum 5 := by
  have h := sub_one_mul_card_le_add_one_mul_inducedDegenerateNum_of_graphGenus G (d := 5)
    (by omega) hVg hg
  omega

/-- Real-division form of `two_card_sub_four_genus_add_four_le_seven_inducedDegenerateNum_one`. -/
theorem two_mul_card_sub_four_genus_add_four_div_seven_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {g : ℕ} (hVg : (1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g)
    (hg : G.graphGenus ≤ g) :
    (2 * (Fintype.card V : ℝ) - 4 * (g : ℝ) + 4) / 7 ≤ (G.inducedDegenerateNum 1 : ℝ) := by
  have h : (2 * (Fintype.card V : ℝ) - 4 * (g : ℝ) + 4) ≤ 7 * (G.inducedDegenerateNum 1 : ℝ) := by
    exact_mod_cast two_card_sub_four_genus_add_four_le_seven_inducedDegenerateNum_one G hVg hg
  linarith

/-- Real-division form of
`two_card_sub_twentyfour_genus_add_two_le_seven_inducedDegenerateNum_one`. -/
theorem two_mul_card_sub_twentyfour_genus_add_two_div_seven_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {g : ℕ} (hVg : (1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g)
    (hg : G.graphGenus ≤ g) :
    (2 * (Fintype.card V : ℝ) - 24 * (g : ℝ) + 2) / 7 ≤ (G.inducedDegenerateNum 1 : ℝ) := by
  have h : (2 * (Fintype.card V : ℝ) - 24 * (g : ℝ) + 2) ≤ 7 * (G.inducedDegenerateNum 1 : ℝ) := by
    exact_mod_cast
      two_card_sub_twentyfour_genus_add_two_le_seven_inducedDegenerateNum_one G hVg hg
  linarith

/-- Real-division form of
`card_sub_two_mul_genus_add_four_le_three_mul_inducedDegenerateNum_two`. -/
theorem card_sub_two_mul_genus_add_four_div_three_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {g : ℕ} (hVg : (2 : ℤ) ≤ Fintype.card V + g)
    (hg : G.graphGenus ≤ g) :
    ((Fintype.card V : ℝ) - 2 * (g : ℝ) + 4) / 3 ≤ (G.inducedDegenerateNum 2 : ℝ) := by
  have h : ((Fintype.card V : ℝ) - 2 * (g : ℝ) + 4) ≤ 3 * (G.inducedDegenerateNum 2 : ℝ) := by
    exact_mod_cast card_sub_two_mul_genus_add_four_le_three_mul_inducedDegenerateNum_two G hVg hg
  linarith

/-- Real-division form of
`card_sub_two_mul_genus_add_two_le_two_mul_inducedDegenerateNum_three`. -/
theorem half_card_sub_genus_add_one_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {g : ℕ} (hVg : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g)
    (hg : G.graphGenus ≤ g) :
    (Fintype.card V : ℝ) / 2 - (g : ℝ) + 1 ≤ (G.inducedDegenerateNum 3 : ℝ) := by
  have h : ((Fintype.card V : ℝ) - 2 * (g : ℝ) + 2) ≤ 2 * (G.inducedDegenerateNum 3 : ℝ) := by
    exact_mod_cast card_sub_two_mul_genus_add_two_le_two_mul_inducedDegenerateNum_three G hVg hg
  linarith

/-- Real-division form of
`three_card_sub_four_genus_add_four_le_five_inducedDegenerateNum_four`. -/
theorem three_mul_card_sub_four_genus_add_four_div_five_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {g : ℕ} (hVg : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g)
    (hg : G.graphGenus ≤ g) :
    (3 * (Fintype.card V : ℝ) - 4 * (g : ℝ) + 4) / 5 ≤ (G.inducedDegenerateNum 4 : ℝ) := by
  have h : (3 * (Fintype.card V : ℝ) - 4 * (g : ℝ) + 4) ≤
      5 * (G.inducedDegenerateNum 4 : ℝ) := by
    exact_mod_cast three_card_sub_four_genus_add_four_le_five_inducedDegenerateNum_four G hVg hg
  linarith

/-- Real-division form of
`two_card_sub_two_genus_add_two_le_three_inducedDegenerateNum_five`. -/
theorem two_mul_card_sub_two_genus_add_two_div_three_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {g : ℕ} (hVg : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g)
    (hg : G.graphGenus ≤ g) :
    (2 * (Fintype.card V : ℝ) - 2 * (g : ℝ) + 2) / 3 ≤ (G.inducedDegenerateNum 5 : ℝ) := by
  have h : (2 * (Fintype.card V : ℝ) - 2 * (g : ℝ) + 2) ≤
      3 * (G.inducedDegenerateNum 5 : ℝ) := by
    exact_mod_cast two_card_sub_two_genus_add_two_le_three_inducedDegenerateNum_five G hVg hg
  linarith

end SurfaceInducedDegeneracy

/-! ### 3. Induced Forest Genus Conjecture and Triangle-Free Planar Theorem -/

section InducedForestConjecture

/-- **Clow--Kim--Stacho Fixed-Genus Half-Forest Conjecture** at genus `g`: there exists a constant
`C : ℝ` such that every finite simple graph `G` with `G.graphGenus = g` satisfies
`a₁(G) ≥ |V(G)| / 2 - C`. -/
def InducedForestGenusHalfConjectureFor.{u} (g : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    G.graphGenus = g → (Fintype.card V : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ)

/-- Definitional expansion of `SimpleGraph.InducedForestGenusHalfConjectureFor`. -/
theorem inducedForestGenusHalfConjectureFor_def.{u} (g : ℕ) :
    InducedForestGenusHalfConjectureFor.{u} g =
      ∃ C : ℝ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.graphGenus = g → (Fintype.card V : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ) := rfl

/-- Characterization of `SimpleGraph.InducedForestGenusHalfConjectureFor`. -/
@[simp, grind =]
theorem inducedForestGenusHalfConjectureFor_iff.{u} (g : ℕ) :
    InducedForestGenusHalfConjectureFor.{u} g ↔
      ∃ C : ℝ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.graphGenus = g → (Fintype.card V : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ) := Iff.rfl

/-- **Clow--Kim--Stacho Induced Forest Genus Conjecture**: for every `g : ℕ`, there exists a
constant `f(g)` such that every finite simple graph `G` of genus `g` satisfies
`a₁(G) ≥ |V(G)| / 2 - f(g)`. -/
def InducedForestGenusHalfConjecture.{u} : Prop :=
  ∀ g : ℕ, InducedForestGenusHalfConjectureFor.{u} g

/-- Definitional expansion of `SimpleGraph.InducedForestGenusHalfConjecture`. -/
theorem inducedForestGenusHalfConjecture_def.{u} :
    InducedForestGenusHalfConjecture.{u} =
      ∀ g : ℕ, InducedForestGenusHalfConjectureFor.{u} g := rfl

/-- Characterization of `SimpleGraph.InducedForestGenusHalfConjecture`. -/
@[simp, grind =]
theorem inducedForestGenusHalfConjecture_iff.{u} :
    InducedForestGenusHalfConjecture.{u} ↔
      ∀ g : ℕ, InducedForestGenusHalfConjectureFor.{u} g := Iff.rfl

/-- Universe-polymorphic invariance of `InducedForestGenusHalfConjectureFor`: equivalence with the
`Fin n` specialization. -/
theorem inducedForestGenusHalfConjectureFor_iff_forall_fin.{u} (g : ℕ) :
    InducedForestGenusHalfConjectureFor.{u} g ↔
      ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.graphGenus = g → (n : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n G hg ↦ ?_⟩
    let iso : G.comap (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n) ≃g G := ⟨Equiv.ulift, Iff.rfl⟩
    have hV := hC (ULift.{u} (Fin n)) (G.comap Equiv.ulift) (iso.graphGenus_eq.trans hg)
    rw [iso.inducedDegenerateNum_eq, Fintype.card_congr Equiv.ulift, Fintype.card_fin] at hV
    exact hV
  · rintro ⟨C, hC⟩
    refine ⟨C, fun V _ G hg ↦ ?_⟩
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let iso : G.comap e ≃g G := ⟨e, Iff.rfl⟩
    have hfin := hC (Fintype.card V) (G.comap e) (iso.graphGenus_eq.trans hg)
    rw [iso.inducedDegenerateNum_eq] at hfin
    exact hfin

/-- Universe-polymorphic invariance of `InducedForestGenusHalfConjecture`. -/
theorem inducedForestGenusHalfConjecture_iff_forall_fin.{u} :
    InducedForestGenusHalfConjecture.{u} ↔
      ∀ g : ℕ, ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.graphGenus = g → (n : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ) :=
  forall_congr' inducedForestGenusHalfConjectureFor_iff_forall_fin

/-- Equivalence between `G.graphGenus = g` and `G.graphGenus ≤ g` formulations of
`InducedForestGenusHalfConjecture`. -/
theorem inducedForestGenusHalfConjecture_iff_forall_le.{u} :
    InducedForestGenusHalfConjecture.{u} ↔
      ∀ g : ℕ, ∃ C : ℝ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.graphGenus ≤ g → (Fintype.card V : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ) := by
  constructor
  · intro h g
    classical
    let f : ℕ → ℝ := fun k ↦ Classical.choose (h k)
    have hf : ∀ k (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.graphGenus = k → (Fintype.card V : ℝ) / 2 - f k ≤ (G.inducedDegenerateNum 1 : ℝ) :=
      fun k ↦ Classical.choose_spec (h k)
    let C : ℝ := ∑ k ∈ Finset.range (g + 1), max 0 (f k)
    refine ⟨C, fun V _ G hGg ↦ ?_⟩
    have hmem : G.graphGenus ∈ Finset.range (g + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hGg)
    have hfC : f G.graphGenus ≤ C :=
      (le_max_right 0 (f G.graphGenus)).trans
        (Finset.single_le_sum (fun k _ ↦ le_max_left 0 (f k)) hmem)
    linarith [hf G.graphGenus V G rfl]
  · intro h g
    obtain ⟨C, hC⟩ := h g
    exact ⟨C, fun V _ G hg ↦ hC V G hg.le⟩

/-- **Triangle-free planar half-forest theorem (standard Lean axioms only)**: every finite
  triangle-free planar
graph (`H.CliqueFree 3`, `H.graphGenus = 0`) has an induced forest of order at least `|V| / 2`. -/
theorem card_le_two_mul_inducedDegenerateNum_one_of_graphGenus_eq_zero_of_cliqueFree
    {V : Type*} [Fintype V] (H : SimpleGraph V) (hcf : H.CliqueFree 3) (hg : H.graphGenus = 0) :
    Fintype.card V ≤ 2 * H.inducedDegenerateNum 1 := by
  have hdeg3 : H.IsSubgraphDegenerate 3 :=
    isSubgraphDegenerate_three_of_graphGenus_eq_zero_of_cliqueFree H hcf hg
  have hadd := card_le_inducedDegenerateNum_add_of_isSubgraphDegenerate (d := 1) (k := 3)
    (by omega) hdeg3
  have heq : H.inducedDegenerateNum (3 - 1 - 1) = H.inducedDegenerateNum 1 := rfl
  rw [heq] at hadd
  omega

end InducedForestConjecture

/-! ### 4. Complete Graph $K_{12}$ Genus-`6` Witness and Sharpness Counterexamples -/

section K12AndSharpness

private lemma isGraphRotation_of_fst {W : Type*} {H : SimpleGraph W} {ρ : Perm H.Dart}
    (hfst : ∀ d : H.Dart, (ρ d).fst = d.fst)
    (htrans : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → ρ.SameCycle d₁ d₂) :
    IsGraphRotation H ρ := fun d₁ d₂ ↦ by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, htrans d₁ d₂⟩
  have hinv : ∀ d : H.Dart, (ρ⁻¹ d).fst = d.fst := fun d ↦ by
    have := hfst (ρ⁻¹ d); simpa using this.symm
  have hpow : ∀ m : ℤ, ((ρ ^ m) d₁).fst = d₁.fst := fun m ↦
    Int.induction_on m rfl
      (fun n ih ↦ by rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hfst, ih])
      (fun n ih ↦ by
        rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply,
          hinv, ih])
  exact (hpow k).symm.trans (congrArg (fun d : H.Dart ↦ d.fst) hk)

private lemma rotationGenus_top_of_triangular {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {ρ : Perm (⊤ : SimpleGraph (Fin n)).Dart}
    (hrot : IsGraphRotation (⊤ : SimpleGraph (Fin n)) ρ)
    (hface3 : ∀ d, (rotationFacePerm (⊤ : SimpleGraph (Fin n)) ρ)^[3] d = d) :
    12 * (rotationGenus (⊤ : SimpleGraph (Fin n)) ρ : ℤ) = (n : ℤ) * (n - 7) + 12 := by
  have hdegV : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree,
      show (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v from by ext w; simp,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hdeg3 : ∀ f : RotationFace (⊤ : SimpleGraph (Fin n)) ρ,
      rotationFaceDegree (⊤ : SimpleGraph (Fin n)) ρ f = 3 := fun f ↦ by
    have hge := three_le_rotationFaceDegree hrot (fun v ↦ by rw [hdegV]; omega) f
    obtain ⟨d, rfl⟩ := rotationFaceOf_surjective (⊤ : SimpleGraph (Fin n)) ρ f
    have hle : Function.minimalPeriod (rotationFacePerm (⊤ : SimpleGraph (Fin n)) ρ) d ≤ 3 :=
      Function.IsPeriodicPt.minimalPeriod_le (by norm_num) (hface3 d)
    rw [rotationFaceDegree_eq_minimalPeriod] at hge ⊢; omega
  have h2E : 2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n * (n - 1) := by
    have h := (⊤ : SimpleGraph (Fin n)).sum_degrees_eq_twice_card_edges
    simp only [hdegV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h; omega
  have h3F : 3 * Fintype.card (RotationFace (⊤ : SimpleGraph (Fin n)) ρ) =
      2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    have h := sum_rotationFaceDegree_eq_two_mul_card_edges (⊤ : SimpleGraph (Fin n)) ρ
    simp only [hdeg3, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h; omega
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := ⟨fun a b ↦ by
    by_cases h : a = b
    · subst h; exact .refl _
    · exact Adj.reachable h⟩
  have heuler := euler_formula_of_isGraphRotation hconn
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)⟩⟩ hrot
  rw [Fintype.card_fin] at heuler
  have h2EZ : (2 : ℤ) * (⊤ : SimpleGraph (Fin n)).edgeFinset.card =
      (n : ℤ) * ((n : ℤ) - 1) := by
    have h1 : (2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℤ) =
        ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast h2E
    push_cast [show 1 ≤ n by omega] at h1; linarith
  have h3FZ : (3 : ℤ) * Fintype.card (RotationFace (⊤ : SimpleGraph (Fin n)) ρ) =
      (2 : ℤ) * (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by exact_mod_cast h3F
  nlinarith

private def a4Sig1 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 1

private def a4Sig (k v : ℕ) : ℕ :=
  Nat.iterate a4Sig1 (k % 3) (v % 4)

private lemma a4Sig1_lt_four (v : ℕ) : a4Sig1 v < 4 := by
  rcases v with _ | _ | _ | _ <;> simp [a4Sig1]

private lemma a4Sig_lt_four (k v : ℕ) : a4Sig k v < 4 := by
  unfold a4Sig
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hv : v % 4 < 4 := Nat.mod_lt _ (by decide)
  rcases hk with h | h | h <;> rw [h]
  · simpa [Nat.iterate] using hv
  · simpa [Nat.iterate] using a4Sig1_lt_four (v % 4)
  · simpa [Nat.iterate] using a4Sig1_lt_four (a4Sig1 (v % 4))

private def a4Mul (x y : Fin 12) : Fin 12 :=
  let c1 := x.val / 4
  let v1 := x.val % 4
  let c2 := y.val / 4
  let v2 := y.val % 4
  ⟨((c1 + c2) % 3) * 4 + (v1 ^^^ a4Sig c1 v2), by
    have hc : (c1 + c2) % 3 < 3 := Nat.mod_lt _ (by decide)
    have h1 : v1 < 2 ^ 2 := Nat.mod_lt _ (by decide)
    have h2 : a4Sig c1 v2 < 2 ^ 2 := a4Sig_lt_four c1 v2
    have hv : v1 ^^^ a4Sig c1 v2 < 4 := Nat.xor_lt_two_pow h1 h2
    omega⟩

private def a4Inv (x : Fin 12) : Fin 12 :=
  let ci := (3 - x.val / 4) % 3
  ⟨ci * 4 + a4Sig ci (x.val % 4), by
    have hc : ci < 3 := Nat.mod_lt _ (by decide)
    have hv : a4Sig ci (x.val % 4) < 4 := a4Sig_lt_four ci (x.val % 4)
    omega⟩

private def k12Cycle : Fin 12 → Fin 12
  | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 9 | 4 => 8 | 5 => 1
  | 6 => 7 | 7 => 2 | 8 => 11 | 9 => 6 | 10 => 3 | 11 => 10

private def k12CycleInv : Fin 12 → Fin 12
  | 0 => 0 | 1 => 5 | 2 => 7 | 3 => 10 | 4 => 1 | 5 => 2
  | 6 => 9 | 7 => 6 | 8 => 4 | 9 => 3 | 10 => 11 | 11 => 8

private def k12Next (a b : Fin 12) : Fin 12 :=
  a4Mul a (k12Cycle (a4Mul (a4Inv a) b))

private def k12Prev (a b : Fin 12) : Fin 12 :=
  a4Mul a (k12CycleInv (a4Mul (a4Inv a) b))

/-- The complete graph $K_{12}$ on `Fin 12` has orientable combinatorial genus equal to `6`,
realized by an $A_4$-equivariant triangular rotation system. -/
theorem graphGenus_top_fin_twelve : (⊤ : SimpleGraph (Fin 12)).graphGenus = 6 := by
  let K12 : SimpleGraph (Fin 12) := ⊤
  have hlow : 6 ≤ K12.graphGenus := by
    have heul := card_edgeFinset_add_six_le_of_graphGenus K12 (by rw [Fintype.card_fin]; decide)
    have hcardE : K12.edgeFinset.card = 66 := by decide
    rw [hcardE, Fintype.card_fin] at heul
    omega
  let ρ : Perm K12.Dart :=
    { toFun := fun d ↦ ⟨(d.fst, k12Next d.fst d.snd),
        (by decide : ∀ a b : Fin 12, a ≠ b → a ≠ k12Next a b) d.fst d.snd d.adj⟩
      invFun := fun d ↦ ⟨(d.fst, k12Prev d.fst d.snd),
        (by decide : ∀ a b : Fin 12, a ≠ b → a ≠ k12Prev a b) d.fst d.snd d.adj⟩
      left_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl
        ((by decide : ∀ a b : Fin 12, a ≠ b → k12Prev a (k12Next a b) = b) d.fst d.snd d.adj))
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl
        ((by decide : ∀ a b : Fin 12, a ≠ b → k12Next a (k12Prev a b) = b) d.fst d.snd d.adj)) }
  have hcancelL : ∀ a t : Fin 12, a4Mul (a4Inv a) (a4Mul a t) = t := by decide
  have hcancelR : ∀ a t : Fin 12, a4Mul a (a4Mul (a4Inv a) t) = t := by decide
  have hrot : IsGraphRotation K12 ρ := isGraphRotation_of_fst (fun _ ↦ rfl)
    fun ⟨⟨a, b⟩, hab⟩ ⟨⟨a', c⟩, hac⟩ hfst ↦ by
      dsimp only at hfst; subst hfst
      have hpow_fst : ∀ n : ℕ, ((ρ ^ n) ⟨(a, b), hab⟩).fst = a := fun n ↦ by
        induction n with | zero => rfl | succ m ihm => rw [pow_succ', Perm.mul_apply]; exact ihm
      have hpow_snd : ∀ n : ℕ,
          ((ρ ^ n) ⟨(a, b), hab⟩).snd = a4Mul a (k12Cycle^[n] (a4Mul (a4Inv a) b)) := by
        intro n
        induction n with
        | zero => simp [hcancelR a b]
        | succ m ihm =>
          rw [pow_succ', Perm.mul_apply, Function.iterate_succ']
          change k12Next ((ρ ^ m) ⟨(a, b), hab⟩).fst ((ρ ^ m) ⟨(a, b), hab⟩).snd = _
          rw [hpow_fst m, ihm, k12Next, hcancelL]
          rfl
      have hx0 : a4Mul (a4Inv a) b ≠ 0 :=
        (by decide : ∀ u v : Fin 12, u ≠ v → a4Mul (a4Inv u) v ≠ 0) a b hab
      have hy0 : a4Mul (a4Inv a) c ≠ 0 :=
        (by decide : ∀ u v : Fin 12, u ≠ v → a4Mul (a4Inv u) v ≠ 0) a c hac
      obtain ⟨n, hn⟩ := (by decide : ∀ x y : Fin 12, x ≠ 0 → y ≠ 0 →
        ∃ n : Fin 11, k12Cycle^[n.val] x = y) (a4Mul (a4Inv a) b) (a4Mul (a4Inv a) c) hx0 hy0
      exact ⟨(n.val : ℤ), Dart.ext _ _ (Prod.ext (by rw [zpow_natCast, hpow_fst])
        (by rw [zpow_natCast, hpow_snd, hn, hcancelR]))⟩
  have hface3 : ∀ d : K12.Dart, (rotationFacePerm K12 ρ)^[3] d = d := fun ⟨⟨a, b⟩, hab⟩ ↦ by
    have ⟨h1, h2⟩ := (by decide : ∀ a b : Fin 12, a ≠ b →
      k12Prev (k12Prev b a) b = a ∧ k12Prev a (k12Prev b a) = b) a b hab
    exact Dart.ext _ _ (Prod.ext h1 (by
      change k12Prev (k12Prev (k12Prev b a) b) (k12Prev b a) = b
      rw [h1]; exact h2))
  have hg' : (12 : ℤ) * (rotationGenus K12 ρ : ℤ) = 72 := by
    have hg := rotationGenus_top_of_triangular (n := 12) (by norm_num) hrot hface3
    norm_num at hg
    exact hg
  have hgen6 : rotationGenus K12 ρ = 6 := by omega
  exact le_antisymm ((graphGenus_le_rotationGenus hrot).trans hgen6.le) hlow

/-- Any constant `C` witnessing `InducedForestGenusHalfConjectureFor 1` satisfies `3 / 2 ≤ C`,
as witnessed by $K_7$ (`graphGenus = 1`, `a₁ = 2`). -/
theorem three_halves_le_of_inducedForestGenusHalf_one {C : ℝ}
    (hC : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.graphGenus = 1 → (n : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ)) :
    (3 : ℝ) / 2 ≤ C := by
  have h7 := hC 7 (⊤ : SimpleGraph (Fin 7)) graphGenus_top_fin_seven
  have ha : (⊤ : SimpleGraph (Fin 7)).inducedDegenerateNum 1 = 2 := by
    rw [inducedDegenerateNum_top_of_finite, Fintype.card_fin]; decide
  rw [ha] at h7
  norm_num at h7 ⊢
  linarith

/-- Any constant `C` witnessing `InducedForestGenusHalfConjectureFor 6` satisfies `4 ≤ C`,
as witnessed by $K_{12}$ (`graphGenus = 6`, `a₁ = 2`). -/
theorem four_le_of_inducedForestGenusHalf_six {C : ℝ}
    (hC : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.graphGenus = 6 → (n : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ)) :
    (4 : ℝ) ≤ C := by
  have h12 := hC 12 (⊤ : SimpleGraph (Fin 12)) graphGenus_top_fin_twelve
  have ha : (⊤ : SimpleGraph (Fin 12)).inducedDegenerateNum 1 = 2 := by
    rw [inducedDegenerateNum_top_of_finite, Fintype.card_fin]; decide
  rw [ha] at h12
  norm_num at h12 ⊢
  linarith

/-- Non-triviality of `f(1) > 0` in `InducedForestGenusHalfConjecture`: `K_7` violates
`n / 2 ≤ a₁(G)` at genus `1`. -/
theorem not_inducedForestGenusHalf_one_zero :
    ∃ G : SimpleGraph (Fin 7), G.graphGenus = 1 ∧
      ¬ ((Fintype.card (Fin 7) : ℝ) / 2 ≤ (G.inducedDegenerateNum 1 : ℝ)) := by
  refine ⟨⊤, graphGenus_top_fin_seven, fun h ↦ ?_⟩
  have ha : (⊤ : SimpleGraph (Fin 7)).inducedDegenerateNum 1 = 2 := by
    rw [inducedDegenerateNum_top_of_finite, Fintype.card_fin]; decide
  rw [Fintype.card_fin, ha] at h
  norm_num at h

/-- Sharpness of `(1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g` in the `d = 1` surface bound: $K_0$
at `g = 0` violates `2 * |V| - 24 * g + 2 ≤ 7 * a₁`. -/
theorem not_surface_d1_bound_empty_genus_zero :
    (⊥ : SimpleGraph (Fin 0)).graphGenus ≤ 0 ∧
      ¬ (2 * (Fintype.card (Fin 0) : ℤ) - 24 * (0 : ℤ) + 2 ≤
          7 * ((⊥ : SimpleGraph (Fin 0)).inducedDegenerateNum 1 : ℤ)) := by
  refine ⟨by rw [graphGenus_bot], ?_⟩
  simp

/-- Sharpness of `(2 : ℤ) ≤ Fintype.card V + g` in the `d = 2` surface bound: both
`(K_0, g = 1)` and `(K_1, g = 0)` violate `|V| - 2 * g + 4 ≤ 3 * a₂`. -/
theorem not_surface_d2_bound_sub_two :
    ((⊥ : SimpleGraph (Fin 0)).graphGenus ≤ 1 ∧
      ¬ ((Fintype.card (Fin 0) : ℤ) - 2 * (1 : ℤ) + 4 ≤
          3 * ((⊥ : SimpleGraph (Fin 0)).inducedDegenerateNum 2 : ℤ))) ∧
    ((⊥ : SimpleGraph (Fin 1)).graphGenus ≤ 0 ∧
      ¬ ((Fintype.card (Fin 1) : ℤ) - 2 * (0 : ℤ) + 4 ≤
          3 * ((⊥ : SimpleGraph (Fin 1)).inducedDegenerateNum 2 : ℤ))) := by
  refine ⟨⟨by rw [graphGenus_bot]; decide, ?_⟩, ⟨by rw [graphGenus_bot], ?_⟩⟩ <;> simp

/-- Sharpness of `(2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g` in the `d = 3, 4, 5` surface bounds:
$K_1$ at `g = 0` violates all three inequalities. -/
theorem not_surface_d345_bound_singleton_genus_zero :
    (⊥ : SimpleGraph (Fin 1)).graphGenus ≤ 0 ∧
      ¬ ((Fintype.card (Fin 1) : ℤ) - 2 * (0 : ℤ) + 2 ≤
          2 * ((⊥ : SimpleGraph (Fin 1)).inducedDegenerateNum 3 : ℤ)) ∧
      ¬ (3 * (Fintype.card (Fin 1) : ℤ) - 4 * (0 : ℤ) + 4 ≤
          5 * ((⊥ : SimpleGraph (Fin 1)).inducedDegenerateNum 4 : ℤ)) ∧
      ¬ (2 * (Fintype.card (Fin 1) : ℤ) - 2 * (0 : ℤ) + 2 ≤
          3 * ((⊥ : SimpleGraph (Fin 1)).inducedDegenerateNum 5 : ℤ)) := by
  refine ⟨by rw [graphGenus_bot], ?_, ?_, ?_⟩ <;> simp

/-- Genus-`6` complete-graph refutation (`K_{12}`) of the unadjusted `d = 4` printed bound
`(3n - 2g + 4) / 5 ≤ a₄(G)` (`28 / 5 > 5`). -/
theorem not_printed_d4_bound_top_fin_twelve :
    (⊤ : SimpleGraph (Fin 12)).graphGenus = 6 ∧
      ¬ (3 * (Fintype.card (Fin 12) : ℤ) - 2 * (6 : ℤ) + 4 ≤
          5 * ((⊤ : SimpleGraph (Fin 12)).inducedDegenerateNum 4 : ℤ)) := by
  refine ⟨graphGenus_top_fin_twelve, ?_⟩
  rw [inducedDegenerateNum_top_of_finite, Fintype.card_fin]
  decide

/-- Genus-`6` complete-graph refutation (`K_{12}`) of the unadjusted `d = 5` printed bound
`(2n - g + 2) / 3 ≤ a₅(G)` (`20 / 3 > 6`). -/
theorem not_printed_d5_bound_top_fin_twelve :
    (⊤ : SimpleGraph (Fin 12)).graphGenus = 6 ∧
      ¬ (2 * (Fintype.card (Fin 12) : ℤ) - (6 : ℤ) + 2 ≤
          3 * ((⊤ : SimpleGraph (Fin 12)).inducedDegenerateNum 5 : ℤ)) := by
  refine ⟨graphGenus_top_fin_twelve, ?_⟩
  rw [inducedDegenerateNum_top_of_finite, Fintype.card_fin]
  decide

end K12AndSharpness

end SimpleGraph
