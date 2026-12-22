module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Harmonic Centrality of Finite Simple Graphs

This module defines the unnormalized (raw) harmonic index `SimpleGraph.rawHarmonic` and normalized
harmonic centrality `SimpleGraph.harmonicCentrality` of a vertex in a finite simple graph, develops
their basic metric and isomorphism properties, establishes characterizations of universal vertices
and complete graphs via unit harmonic centrality, proves closed-form formulas in the presence of a
universal neighbor and on Cartesian box products `G □ H`, and provides concrete `[Nontrivial]` and
boundary witnesses.

## Main declarations

* **Definitions and basic API**: `SimpleGraph.rawHarmonic`, `SimpleGraph.harmonicCentrality`,
  `SimpleGraph.rawHarmonic_def`, `SimpleGraph.harmonicCentrality_def`,
  `SimpleGraph.rawHarmonic_comm_dist`, `SimpleGraph.rawHarmonic_eq_sum_erase`,
  `SimpleGraph.rawHarmonic_eq_sum_reachable`, `SimpleGraph.rawHarmonic_of_subsingleton`,
  `SimpleGraph.harmonicCentrality_of_subsingleton`, `SimpleGraph.rawHarmonic_bot`,
  `SimpleGraph.harmonicCentrality_bot`, `SimpleGraph.rawHarmonic_top`,
  `SimpleGraph.harmonicCentrality_top`, `SimpleGraph.rawHarmonic_nonneg`,
  `SimpleGraph.harmonicCentrality_nonneg`, `SimpleGraph.rawHarmonic_le_card_sub_one`,
  `SimpleGraph.harmonicCentrality_le_one`, `SimpleGraph.rawHarmonic_eq_zero_of_isIsolated`,
  `SimpleGraph.harmonicCentrality_eq_zero_of_isIsolated`, `SimpleGraph.Connected.rawHarmonic_pos`,
  `SimpleGraph.Connected.harmonicCentrality_pos`, `SimpleGraph.Iso.rawHarmonic_eq`,
  `SimpleGraph.Iso.harmonicCentrality_eq`.
* **Universal vertex and completeness characterizations**:
  `SimpleGraph.rawHarmonic_eq_card_sub_one_iff_isUniversal`,
  `SimpleGraph.harmonicCentrality_eq_one_iff_isUniversal`,
  `SimpleGraph.harmonicCentrality_eq_one_iff_degree`,
  `SimpleGraph.forall_harmonicCentrality_eq_one_iff_eq_top`.
* **Structural and Cartesian box-product formulas**:
  `SimpleGraph.rawHarmonic_eq_of_isUniversal_neighbor`,
  `SimpleGraph.harmonicCentrality_eq_of_isUniversal_neighbor`,
  `SimpleGraph.rawHarmonic_boxProd_eq`, `SimpleGraph.harmonicCentrality_boxProd_eq`,
  `SimpleGraph.rawHarmonic_boxProd_fin_two`.
* **Concrete `[Nontrivial]` and boundary witnesses**:
  `SimpleGraph.harmonicCentrality_top_fin_four`,
  `SimpleGraph.harmonicCentrality_disconnected_witness`,
  `SimpleGraph.harmonicCentrality_unit_witness`.

## References

* Jose Mari E. Ortega, Rolito G. Eballe, *Harmonic Centrality in Some Graph Families*,
  arXiv:2111.12239 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

private lemma inv_natCast_le_one (n : ℕ) : ((n : ℝ))⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact inv_le_one_of_one_le₀ h1

private lemma card_erase_univ_real [Fintype V] [DecidableEq V] (u : V) :
    ((Finset.univ.erase u).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.cast_sub hpos,
    Nat.cast_one]

private lemma dist_eq_zero_of_isIsolated_right {G : SimpleGraph V} {u : V}
    (hu : G.IsIsolated u) (x : V) : G.dist x u = 0 := by
  rw [dist_eq_zero_iff_eq_or_not_reachable]
  by_cases hxu : x = u
  · exact Or.inl hxu
  · refine Or.inr fun ⟨p⟩ ↦ ?_
    rcases p.reverse with _ | ⟨hadj, _⟩
    · exact hxu rfl
    · exact hu _ hadj

private lemma dist_boxProd_of_connected {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (p q : V × W) :
    (G □ H).dist p q = G.dist p.1 q.1 + H.dist p.2 q.2 := by
  have hr : (G □ H).Reachable p q := reachable_boxProd.mpr ⟨hG p.1 q.1, hH p.2 q.2⟩
  have hcast : ((G □ H).dist p q : ℕ∞) = ((G.dist p.1 q.1 + H.dist p.2 q.2 : ℕ) : ℕ∞) := by
    rw [hr.coe_dist_eq_edist, edist_boxProd, ← (hG p.1 q.1).coe_dist_eq_edist,
      ← (hH p.2 q.2).coe_dist_eq_edist, Nat.cast_add]
  exact Nat.cast_injective hcast

/-! ### 1. Definitions and Basic API -/

/-- The unnormalized (raw) harmonic centrality of a vertex `u` in a finite simple graph `G`,
defined as `∑ x : V, ((G.dist x u : ℝ))⁻¹`. Because `(0 : ℝ)⁻¹ = 0` and `G.dist x u = 0` whenever
`x = u` or `x` is not reachable from `u`, this sums the reciprocals of shortest-path distances over
all reachable vertices `x ≠ u`. -/
noncomputable def rawHarmonic (G : SimpleGraph V) [Fintype V] (u : V) : ℝ :=
  ∑ x : V, ((G.dist x u : ℝ))⁻¹

/-- The normalized harmonic centrality of a vertex `u` in a finite simple graph `G`, defined as
`G.rawHarmonic u / ((Fintype.card V : ℝ) - 1)` (defaulting to `0` on subsingleton vertex types
via real division by `0`). -/
noncomputable def harmonicCentrality (G : SimpleGraph V) [Fintype V] (u : V) : ℝ :=
  G.rawHarmonic u / ((Fintype.card V : ℝ) - 1)

/-- Definitional expansion of `SimpleGraph.rawHarmonic`. -/
theorem rawHarmonic_def (G : SimpleGraph V) [Fintype V] (u : V) :
    G.rawHarmonic u = ∑ x : V, ((G.dist x u : ℝ))⁻¹ := rfl

/-- Definitional expansion of `SimpleGraph.harmonicCentrality`. -/
theorem harmonicCentrality_def (G : SimpleGraph V) [Fintype V] (u : V) :
    G.harmonicCentrality u = G.rawHarmonic u / ((Fintype.card V : ℝ) - 1) := rfl

/-- Symmetry of graph distance allows writing `G.rawHarmonic u` with `G.dist u x`. -/
theorem rawHarmonic_comm_dist (G : SimpleGraph V) [Fintype V] (u : V) :
    G.rawHarmonic u = ∑ x : V, ((G.dist u x : ℝ))⁻¹ := by
  simp_rw [rawHarmonic_def, dist_comm]

/-- Expression for `G.rawHarmonic u` omitting the self-term `x = u`. -/
theorem rawHarmonic_eq_sum_erase (G : SimpleGraph V) [Fintype V] [DecidableEq V] (u : V) :
    G.rawHarmonic u = ∑ x ∈ Finset.univ.erase u, ((G.dist x u : ℝ))⁻¹ := by
  rw [rawHarmonic_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  simp

/-- Expression for `G.rawHarmonic u` restricted to vertices `x ≠ u` reachable from `u`. -/
theorem rawHarmonic_eq_sum_reachable (G : SimpleGraph V) [Fintype V] (u : V)
    [DecidablePred (fun x ↦ x ≠ u ∧ G.Reachable x u)] :
    G.rawHarmonic u =
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ u ∧ G.Reachable x u), ((G.dist x u : ℝ))⁻¹ := by
  rw [rawHarmonic_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h
  · rfl
  · have hdist : G.dist x u = 0 := by
      rw [dist_eq_zero_iff_eq_or_not_reachable]
      tauto
    simp [hdist]

/-- On a subsingleton vertex type, every vertex has raw harmonic centrality `0`. -/
@[simp, grind =]
theorem rawHarmonic_of_subsingleton [Subsingleton V] (G : SimpleGraph V) [Fintype V] (u : V) :
    G.rawHarmonic u = 0 := by
  rw [rawHarmonic_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  obtain rfl := Subsingleton.elim x u
  simp

/-- On a subsingleton vertex type, every vertex has harmonic centrality `0`. -/
@[simp, grind =]
theorem harmonicCentrality_of_subsingleton [Subsingleton V] (G : SimpleGraph V) [Fintype V]
    (u : V) :
    G.harmonicCentrality u = 0 := by
  simp [harmonicCentrality_def]

/-- In the edgeless graph `⊥`, every vertex has raw harmonic centrality `0`. -/
@[simp, grind =]
theorem rawHarmonic_bot [Fintype V] (u : V) :
    (⊥ : SimpleGraph V).rawHarmonic u = 0 := by
  rw [rawHarmonic_def]
  simp

/-- In the edgeless graph `⊥`, every vertex has harmonic centrality `0`. -/
@[simp, grind =]
theorem harmonicCentrality_bot [Fintype V] (u : V) :
    (⊥ : SimpleGraph V).harmonicCentrality u = 0 := by
  simp [harmonicCentrality_def]

/-- In the complete graph `⊤` on `V`, every vertex has raw harmonic centrality `|V| - 1`. -/
theorem rawHarmonic_top [Fintype V] (u : V) :
    (⊤ : SimpleGraph V).rawHarmonic u = (Fintype.card V : ℝ) - 1 := by
  classical
  rw [rawHarmonic_eq_sum_erase]
  have hsum : ∑ x ∈ Finset.univ.erase u, (((⊤ : SimpleGraph V).dist x u : ℝ))⁻¹ =
      ∑ _x ∈ Finset.univ.erase u, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [dist_top_of_ne (Finset.ne_of_mem_erase hx)]
    norm_num
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, card_erase_univ_real]

/-- In the complete graph `⊤` on a nontrivial finite type, every vertex has harmonic centrality
`1`. -/
@[simp, grind =]
theorem harmonicCentrality_top [Fintype V] [Nontrivial V] (u : V) :
    (⊤ : SimpleGraph V).harmonicCentrality u = 1 := by
  rw [harmonicCentrality_def, rawHarmonic_top]
  have hlt : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  exact div_self (sub_ne_zero.mpr hlt.ne')

/-- The raw harmonic centrality of any vertex is nonnegative. -/
theorem rawHarmonic_nonneg (G : SimpleGraph V) [Fintype V] (u : V) :
    0 ≤ G.rawHarmonic u := by
  rw [rawHarmonic_def]
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

/-- The normalized harmonic centrality of any vertex is nonnegative. -/
theorem harmonicCentrality_nonneg (G : SimpleGraph V) [Fintype V] (u : V) :
    0 ≤ G.harmonicCentrality u := by
  rw [harmonicCentrality_def]
  have hpos : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
  exact div_nonneg (G.rawHarmonic_nonneg u) (sub_nonneg.mpr hpos)

/-- The raw harmonic centrality of any vertex is at most `|V| - 1`. -/
theorem rawHarmonic_le_card_sub_one (G : SimpleGraph V) [Fintype V] (u : V) :
    G.rawHarmonic u ≤ (Fintype.card V : ℝ) - 1 := by
  classical
  rw [rawHarmonic_eq_sum_erase]
  calc ∑ x ∈ Finset.univ.erase u, ((G.dist x u : ℝ))⁻¹
      ≤ ∑ _x ∈ Finset.univ.erase u, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ inv_natCast_le_one (G.dist x u)
    _ = (Fintype.card V : ℝ) - 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_erase_univ_real]

/-- The normalized harmonic centrality of any vertex is at most `1`. -/
theorem harmonicCentrality_le_one (G : SimpleGraph V) [Fintype V] (u : V) :
    G.harmonicCentrality u ≤ 1 := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · simp
  · have hlt : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
    have hpos : 0 < (Fintype.card V : ℝ) - 1 := sub_pos.mpr hlt
    rw [harmonicCentrality_def, div_le_one hpos]
    exact G.rawHarmonic_le_card_sub_one u

/-- An isolated vertex has raw harmonic centrality `0`. -/
theorem rawHarmonic_eq_zero_of_isIsolated {G : SimpleGraph V} [Fintype V] {u : V}
    (hu : G.IsIsolated u) : G.rawHarmonic u = 0 := by
  rw [rawHarmonic_def]
  exact Finset.sum_eq_zero fun x _ ↦ by simp [dist_eq_zero_of_isIsolated_right hu x]

/-- An isolated vertex has harmonic centrality `0`. -/
theorem harmonicCentrality_eq_zero_of_isIsolated {G : SimpleGraph V} [Fintype V] {u : V}
    (hu : G.IsIsolated u) : G.harmonicCentrality u = 0 := by
  rw [harmonicCentrality_def, rawHarmonic_eq_zero_of_isIsolated hu, zero_div]

/-- In a connected graph on a nontrivial finite vertex type, every vertex has strictly positive
raw harmonic centrality. -/
theorem Connected.rawHarmonic_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) : 0 < G.rawHarmonic u := by
  obtain ⟨w, hwu⟩ := exists_ne u
  have hpos : (0 : ℝ) < ((G.dist w u : ℝ))⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (hG.pos_dist_of_ne hwu))
  have hle : ((G.dist w u : ℝ))⁻¹ ≤ G.rawHarmonic u := by
    rw [rawHarmonic_def]
    exact Finset.single_le_sum (f := fun x : V ↦ ((G.dist x u : ℝ))⁻¹)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.mem_univ w)
  exact lt_of_lt_of_le hpos hle

/-- In a connected graph on a nontrivial finite vertex type, every vertex has strictly positive
normalized harmonic centrality. -/
theorem Connected.harmonicCentrality_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) : 0 < G.harmonicCentrality u := by
  have hlt : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rw [harmonicCentrality_def]
  exact div_pos (hG.rawHarmonic_pos u) (sub_pos.mpr hlt)

/-- Graph isomorphisms preserve `SimpleGraph.rawHarmonic`. -/
theorem Iso.rawHarmonic_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) : G.rawHarmonic u = H.rawHarmonic (e u) := by
  rw [rawHarmonic_def, rawHarmonic_def]
  exact Fintype.sum_equiv e.toEquiv _ _ fun x ↦ by simp

/-- Graph isomorphisms preserve `SimpleGraph.harmonicCentrality`. -/
theorem Iso.harmonicCentrality_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) : G.harmonicCentrality u = H.harmonicCentrality (e u) := by
  rw [harmonicCentrality_def, harmonicCentrality_def, e.rawHarmonic_eq u,
    Fintype.card_congr e.toEquiv]

/-! ### 2. Universal Vertex and Completeness Characterizations -/

/-- A vertex `u` has raw harmonic centrality `|V| - 1` if and only if `u` is universal in `G`. -/
theorem rawHarmonic_eq_card_sub_one_iff_isUniversal (G : SimpleGraph V) [Fintype V] (u : V) :
    G.rawHarmonic u = (Fintype.card V : ℝ) - 1 ↔ G.IsUniversal u := by
  classical
  rw [rawHarmonic_eq_sum_erase]
  have hcard : (Fintype.card V : ℝ) - 1 = ∑ _x ∈ Finset.univ.erase u, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_erase_univ_real]
  rw [hcard, Finset.sum_eq_sum_iff_of_le fun x _ ↦ inv_natCast_le_one (G.dist x u)]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
  refine ⟨fun h x hux ↦ ?_, fun h x hxu ↦ ?_⟩
  · have hx1 : (G.dist x u : ℝ) = 1 := inv_eq_one.mp (h x (Ne.symm hux))
    exact (dist_eq_one_iff_adj.mp (Nat.cast_eq_one.mp hx1)).symm
  · have hadj : G.Adj x u := (h (Ne.symm hxu)).symm
    rw [dist_eq_one_iff_adj.mpr hadj]
    norm_num

/-- On a nontrivial finite vertex type, a vertex `u` has harmonic centrality `1` if and only if
`u` is universal in `G`. -/
theorem harmonicCentrality_eq_one_iff_isUniversal (G : SimpleGraph V) [Fintype V] [Nontrivial V]
    (u : V) :
    G.harmonicCentrality u = 1 ↔ G.IsUniversal u := by
  have hlt : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hne : (Fintype.card V : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [harmonicCentrality_def, div_eq_one_iff_eq hne, G.rawHarmonic_eq_card_sub_one_iff_isUniversal]

/-- On a nontrivial finite vertex type, a vertex `u` has harmonic centrality `1` if and only if
its degree equals `|V| - 1`. -/
theorem harmonicCentrality_eq_one_iff_degree (G : SimpleGraph V) [Fintype V] [Nontrivial V]
    [DecidableRel G.Adj] (u : V) :
    G.harmonicCentrality u = 1 ↔ G.degree u = Fintype.card V - 1 := by
  rw [G.harmonicCentrality_eq_one_iff_isUniversal u, G.degree_eq_card_sub_one u]

/-- A finite simple graph on a nontrivial vertex type has harmonic centrality `1` at every vertex
if and only if it is the complete graph `⊤`. -/
theorem forall_harmonicCentrality_eq_one_iff_eq_top (G : SimpleGraph V) [Fintype V]
    [Nontrivial V] :
    (∀ u : V, G.harmonicCentrality u = 1) ↔ G = ⊤ := by
  simp_rw [G.harmonicCentrality_eq_one_iff_isUniversal, eq_top_iff_forall_isUniversal]

/-! ### 3. Structural and Cartesian Box-Product Formulas -/

/-- If `w` is a universal vertex of `G` distinct from `u`, then every vertex other than `u` has
distance `1` or `2` to `u`, so `G.rawHarmonic u = deg(u) + (|V| - 1 - deg(u)) / 2`. -/
theorem rawHarmonic_eq_of_isUniversal_neighbor [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u w : V} (hw : G.IsUniversal w) (huw : u ≠ w) :
    G.rawHarmonic u =
      (G.degree u : ℝ) + ((Fintype.card V - 1 - G.degree u : ℕ) : ℝ) / 2 := by
  classical
  rw [rawHarmonic_eq_sum_erase]
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    exact ((G.mem_neighborFinset u x).mp hx).ne.symm
  have hsplit := Finset.sum_sdiff (f := fun x : V ↦ ((G.dist x u : ℝ))⁻¹) hsub
  have hdeg : ∑ x ∈ G.neighborFinset u, ((G.dist x u : ℝ))⁻¹ = (G.degree u : ℝ) := by
    have hterm : ∑ x ∈ G.neighborFinset u, ((G.dist x u : ℝ))⁻¹ =
        ∑ _x ∈ G.neighborFinset u, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hadj : G.Adj x u := ((G.mem_neighborFinset u x).mp hx).symm
      rw [dist_eq_one_iff_adj.mpr hadj]
      norm_num
    rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
  have hnonadj : ∑ x ∈ (Finset.univ.erase u) \ G.neighborFinset u, ((G.dist x u : ℝ))⁻¹ =
      ((Fintype.card V - 1 - G.degree u : ℕ) : ℝ) / 2 := by
    have hterm : ∑ x ∈ (Finset.univ.erase u) \ G.neighborFinset u, ((G.dist x u : ℝ))⁻¹ =
        ∑ _x ∈ (Finset.univ.erase u) \ G.neighborFinset u, (2 : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
        mem_neighborFinset] at hx
      rcases hx with ⟨hxu, hnadj⟩
      have huw_adj : G.Adj u w := (hw (Ne.symm huw)).symm
      have hxw : x ≠ w := by
        rintro rfl
        exact hnadj huw_adj
      have hed : G.edist x u = 2 := by
        refine edist_eq_two_iff.mpr ⟨hxu, fun h ↦ hnadj h.symm, ⟨w, ?_⟩⟩
        exact G.mem_commonNeighbors.mpr ⟨(hw (Ne.symm hxw)).symm, huw_adj⟩
      have hdist : G.dist x u = 2 := by
        rw [dist, hed]
        rfl
      rw [hdist]
      norm_num
    rw [hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      G.card_neighborFinset_eq_degree, div_eq_mul_inv]
  rw [← hsplit, hdeg, hnonadj, add_comm]

/-- If `w` is a universal vertex of `G` distinct from `u` on a nontrivial finite vertex type, then
`G.harmonicCentrality u = (|V| - 1 + deg(u)) / (2 * (|V| - 1))`. -/
theorem harmonicCentrality_eq_of_isUniversal_neighbor [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (hw : G.IsUniversal w) (huw : u ≠ w) :
    G.harmonicCentrality u =
      ((Fintype.card V : ℝ) - 1 + (G.degree u : ℝ)) / (2 * ((Fintype.card V : ℝ) - 1)) := by
  rw [harmonicCentrality_def, G.rawHarmonic_eq_of_isUniversal_neighbor hw huw]
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hdeg : G.degree u ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
  have hcast : ((Fintype.card V - 1 - G.degree u : ℕ) : ℝ) =
      (Fintype.card V : ℝ) - 1 - (G.degree u : ℝ) := by
    rw [Nat.cast_sub hdeg, Nat.cast_sub hV, Nat.cast_one]
  have hlt : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hne : (Fintype.card V : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [hcast]
  field_simp
  ring

/-- Raw harmonic centrality on the Cartesian box product `G □ H` of two connected finite simple
graphs decomposes via coordinatewise shortest-path distances. -/
theorem rawHarmonic_boxProd_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (u : V) (v : W) :
    (G □ H).rawHarmonic (u, v) =
      ∑ x : V, ∑ y : W, ((G.dist x u + H.dist y v : ℕ) : ℝ)⁻¹ := by
  rw [rawHarmonic_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [dist_boxProd_of_connected hG hH (x, y) (u, v)]

/-- Normalized harmonic centrality on the Cartesian box product `G □ H` of two connected finite
simple graphs. -/
theorem harmonicCentrality_boxProd_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (u : V) (v : W) :
    (G □ H).harmonicCentrality (u, v) =
      (∑ x : V, ∑ y : W, ((G.dist x u + H.dist y v : ℕ) : ℝ)⁻¹) /
        ((Fintype.card V : ℝ) * (Fintype.card W : ℝ) - 1) := by
  rw [harmonicCentrality_def, rawHarmonic_boxProd_eq hG hH u v, Fintype.card_prod, Nat.cast_mul]

/-- Prism formula: raw harmonic centrality on `G □ K₂` (modeled as `G □ (⊤ : SimpleGraph (Fin 2))`)
for a connected finite simple graph `G`. -/
theorem rawHarmonic_boxProd_fin_two [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (j : Fin 2) :
    (G □ (⊤ : SimpleGraph (Fin 2))).rawHarmonic (u, j) =
      G.rawHarmonic u + 1 + ∑ x ∈ Finset.univ.erase u, ((G.dist x u + 1 : ℕ) : ℝ)⁻¹ := by
  rw [rawHarmonic_boxProd_eq hG connected_top u j]
  have hinner : ∀ x : V,
      ∑ y : Fin 2, ((G.dist x u + (⊤ : SimpleGraph (Fin 2)).dist y j : ℕ) : ℝ)⁻¹ =
        ((G.dist x u : ℝ))⁻¹ + ((G.dist x u + 1 : ℕ) : ℝ)⁻¹ := fun x ↦ by
    rw [Fin.sum_univ_two]
    fin_cases j
    · have h01 : (1 : Fin 2) ≠ 0 := by decide
      simp [dist_top_of_ne h01]
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp [dist_top_of_ne h01, add_comm]
  simp_rw [hinner, Finset.sum_add_distrib, ← rawHarmonic_def]
  have hself : ((G.dist u u + 1 : ℕ) : ℝ)⁻¹ = 1 := by simp
  rw [← Finset.add_sum_erase Finset.univ (fun x : V ↦ ((G.dist x u + 1 : ℕ) : ℝ)⁻¹)
    (Finset.mem_univ u), hself, add_assoc]

/-! ### 4. Concrete Nontrivial and Boundary Witnesses -/

/-- Concrete `[Nontrivial]` witness: in the complete graph on `Fin 4`, vertex `0` has normalized
harmonic centrality `1`. -/
theorem harmonicCentrality_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).harmonicCentrality 0 = 1 := by
  simp

/-- Concrete `[Nontrivial]` witness on a disconnected graph: in `(⊤ : SimpleGraph (Fin 2)) ⊕g
(⊥ : SimpleGraph Unit)`, vertex `.inl 0` has a nonempty neighbor set, yet the graph is
disconnected and `((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)).harmonicCentrality
(.inl 0) = 1 / 2`. -/
theorem harmonicCentrality_disconnected_witness :
    (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)).neighborSet (.inl 0)).Nonempty ∧
    ¬ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)).Connected ∧
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)).harmonicCentrality (.inl 0) =
      1 / 2 := by
  refine ⟨⟨.inl 1, by simp⟩, not_connected_sum, ?_⟩
  set G : SimpleGraph (Fin 2 ⊕ Unit) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)
  have hadj10 : G.Adj (.inl 1) (.inl 0) := by simp [G]
  have hdist10 : G.dist (.inl 1) (.inl 0) = 1 := dist_eq_one_iff_adj.mpr hadj10
  have hinr : ∀ y : Unit, G.dist (.inr y) (.inl 0) = 0 := fun y ↦
    dist_eq_zero_of_not_reachable fun h ↦ not_reachable_sum_inl_inr 0 y h.symm
  rw [harmonicCentrality_def, rawHarmonic_def, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [G, hdist10, hinr]
  norm_num

/-- Concrete subsingleton boundary witness: on the single-vertex edgeless graph
`(⊥ : SimpleGraph Unit)`, the normalized harmonic centrality at `()` defaults to `0`. -/
theorem harmonicCentrality_unit_witness :
    (⊥ : SimpleGraph Unit).harmonicCentrality () = 0 := by
  simp

end SimpleGraph
