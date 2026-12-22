module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.MinimalSeparator
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.GraphMinor.Treewidth
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Chordal Graph Metrics, Minimal-Separator Full Components, and the Chang–Nemhauser Inequality

This module establishes minimal-separator component characterizations and metric radius–diameter
bounds for chordal simple graphs on canonical `Mathlib` `SimpleGraph` carriers:

1. **Connectedness of closed metric balls**: every closed metric ball `G.metricBall x r` induces a
   connected subgraph of `G` on an arbitrary vertex type.
2. **Minimal separators and full components**: every `S`-full component `C` has external
   neighborhood `G.externalNeighborSet C = S`, `S` is a minimal separator iff `G - S` has two
   distinct connected components with external neighborhood `S`, and every minimal separator of a
   chordal graph is a clique.
3. **Chang–Nemhauser radius–diameter inequality**: on any finite connected chordal graph `G`,
   Helly's theorem on a junction tree of maximal cliques yields a maximal clique meeting every
   closed ball of radius `G.diam / 2`, hence a vertex of eccentricity at most `G.diam / 2 + 1`,
   giving `2 * G.radius ≤ G.ediam + 2` and `2 * G.radius.toNat - 2 ≤ G.diam`.
4. **Concrete witnesses**: the `6`-vertex `3`-sun `threeSunGraph` (`radius = 2`, `ediam = 2`,
   `diam = 2`, achieving equality in Chang–Nemhauser), the `4`-vertex path `pathGraph 4`
   (`radius = 2`, `diam = 3`), and the `6`-cycle `cycleGraph 6` (non-chordal with `radius = 3` and
   `ediam = 3`, refuting the inequality without chordality).

## Main declarations

- `SimpleGraph.connected_induce_metricBall`
- `SimpleGraph.IsFullComponentOf.externalNeighborSet_eq`,
  `SimpleGraph.isMinimalSeparator_iff_exists_two_connectedComponent`,
  `SimpleGraph.IsChordal.isClique_of_isMinimalSeparator`
- `SimpleGraph.IsChordal.exists_maximal_isClique_inter_metricBall_nonempty`,
  `SimpleGraph.IsChordal.exists_eccent_le_diam_div_two_add_one`,
  `SimpleGraph.IsChordal.two_mul_radius_le_ediam_add_two`,
  `SimpleGraph.IsChordal.two_mul_radius_toNat_le_diam_add_two`,
  `SimpleGraph.IsChordal.two_mul_radius_toNat_sub_two_le_diam`
- `SimpleGraph.threeSunGraph`, `SimpleGraph.threeSunGraph_def`,
  `SimpleGraph.instDecidableRelThreeSunGraph`, `SimpleGraph.threeSunGraph_adj_iff`,
  `SimpleGraph.connected_threeSunGraph`, `SimpleGraph.isChordal_threeSunGraph`,
  `SimpleGraph.radius_threeSunGraph`, `SimpleGraph.ediam_threeSunGraph`,
  `SimpleGraph.diam_threeSunGraph`, `SimpleGraph.isChordal_pathGraph_four`,
  `SimpleGraph.radius_pathGraph_four`, `SimpleGraph.ediam_pathGraph_four`,
  `SimpleGraph.diam_pathGraph_four_eq_three`, `SimpleGraph.connected_cycleGraph_six`,
  `SimpleGraph.not_isChordal_cycleGraph_six`, `SimpleGraph.radius_cycleGraph_six`,
  `SimpleGraph.ediam_cycleGraph_six`, `SimpleGraph.diam_cycleGraph_six`,
  `SimpleGraph.not_two_mul_radius_le_ediam_add_two_cycleGraph_six`

## References

* Pierre Aboulker, Martin Milanič, Peter Muršič, Miguel A. Pizaña, *There are no nontrivial
  chordal square-complementary graphs*, arXiv:2609.28702 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Connectedness of Closed Metric Balls -/

section MetricBallConnected

variable {V : Type*}

/-- Every closed combinatorial metric ball `G.metricBall x r` induces a connected subgraph of `G`
on an arbitrary vertex set `V`. -/
theorem connected_induce_metricBall (G : SimpleGraph V) (x : V) (r : ℕ) :
    (G.induce (G.metricBall x r)).Connected := by
  classical
  have hreach : ∀ y : G.metricBall x r,
      (G.induce (G.metricBall x r)).Reachable ⟨x, G.self_mem_metricBall x r⟩ y := by
    intro y
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp y.property
    refine reachable_induce_iff.mpr ⟨p, fun w hw ↦ mem_metricBall_iff_exists_walk.mpr ?_⟩
    exact ⟨p.takeUntil w hw, (p.length_takeUntil_le_length hw).trans hp⟩
  refine (connected_iff _).mpr ⟨fun y z ↦ (hreach y).symm.trans (hreach z), ?_⟩
  exact ⟨⟨x, G.self_mem_metricBall x r⟩⟩

end MetricBallConnected

/-! ### 2. Component Characterization of Minimal Separators -/

section MinimalSeparatorComponents

variable {V : Type*}

/-- Every `S`-full component `C` of `G - S` has external neighborhood equal to `S`. -/
theorem IsFullComponentOf.externalNeighborSet_eq {G : SimpleGraph V} {S C : Set V}
    (hC : G.IsFullComponentOf S C) : G.externalNeighborSet C = S := by
  rcases isFullComponentOf_iff.mp hC with ⟨_, _, hanti, hfull⟩
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (isFullTo_iff.mp hfull)
  obtain ⟨hvC, u, huC, huv⟩ := G.mem_externalNeighborSet_iff.mp hv
  by_contra hvS
  exact isAntiCompleteBetween_iff.mp hanti huC ⟨hvS, hvC⟩ huv

private def inducedCompSuppIso {G : SimpleGraph V} {S : Set V}
    (C : (G.induce Sᶜ).ConnectedComponent) :
    (G.induce Sᶜ).induce C.supp ≃g G.induce (Subtype.val '' C.supp) where
  toFun z := ⟨z.val.val, z.val, z.property, rfl⟩
  invFun w :=
    have hwS : w.val ∈ Sᶜ := let ⟨z, _, hz⟩ := w.property; hz ▸ z.property
    ⟨⟨w.val, hwS⟩, by
      obtain ⟨z, hz, hzw⟩ := w.property
      exact (Subtype.ext hzw : z = ⟨w.val, hwS⟩) ▸ hz⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma isFullComponentOf_image_supp_of_externalNeighborSet_eq {G : SimpleGraph V}
    {S : Set V} (C : (G.induce Sᶜ).ConnectedComponent)
    (hN : G.externalNeighborSet (Subtype.val '' C.supp) = S) :
    G.IsFullComponentOf S (Subtype.val '' C.supp) := by
  refine isFullComponentOf_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact z.property
  · exact (inducedCompSuppIso C).connected_iff.mp C.connected_toSimpleGraph
  · refine isAntiCompleteBetween_iff.mpr ?_
    rintro u ⟨z, hzC, rfl⟩ v ⟨hvS, hvImg⟩ huv
    have hadj : (G.induce Sᶜ).Adj z ⟨v, hvS⟩ := huv
    exact hvImg ⟨⟨v, hvS⟩, C.mem_supp_of_adj_mem_supp hzC hadj, rfl⟩
  · rw [isFullTo_iff, hN]

private lemma exists_connectedComponent_supp_eq_of_isFullComponentOf {G : SimpleGraph V}
    {S C₁ : Set V} (hC₁ : G.IsFullComponentOf S C₁) :
    ∃ C : (G.induce Sᶜ).ConnectedComponent, Subtype.val '' C.supp = C₁ := by
  rcases isFullComponentOf_iff.mp hC₁ with ⟨hsub, hconn, -, -⟩
  obtain ⟨x, hx⟩ := hC₁.nonempty
  let C : (G.induce Sᶜ).ConnectedComponent := (G.induce Sᶜ).connectedComponentMk ⟨x, hsub hx⟩
  refine ⟨C, Set.Subset.antisymm ?_ ?_⟩
  · have hconnC : (G.induce (Subtype.val '' C.supp)).Connected :=
      (inducedCompSuppIso C).connected_iff.mp C.connected_toSimpleGraph
    have hsubC : Subtype.val '' C.supp ⊆ Sᶜ := by rintro _ ⟨z, _, rfl⟩; exact z.property
    have hinter : (C₁ ∩ (Subtype.val '' C.supp)).Nonempty :=
      ⟨x, hx, ⟨x, hsub hx⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
    exact hC₁.subset_of_connected_disjoint hconnC hsubC hinter
  · intro y hy
    obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩)
    refine ⟨⟨y, hsub hy⟩, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, eq_comm, ConnectedComponent.eq]
    exact reachable_induce_iff.mpr ⟨p, fun w hw ↦ hsub (hp w hw)⟩

/-- A subset `S ⊆ V` is a minimal separator of `G` if and only if `G - S` possesses two distinct
connected components whose external neighborhoods in `G` both equal `S`. -/
theorem isMinimalSeparator_iff_exists_two_connectedComponent {G : SimpleGraph V} {S : Set V} :
    G.IsMinimalSeparator S ↔
      ∃ C D : (G.induce Sᶜ).ConnectedComponent,
        C ≠ D ∧
        G.externalNeighborSet (Subtype.val '' C.supp) = S ∧
        G.externalNeighborSet (Subtype.val '' D.supp) = S := by
  rw [isMinimalSeparator_iff_exists_two_isFullComponentOf]
  constructor
  · rintro ⟨C₁, C₂, hC₁, hC₂, hdisj⟩
    obtain ⟨C, hC⟩ := exists_connectedComponent_supp_eq_of_isFullComponentOf hC₁
    obtain ⟨D, hD⟩ := exists_connectedComponent_supp_eq_of_isFullComponentOf hC₂
    have hCD : C ≠ D := by
      intro hEq
      obtain ⟨x, hx⟩ := hC₁.nonempty
      have hx₂ : x ∈ C₂ := hD ▸ hEq ▸ hC.symm ▸ hx
      exact Set.disjoint_left.mp hdisj hx hx₂
    exact ⟨C, D, hCD, hC ▸ hC₁.externalNeighborSet_eq, hD ▸ hC₂.externalNeighborSet_eq⟩
  · rintro ⟨C, D, hCD, hNC, hND⟩
    refine ⟨Subtype.val '' C.supp, Subtype.val '' D.supp,
      isFullComponentOf_image_supp_of_externalNeighborSet_eq C hNC,
      isFullComponentOf_image_supp_of_externalNeighborSet_eq D hND, ?_⟩
    refine Set.disjoint_left.mpr ?_
    rintro v ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzEq⟩
    have hz : z₁ = z₂ := Subtype.ext hzEq.symm
    exact hCD (ConnectedComponent.eq_of_common_vertex hz₁ (hz ▸ hz₂))

/-- In any chordal simple graph `G`, every minimal separator `S` is a clique in `G`. -/
theorem IsChordal.isClique_of_isMinimalSeparator {G : SimpleGraph V} (hG : G.IsChordal)
    {S : Set V} (hS : G.IsMinimalSeparator S) : G.IsClique S := by
  obtain ⟨u, v, huv⟩ := isMinimalSeparator_iff.mp hS
  exact hG.isClique_of_isMinVertexSep huv

end MinimalSeparatorComponents

/-! ### 3. Chang–Nemhauser Radius–Diameter Inequality -/

section ChangNemhauser

variable {V : Type*}

/-- **Chang–Nemhauser Ball-Intersection Lemma**: in a finite connected chordal simple graph `G`,
writing `m := G.diam / 2`, there exists an inclusion-maximal clique `K` of `G` meeting
`G.metricBall x m` for every vertex `x : V`. -/
theorem IsChordal.exists_maximal_isClique_inter_metricBall_nonempty [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) (hconn : G.Connected) :
    ∃ K : Set V, Maximal G.IsClique K ∧ ∀ x : V, (K ∩ G.metricBall x (G.diam / 2)).Nonempty := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨T, hJT⟩ := hG.exists_isJunctionTree_on_maximalCliques
  let bag : {C : Finset V // C ∈ G.maximalCliquesFinset} → Set V := fun C ↦ (C.val : Set V)
  let m : ℕ := G.diam / 2
  let F : V → Set {C : Finset V // C ∈ G.maximalCliquesFinset} :=
    fun x ↦ bagFiber bag (G.metricBall x m)
  have hTD : G.IsTreeDecomposition T bag := hJT.isTreeDecomposition
  have hconn_F : ∀ x : V, (T.induce (F x)).Preconnected := fun x ↦
    (hTD.connected_bagFiber (connected_induce_metricBall G x m)).preconnected
  have hneV : Nonempty V := hconn.nonempty
  have hediam_ne_top : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hinter_F : ∀ x y : V, (F x ∩ F y).Nonempty := by
    intro x y
    refine hTD.bagFiber_inter_nonempty ?_
    set ℓ : ℕ := G.dist x y
    have hℓ_diam : ℓ ≤ G.diam := dist_le_diam hediam_ne_top
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · have hxy : x = y := hconn.dist_eq_zero_iff.mp h0
      exact Or.inl ⟨x, G.self_mem_metricBall x m, hxy ▸ G.self_mem_metricBall y m⟩
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
      let k : ℕ := ℓ / 2
      have hk_lt : k < p.length := by
        rw [hp]
        exact Nat.div_lt_self hpos (by decide)
      have hk_m : k ≤ m := Nat.div_le_div_right hℓ_diam
      have hrem_m : p.length - (k + 1) ≤ m := by
        have hk_rem : p.length - (k + 1) ≤ k := by
          rw [hp]
          change ℓ - (ℓ / 2 + 1) ≤ ℓ / 2
          omega
        exact hk_rem.trans hk_m
      have hmem_x : p.getVert k ∈ G.metricBall x m :=
        mem_metricBall_iff_exists_walk.mpr ⟨p.take k, (Walk.take_length p k).trans_le
          ((min_le_left k p.length).trans hk_m)⟩
      have hmem_y : p.getVert (k + 1) ∈ G.metricBall y m :=
        mem_metricBall_iff_exists_walk.mpr ⟨(p.drop (k + 1)).reverse, by
          rw [Walk.length_reverse, Walk.drop_length]
          exact hrem_m⟩
      exact Or.inr ⟨p.getVert k, hmem_x, p.getVert (k + 1), hmem_y, p.adj_getVert_succ hk_lt⟩
  obtain ⟨t, ht⟩ := hTD.isTree.iInter_nonempty_of_preconnected hconn_F hinter_F
  refine ⟨bag t, hJT.bag_maximal_isClique t, fun x ↦ ?_⟩
  exact mem_bagFiber_iff.mp (Set.mem_iInter.mp ht x)

/-- **Chang–Nemhauser Eccentricity Bound**: every finite connected chordal simple graph `G` has a
vertex `c` of eccentricity at most `G.diam / 2 + 1`. -/
theorem IsChordal.exists_eccent_le_diam_div_two_add_one [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) (hconn : G.Connected) :
    ∃ c : V, G.eccent c ≤ ((G.diam / 2 + 1 : ℕ) : ℕ∞) := by
  obtain ⟨K, hKmax, hKball⟩ := hG.exists_maximal_isClique_inter_metricBall_nonempty hconn
  obtain ⟨x₀⟩ := hconn.nonempty
  obtain ⟨c, hcK, -⟩ := hKball x₀
  refine ⟨c, (eccent_le_iff c _).mpr fun x ↦ ?_⟩
  obtain ⟨w, hwK, hwx⟩ := hKball x
  have hcw : G.edist c w ≤ 1 := by
    rw [edist_le_one_iff_adj_or_eq]
    by_cases hne : c = w
    · exact Or.inr hne
    · exact Or.inl (hKmax.prop hcK hwK hne)
  have hwx' : G.edist w x ≤ ((G.diam / 2 : ℕ) : ℕ∞) := by
    rw [edist_comm]
    exact mem_metricBall_iff.mp hwx
  calc G.edist c x ≤ G.edist c w + G.edist w x := G.edist_triangle
    _ ≤ 1 + ((G.diam / 2 : ℕ) : ℕ∞) := add_le_add hcw hwx'
    _ = ((G.diam / 2 + 1 : ℕ) : ℕ∞) := by rw [add_comm, Nat.cast_add, Nat.cast_one]

/-- **Chang–Nemhauser Radius–Diameter Inequality (`ℕ∞` form)**: every finite connected chordal
simple graph `G` satisfies `2 * G.radius ≤ G.ediam + 2`. -/
theorem IsChordal.two_mul_radius_le_ediam_add_two [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) (hconn : G.Connected) : 2 * G.radius ≤ G.ediam + 2 := by
  obtain ⟨c, hc⟩ := hG.exists_eccent_le_diam_div_two_add_one hconn
  have hr : G.radius ≤ ((G.diam / 2 + 1 : ℕ) : ℕ∞) := radius_le_eccent.trans hc
  have hmul : 2 * G.radius ≤ 2 * ((G.diam / 2 + 1 : ℕ) : ℕ∞) :=
    mul_le_mul_right hr 2
  have hnat : ((2 * (G.diam / 2 + 1) : ℕ) : ℕ∞) ≤ ((G.diam + 2 : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr (by omega)
  have hne : Nonempty V := hconn.nonempty
  have hed : (G.diam : ℕ∞) = G.ediam :=
    natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hconn)
  calc 2 * G.radius ≤ 2 * ((G.diam / 2 + 1 : ℕ) : ℕ∞) := hmul
    _ = ((2 * (G.diam / 2 + 1) : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((G.diam + 2 : ℕ) : ℕ∞) := hnat
    _ = G.ediam + 2 := by rw [Nat.cast_add, hed]; rfl

/-- **Chang–Nemhauser Radius–Diameter Inequality (`ℕ` addition form)**: every finite connected
chordal simple graph `G` satisfies `2 * G.radius.toNat ≤ G.diam + 2`. -/
theorem IsChordal.two_mul_radius_toNat_le_diam_add_two [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) (hconn : G.Connected) : 2 * G.radius.toNat ≤ G.diam + 2 := by
  have hne : Nonempty V := hconn.nonempty
  have hr_ne_top : G.radius ≠ ⊤ := radius_ne_top_iff.mpr hconn
  have hed_ne_top : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hr_cast : (G.radius.toNat : ℕ∞) = G.radius := ENat.natCast_toNat hr_ne_top
  have hed_cast : (G.diam : ℕ∞) = G.ediam := natCast_diam_eq_ediam_iff.mpr hed_ne_top
  have hle : ((2 * G.radius.toNat : ℕ) : ℕ∞) ≤ ((G.diam + 2 : ℕ) : ℕ∞) := by
    calc ((2 * G.radius.toNat : ℕ) : ℕ∞) = 2 * (G.radius.toNat : ℕ∞) := by push_cast; rfl
      _ = 2 * G.radius := by rw [hr_cast]
      _ ≤ G.ediam + 2 := hG.two_mul_radius_le_ediam_add_two hconn
      _ = ((G.diam + 2 : ℕ) : ℕ∞) := by rw [Nat.cast_add, hed_cast]; rfl
  exact Nat.cast_le.mp hle

/-- **Chang–Nemhauser Radius–Diameter Inequality (`ℕ` subtraction form)**: every finite connected
chordal simple graph `G` satisfies `2 * G.radius.toNat - 2 ≤ G.diam`. -/
theorem IsChordal.two_mul_radius_toNat_sub_two_le_diam [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) (hconn : G.Connected) : 2 * G.radius.toNat - 2 ≤ G.diam := by
  have h := hG.two_mul_radius_toNat_le_diam_add_two hconn
  omega

end ChangNemhauser

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The `6`-vertex `3`-sun graph consisting of a central triangle `{0, 1, 2}` and three apexes
`3 ~ {0, 1}`, `4 ~ {1, 2}`, and `5 ~ {2, 0}`. -/
@[expose] def threeSunGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1)) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 5 ∧ (v = 2 ∨ v = 0))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional expansion of `SimpleGraph.threeSunGraph`. -/
lemma threeSunGraph_def :
    threeSunGraph =
      { Adj := fun u v : Fin 6 ↦
          (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)) ∨
          (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
          (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5)) ∨
          (u = 3 ∧ (v = 0 ∨ v = 1)) ∨
          (u = 4 ∧ (v = 1 ∨ v = 2)) ∨
          (u = 5 ∧ (v = 2 ∨ v = 0))
        symm := ⟨by decide⟩
        loopless := ⟨by decide⟩ } := rfl

/-- Decidable adjacency instance for `SimpleGraph.threeSunGraph`. -/
instance instDecidableRelThreeSunGraph : DecidableRel threeSunGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1)) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 5 ∧ (v = 2 ∨ v = 0))))

/-- Adjacency characterization of `SimpleGraph.threeSunGraph`. -/
@[simp, grind =]
theorem threeSunGraph_adj_iff {u v : Fin 6} :
    threeSunGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)) ∨
      (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
      (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5)) ∨
      (u = 3 ∧ (v = 0 ∨ v = 1)) ∨
      (u = 4 ∧ (v = 1 ∨ v = 2)) ∨
      (u = 5 ∧ (v = 2 ∨ v = 0)) := Iff.rfl

private lemma threeSunGraph_exists_mid :
    ∀ u v : Fin 6, ∃ w : Fin 6,
      (u = w ∨ threeSunGraph.Adj u w) ∧ (w = v ∨ threeSunGraph.Adj w v) := by
  decide

private lemma threeSunGraph_exists_nonAdj :
    ∀ u : Fin 6, ∃ v : Fin 6, u ≠ v ∧ ¬ threeSunGraph.Adj u v := by
  decide

/-- The `3`-sun graph `threeSunGraph` is connected. -/
theorem connected_threeSunGraph : threeSunGraph.Connected := by
  refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩
  obtain ⟨w, huw, hwv⟩ := threeSunGraph_exists_mid u v
  have r₁ : threeSunGraph.Reachable u w :=
    huw.elim (fun h ↦ h ▸ Reachable.rfl) Adj.reachable
  have r₂ : threeSunGraph.Reachable w v :=
    hwv.elim (fun h ↦ h ▸ Reachable.rfl) Adj.reachable
  exact r₁.trans r₂

/-- The `3`-sun graph `threeSunGraph` is chordal, witnessed by the perfect elimination ordering
`![3, 4, 5, 0, 1, 2]`. -/
theorem isChordal_threeSunGraph : threeSunGraph.IsChordal := by
  let f : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]
  let σ : Fin 6 ≃ Fin 6 :=
    { toFun := f
      invFun := f
      left_inv := by decide
      right_inv := by decide }
  have hpeo : threeSunGraph.IsPerfectElimination σ := by
    rw [isPerfectElimination_iff]
    decide
  have hiff := isChordal_iff_exists_isPerfectElimination (G := threeSunGraph)
  rw [Fintype.card_fin] at hiff
  exact hiff.mpr ⟨σ, hpeo⟩

private lemma two_le_edist_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : (2 : ℕ∞) ≤ G.edist u v := by
  by_contra! hlt
  have hlt' : G.edist u v < ((1 : ℕ) : ℕ∞) + 1 := by
    simpa [one_add_one_eq_two] using hlt
  have hle : G.edist u v ≤ 1 := Order.le_of_lt_add_one hlt'
  rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | heq
  · exact hnadj hadj
  · exact hne heq

private lemma radius_threeSunGraph_ge_two : (2 : ℕ∞) ≤ threeSunGraph.radius := by
  refine le_iInf fun u ↦ ?_
  obtain ⟨v, hne, hnadj⟩ := threeSunGraph_exists_nonAdj u
  exact (two_le_edist_of_ne_of_not_adj hne hnadj).trans edist_le_eccent

private lemma ediam_threeSunGraph_le_two : threeSunGraph.ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  obtain ⟨w, huw, hwv⟩ := threeSunGraph_exists_mid u v
  have h1 : threeSunGraph.edist u w ≤ 1 := edist_le_one_iff_adj_or_eq.mpr huw.symm
  have h2 : threeSunGraph.edist w v ≤ 1 := edist_le_one_iff_adj_or_eq.mpr hwv.symm
  calc threeSunGraph.edist u v
      ≤ threeSunGraph.edist u w + threeSunGraph.edist w v := threeSunGraph.edist_triangle
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-- The radius of `threeSunGraph` equals `2`. -/
theorem radius_threeSunGraph : threeSunGraph.radius = 2 :=
  le_antisymm (radius_le_ediam.trans ediam_threeSunGraph_le_two) radius_threeSunGraph_ge_two

/-- The extended diameter of `threeSunGraph` equals `2`. -/
theorem ediam_threeSunGraph : threeSunGraph.ediam = 2 :=
  le_antisymm ediam_threeSunGraph_le_two (radius_threeSunGraph_ge_two.trans radius_le_ediam)

/-- The finite diameter of `threeSunGraph` equals `2` (achieving equality in the Chang–Nemhauser
inequality `2 * r(G) ≤ d(G) + 2`). -/
theorem diam_threeSunGraph : threeSunGraph.diam = 2 := by
  rw [diam, ediam_threeSunGraph]
  rfl

/-- The `4`-vertex path `pathGraph 4` is chordal. -/
theorem isChordal_pathGraph_four : (pathGraph 4).IsChordal :=
  (isAcyclic_pathGraph 4).isChordal

private lemma natAbs_sub_le_length_pathGraph {n : ℕ} {u v : Fin n} (p : (pathGraph n).Walk u v) :
    Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab _ ih =>
    rw [pathGraph_adj] at hab
    rw [Walk.length_cons]
    omega

private lemma edist_pathGraph_four (u v : Fin 4) :
    (pathGraph 4).edist u v = (Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) : ℕ) := by
  refine le_antisymm ?_ ?_
  · have h01 : (pathGraph 4).Adj 0 1 := by decide
    have h12 : (pathGraph 4).Adj 1 2 := by decide
    have h23 : (pathGraph 4).Adj 2 3 := by decide
    fin_cases u <;> fin_cases v
    · simp
    · exact_mod_cast h01.toWalk.edist_le
    · exact_mod_cast (Walk.cons h01 h12.toWalk).edist_le
    · exact_mod_cast (Walk.cons h01 (Walk.cons h12 h23.toWalk)).edist_le
    · exact_mod_cast h01.symm.toWalk.edist_le
    · simp
    · exact_mod_cast h12.toWalk.edist_le
    · exact_mod_cast (Walk.cons h12 h23.toWalk).edist_le
    · exact_mod_cast (Walk.cons h12.symm h01.symm.toWalk).edist_le
    · exact_mod_cast h12.symm.toWalk.edist_le
    · simp
    · exact_mod_cast h23.toWalk.edist_le
    · exact_mod_cast (Walk.cons h23.symm (Walk.cons h12.symm h01.symm.toWalk)).edist_le
    · exact_mod_cast (Walk.cons h23.symm h12.symm.toWalk).edist_le
    · exact_mod_cast h23.symm.toWalk.edist_le
    · simp
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact Nat.cast_le.mpr (natAbs_sub_le_length_pathGraph p)

/-- The radius of `pathGraph 4` equals `2`. -/
theorem radius_pathGraph_four : (pathGraph 4).radius = 2 := by
  refine le_antisymm ?_ ?_
  · refine radius_le_eccent.trans ((eccent_le_iff (1 : Fin 4) 2).mpr fun v ↦ ?_)
    rw [edist_pathGraph_four]
    fin_cases v <;> decide
  · refine le_iInf fun u ↦ ?_
    fin_cases u
    · have h : (2 : ℕ∞) ≤ (pathGraph 4).edist 0 3 := by rw [edist_pathGraph_four]; decide
      exact h.trans edist_le_eccent
    · have h : (2 : ℕ∞) ≤ (pathGraph 4).edist 1 3 := by rw [edist_pathGraph_four]; decide
      exact h.trans edist_le_eccent
    · have h : (2 : ℕ∞) ≤ (pathGraph 4).edist 2 0 := by rw [edist_pathGraph_four]; decide
      exact h.trans edist_le_eccent
    · have h : (2 : ℕ∞) ≤ (pathGraph 4).edist 3 0 := by rw [edist_pathGraph_four]; decide
      exact h.trans edist_le_eccent

/-- The extended diameter of `pathGraph 4` equals `3`. -/
theorem ediam_pathGraph_four : (pathGraph 4).ediam = 3 := by
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · rw [edist_pathGraph_four]
    fin_cases u <;> fin_cases v <;> decide
  · have h03 : (pathGraph 4).edist 0 3 = 3 := by rw [edist_pathGraph_four]; decide
    exact h03 ▸ edist_le_ediam

/-- The finite diameter of `pathGraph 4` equals `3`. (This is the companion evaluation to
`SimpleGraph.diam_pathGraph_four` in `PaperLib.Combinatorics.SimpleGraph.BoxProductMetric`,
renamed here to avoid a duplicate declaration across `PaperLib`.) -/
theorem diam_pathGraph_four_eq_three : (pathGraph 4).diam = 3 := by
  rw [diam, ediam_pathGraph_four]
  rfl

/-- The `6`-cycle `cycleGraph 6` is connected. -/
theorem connected_cycleGraph_six : (cycleGraph 6).Connected :=
  connected_cycleGraph_add_one (n := 5)

/-- The `6`-cycle `cycleGraph 6` is not chordal. -/
theorem not_isChordal_cycleGraph_six : ¬ (cycleGraph 6).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  exact fun h ↦ (h 6 (by decide)).false Embedding.refl

private def cycleSixRot (a : Fin 6) : cycleGraph 6 ≃g cycleGraph 6 where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by
    intro u v
    simp [cycleGraph_adj]

private lemma cycleSixRot_apply (a x : Fin 6) : cycleSixRot a x = x + a := rfl

private lemma three_le_edist_cycleGraph_six_zero_three :
    (3 : ℕ∞) ≤ (cycleGraph 6).edist 0 3 := by
  by_contra! hlt
  have hle : (cycleGraph 6).edist 0 3 ≤ ((2 : ℕ) : ℕ∞) := Order.le_of_lt_add_one hlt
  obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp (mem_metricBall_iff.mpr hle)
  cases p with
  | @cons _ b _ h1 q =>
    cases q with
    | nil => exact absurd h1 (by decide)
    | @cons _ c _ h2 r =>
      cases r with
      | nil => exact absurd (⟨b, h1, h2⟩ : ∃ x : Fin 6,
          (cycleGraph 6).Adj 0 x ∧ (cycleGraph 6).Adj x 3) (by decide)
      | cons _ _ => simp at hp

private lemma radius_cycleGraph_six_ge_three : (3 : ℕ∞) ≤ (cycleGraph 6).radius := by
  refine le_iInf fun u ↦ ?_
  have heq : (cycleGraph 6).edist u (u + 3) = (cycleGraph 6).edist 0 3 := by
    have h := (cycleSixRot (-u)).edist_eq u (u + 3)
    rw [cycleSixRot_apply, cycleSixRot_apply, add_neg_cancel, add_assoc,
      add_comm 3 (-u), ← add_assoc, add_neg_cancel, zero_add] at h
    exact h.symm
  exact three_le_edist_cycleGraph_six_zero_three.trans (heq ▸ edist_le_eccent)

private lemma ediam_cycleGraph_six_le_three : (cycleGraph 6).ediam ≤ 3 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  have h := (cycleSixRot (-u)).edist_eq u v
  rw [cycleSixRot_apply, cycleSixRot_apply, add_neg_cancel] at h
  rw [← h]
  have h01 : (cycleGraph 6).Adj 0 1 := by decide
  have h12 : (cycleGraph 6).Adj 1 2 := by decide
  have h23 : (cycleGraph 6).Adj 2 3 := by decide
  have h05 : (cycleGraph 6).Adj 0 5 := by decide
  have h54 : (cycleGraph 6).Adj 5 4 := by decide
  generalize v + -u = w
  fin_cases w
  · simp
  · exact h01.toWalk.edist_le.trans (by simp)
  · exact (Walk.cons h01 h12.toWalk).edist_le.trans
      (by change ((2 : ℕ) : ℕ∞) ≤ 3; norm_num)
  · exact (Walk.cons h01 (Walk.cons h12 h23.toWalk)).edist_le.trans (by simp)
  · exact (Walk.cons h05 h54.toWalk).edist_le.trans
      (by change ((2 : ℕ) : ℕ∞) ≤ 3; norm_num)
  · exact h05.toWalk.edist_le.trans (by simp)

/-- The radius of `cycleGraph 6` equals `3`. -/
theorem radius_cycleGraph_six : (cycleGraph 6).radius = 3 :=
  le_antisymm (radius_le_ediam.trans ediam_cycleGraph_six_le_three) radius_cycleGraph_six_ge_three

/-- The extended diameter of `cycleGraph 6` equals `3`. -/
theorem ediam_cycleGraph_six : (cycleGraph 6).ediam = 3 :=
  le_antisymm ediam_cycleGraph_six_le_three (radius_cycleGraph_six_ge_three.trans radius_le_ediam)

/-- The finite diameter of `cycleGraph 6` equals `3`. -/
theorem diam_cycleGraph_six : (cycleGraph 6).diam = 3 := by
  rw [diam, ediam_cycleGraph_six]
  rfl

/-- On `cycleGraph 6`, `2 * r(C₆) = 6 > 5 = d(C₆) + 2`, showing that the chordality hypothesis in
the Chang–Nemhauser inequality cannot be omitted. -/
theorem not_two_mul_radius_le_ediam_add_two_cycleGraph_six :
    ¬ 2 * (cycleGraph 6).radius ≤ (cycleGraph 6).ediam + 2 := by
  rw [radius_cycleGraph_six, ediam_cycleGraph_six]
  change ¬ ((6 : ℕ) : ℕ∞) ≤ ((5 : ℕ) : ℕ∞)
  rw [Nat.cast_le]
  omega

end Witnesses

end SimpleGraph
