/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.Transitive

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.VertexSpan.Metric
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Transmission Regularity, the Wiener Index, Distance Spheres, and Product Transmissions

This module develops foundational distance-matrix invariants and transmission computations for
finite simple graphs (`SimpleGraph V`) under standard Lean axioms, building directly on
`SimpleGraph.transmission` and `SimpleGraph.maxTransmission` from
`PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian`, `SimpleGraph.IsVertexTransitive` from
`TauCeti.Combinatorics.SimpleGraph.Transitive`, and `SimpleGraph.sphereFinset` from
`PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient`:

1. **Transmission regularity**: `PaperLib.SimpleGraph.IsTransmissionRegular`, `_def` / `@[grind =]`
   `_iff` / pairwise-equality characterizations, isomorphism invariance, vertex-transitivity
   implication, complete/edgeless/subsingleton/cycle regularity, and attainment of
   `SimpleGraph.maxTransmission`.
2. **Wiener index**: `PaperLib.SimpleGraph.distWienerIndex`,
   `PaperLib.SimpleGraph.two_mul_distWienerIndex_eq_sum_transmission`, `Sym2` and `powersetCard 2`
   decompositions, isomorphism invariance, empty/subsingleton/complete evaluations, strict
   positivity on nontrivial connected graphs, and the sharp bound
   `2 * distWienerIndex G ≤ Fintype.card V * G.maxTransmission` with equality iff
   `IsTransmissionRegular G`.
3. **Distance spheres**: connected `SimpleGraph.dist` membership and filter bridges for
   `SimpleGraph.sphereFinset`, isomorphism invariance
   (`PaperLib.SimpleGraph.Iso.card_sphereFinset`), vertex-transitive constancy, sphere
   nonemptiness along shortest walks, sphere partitions of `Finset.univ`, and sphere-cardinal
   decomposition of `SimpleGraph.transmission`.
4. **Cartesian product transmissions & standard families**: `PaperLib.SimpleGraph.dist_boxProd`,
   `PaperLib.SimpleGraph.transmission_boxProd`, `PaperLib.SimpleGraph.maxTransmission_boxProd`,
   `PaperLib.SimpleGraph.transmission_piBoxProd`, `PaperLib.SimpleGraph.maxTransmission_piBoxProd`,
   `PaperLib.SimpleGraph.transmission_boxPower`, `PaperLib.SimpleGraph.maxTransmission_boxPower`,
   and exact transmission and maximum transmission formulas for `pathGraph`, `cycleGraph`
   (including the real floor-ceil identity), `starGraph`, and `completeBipartiteGraph`.

## Main declarations

- **Transmission regularity (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.IsTransmissionRegular`, `PaperLib.SimpleGraph.isTransmissionRegular_def`,
  `PaperLib.SimpleGraph.isTransmissionRegular_iff`,
  `PaperLib.SimpleGraph.isTransmissionRegular_iff_forall_eq`,
  `PaperLib.SimpleGraph.Iso.isTransmissionRegular_iff`,
  `PaperLib.SimpleGraph.IsVertexTransitive.isTransmissionRegular`,
  `PaperLib.SimpleGraph.isTransmissionRegular_bot`,
  `PaperLib.SimpleGraph.isTransmissionRegular_of_subsingleton`,
  `PaperLib.SimpleGraph.isTransmissionRegular_top`,
  `PaperLib.SimpleGraph.isTransmissionRegular_cycleGraph`,
  `PaperLib.SimpleGraph.IsTransmissionRegular.transmission_eq_maxTransmission`,
  `PaperLib.SimpleGraph.Connected.transmission_eq_maxTransmission_of_isTransmissionRegular`.
- **Wiener index (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.distWienerIndex`, `PaperLib.SimpleGraph.distWienerIndex_def`,
  `PaperLib.SimpleGraph.two_mul_distWienerIndex_eq_sum_transmission`,
  `PaperLib.SimpleGraph.distWienerIndex_eq_sum_sym2`,
  `PaperLib.SimpleGraph.distWienerIndex_eq_sum_powersetCard_two`,
  `PaperLib.SimpleGraph.Iso.distWienerIndex_eq`, `PaperLib.SimpleGraph.distWienerIndex_bot`,
  `PaperLib.SimpleGraph.distWienerIndex_of_subsingleton`,
  `PaperLib.SimpleGraph.distWienerIndex_top`, `PaperLib.SimpleGraph.Connected.distWienerIndex_pos`,
  `PaperLib.SimpleGraph.two_mul_distWienerIndex_le_card_mul_maxTransmission`,
  `PaperLib.SimpleGraph.two_mul_distWienerIndex_eq_card_mul_maxTransmission_iff`.
- **Distance spheres (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.Reachable.mem_sphereFinset_iff`,
  `PaperLib.SimpleGraph.Connected.mem_sphereFinset_iff`,
  `PaperLib.SimpleGraph.Connected.sphereFinset_eq_filter_dist`,
  `PaperLib.SimpleGraph.Iso.mem_sphereFinset_iff`, `PaperLib.SimpleGraph.Iso.sphereFinset_map`,
  `PaperLib.SimpleGraph.Iso.card_sphereFinset`,
  `PaperLib.SimpleGraph.IsVertexTransitive.card_sphereFinset_eq`,
  `PaperLib.SimpleGraph.dist_lt_card_of_reachable`,
  `PaperLib.SimpleGraph.Connected.nonempty_sphereFinset_of_le_dist`,
  `PaperLib.SimpleGraph.Connected.biUnion_sphereFinset_range_eq_univ`,
  `PaperLib.SimpleGraph.Connected.biUnion_sphereFinset_Icc_eq_erase`,
  `PaperLib.SimpleGraph.Connected.sum_sphereFinset_Icc`,
  `PaperLib.SimpleGraph.sum_card_mul_sphereFinset_eq_transmission`,
  `PaperLib.SimpleGraph.Connected.sum_card_mul_sphereFinset_Icc_eq_transmission`,
  `PaperLib.SimpleGraph.Connected.sum_card_mul_sphereFinset_range_eq_transmission`.
- **Cartesian products & standard families (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.dist_boxProd_of_reachable`, `PaperLib.SimpleGraph.dist_boxProd`,
  `PaperLib.SimpleGraph.transmission_boxProd`, `PaperLib.SimpleGraph.maxTransmission_boxProd`,
  `PaperLib.SimpleGraph.isTransmissionRegular_boxProd`,
  `PaperLib.SimpleGraph.transmission_piBoxProd`, `PaperLib.SimpleGraph.maxTransmission_piBoxProd`,
  `PaperLib.SimpleGraph.transmission_boxPower`, `PaperLib.SimpleGraph.maxTransmission_boxPower`,
  `PaperLib.SimpleGraph.transmission_pathGraph`, `PaperLib.SimpleGraph.transmission_pathGraph_zero`,
  `PaperLib.SimpleGraph.transmission_pathGraph_last`,
  `PaperLib.SimpleGraph.transmission_pathGraph_le`,
  `PaperLib.SimpleGraph.maxTransmission_pathGraph`,
  `PaperLib.SimpleGraph.coe_maxTransmission_pathGraph`,
  `PaperLib.SimpleGraph.transmission_cycleGraph`,
  `PaperLib.SimpleGraph.maxTransmission_cycleGraph`,
  `PaperLib.SimpleGraph.natDiv_two_mul_add_one_div_two_real`,
  `PaperLib.SimpleGraph.coe_maxTransmission_cycleGraph`,
  `PaperLib.SimpleGraph.transmission_starGraph_center`,
  `PaperLib.SimpleGraph.transmission_starGraph_ne_center`,
  `PaperLib.SimpleGraph.maxTransmission_starGraph`,
  `PaperLib.SimpleGraph.completeBipartiteGraph_transmission_inl`,
  `PaperLib.SimpleGraph.completeBipartiteGraph_transmission_inr`,
  `PaperLib.SimpleGraph.maxTransmission_completeBipartiteGraph_eq_max`,
  `PaperLib.SimpleGraph.maxTransmission_completeBipartiteGraph`.
- **Concrete `[Nontrivial]` witnesses (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.isTransmissionRegular_top_fin_three`,
  `PaperLib.SimpleGraph.not_isTransmissionRegular_pathGraph_three`,
  `PaperLib.SimpleGraph.distWienerIndex_top_fin_three`,
  `PaperLib.SimpleGraph.two_mul_distWienerIndex_eq_card_mul_maxTransmission_top_fin_three`,
  `PaperLib.SimpleGraph.distWienerIndex_pathGraph_three`,
  `PaperLib.SimpleGraph.two_mul_distWienerIndex_lt_card_mul_maxTransmission_pathGraph_three`.

## References

* R. B. Bapat, *Graphs and Matrices*, Springer, 2010, doi:10.1007/978-1-4471-6569-9.
* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, CRC Press, 2011,
  ISBN 978-0-429-13059-5, doi:10.1201/b10959.
* H. Wiener, *Structural determination of paraffin boiling points*, J. Amer. Chem. Soc.
  **69** (1947), no. 1, 17–20, doi:10.1021/ja01193a005.
* A. A. Dobrynin, R. Entringer, and I. Gutman, *Wiener index of trees: theory and
  applications*, Acta Appl. Math. **66** (2001), no. 3, 211–249,
  doi:10.1023/a:1010767517079.
* M. Aouchiche and P. Hansen, *Distance spectra of graphs: a survey*, Linear Algebra Appl.
  **458** (2014), 301–386, doi:10.1016/j.laa.2014.06.010.
* J. Cáceres, C. Hernando, M. Mora, I. M. Pelayo, M. L. Puertas, C. Seara, and D. R. Wood,
  *On the metric dimension of Cartesian products of graphs*, SIAM J. Discrete Math. **21**
  (2007), no. 2, 423–441, doi:10.1137/050641867.
* M. Rajesh Kannan, Rahul Roy, *On the $l_\infty$-analog of Algebraic Connectivity*,
  arXiv:2507.22015 (2025) (source licensed under CC BY 4.0).
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Transmission Regularity -/

section TransmissionRegularity

variable {V W : Type*} [Fintype V]

/-- A finite simple graph `G` is *transmission-regular* if every vertex has the same transmission
`G.transmission v = k` for some constant `k : ℕ`. -/
def IsTransmissionRegular (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, ∀ v : V, G.transmission v = k

/-- Definitional expansion of `PaperLib.SimpleGraph.IsTransmissionRegular`. -/
theorem isTransmissionRegular_def (G : SimpleGraph V) :
    IsTransmissionRegular G = ∃ k : ℕ, ∀ v : V, G.transmission v = k := by
  rfl

@[grind =]
theorem isTransmissionRegular_iff {G : SimpleGraph V} :
    IsTransmissionRegular G ↔ ∃ k : ℕ, ∀ v : V, G.transmission v = k := by
  rfl

/-- A finite simple graph is transmission-regular if and only if all vertices have pairwise equal
transmissions. -/
theorem isTransmissionRegular_iff_forall_eq {G : SimpleGraph V} :
    IsTransmissionRegular G ↔ ∀ u v : V, G.transmission u = G.transmission v := by
  refine ⟨fun ⟨k, hk⟩ u v ↦ (hk u).trans (hk v).symm, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty V with hV | ⟨⟨u₀⟩⟩
  · exact ⟨0, fun v ↦ isEmptyElim v⟩
  · exact ⟨G.transmission u₀, fun v ↦ h v u₀⟩

/-- Graph isomorphisms preserve and reflect transmission regularity. -/
theorem Iso.isTransmissionRegular_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsTransmissionRegular G ↔ IsTransmissionRegular H := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, fun w ↦ ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, fun v ↦ ?_⟩⟩
  · rw [← e.apply_symm_apply w, e.transmission_eq, hk]
  · rw [← e.transmission_eq v, hk]

/-- Every vertex-transitive finite simple graph is transmission-regular. -/
theorem IsVertexTransitive.isTransmissionRegular {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) : IsTransmissionRegular G :=
  isTransmissionRegular_iff_forall_eq.mpr fun u v ↦ by
    obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.mp hvt u v
    rw [← hφ, G.transmission_map_aut φ u]

/-- The edgeless graph `⊥` is transmission-regular. -/
theorem isTransmissionRegular_bot : IsTransmissionRegular (⊥ : SimpleGraph V) :=
  ⟨0, fun u ↦ transmission_bot u⟩

/-- Every finite simple graph on a subsingleton vertex type is transmission-regular. -/
theorem isTransmissionRegular_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    IsTransmissionRegular G :=
  ⟨0, fun u ↦ G.transmission_eq_zero_of_subsingleton u⟩

/-- Every complete graph `⊤` on a finite vertex type is transmission-regular. -/
theorem isTransmissionRegular_top : IsTransmissionRegular (⊤ : SimpleGraph V) :=
  ⟨Fintype.card V - 1, fun u ↦ transmission_top u⟩

/-- In any transmission-regular finite simple graph, every vertex transmission equals
`G.maxTransmission`. -/
theorem IsTransmissionRegular.transmission_eq_maxTransmission {G : SimpleGraph V}
    (hreg : IsTransmissionRegular G) (u : V) :
    G.transmission u = G.maxTransmission := by
  refine le_antisymm (G.transmission_le_maxTransmission u) ?_
  rw [maxTransmission_def]
  exact Finset.sup_le fun v _ ↦ (isTransmissionRegular_iff_forall_eq.mp hreg v u).le

/-- In a connected transmission-regular finite simple graph, every vertex attains
`G.maxTransmission`. -/
theorem Connected.transmission_eq_maxTransmission_of_isTransmissionRegular {G : SimpleGraph V}
    (hG : G.Connected) (hreg : IsTransmissionRegular G) (u : V) :
    G.transmission u = G.maxTransmission := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv⟩ := G.exists_transmission_eq_maxTransmission
  rw [← hv, isTransmissionRegular_iff_forall_eq.mp hreg u v]

end TransmissionRegularity

/-! ### 2. The Wiener Index -/

section WienerIndex

variable {V W : Type*} [Fintype V]

/-- The *Wiener index* `W(G)` of a finite simple graph `G`, defined as half the sum of all vertex
transmissions `(∑ u : V, G.transmission u) / 2` (equivalently, the sum of `G.dist u v` over all
unordered pairs `{u, v} ⊆ V`). -/
noncomputable def distWienerIndex (G : SimpleGraph V) : ℕ :=
  (∑ u : V, G.transmission u) / 2

/-- Definitional expansion of `PaperLib.SimpleGraph.distWienerIndex`. -/
theorem distWienerIndex_def (G : SimpleGraph V) :
    distWienerIndex G = (∑ u : V, G.transmission u) / 2 := by
  rfl

private lemma sum_transmission_eq_two_mul_sum_sym2 (G : SimpleGraph V) :
    ∑ u : V, G.transmission u =
      2 * ∑ e : Sym2 V, e.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ := by
  classical
  let f : Sym2 V → ℕ := Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩
  have hdiag : ∀ e : Sym2 V, e.IsDiag → f e = 0 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v => obtain rfl := Sym2.mk_isDiag_iff.mp he; simp [f]
  have hfilt : ∑ e : Sym2 V, f e =
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag), f e :=
    (Finset.sum_filter_of_ne (s := Finset.univ) (p := fun e : Sym2 V ↦ ¬ e.IsDiag)
      fun e _ hne h ↦ hne (hdiag e h)).symm
  have hsum_tr : ∑ u : V, G.transmission u = ∑ p : V × V, G.dist p.1 p.2 := by
    simp only [transmission_def, Fintype.sum_prod_type]
  rw [hsum_tr, hfilt, Finset.mul_sum, ← Finset.univ_product_univ, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  have hdiag0 : ∑ p ∈ (Finset.univ : Finset V).diag, G.dist p.1 p.2 = 0 :=
    Finset.sum_eq_zero fun p h ↦ by simp [(Finset.mem_diag.mp h).2]
  rw [hdiag0, zero_add]
  have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag,
      s(p.1, p.2) ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag) := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_isDiag_mk_of_mem_offDiag hp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
    have hfib : (Finset.univ : Finset V).offDiag.filter (fun p ↦ s(p.1, p.2) = s(a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      exact ⟨And.right, fun h ↦
        ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hne, hne.symm], h⟩⟩
    rw [hfib, Finset.sum_pair (by simp [hne])]
    simp [f, two_mul, G.dist_comm]

/-- Twice the Wiener index equals the sum of all vertex transmissions. -/
theorem two_mul_distWienerIndex_eq_sum_transmission (G : SimpleGraph V) :
    2 * distWienerIndex G = ∑ u : V, G.transmission u := by
  rw [distWienerIndex_def, sum_transmission_eq_two_mul_sum_sym2,
    Nat.mul_div_cancel_left _ (by decide)]

/-- The Wiener index equals the sum of `G.dist` over all unordered pairs in `Sym2 V`. -/
theorem distWienerIndex_eq_sum_sym2 (G : SimpleGraph V) :
    distWienerIndex G = ∑ e : Sym2 V, e.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ := by
  have h := two_mul_distWienerIndex_eq_sum_transmission G
  rw [sum_transmission_eq_two_mul_sum_sym2] at h
  omega

/-- The Wiener index equals the sum of `G.dist u v` over all `2`-element subsets `{u, v}` of `V`,
expressed without auxiliary choice via `(∑ u ∈ p, ∑ v ∈ p, G.dist u v) / 2`. -/
theorem distWienerIndex_eq_sum_powersetCard_two (G : SimpleGraph V) :
    distWienerIndex G =
      ∑ p ∈ (Finset.univ : Finset V).powersetCard 2,
        (∑ u ∈ p, ∑ v ∈ p, G.dist u v) / 2 := by
  classical
  let f : Sym2 V → ℕ := Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩
  have hdiag : ∀ e : Sym2 V, e.IsDiag → f e = 0 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v => obtain rfl := Sym2.mk_isDiag_iff.mp he; simp [f]
  rw [distWienerIndex_eq_sum_sym2,
    ← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun e : Sym2 V ↦ ¬ e.IsDiag)
      fun e _ hne h ↦ hne (hdiag e h)]
  refine Finset.sum_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_ ?_
  · intro e he
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Sym2.card_toFinset_of_not_isDiag e (Finset.mem_filter.mp he).2⟩
  · intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he₁).2
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at heq
        have ha : a = c ∨ a = d := by
          have := heq ▸ Finset.mem_insert_self a {b}
          simpa using this
        have hb : b = c ∨ b = d := by
          have := heq ▸ Finset.mem_insert_of_mem (b := a) (Finset.mem_singleton_self b)
          simpa using this
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
  · intro p hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    exact ⟨s(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mk_isDiag_iff.not.mpr hab⟩,
      Sym2.toFinset_mk_eq⟩
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
      rw [Sym2.toFinset_mk_eq, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]
      simp [f, G.dist_comm, ← two_mul]

/-- Graph isomorphisms preserve the Wiener index. -/
theorem Iso.distWienerIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : distWienerIndex G = distWienerIndex H := by
  rw [distWienerIndex_def, distWienerIndex_def]
  congr 1
  exact Fintype.sum_equiv e.toEquiv (fun v ↦ G.transmission v) (fun w ↦ H.transmission w)
    fun v ↦ (e.transmission_eq v).symm

/-- The edgeless graph `⊥` has Wiener index `0`. -/
@[simp]
theorem distWienerIndex_bot : distWienerIndex (⊥ : SimpleGraph V) = 0 := by
  simp [distWienerIndex_def]

/-- Any finite simple graph on a subsingleton vertex type has Wiener index `0`. -/
theorem distWienerIndex_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    distWienerIndex G = 0 := by
  simp [distWienerIndex_def, G.transmission_eq_zero_of_subsingleton]

/-- The Wiener index of the complete graph `⊤` is `Fintype.card V * (Fintype.card V - 1) / 2`. -/
theorem distWienerIndex_top :
    distWienerIndex (⊤ : SimpleGraph V) = Fintype.card V * (Fintype.card V - 1) / 2 := by
  have h2 := two_mul_distWienerIndex_eq_sum_transmission (⊤ : SimpleGraph V)
  simp only [transmission_top, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

/-- A connected finite simple graph on a nontrivial vertex type has strictly positive Wiener
index. -/
theorem Connected.distWienerIndex_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    0 < distWienerIndex G := by
  obtain ⟨u⟩ := hG.nonempty
  have hpos : 0 < G.transmission u := hG.transmission_pos u
  have hle : G.transmission u ≤ ∑ v : V, G.transmission v :=
    Finset.single_le_sum (f := G.transmission) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
  have h2 := two_mul_distWienerIndex_eq_sum_transmission G
  omega

/-- Upper bound `2 * W(G) ≤ |V| * Tr_max(G)` for every finite simple graph `G`. -/
theorem two_mul_distWienerIndex_le_card_mul_maxTransmission (G : SimpleGraph V) :
    2 * distWienerIndex G ≤ Fintype.card V * G.maxTransmission := by
  rw [two_mul_distWienerIndex_eq_sum_transmission G]
  calc ∑ u : V, G.transmission u
      ≤ ∑ _u : V, G.maxTransmission :=
        Finset.sum_le_sum fun u _ ↦ G.transmission_le_maxTransmission u
    _ = Fintype.card V * G.maxTransmission := by simp

/-- Equality `2 * W(G) = |V| * Tr_max(G)` holds if and only if `G` is transmission-regular. -/
theorem two_mul_distWienerIndex_eq_card_mul_maxTransmission_iff (G : SimpleGraph V) :
    2 * distWienerIndex G = Fintype.card V * G.maxTransmission ↔ IsTransmissionRegular G := by
  rw [two_mul_distWienerIndex_eq_sum_transmission G]
  constructor
  · intro heq
    have hsum : ∑ u : V, G.transmission u = ∑ _u : V, G.maxTransmission := by
      simpa using heq
    have hall := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset V))
      fun u _ ↦ G.transmission_le_maxTransmission u).mp hsum
    exact ⟨G.maxTransmission, fun u ↦ hall u (Finset.mem_univ u)⟩
  · intro hreg
    calc ∑ u : V, G.transmission u
        = ∑ _u : V, G.maxTransmission :=
          Finset.sum_congr rfl fun u _ ↦ hreg.transmission_eq_maxTransmission u
      _ = Fintype.card V * G.maxTransmission := by simp

end WienerIndex

/-! ### 3. Distance Spheres and Transmission Decomposition -/

section DistanceSpheres

variable {V W : Type*} [Fintype V]

/-- When `v` is reachable from `u`, membership in `G.sphereFinset u r` is equivalent to
`G.dist u v = r`. -/
theorem Reachable.mem_sphereFinset_iff {G : SimpleGraph V} {u v : V} (hr : G.Reachable u v)
    {r : ℕ} : v ∈ G.sphereFinset u r ↔ G.dist u v = r := by
  rw [mem_sphereFinset, ← hr.coe_dist_eq_edist, Nat.cast_inj]

/-- On a connected finite simple graph, membership in `G.sphereFinset u r` is equivalent to
`G.dist u v = r`. -/
theorem Connected.mem_sphereFinset_iff {G : SimpleGraph V} (hG : G.Connected) {u v : V} {r : ℕ} :
    v ∈ G.sphereFinset u r ↔ G.dist u v = r :=
  Reachable.mem_sphereFinset_iff (hG u v)

/-- On a connected finite simple graph, `G.sphereFinset u r` equals the filter of vertices at
`SimpleGraph.dist` exactly `r` from `u`. -/
theorem Connected.sphereFinset_eq_filter_dist {G : SimpleGraph V} (hG : G.Connected) (u : V)
    (r : ℕ) : G.sphereFinset u r = Finset.univ.filter fun v ↦ G.dist u v = r := by
  ext v; simp [Connected.mem_sphereFinset_iff hG]

/-- Graph isomorphisms preserve and reflect membership in distance spheres. -/
theorem Iso.mem_sphereFinset_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} {r : ℕ} :
    e v ∈ H.sphereFinset (e u) r ↔ v ∈ G.sphereFinset u r := by
  simp

/-- A graph isomorphism maps `G.sphereFinset u r` onto `H.sphereFinset (e u) r`. -/
theorem Iso.sphereFinset_map [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) (r : ℕ) :
    (G.sphereFinset u r).map e.toEquiv.toEmbedding = H.sphereFinset (e u) r := by
  ext w; rw [Finset.mem_map]
  refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  · rintro ⟨v, hv, rfl⟩; exact (Iso.mem_sphereFinset_iff e).mpr hv
  · rwa [← Iso.mem_sphereFinset_iff e, e.apply_symm_apply]

/-- Graph isomorphisms preserve distance-sphere cardinalities. -/
@[simp]
theorem Iso.card_sphereFinset [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) (r : ℕ) :
    (H.sphereFinset (e u) r).card = (G.sphereFinset u r).card := by
  rw [← Iso.sphereFinset_map e, Finset.card_map]

/-- In a vertex-transitive finite simple graph, every sphere of radius `r` has the same
cardinality regardless of center. -/
theorem IsVertexTransitive.card_sphereFinset_eq {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (u v : V) (r : ℕ) :
    (G.sphereFinset u r).card = (G.sphereFinset v r).card := by
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.mp hvt u v
  rw [← hφ, Iso.card_sphereFinset φ]

/-- The graph distance between any two reachable vertices in a finite simple graph is strictly
less than `Fintype.card V`. -/
theorem dist_lt_card_of_reachable {G : SimpleGraph V} {u v : V} (hr : G.Reachable u v) :
    G.dist u v < Fintype.card V := by
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  exact hlen ▸ hp.length_lt

/-- In a connected finite simple graph, if `r ≤ G.dist u v`, then the sphere `G.sphereFinset u r`
is nonempty (witnessed by the `r`-th vertex along a shortest walk from `u` to `v`). -/
theorem Connected.nonempty_sphereFinset_of_le_dist {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} {r : ℕ} (hr : r ≤ G.dist u v) : (G.sphereFinset u r).Nonempty := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  refine ⟨p.getVert r, (Connected.mem_sphereFinset_iff hG).mpr ?_⟩
  have hle1 : G.dist u (p.getVert r) ≤ r := by
    have htake := dist_le (p.take r)
    rwa [Walk.take_length, min_eq_left (hp ▸ hr)] at htake
  have hle2 : G.dist (p.getVert r) v ≤ p.length - r := by
    have hdrop := dist_le (p.drop r)
    rwa [Walk.drop_length] at hdrop
  have htri := hG.dist_triangle (u := u) (v := p.getVert r) (w := v)
  omega

/-- On a connected finite simple graph, the distance spheres of radii `0, …, G.diam` partition
`Finset.univ`. -/
theorem Connected.biUnion_sphereFinset_range_eq_univ [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    (Finset.range (G.diam + 1)).biUnion (G.sphereFinset u) = Finset.univ := by
  have : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_range, Connected.mem_sphereFinset_iff hG,
    Finset.mem_univ, iff_true]
  exact ⟨G.dist u v, Nat.lt_succ_of_le (dist_le_diam hed), rfl⟩

/-- On a connected finite simple graph, the positive-radius distance spheres of radii `1, …, G.diam`
partition `Finset.univ.erase u`. -/
theorem Connected.biUnion_sphereFinset_Icc_eq_erase [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    (Finset.Icc 1 G.diam).biUnion (G.sphereFinset u) = Finset.univ.erase u := by
  have : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Connected.mem_sphereFinset_iff hG,
    Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨fun ⟨r, ⟨hr1, _⟩, hr⟩ hvu ↦ ?_, fun hvu ↦ ⟨G.dist u v, ⟨?_, dist_le_diam hed⟩, rfl⟩⟩
  · subst hvu; simp at hr; omega
  · exact hG.pos_dist_of_ne hvu.symm

/-- Grouping a vertex sum over positive-radius distance spheres `1 ≤ r ≤ G.diam` on a connected
finite simple graph. -/
theorem Connected.sum_sphereFinset_Icc {M : Type*} [AddCommMonoid M] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (f : V → M) :
    ∑ v : V, f v = f u + ∑ r ∈ Finset.Icc 1 G.diam, ∑ v ∈ G.sphereFinset u r, f v := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u),
    ← Connected.biUnion_sphereFinset_Icc_eq_erase hG u, Finset.sum_biUnion]
  intro r₁ _ r₂ _ hne
  exact G.disjoint_sphereFinset u hne

/-- Unconditional sphere-cardinal decomposition of vertex transmission:
`∑ r ∈ Finset.range (Fintype.card V), r * (G.sphereFinset u r).card = G.transmission u`. -/
theorem sum_card_mul_sphereFinset_eq_transmission (G : SimpleGraph V) (u : V) :
    ∑ r ∈ Finset.range (Fintype.card V), r * (G.sphereFinset u r).card = G.transmission u := by
  classical
  let S : Finset V := (Finset.range (Fintype.card V)).biUnion (G.sphereFinset u)
  have hpair : ∀ r ∈ Finset.range (Fintype.card V),
      r * (G.sphereFinset u r).card = ∑ v ∈ G.sphereFinset u r, G.dist u v := fun r _ ↦ by
    have hsum : ∑ v ∈ G.sphereFinset u r, G.dist u v = ∑ _v ∈ G.sphereFinset u r, r :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [SimpleGraph.dist, mem_sphereFinset.mp hv, ENat.toNat_natCast]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbi : ∑ r ∈ Finset.range (Fintype.card V), ∑ v ∈ G.sphereFinset u r, G.dist u v =
      ∑ v ∈ S, G.dist u v :=
    (Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ G.disjoint_sphereFinset u hne).symm
  have hcompl : ∑ v ∈ Finset.univ \ S, G.dist u v = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    have hnot : ¬ G.Reachable u v := fun hr ↦ hvS <|
      Finset.mem_biUnion.mpr ⟨G.dist u v, Finset.mem_range.mpr (dist_lt_card_of_reachable hr),
        (Reachable.mem_sphereFinset_iff hr).mpr rfl⟩
    exact dist_eq_zero_of_not_reachable hnot
  rw [Finset.sum_congr rfl hpair, hbi, transmission_def,
    ← Finset.sum_sdiff (Finset.subset_univ S), hcompl, zero_add]

/-- Sphere-cardinal decomposition of vertex transmission over `1 ≤ r ≤ G.diam` on a connected
finite simple graph. -/
theorem Connected.sum_card_mul_sphereFinset_Icc_eq_transmission {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    ∑ r ∈ Finset.Icc 1 G.diam, r * (G.sphereFinset u r).card = G.transmission u := by
  classical
  have hpair : ∀ r ∈ Finset.Icc 1 G.diam,
      r * (G.sphereFinset u r).card = ∑ v ∈ G.sphereFinset u r, G.dist u v := fun r _ ↦ by
    have hsum : ∑ v ∈ G.sphereFinset u r, G.dist u v = ∑ _v ∈ G.sphereFinset u r, r :=
      Finset.sum_congr rfl fun v hv ↦ (Connected.mem_sphereFinset_iff hG).mp hv
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hpair,
    ← Finset.sum_biUnion fun _ _ _ _ hne ↦ G.disjoint_sphereFinset u hne,
    Connected.biUnion_sphereFinset_Icc_eq_erase hG u, transmission_def,
    ← Finset.add_sum_erase Finset.univ (fun v ↦ G.dist u v) (Finset.mem_univ u),
    dist_self, zero_add]

/-- Sphere-cardinal decomposition of vertex transmission over `Finset.range (G.diam + 1)` on a
connected finite simple graph. -/
theorem Connected.sum_card_mul_sphereFinset_range_eq_transmission {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    ∑ r ∈ Finset.range (G.diam + 1), r * (G.sphereFinset u r).card = G.transmission u := by
  classical
  have hpair : ∀ r ∈ Finset.range (G.diam + 1),
      r * (G.sphereFinset u r).card = ∑ v ∈ G.sphereFinset u r, G.dist u v := fun r _ ↦ by
    have hsum : ∑ v ∈ G.sphereFinset u r, G.dist u v = ∑ _v ∈ G.sphereFinset u r, r :=
      Finset.sum_congr rfl fun v hv ↦ (Connected.mem_sphereFinset_iff hG).mp hv
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hpair,
    ← Finset.sum_biUnion fun _ _ _ _ hne ↦ G.disjoint_sphereFinset u hne,
    Connected.biUnion_sphereFinset_range_eq_univ hG u, transmission_def]

end DistanceSpheres

/-! ### 4. Cartesian Product Transmissions and Standard Graph Families -/

section BoxProductTransmissions

variable {V W : Type*}

/-- Distance additivity on a binary Cartesian box product `G □ H` for coordinatewise reachable
vertices. -/
theorem dist_boxProd_of_reachable {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (hG : G.Reachable x.1 y.1) (hH : H.Reachable x.2 y.2) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have hreach : (G □ H).Reachable x y := reachable_boxProd.mpr ⟨hG, hH⟩
  have hcast : ((G □ H).dist x y : ℕ∞) = ((G.dist x.1 y.1 + H.dist x.2 y.2 : ℕ) : ℕ∞) := by
    rw [hreach.coe_dist_eq_edist, edist_boxProd, Nat.cast_add, hG.coe_dist_eq_edist,
      hH.coe_dist_eq_edist]
  exact Nat.cast_injective hcast

/-- Distance additivity on a binary Cartesian box product `G □ H` of connected graphs. -/
theorem dist_boxProd {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (x y : V × W) : (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 :=
  dist_boxProd_of_reachable (hG x.1 y.1) (hH x.2 y.2)

/-- Exact vertex transmission in a finite connected binary Cartesian box product `G □ H`:
`(G □ H).transmission x = |W| * G.transmission x.1 + |V| * H.transmission x.2`. -/
theorem transmission_boxProd [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (x : V × W) :
    (G □ H).transmission x =
      Fintype.card W * G.transmission x.1 + Fintype.card V * H.transmission x.2 := by
  rw [transmission_def, Fintype.sum_prod_type]
  simp_rw [dist_boxProd hG hH, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Finset.mul_sum, transmission_def]

/-- Exact maximum transmission in a finite connected binary Cartesian box product `G □ H`:
`(G □ H).maxTransmission = |W| * G.maxTransmission + |V| * H.maxTransmission`. -/
theorem maxTransmission_boxProd [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) :
    (G □ H).maxTransmission =
      Fintype.card W * G.maxTransmission + Fintype.card V * H.maxTransmission := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  refine le_antisymm ?_ ?_
  · rw [maxTransmission_def]
    refine Finset.sup_le fun x _ ↦ ?_
    rw [transmission_boxProd hG hH x]
    exact add_le_add (Nat.mul_le_mul_left _ (G.transmission_le_maxTransmission x.1))
      (Nat.mul_le_mul_left _ (H.transmission_le_maxTransmission x.2))
  · obtain ⟨u, hu⟩ := G.exists_transmission_eq_maxTransmission
    obtain ⟨v, hv⟩ := H.exists_transmission_eq_maxTransmission
    calc Fintype.card W * G.maxTransmission + Fintype.card V * H.maxTransmission
        = (G □ H).transmission (u, v) := by
          rw [transmission_boxProd hG hH (u, v), hu, hv]
      _ ≤ (G □ H).maxTransmission := (G □ H).transmission_le_maxTransmission (u, v)

/-- The binary Cartesian box product of connected transmission-regular finite simple graphs is
transmission-regular. -/
theorem isTransmissionRegular_boxProd [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (hrG : IsTransmissionRegular G)
    (hrH : IsTransmissionRegular H) : IsTransmissionRegular (G □ H) := by
  obtain ⟨k₁, hk₁⟩ := hrG
  obtain ⟨k₂, hk₂⟩ := hrH
  exact ⟨Fintype.card W * k₁ + Fintype.card V * k₂, fun x ↦ by
    rw [transmission_boxProd hG hH x, hk₁ x.1, hk₂ x.2]⟩

/-- Exact vertex transmission in a finite connected indexed Cartesian box product
`SimpleGraph.piBoxProd G`. -/
theorem transmission_piBoxProd {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] {G : ∀ i, SimpleGraph (U i)} (hG : ∀ i, (G i).Connected)
    (x : ∀ i, U i) :
    (piBoxProd G).transmission x =
      ∑ i : ι, (∏ j ∈ Finset.univ.erase i, Fintype.card (U j)) * (G i).transmission (x i) := by
  rw [transmission_def]
  simp_rw [dist_piBoxProd hG]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : ∑ y : (∀ j, U j), (G i).dist (x i) (y i) =
      ∑ p : U i × ∀ j : {j // j ≠ i}, U j, (G i).dist (x i) p.1 :=
    Fintype.sum_equiv (Equiv.piSplitAt i U) _ _ fun _ ↦ rfl
  rw [heq, Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi]
  rw [← transmission_def]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun j ↦ by simp) _ _ fun _ ↦ rfl

/-- Exact maximum transmission in a finite connected indexed Cartesian box product
`SimpleGraph.piBoxProd G`. -/
theorem maxTransmission_piBoxProd {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] {G : ∀ i, SimpleGraph (U i)} (hG : ∀ i, (G i).Connected) :
    (piBoxProd G).maxTransmission =
      ∑ i : ι, (∏ j ∈ Finset.univ.erase i, Fintype.card (U j)) * (G i).maxTransmission := by
  refine le_antisymm ?_ ?_
  · rw [maxTransmission_def]
    refine Finset.sup_le fun x _ ↦ ?_
    rw [transmission_piBoxProd hG x]
    exact Finset.sum_le_sum fun i _ ↦
      Nat.mul_le_mul_left _ ((G i).transmission_le_maxTransmission (x i))
  · have hex : ∀ i : ι, ∃ u : U i, (G i).transmission u = (G i).maxTransmission := fun i ↦ by
      have : Nonempty (U i) := (hG i).nonempty
      exact (G i).exists_transmission_eq_maxTransmission
    choose x hx using hex
    calc ∑ i : ι, (∏ j ∈ Finset.univ.erase i, Fintype.card (U j)) * (G i).maxTransmission
        = (piBoxProd G).transmission x := by
          rw [transmission_piBoxProd hG x]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
      _ ≤ (piBoxProd G).maxTransmission := (piBoxProd G).transmission_le_maxTransmission x

/-- Exact vertex transmission in a $d$-fold Cartesian box power `SimpleGraph.boxPower d G` of a
finite connected graph `G`. -/
theorem transmission_boxPower (d : ℕ) [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (x : Fin d → V) :
    (boxPower d G).transmission x =
      Fintype.card V ^ (d - 1) * ∑ i : Fin d, G.transmission (x i) := by
  rw [boxPower_def, transmission_piBoxProd (fun _ ↦ hG) x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

/-- Exact maximum transmission in a $d$-fold Cartesian box power `SimpleGraph.boxPower d G` of a
finite connected graph `G`. -/
theorem maxTransmission_boxPower (d : ℕ) [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    (boxPower d G).maxTransmission = d * Fintype.card V ^ (d - 1) * G.maxTransmission := by
  rw [boxPower_def, maxTransmission_piBoxProd (fun _ ↦ hG)]
  have hterm : ∀ i : Fin d,
      (∏ _j ∈ Finset.univ.erase i, Fintype.card V) * G.maxTransmission =
        Fintype.card V ^ (d - 1) * G.maxTransmission := fun i ↦ by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

end BoxProductTransmissions

section StandardFamilies

/-! #### Path Graphs -/

private lemma sum_range_sub (k : ℕ) : ∑ j ∈ Finset.range k, (k - j) = k * (k + 1) / 2 := by
  have h2 : 2 * ∑ j ∈ Finset.range k, (k - j) = k * (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      linarith
  omega

/-- Exact transmission of an arbitrary vertex `i : Fin n` in the path graph `pathGraph n`. -/
theorem transmission_pathGraph {n : ℕ} (i : Fin n) :
    (pathGraph n).transmission i =
      i.val * (i.val + 1) / 2 + (n - 1 - i.val) * (n - i.val) / 2 := by
  rw [transmission_def]
  have hsum : ∑ j : Fin n, (pathGraph n).dist i j =
      ∑ j ∈ Finset.range n, Int.natAbs ((i.val : ℤ) - (j : ℤ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Int.natAbs ((i.val : ℤ) - (j : ℤ))) n]
    exact Finset.sum_congr rfl fun j _ ↦ dist_pathGraph i j
  rw [hsum]
  have hsplit : Finset.range n = Finset.range (i.val + (n - i.val)) :=
    congrArg Finset.range (by omega)
  rw [hsplit, Finset.sum_range_add]
  have hleft : ∑ j ∈ Finset.range i.val, Int.natAbs ((i.val : ℤ) - (j : ℤ)) =
      i.val * (i.val + 1) / 2 := by
    rw [← sum_range_sub i.val]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt := Finset.mem_range.mp hj
    omega
  have hright : ∑ k ∈ Finset.range (n - i.val), Int.natAbs ((i.val : ℤ) - ((i.val + k : ℕ) : ℤ)) =
      (n - 1 - i.val) * (n - i.val) / 2 := by
    have hcongr : ∑ k ∈ Finset.range (n - i.val),
        Int.natAbs ((i.val : ℤ) - ((i.val + k : ℕ) : ℤ)) = ∑ k ∈ Finset.range (n - i.val), k :=
      Finset.sum_congr rfl fun k _ ↦ by omega
    rw [hcongr, Finset.sum_range_id, mul_comm]
    congr 2
    omega
  rw [hleft, hright]

/-- The left endpoint `0 : Fin n` of `pathGraph n` has transmission `n * (n - 1) / 2`. -/
theorem transmission_pathGraph_zero (n : ℕ) [NeZero n] :
    (pathGraph n).transmission 0 = n * (n - 1) / 2 := by
  rw [transmission_pathGraph, Fin.val_zero]
  simp [Nat.mul_comm]

/-- The right endpoint `Fin.last n : Fin (n + 1)` of `pathGraph (n + 1)` has transmission
`(n + 1) * n / 2`. -/
theorem transmission_pathGraph_last (n : ℕ) :
    (pathGraph (n + 1)).transmission (Fin.last n) = (n + 1) * n / 2 := by
  rw [transmission_pathGraph, Fin.val_last]
  simp [Nat.mul_comm]

/-- Every vertex of `pathGraph n` has transmission at most `n * (n - 1) / 2`. -/
theorem transmission_pathGraph_le {n : ℕ} (i : Fin n) :
    (pathGraph n).transmission i ≤ n * (n - 1) / 2 := by
  rw [transmission_pathGraph]
  have h1 : 2 * (i.val * (i.val + 1) / 2) = i.val * (i.val + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self i.val).two_dvd
  have h2 : 2 * ((n - 1 - i.val) * (n - i.val) / 2) = (n - 1 - i.val) * (n - i.val) := by
    have heq : n - i.val = (n - 1 - i.val) + 1 := by omega
    rw [heq]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (n - 1 - i.val)).two_dvd
  have h3 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hineq : i.val * (i.val + 1) + (n - 1 - i.val) * (n - i.val) ≤ n * (n - 1) := by
    have ha : i.val + (n - 1 - i.val) = n - 1 := by omega
    have hb : n - i.val = (n - 1 - i.val) + 1 := by omega
    have hc : n = (n - 1) + 1 := by omega
    nlinarith
  omega

/-- The maximum transmission of `pathGraph n` is `n * (n - 1) / 2` for every `n : ℕ`. -/
theorem maxTransmission_pathGraph (n : ℕ) :
    (pathGraph n).maxTransmission = n * (n - 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [maxTransmission_def]; simp
  · have : NeZero n := ⟨hn.ne'⟩
    refine le_antisymm ?_ ?_
    · rw [maxTransmission_def]
      exact Finset.sup_le fun i _ ↦ transmission_pathGraph_le i
    · calc n * (n - 1) / 2 = (pathGraph n).transmission 0 := (transmission_pathGraph_zero n).symm
        _ ≤ (pathGraph n).maxTransmission := (pathGraph n).transmission_le_maxTransmission 0

/-- Real-cast maximum transmission of `pathGraph n`:
`((pathGraph n).maxTransmission : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2` for every `n : ℕ`. -/
theorem coe_maxTransmission_pathGraph (n : ℕ) :
    ((pathGraph n).maxTransmission : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxTransmission_pathGraph]
  · rw [maxTransmission_pathGraph]
    have h2 : (2 : ℕ) * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have h2r : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hcast : ((2 * (n * (n - 1) / 2) : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast h2
      push_cast [Nat.cast_sub hn] at hcast
      exact hcast
    linarith

/-! #### Cycle Graphs -/

/-- Every cycle graph `cycleGraph n` is transmission-regular. -/
theorem isTransmissionRegular_cycleGraph (n : ℕ) : IsTransmissionRegular (cycleGraph n) :=
  IsVertexTransitive.isTransmissionRegular (TauCeti.isVertexTransitive_cycleGraph n)

private lemma sum_range_min_sub (n : ℕ) :
    ∑ j ∈ Finset.range n, min j (n - j) = (n / 2) * ((n + 1) / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hsplit : 2 * k = k + k := by omega
    rw [hsplit, Finset.sum_range_add, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range k, min j (k + k - j) + min (k + j) (k + k - (k + j)) = k := by
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k + 1) / 2 = k := by omega
    rw [h1, h2]
  · rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, min_eq_left (Nat.zero_le _), add_zero]
    have hsplit : 2 * k = k + k := by omega
    rw [hsplit, Finset.sum_range_add, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range k,
        min (j + 1) (k + k + 1 - (j + 1)) + min (k + j + 1) (k + k + 1 - (k + j + 1)) = k + 1 := by
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1 : (k + k + 1) / 2 = k := by omega
    have h2 : (k + k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]

/-- Every vertex `i : Fin n` of `cycleGraph n` has transmission `(n / 2) * ((n + 1) / 2)`. -/
theorem transmission_cycleGraph {n : ℕ} (i : Fin n) :
    (cycleGraph n).transmission i = (n / 2) * ((n + 1) / 2) := by
  have : NeZero n := i.neZero
  have hreg : (cycleGraph n).transmission i = (cycleGraph n).transmission 0 :=
    isTransmissionRegular_iff_forall_eq.mp (isTransmissionRegular_cycleGraph n) i 0
  rw [hreg, transmission_def]
  have hzero : ∀ j : Fin n, (cycleGraph n).dist 0 j = min j.val (n - j.val) := fun j ↦ by
    rw [cycleGraph_dist, Fin.val_zero, Nat.dist_zero_left]
  have hsum : ∑ j : Fin n, (cycleGraph n).dist 0 j = ∑ j ∈ Finset.range n, min j (n - j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ min j (n - j)) n]
    exact Finset.sum_congr rfl fun j _ ↦ hzero j
  rw [hsum, sum_range_min_sub]

/-- The maximum transmission of `cycleGraph n` is `(n / 2) * ((n + 1) / 2)` for every `n : ℕ`. -/
theorem maxTransmission_cycleGraph (n : ℕ) :
    (cycleGraph n).maxTransmission = (n / 2) * ((n + 1) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [maxTransmission_def]; simp
  · have : NeZero n := ⟨hn.ne'⟩
    rw [← (isTransmissionRegular_cycleGraph n).transmission_eq_maxTransmission 0,
      transmission_cycleGraph]

/-- Real floor-ceiling identity for integer halving:
`((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) = (⌊(n : ℝ) / 2⌋ : ℝ) * (⌈(n : ℝ) / 2⌉ : ℝ)`. -/
theorem natDiv_two_mul_add_one_div_two_real (n : ℕ) :
    ((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) =
      (⌊(n : ℝ) / 2⌋ : ℝ) * (⌈(n : ℝ) / 2⌉ : ℝ) := by
  have hfl : (⌊(n : ℝ) / 2⌋ : ℤ) = ((n / 2 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor
    · have h : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have hr : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      linarith
    · have h : n < 2 * (n / 2) + 2 := by omega
      have hr : (n : ℝ) < (2 : ℝ) * ((n / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast h
      linarith
  have hcl : (⌈(n : ℝ) / 2⌉ : ℤ) = (((n + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff, Int.cast_natCast]
    constructor
    · have h : 2 * ((n + 1) / 2) < n + 2 := by omega
      have hr : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) < (n : ℝ) + 2 := by exact_mod_cast h
      linarith
    · have h : n ≤ 2 * ((n + 1) / 2) := by omega
      have hr : (n : ℝ) ≤ (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
  rw [hfl, hcl, Int.cast_natCast, Int.cast_natCast]

/-- Real-cast maximum transmission of `cycleGraph n` in floor-ceiling form:
`((cycleGraph n).maxTransmission : ℝ) = (⌊(n : ℝ) / 2⌋ : ℝ) * (⌈(n : ℝ) / 2⌉ : ℝ)`. -/
theorem coe_maxTransmission_cycleGraph (n : ℕ) :
    ((cycleGraph n).maxTransmission : ℝ) =
      (⌊(n : ℝ) / 2⌋ : ℝ) * (⌈(n : ℝ) / 2⌉ : ℝ) := by
  rw [maxTransmission_cycleGraph, Nat.cast_mul, natDiv_two_mul_add_one_div_two_real]

/-! #### Star Graphs -/

/-- The center vertex `r` of a finite star graph `starGraph r` has transmission
`Fintype.card V - 1`. -/
theorem transmission_starGraph_center {V : Type*} [Fintype V] (r : V) :
    (starGraph r).transmission r = Fintype.card V - 1 := by
  classical
  rw [transmission_def]
  have hterm : ∀ v : V, (starGraph r).dist r v = if v = r then 0 else 1 := fun v ↦ by
    rw [dist_starGraph]
    by_cases hvr : v = r
    · subst hvr; simp
    · simp [hvr, Ne.symm hvr]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt : (Finset.univ.filter fun v : V ↦ ¬ v = r) = Finset.univ.erase r := by
    ext v; simp
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

/-- Every non-center leaf `u ≠ r` of a finite star graph `starGraph r` has transmission
`2 * Fintype.card V - 3`. -/
theorem transmission_starGraph_ne_center {V : Type*} [Fintype V] {r u : V} (hu : u ≠ r) :
    (starGraph r).transmission u = 2 * Fintype.card V - 3 := by
  classical
  have hcard2 : 2 ≤ Fintype.card V :=
    Fintype.one_lt_card_iff.mpr ⟨u, r, hu⟩
  rw [transmission_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), dist_self,
    zero_add]
  have hr_mem : r ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hu.symm, Finset.mem_univ r⟩
  rw [← Finset.add_sum_erase _ _ hr_mem]
  have hdist_ur : (starGraph r).dist u r = 1 := by simp [dist_starGraph, hu]
  have hrest : ∀ v ∈ (Finset.univ.erase u).erase r, (starGraph r).dist u v = 2 := fun v hv ↦ by
    have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
    have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    simp [dist_starGraph, Ne.symm hvu, hu, hvr]
  rw [hdist_ur, Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hr_mem, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

/-- On a finite vertex type of cardinality at least `2`, the maximum transmission of `starGraph r`
is `2 * Fintype.card V - 3`. -/
theorem maxTransmission_starGraph {V : Type*} [Fintype V] (r : V) (hcard : 2 ≤ Fintype.card V) :
    (starGraph r).maxTransmission = 2 * Fintype.card V - 3 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hur⟩ := exists_ne r
  refine le_antisymm ?_ ?_
  · rw [maxTransmission_def]
    refine Finset.sup_le fun v _ ↦ ?_
    rcases eq_or_ne v r with rfl | hvr
    · rw [transmission_starGraph_center]; omega
    · rw [transmission_starGraph_ne_center hvr]
  · calc 2 * Fintype.card V - 3 = (starGraph r).transmission u :=
          (transmission_starGraph_ne_center hur).symm
      _ ≤ (starGraph r).maxTransmission := (starGraph r).transmission_le_maxTransmission u

/-! #### Complete Bipartite Graphs -/

/-- Every left vertex `.inl a` of `completeBipartiteGraph α β` (with `[Nonempty β]`) has
transmission `2 * Fintype.card α + Fintype.card β - 2`. -/
theorem completeBipartiteGraph_transmission_inl {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (a : α) :
    (completeBipartiteGraph α β).transmission (.inl a) =
      2 * Fintype.card α + Fintype.card β - 2 := by
  classical
  have hα : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [transmission_def, Fintype.sum_sum_type]
  have hleft : ∑ a' : α, (completeBipartiteGraph α β).dist (.inl a) (.inl a') =
      2 * (Fintype.card α - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), dist_self, zero_add]
    have h2 : ∀ a' ∈ Finset.univ.erase a,
        (completeBipartiteGraph α β).dist (.inl a) (.inl a') = 2 := fun a' ha' ↦
      dist_completeBipartiteGraph_inl_inl_of_ne (Finset.mem_erase.mp ha').1.symm
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, smul_eq_mul, mul_comm]
  have hright : ∑ b : β, (completeBipartiteGraph α β).dist (.inl a) (.inr b) = Fintype.card β := by
    simp [dist_completeBipartiteGraph_inl_inr]
  rw [hleft, hright]
  omega

/-- Every right vertex `.inr b` of `completeBipartiteGraph α β` (with `[Nonempty α]`) has
transmission `Fintype.card α + 2 * Fintype.card β - 2`. -/
theorem completeBipartiteGraph_transmission_inr {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (b : β) :
    (completeBipartiteGraph α β).transmission (.inr b) =
      Fintype.card α + 2 * Fintype.card β - 2 := by
  classical
  have hβ : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr ⟨b⟩
  rw [transmission_def, Fintype.sum_sum_type]
  have hleft : ∑ a : α, (completeBipartiteGraph α β).dist (.inr b) (.inl a) = Fintype.card α := by
    simp [dist_completeBipartiteGraph_inr_inl]
  have hright : ∑ b' : β, (completeBipartiteGraph α β).dist (.inr b) (.inr b') =
      2 * (Fintype.card β - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), dist_self, zero_add]
    have h2 : ∀ b' ∈ Finset.univ.erase b,
        (completeBipartiteGraph α β).dist (.inr b) (.inr b') = 2 := fun b' hb' ↦
      dist_completeBipartiteGraph_inr_inr_of_ne (Finset.mem_erase.mp hb').1.symm
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hleft, hright]
  omega

/-- The maximum transmission of `completeBipartiteGraph α β` on nonempty finite parts is
`max (2 * |α| + |β| - 2) (|α| + 2 * |β| - 2)`. -/
theorem maxTransmission_completeBipartiteGraph_eq_max {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).maxTransmission =
      max (2 * Fintype.card α + Fintype.card β - 2)
        (Fintype.card α + 2 * Fintype.card β - 2) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  refine le_antisymm ?_ ?_
  · rw [maxTransmission_def]
    refine Finset.sup_le fun v _ ↦ ?_
    cases v with
    | inl a => rw [completeBipartiteGraph_transmission_inl]; exact le_max_left _ _
    | inr b => rw [completeBipartiteGraph_transmission_inr]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [← completeBipartiteGraph_transmission_inl (β := β) a₀]
      exact (completeBipartiteGraph α β).transmission_le_maxTransmission (.inl a₀)
    · rw [← completeBipartiteGraph_transmission_inr (α := α) b₀]
      exact (completeBipartiteGraph α β).transmission_le_maxTransmission (.inr b₀)

/-- For `1 ≤ n ≤ m`, the maximum transmission of `completeBipartiteGraph (Fin m) (Fin n)` is
`2 * m + n - 2`. -/
theorem maxTransmission_completeBipartiteGraph {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin n)).maxTransmission = 2 * m + n - 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [maxTransmission_completeBipartiteGraph_eq_max, Fintype.card_fin, Fintype.card_fin]
  exact max_eq_left (by omega)

end StandardFamilies

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `PaperLib.SimpleGraph.IsTransmissionRegular`: the
complete graph `⊤ : SimpleGraph (Fin 3)` (`K₃`) is transmission-regular. -/
theorem isTransmissionRegular_top_fin_three :
    IsTransmissionRegular (⊤ : SimpleGraph (Fin 3)) :=
  isTransmissionRegular_top

/-- Negative `[Nontrivial]` witness for `PaperLib.SimpleGraph.IsTransmissionRegular`: the
`3`-vertex path `pathGraph 3` (`P₃`) has transmissions `3, 2, 3` and is therefore not
transmission-regular. -/
theorem not_isTransmissionRegular_pathGraph_three :
    ¬ IsTransmissionRegular (pathGraph 3) := by
  rw [isTransmissionRegular_iff_forall_eq]
  intro h
  have h01 := h 0 1
  rw [transmission_pathGraph 0, transmission_pathGraph 1] at h01
  norm_num at h01

/-- Concrete Wiener index witness on `⊤ : SimpleGraph (Fin 3)`: `W(K₃) = 3`. -/
theorem distWienerIndex_top_fin_three : distWienerIndex (⊤ : SimpleGraph (Fin 3)) = 3 := by
  rw [distWienerIndex_top, Fintype.card_fin]

/-- Equality witness for `2 * W(G) = |V| * Tr_max(G)` on `⊤ : SimpleGraph (Fin 3)`. -/
theorem two_mul_distWienerIndex_eq_card_mul_maxTransmission_top_fin_three :
    2 * distWienerIndex (⊤ : SimpleGraph (Fin 3)) =
      Fintype.card (Fin 3) * (⊤ : SimpleGraph (Fin 3)).maxTransmission :=
  (two_mul_distWienerIndex_eq_card_mul_maxTransmission_iff _).mpr
    isTransmissionRegular_top_fin_three

/-- Concrete Wiener index witness on `pathGraph 3`: `W(P₃) = 4`. -/
theorem distWienerIndex_pathGraph_three : distWienerIndex (pathGraph 3) = 4 := by
  have h2 := two_mul_distWienerIndex_eq_sum_transmission (pathGraph 3)
  simp only [Fin.sum_univ_three, transmission_pathGraph] at h2
  norm_num at h2
  omega

/-- Strict inequality witness for `2 * W(G) < |V| * Tr_max(G)` on the non-transmission-regular
graph `pathGraph 3` (`8 < 9`). -/
theorem two_mul_distWienerIndex_lt_card_mul_maxTransmission_pathGraph_three :
    2 * distWienerIndex (pathGraph 3) <
      Fintype.card (Fin 3) * (pathGraph 3).maxTransmission := by
  rw [distWienerIndex_pathGraph_three, maxTransmission_pathGraph, Fintype.card_fin]
  decide

end Witnesses

end PaperLib.SimpleGraph
