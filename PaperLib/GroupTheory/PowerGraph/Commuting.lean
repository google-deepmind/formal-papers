module

public import PaperLib.GroupTheory.PowerGraph.Basic

import PaperLib.GroupTheory.PowerGraph.Complement

/-!
# Total Commuting Graphs of Groups and Cameron's Graph Hierarchy

This module introduces the total commuting graph `Group.totalCommutingGraph G` on all elements of a
group `G` (distinguishing it from `Group.commutingGraph` on non-central elements
`{g : G // g ∉ Subgroup.center G}`) and situates the power graph `Group.powerGraph G` and enhanced
power graph `Group.enhancedPowerGraph G` inside Cameron's spanning-subgraph hierarchy:

1. **Total commuting graph and Cameron's hierarchy**: for any `[Group G]`, defines
   `Group.totalCommutingGraph G` (distinct commuting elements of `G`), proves identity domination,
   establishes the spanning-subgraph inclusions
   `powerGraph G ≤ enhancedPowerGraph G ≤ totalCommutingGraph G` and connectedness of
   `totalCommutingGraph G`, and provides functorial graph isomorphisms from group isomorphisms
   (`MulEquiv.totalCommutingGraphIso`).
2. **Cliques, completeness, and central universal vertices**: proves that pairwise-commuting
   subsets (and arbitrary subsets of commutative groups) form cliques in
   `totalCommutingGraph G`, characterizes completeness
   `totalCommutingGraph G = ⊤ ↔ ∀ u v : G, Commute u v`, characterizes universal vertices as
   elements of `Subgroup.center G`, and exhibits the strict inclusion
   `enhancedPowerGraph < totalCommutingGraph` on the Klein four-group
   `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`.
3. **Subgroup induced subgraphs and hereditary equalities**: constructs canonical graph
   isomorphisms between the induced subgraphs on any subgroup `H : Subgroup G` and the intrinsic
   graphs on `H` (`Group.powerGraphSubgroupIso`, `Group.enhancedPowerGraphSubgroupIso`,
   `Group.totalCommutingGraphSubgroupIso`), and deduces hereditary transfer of graph equalities in
   Cameron's hierarchy from `G` to every subgroup `H ≤ G`.

## Main declarations

- `Group.totalCommutingGraph`, `Group.totalCommutingGraph_def`,
  `Group.totalCommutingGraph_adj`, `Group.totalCommutingGraph_adj_one_left`,
  `Group.totalCommutingGraph_adj_one_right`, `Group.enhancedPowerGraph_le_totalCommutingGraph`,
  `Group.powerGraph_le_totalCommutingGraph`, `Group.connected_totalCommutingGraph`.
- `MulEquiv.totalCommutingGraphIso`, `MulEquiv.totalCommutingGraphIso_def`,
  `MulEquiv.totalCommutingGraphIso_apply`, `MulEquiv.totalCommutingGraphIso_symm_apply`,
  `MulEquiv.totalCommutingGraphIso_refl`, `MulEquiv.totalCommutingGraphIso_symm`,
  `MulEquiv.totalCommutingGraphIso_trans`.
- `Group.isClique_totalCommutingGraph_of_pairwise_commute`,
  `Group.isClique_totalCommutingGraph_of_commGroup`,
  `Group.totalCommutingGraph_eq_top_of_commGroup`, `Group.totalCommutingGraph_eq_top_iff`,
  `Group.neighborSet_totalCommutingGraph_eq_compl_singleton_iff_mem_center`,
  `Group.enhancedPowerGraph_lt_totalCommutingGraph_kleinFour`.
- `Group.powerGraphSubgroupIso`, `Group.enhancedPowerGraphSubgroupIso`,
  `Group.totalCommutingGraphSubgroupIso`,
  `Group.powerGraph_subgroup_eq_enhancedPowerGraph_of_eq`,
  `Group.enhancedPowerGraph_subgroup_eq_totalCommutingGraph_of_eq`,
  `Group.powerGraph_subgroup_eq_totalCommutingGraph_of_eq`.

## References

* Surbhi, Geetha Venkataraman, *Infinite groups with isomorphic power graph and commuting
  graph*, arXiv:2410.10401 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Group

/-! ### Total Commuting Graph and Cameron's Graph Hierarchy -/

section TotalCommutingGraph

variable {G : Type*} [Group G]

variable (G) in
/-- The total commuting graph of a group `G` on all elements `G`: distinct elements `u` and `v` are
adjacent if and only if they commute (`Commute u v`). -/
def totalCommutingGraph : SimpleGraph G where
  Adj u v := u ≠ v ∧ Commute u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable (G) in
/-- Definitional expansion of adjacency in `Group.totalCommutingGraph`. -/
lemma totalCommutingGraph_def :
    totalCommutingGraph G =
      { Adj := fun u v ↦ u ≠ v ∧ Commute u v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem totalCommutingGraph_adj {u v : G} :
    (totalCommutingGraph G).Adj u v ↔ u ≠ v ∧ Commute u v :=
  Iff.rfl

/-- In the total commuting graph of a group `G`, the identity `1` is adjacent to `u` if and only if
`u ≠ 1`. -/
theorem totalCommutingGraph_adj_one_left {u : G} : (totalCommutingGraph G).Adj 1 u ↔ u ≠ 1 := by
  simp [ne_comm, Commute.one_left]

/-- In the total commuting graph of a group `G`, `u` is adjacent to the identity `1` if and only if
`u ≠ 1`. -/
theorem totalCommutingGraph_adj_one_right {u : G} : (totalCommutingGraph G).Adj u 1 ↔ u ≠ 1 := by
  simp [Commute.one_right]

variable (G) in
/-- The enhanced power graph of any group `G` is a spanning subgraph of its total commuting
graph. -/
theorem enhancedPowerGraph_le_totalCommutingGraph :
    enhancedPowerGraph G ≤ totalCommutingGraph G := by
  intro u v h
  rw [enhancedPowerGraph_adj] at h
  obtain ⟨hne, z, hu, hv⟩ := h
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  exact ⟨hne, (Commute.refl z).zpow_zpow m n⟩

variable (G) in
/-- The power graph of any group `G` is a spanning subgraph of its total commuting graph. -/
theorem powerGraph_le_totalCommutingGraph : powerGraph G ≤ totalCommutingGraph G :=
  (powerGraph_le_enhancedPowerGraph G).trans (enhancedPowerGraph_le_totalCommutingGraph G)

variable (G) in
/-- The total commuting graph of any group `G` is connected. -/
theorem connected_totalCommutingGraph : (totalCommutingGraph G).Connected :=
  (connected_enhancedPowerGraph G).mono (enhancedPowerGraph_le_totalCommutingGraph G)

/-- Every pairwise-commuting subset `S ⊆ G` forms a clique in `Group.totalCommutingGraph G`. -/
theorem isClique_totalCommutingGraph_of_pairwise_commute {S : Set G} (hS : S.Pairwise Commute) :
    (totalCommutingGraph G).IsClique S :=
  fun _ hu _ hv huv ↦ ⟨huv, hS hu hv huv⟩

/-- The total commuting graph `Group.totalCommutingGraph G` of a group `G` is complete if and only
if every pair of elements of `G` commutes. -/
theorem totalCommutingGraph_eq_top_iff :
    totalCommutingGraph G = ⊤ ↔ ∀ u v : G, Commute u v := by
  refine ⟨fun htop u v ↦ ?_, fun hcomm ↦ ?_⟩
  · by_cases huv : u = v
    · exact huv ▸ Commute.refl u
    · have hadj : (totalCommutingGraph G).Adj u v := by
        rw [htop]
        exact huv
      exact hadj.2
  · ext u v
    simp [hcomm u v]

/-- An element `z : G` is a universal vertex of `Group.totalCommutingGraph G` (that is, its open
neighborhood equals `{z}ᶜ`) if and only if `z` belongs to `Subgroup.center G`. -/
theorem neighborSet_totalCommutingGraph_eq_compl_singleton_iff_mem_center {z : G} :
    (totalCommutingGraph G).neighborSet z = {z}ᶜ ↔ z ∈ Subgroup.center G := by
  rw [Set.ext_iff, Subgroup.mem_center_iff]
  refine ⟨fun h g ↦ ?_, fun hz g ↦ ?_⟩
  · by_cases hgz : g = z
    · rw [hgz]
    · have hmem : g ∈ (totalCommutingGraph G).neighborSet z := (h g).mpr hgz
      exact hmem.2.eq.symm
  · simp only [SimpleGraph.mem_neighborSet, totalCommutingGraph_adj, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨fun hg ↦ Ne.symm hg.1, fun hg ↦ ⟨Ne.symm hg, (hz g).symm⟩⟩

end TotalCommutingGraph

section CommGroup

/-- Every subset `S` of a commutative group `A` forms a clique in
`Group.totalCommutingGraph A`. -/
theorem isClique_totalCommutingGraph_of_commGroup {A : Type*} [CommGroup A] (S : Set A) :
    (totalCommutingGraph A).IsClique S :=
  isClique_totalCommutingGraph_of_pairwise_commute fun _ _ _ _ _ ↦ Commute.all _ _

/-- The total commuting graph of any commutative group `A` is complete. -/
theorem totalCommutingGraph_eq_top_of_commGroup (A : Type*) [CommGroup A] :
    totalCommutingGraph A = ⊤ := by
  ext u v
  simp [Commute.all]

end CommGroup

end Group

/-! ### Functorial Graph Isomorphisms for Total Commuting Graphs -/

namespace MulEquiv

section GraphIso

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
`Group.totalCommutingGraph G` and `Group.totalCommutingGraph H`. -/
def totalCommutingGraphIso (e : G ≃* H) :
    Group.totalCommutingGraph G ≃g Group.totalCommutingGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [toEquiv_eq_coe, EquivLike.coe_coe, Group.totalCommutingGraph_adj, ne_eq,
      e.injective.eq_iff, Commute, SemiconjBy]
    refine and_congr_right fun _ ↦ ?_
    rw [← map_mul, ← map_mul, e.injective.eq_iff]

/-- Definitional expansion of `MulEquiv.totalCommutingGraphIso`. -/
lemma totalCommutingGraphIso_def (e : G ≃* H) :
    (e.totalCommutingGraphIso : G → H) = e := rfl

@[simp, grind =]
theorem totalCommutingGraphIso_apply (e : G ≃* H) (x : G) :
    e.totalCommutingGraphIso x = e x := rfl

@[simp, grind =]
theorem totalCommutingGraphIso_symm_apply (e : G ≃* H) (y : H) :
    e.totalCommutingGraphIso.symm y = e.symm y := rfl

@[simp]
theorem totalCommutingGraphIso_refl :
    (MulEquiv.refl G).totalCommutingGraphIso = SimpleGraph.Iso.refl := rfl

@[simp]
theorem totalCommutingGraphIso_symm (e : G ≃* H) :
    e.symm.totalCommutingGraphIso = e.totalCommutingGraphIso.symm := rfl

@[simp]
theorem totalCommutingGraphIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (e₁.trans e₂).totalCommutingGraphIso =
      e₁.totalCommutingGraphIso.trans e₂.totalCommutingGraphIso := rfl

end GraphIso

end MulEquiv

namespace Group

/-! ### Induced Subgraphs on Subgroups and Hereditary Equalities -/

section SubgroupInduced

variable {G : Type*} [Group G]

private lemma mem_zpowers_subgroup_iff {H : Subgroup G} {a b : H} :
    a ∈ Subgroup.zpowers b ↔ (a : G) ∈ Subgroup.zpowers (b : G) := by
  simp only [Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa using congrArg Subtype.val hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext (by simpa using hk)⟩⟩

private lemma mem_closure_pair_subgroup_iff {H : Subgroup G} {a b x : H} :
    x ∈ Subgroup.closure ({a, b} : Set H) ↔
      (x : G) ∈ Subgroup.closure ({(a : G), (b : G)} : Set G) := by
  have hmap : (Subgroup.closure ({a, b} : Set H)).map H.subtype =
      Subgroup.closure ({(a : G), (b : G)} : Set G) := by
    rw [MonoidHom.map_closure, Set.image_pair]
    rfl
  rw [← hmap, Subgroup.mem_map]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ Subtype.ext hxy ▸ hy⟩

private def subgroupClosurePairMulEquiv (H : Subgroup G) (a b : H) :
    Subgroup.closure ({a, b} : Set H) ≃* Subgroup.closure ({(a : G), (b : G)} : Set G) where
  toFun x := ⟨(x.val : G), mem_closure_pair_subgroup_iff.mp x.property⟩
  invFun y :=
    have hyH : y.val ∈ H := by
      have hle : Subgroup.closure ({(a : G), (b : G)} : Set G) ≤ H := by
        rw [Subgroup.closure_le]
        exact Set.pair_subset_iff.mpr ⟨a.property, b.property⟩
      exact hle y.property
    ⟨⟨y.val, hyH⟩, mem_closure_pair_subgroup_iff.mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma isCyclic_closure_subgroup_iff {H : Subgroup G} {a b : H} :
    IsCyclic (Subgroup.closure ({a, b} : Set H)) ↔
      IsCyclic (Subgroup.closure ({(a : G), (b : G)} : Set G)) := by
  let e := subgroupClosurePairMulEquiv H a b
  exact ⟨fun _ ↦ isCyclic_of_surjective e.toMonoidHom e.surjective,
    fun _ ↦ isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- For any subgroup `H ≤ G`, the induced subgraph of `Group.powerGraph G` on `(H : Set G)` is
canonically isomorphic to `Group.powerGraph H`. -/
def powerGraphSubgroupIso (H : Subgroup G) :
    (powerGraph G).induce (H : Set G) ≃g powerGraph H where
  toEquiv := Equiv.refl H
  map_rel_iff' := by
    intro u v
    simp only [powerGraph_adj, SimpleGraph.induce_adj, ne_eq, Subtype.ext_iff,
      mem_zpowers_subgroup_iff]
    exact Iff.rfl

/-- Definitional expansion of `Group.powerGraphSubgroupIso`. -/
lemma powerGraphSubgroupIso_def (H : Subgroup G) :
    (powerGraphSubgroupIso H).toEquiv = Equiv.refl H := rfl

@[grind =]
theorem powerGraphSubgroupIso_apply (H : Subgroup G) (x : H) :
    powerGraphSubgroupIso H x = x := rfl

@[grind =]
theorem powerGraphSubgroupIso_symm_apply (H : Subgroup G) (x : H) :
    (powerGraphSubgroupIso H).symm x = x := rfl

/-- For any subgroup `H ≤ G`, the induced subgraph of `Group.enhancedPowerGraph G` on `(H : Set G)`
is canonically isomorphic to `Group.enhancedPowerGraph H`. -/
def enhancedPowerGraphSubgroupIso (H : Subgroup G) :
    (enhancedPowerGraph G).induce (H : Set G) ≃g enhancedPowerGraph H where
  toEquiv := Equiv.refl H
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.induce_adj, enhancedPowerGraph_adj_iff_isCyclic_closure, ne_eq,
      Subtype.ext_iff, isCyclic_closure_subgroup_iff]
    exact Iff.rfl

/-- Definitional expansion of `Group.enhancedPowerGraphSubgroupIso`. -/
lemma enhancedPowerGraphSubgroupIso_def (H : Subgroup G) :
    (enhancedPowerGraphSubgroupIso H).toEquiv = Equiv.refl H := rfl

@[grind =]
theorem enhancedPowerGraphSubgroupIso_apply (H : Subgroup G) (x : H) :
    enhancedPowerGraphSubgroupIso H x = x := rfl

@[grind =]
theorem enhancedPowerGraphSubgroupIso_symm_apply (H : Subgroup G) (x : H) :
    (enhancedPowerGraphSubgroupIso H).symm x = x := rfl

/-- For any subgroup `H ≤ G`, the induced subgraph of `Group.totalCommutingGraph G` on `(H : Set G)`
is canonically isomorphic to `Group.totalCommutingGraph H`. -/
def totalCommutingGraphSubgroupIso (H : Subgroup G) :
    (totalCommutingGraph G).induce (H : Set G) ≃g totalCommutingGraph H where
  toEquiv := Equiv.refl H
  map_rel_iff' := by
    intro u v
    simp only [totalCommutingGraph_adj, SimpleGraph.induce_adj, ne_eq, Subtype.ext_iff, Commute,
      SemiconjBy, Subgroup.coe_mul]
    exact Iff.rfl

/-- Definitional expansion of `Group.totalCommutingGraphSubgroupIso`. -/
lemma totalCommutingGraphSubgroupIso_def (H : Subgroup G) :
    (totalCommutingGraphSubgroupIso H).toEquiv = Equiv.refl H := rfl

@[grind =]
theorem totalCommutingGraphSubgroupIso_apply (H : Subgroup G) (x : H) :
    totalCommutingGraphSubgroupIso H x = x := rfl

@[grind =]
theorem totalCommutingGraphSubgroupIso_symm_apply (H : Subgroup G) (x : H) :
    (totalCommutingGraphSubgroupIso H).symm x = x := rfl

/-- If `powerGraph G = enhancedPowerGraph G`, then `powerGraph H = enhancedPowerGraph H` for every
subgroup `H ≤ G`. -/
theorem powerGraph_subgroup_eq_enhancedPowerGraph_of_eq
    (h : powerGraph G = enhancedPowerGraph G) (H : Subgroup G) :
    powerGraph H = enhancedPowerGraph H := by
  ext u v
  have h1 := (powerGraphSubgroupIso H).map_rel_iff (a := u) (b := v)
  have h2 := (enhancedPowerGraphSubgroupIso H).map_rel_iff (a := u) (b := v)
  simp only [powerGraphSubgroupIso_apply, enhancedPowerGraphSubgroupIso_apply,
    SimpleGraph.induce_adj, h] at h1 h2
  exact h1.trans h2.symm

/-- If `enhancedPowerGraph G = totalCommutingGraph G`, then
`enhancedPowerGraph H = totalCommutingGraph H` for every subgroup `H ≤ G`. -/
theorem enhancedPowerGraph_subgroup_eq_totalCommutingGraph_of_eq
    (h : enhancedPowerGraph G = totalCommutingGraph G) (H : Subgroup G) :
    enhancedPowerGraph H = totalCommutingGraph H := by
  ext u v
  have h1 := (enhancedPowerGraphSubgroupIso H).map_rel_iff (a := u) (b := v)
  have h2 := (totalCommutingGraphSubgroupIso H).map_rel_iff (a := u) (b := v)
  simp only [enhancedPowerGraphSubgroupIso_apply, totalCommutingGraphSubgroupIso_apply,
    SimpleGraph.induce_adj, h] at h1 h2
  exact h1.trans h2.symm

/-- If `powerGraph G = totalCommutingGraph G`, then `powerGraph H = totalCommutingGraph H` for
every subgroup `H ≤ G`. -/
theorem powerGraph_subgroup_eq_totalCommutingGraph_of_eq
    (h : powerGraph G = totalCommutingGraph G) (H : Subgroup G) :
    powerGraph H = totalCommutingGraph H := by
  ext u v
  have h1 := (powerGraphSubgroupIso H).map_rel_iff (a := u) (b := v)
  have h2 := (totalCommutingGraphSubgroupIso H).map_rel_iff (a := u) (b := v)
  simp only [powerGraphSubgroupIso_apply, totalCommutingGraphSubgroupIso_apply,
    SimpleGraph.induce_adj, h] at h1 h2
  exact h1.trans h2.symm

end SubgroupInduced

/-! ### Strict-Inclusion Witness in Cameron's Hierarchy -/

section Witnesses

/-- On the Klein four-group `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`, the enhanced power
graph is strictly contained in the total commuting graph. -/
theorem enhancedPowerGraph_lt_totalCommutingGraph_kleinFour :
    enhancedPowerGraph (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) <
      totalCommutingGraph (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  let V := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  refine lt_of_le_of_ne (enhancedPowerGraph_le_totalCommutingGraph V) fun heq ↦ ?_
  let u : V := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
  let v : V := (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
  have huv : u ≠ v := by decide
  have hcomm : (totalCommutingGraph V).Adj u v := by
    rw [totalCommutingGraph_eq_top_of_commGroup V]
    exact huv
  have henh : (enhancedPowerGraph V).Adj u v := heq.symm ▸ hcomm
  rw [enhancedPowerGraph_adj] at henh
  obtain ⟨-, z, hu, hv⟩ := henh
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hu
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hv
  have hz_zmod : ∀ y : ZMod 2, y + y = 0 := by decide
  have hz_sq : ∀ x : V, x ^ (2 : ℤ) = 1 := by
    rintro ⟨a, b⟩
    rw [zpow_two, Prod.mk_mul_mk]
    exact Prod.ext (Multiplicative.toAdd.injective (by simpa using hz_zmod a.toAdd))
      (Multiplicative.toAdd.injective (by simpa using hz_zmod b.toAdd))
  have hz_zpow : ∀ (x : V) (k : ℤ), x ^ k = 1 ∨ x ^ k = x := by
    intro x k
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have hdiv : k = 2 * (k / 2) + k % 2 := by omega
    rw [hdiv, zpow_add, zpow_mul, hz_sq, one_zpow, one_mul]
    rcases hmod with h0 | h1
    · left; rw [h0, zpow_zero]
    · right; rw [h1, zpow_one]
  have hu1 : u ≠ 1 := by decide
  have hv1 : v ≠ 1 := by decide
  have huz : z = u := by
    rcases hz_zpow z m with h1 | hz
    · exact (hu1 (hm.symm.trans h1)).elim
    · exact hz.symm.trans hm
  have hvz : z = v := by
    rcases hz_zpow z n with h1 | hz
    · exact (hv1 (hn.symm.trans h1)).elim
    · exact hz.symm.trans hn
  exact huv (huz.symm.trans hvz)

end Witnesses

end Group
