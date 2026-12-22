module

public import PaperLib.Combinatorics.Ramsey.CliqueUnion

/-!
# Maximum Disjoint Clique Packings and Component Unions on Simple Graphs

This module develops maximum vertex-disjoint clique packings `SimpleGraph.maxCliquePacking` and
component-union vertex sets `SimpleGraph.componentUnionFinset` on `SimpleGraph`, proving additive
component decomposition (`SimpleGraph.maxCliquePacking_eq_sum_connectedComponent`), induced
component-union decomposition (`SimpleGraph.maxCliquePacking_induce_componentUnionFinset`), and
complement cross-adjacency for connected-extension Ramsey proofs.

## Main declarations

- `SimpleGraph.maxCliquePacking`, `SimpleGraph.maxCliquePacking_def`,
  `SimpleGraph.cliqueUnion_maxCliquePacking_isContained`,
  `SimpleGraph.le_maxCliquePacking`, `SimpleGraph.not_cliqueUnion_succ_maxCliquePacking`,
  `SimpleGraph.mul_maxCliquePacking_le_card`:
  maximum number of pairwise vertex-disjoint `r`-cliques in a simple graph and its threshold API.
- `SimpleGraph.componentUnionFinset`, `SimpleGraph.mem_componentUnionFinset`,
  `SimpleGraph.coe_componentUnionFinset`, `SimpleGraph.componentUnionFinset_disjoint`,
  `SimpleGraph.adj_compl_of_mem_componentUnionFinset`,
  `SimpleGraph.card_componentUnionFinset_eq_sum`, `SimpleGraph.card_componentUnionFinset_ge`,
  `SimpleGraph.cliqueUnion_sum_maxCliquePacking_isContained`,
  `SimpleGraph.maxCliquePacking_induce_componentUnionFinset`,
  `SimpleGraph.not_cliqueUnion_succ_sum_maxCliquePacking`,
  `SimpleGraph.maxCliquePacking_eq_sum_connectedComponent`,
  `SimpleGraph.sum_card_componentUnionFinset_eq`:
  component-union finsets, complement cross-adjacency, cardinality partitions, and additive
  component decompositions of `maxCliquePacking`.

## References

* Krit Kanopthamakun, Panupong Vichitkunakorn, *Ramsey numbers of connected 4-clique matchings*,
  arXiv:2306.08412 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Maximum Clique Packings and Component Unions -/

section CliquePacking

private lemma mul_le_card_of_cliqueUnion_isContained {V : Type*} [Finite V] {G : SimpleGraph V}
    {m r : ℕ} (h : cliqueUnion (fun _ : Fin m ↦ r) ⊑ G) : m * r ≤ Nat.card V := by
  cases nonempty_fintype V
  obtain ⟨c⟩ := h
  have hcard := Fintype.card_le_of_injective c c.injective
  rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at hcard
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hcard

/-- The maximum number of vertex-disjoint `r`-cliques contained in a simple graph `G` (taking
value `0` on infinite graphs). -/
noncomputable def maxCliquePacking {V : Type*} (G : SimpleGraph V) (r : ℕ) : ℕ :=
  by
    classical
    exact Nat.findGreatest (fun m ↦ cliqueUnion (fun _ : Fin m ↦ r) ⊑ G) (Nat.card V)

/-- Definitional unfolding of `SimpleGraph.maxCliquePacking`. -/
lemma maxCliquePacking_def {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    maxCliquePacking G r = by
      classical
      exact Nat.findGreatest (fun m ↦ cliqueUnion (fun _ : Fin m ↦ r) ⊑ G) (Nat.card V) := by
  unfold maxCliquePacking
  rfl

/-- A graph `G` always contains `maxCliquePacking G r` vertex-disjoint `r`-cliques. -/
theorem cliqueUnion_maxCliquePacking_isContained {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    cliqueUnion (fun _ : Fin (maxCliquePacking G r) ↦ r) ⊑ G := by
  classical
  exact Nat.findGreatest_spec (P := fun m ↦ cliqueUnion (fun _ : Fin m ↦ r) ⊑ G)
    (n := Nat.card V) (Nat.zero_le _) (cliqueUnion_const_isContained_zero G r)

/-- Any `m` vertex-disjoint `r`-cliques in `G` (`1 ≤ r`) satisfy `m ≤ maxCliquePacking G r`. -/
theorem le_maxCliquePacking {V : Type*} [Finite V] {G : SimpleGraph V} {m r : ℕ} (hr : 1 ≤ r)
    (h : cliqueUnion (fun _ : Fin m ↦ r) ⊑ G) :
    m ≤ maxCliquePacking G r := by
  classical
  have hm : m ≤ Nat.card V := by
    have hmul := mul_le_card_of_cliqueUnion_isContained h
    calc m = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * r := Nat.mul_le_mul_left m hr
      _ ≤ Nat.card V := hmul
  exact Nat.le_findGreatest hm h

/-- When `1 ≤ r`, `G` avoids `maxCliquePacking G r + 1` vertex-disjoint `r`-cliques. -/
theorem not_cliqueUnion_succ_maxCliquePacking {V : Type*} [Finite V]
    (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    ¬ cliqueUnion (fun _ : Fin (maxCliquePacking G r + 1) ↦ r) ⊑ G := by
  intro h
  have hle := le_maxCliquePacking hr h
  omega

/-- Vertex-count lower bound `r * maxCliquePacking G r ≤ Nat.card V`. -/
theorem mul_maxCliquePacking_le_card {V : Type*} [Finite V] (G : SimpleGraph V) (r : ℕ) :
    r * maxCliquePacking G r ≤ Nat.card V := by
  rw [Nat.mul_comm]
  exact mul_le_card_of_cliqueUnion_isContained (cliqueUnion_maxCliquePacking_isContained G r)

/-- The union of vertices lying in a finite collection `S` of connected components of `G`. -/
noncomputable def componentUnionFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset G.ConnectedComponent) : Finset V :=
  by
    classical
    exact Finset.univ.filter (fun v ↦ G.connectedComponentMk v ∈ S)

/-- Membership criterion for `SimpleGraph.componentUnionFinset`. -/
@[simp, grind =]
theorem mem_componentUnionFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset G.ConnectedComponent} {v : V} :
    v ∈ componentUnionFinset G S ↔ G.connectedComponentMk v ∈ S := by
  classical
  simp [componentUnionFinset]

/-- Set coercion formula for `SimpleGraph.componentUnionFinset`. -/
theorem coe_componentUnionFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset G.ConnectedComponent) :
    (componentUnionFinset G S : Set V) = {v : V | G.connectedComponentMk v ∈ S} := by
  ext v
  simp

/-- Disjoint sets of connected components yield vertex-disjoint unions. -/
theorem componentUnionFinset_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S₁ S₂ : Finset G.ConnectedComponent} (h : Disjoint S₁ S₂) :
    Disjoint (componentUnionFinset G S₁) (componentUnionFinset G S₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact Finset.disjoint_left.mp h (mem_componentUnionFinset.mp hv₁)
    (mem_componentUnionFinset.mp hv₂)

/-- Vertices in disjoint component unions of `G` are adjacent in the complement `Gᶜ`. -/
theorem adj_compl_of_mem_componentUnionFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S₁ S₂ : Finset G.ConnectedComponent} (hdisj : Disjoint S₁ S₂)
    {u v : V} (hu : u ∈ componentUnionFinset G S₁) (hv : v ∈ componentUnionFinset G S₂) :
    Gᶜ.Adj u v := by
  have hne : u ≠ v := fun heq ↦ Finset.disjoint_left.mp (componentUnionFinset_disjoint hdisj)
    hu (heq ▸ hv)
  refine (G.compl_adj u v).mpr ⟨hne, fun hadj ↦ ?_⟩
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.sound hadj.reachable
  exact Finset.disjoint_left.mp hdisj (mem_componentUnionFinset.mp hu)
    (hcomp ▸ mem_componentUnionFinset.mp hv)

/-- Cardinality of `componentUnionFinset G S` equals the sum of component support sizes. -/
theorem card_componentUnionFinset_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset G.ConnectedComponent) :
    (componentUnionFinset G S).card = ∑ C ∈ S, C.supp.ncard := by
  classical
  have hcard : (componentUnionFinset G S).card =
      ∑ C ∈ S, (Finset.univ.filter (fun v ↦ G.connectedComponentMk v = C)).card := by
    rw [componentUnionFinset, ← Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
      (t := S) (g := G.connectedComponentMk)]
  rw [hcard]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp [ConnectedComponent.mem_supp_iff]

/-- Every component union has at least `r * ∑ C ∈ S, maxCliquePacking (G.induce C.supp) r`
vertices. -/
theorem card_componentUnionFinset_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset G.ConnectedComponent) (r : ℕ) :
    r * ∑ C ∈ S, maxCliquePacking (G.induce C.supp) r ≤ (componentUnionFinset G S).card := by
  rw [card_componentUnionFinset_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  have h := mul_maxCliquePacking_le_card (G.induce C.supp) r
  rwa [Nat.card_coe_set_eq] at h

/-- The induced subgraph on `componentUnionFinset G S` contains the sum of the component
maximum clique packings. -/
theorem cliqueUnion_sum_maxCliquePacking_isContained {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset G.ConnectedComponent) (r : ℕ) :
    cliqueUnion (fun _ : Fin (∑ C ∈ S, maxCliquePacking (G.induce C.supp) r) ↦ r) ⊑
      G.induce (componentUnionFinset G S : Set V) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact cliqueUnion_const_isContained_zero _ r
  | @insert C S hCS ih =>
    rw [Finset.sum_insert hCS]
    let s1 : Set V := C.supp
    let s2 : Set V := (componentUnionFinset G S : Set V)
    have hdisj : Disjoint s1 s2 := Set.disjoint_left.mpr fun v hv1 hv2 ↦ by
      have hc : G.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff C v).mp hv1
      have hmem : G.connectedComponentMk v ∈ S := mem_componentUnionFinset.mp hv2
      exact hCS (hc ▸ hmem)
    have hC : cliqueUnion (fun _ : Fin (maxCliquePacking (G.induce C.supp) r) ↦ r) ⊑
        G.induce s1 := cliqueUnion_maxCliquePacking_isContained (G.induce C.supp) r
    have hunion := cliqueUnion_const_isContained_induce_union hdisj hC ih
    have hset : s1 ∪ s2 = (componentUnionFinset G (insert C S) : Set V) := by
      ext v
      simp [s1, s2, ConnectedComponent.mem_supp_iff]
    rw [hset] at hunion
    exact hunion

/-- When `2 ≤ r`, the maximum `r`-clique packing in `G.induce (componentUnionFinset G S)` equals
the sum of `maxCliquePacking (G.induce C.supp) r` over `C ∈ S`. -/
theorem maxCliquePacking_induce_componentUnionFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset G.ConnectedComponent) {r : ℕ} (hr : 2 ≤ r) :
    maxCliquePacking (G.induce (componentUnionFinset G S : Set V)) r =
      ∑ C ∈ S, maxCliquePacking (G.induce C.supp) r := by
  classical
  refine le_antisymm ?_ (le_maxCliquePacking (by omega)
    (cliqueUnion_sum_maxCliquePacking_isContained G S r))
  have hcont := cliqueUnion_maxCliquePacking_isContained
    (G.induce (componentUnionFinset G S : Set V)) r
  obtain ⟨c⟩ := hcont
  let k := maxCliquePacking (G.induce (componentUnionFinset G S : Set V)) r
  let compOf : Fin k → G.ConnectedComponent := fun i ↦
    G.connectedComponentMk (c ⟨i, ⟨0, by omega⟩⟩).val
  have hcomp_all : ∀ (i : Fin k) (x : Fin r),
      G.connectedComponentMk (c ⟨i, x⟩).val = compOf i := fun i x ↦ by
    by_cases hx0 : x = ⟨0, by omega⟩
    · subst hx0; rfl
    · have hadj : G.Adj (c ⟨i, x⟩).val (c ⟨i, ⟨0, by omega⟩⟩).val :=
        c.toHom.map_adj (cliqueUnion_adj_mk_self.mpr hx0)
      exact ConnectedComponent.sound hadj.reachable
  have hcomp_mem : ∀ i : Fin k, compOf i ∈ S := fun i ↦
    mem_componentUnionFinset.mp (c ⟨i, ⟨0, by omega⟩⟩).property
  have hfiber_le : ∀ C ∈ S,
      (Finset.univ.filter (fun i : Fin k ↦ compOf i = C)).card ≤
        maxCliquePacking (G.induce C.supp) r := fun C hC ↦ by
    let idxFin := Finset.univ.filter (fun i : Fin k ↦ compOf i = C)
    let eIdx : Fin idxFin.card ≃ idxFin := (Finset.equivFin idxFin).symm
    let φ : (Σ _ : Fin idxFin.card, Fin r) → C.supp := fun ⟨j, x⟩ ↦
      ⟨(c ⟨(eIdx j).val, x⟩).val, (ConnectedComponent.mem_supp_iff C _).mpr
        ((hcomp_all (eIdx j).val x).trans (Finset.mem_filter.mp (eIdx j).property).2)⟩
    have hφ_inj : Function.Injective φ := fun ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ hEq ↦ by
      have hEq1 : (c ⟨(eIdx j₁).val, x₁⟩).val = (c ⟨(eIdx j₂).val, x₂⟩).val :=
        congrArg (fun z : C.supp ↦ z.val) hEq
      have hc_eq := c.injective (Subtype.ext hEq1)
      have hj_eq : (eIdx j₁).val = (eIdx j₂).val := (Sigma.mk.inj_iff.mp hc_eq).1
      obtain rfl : j₁ = j₂ := eIdx.injective (Subtype.ext hj_eq)
      obtain rfl : x₁ = x₂ := eq_of_heq (Sigma.mk.inj_iff.mp hc_eq).2
      rfl
    have hcontC : cliqueUnion (fun _ : Fin idxFin.card ↦ r) ⊑ G.induce C.supp := by
      refine ⟨⟨⟨φ, fun {u v} huv ↦ ?_⟩, hφ_inj⟩⟩
      rcases u with ⟨j₁, x₁⟩
      rcases v with ⟨j₂, x₂⟩
      rcases cliqueUnion_adj.mp huv with ⟨hne, rfl⟩
      exact c.toHom.map_adj (cliqueUnion_adj_mk_self.mpr
        (fun hx ↦ hne (congrArg (Sigma.mk j₁) hx)))
    exact le_maxCliquePacking (by omega) hcontC
  calc k = (Finset.univ : Finset (Fin k)).card := (Fintype.card_fin k).symm
    _ = ∑ C ∈ S, (Finset.univ.filter (fun i : Fin k ↦ compOf i = C)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := compOf) (fun i _ ↦ hcomp_mem i)]
    _ ≤ ∑ C ∈ S, maxCliquePacking (G.induce C.supp) r := Finset.sum_le_sum hfiber_le

/-- When `2 ≤ r`, `G.induce (componentUnionFinset G S)` avoids `1` more than the sum of
component maximum clique packings. -/
theorem not_cliqueUnion_succ_sum_maxCliquePacking {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset G.ConnectedComponent) {r : ℕ} (hr : 2 ≤ r) :
    ¬ cliqueUnion (fun _ : Fin ((∑ C ∈ S, maxCliquePacking (G.induce C.supp) r) + 1) ↦ r) ⊑
      G.induce (componentUnionFinset G S : Set V) := by
  rw [← maxCliquePacking_induce_componentUnionFinset G S hr]
  exact not_cliqueUnion_succ_maxCliquePacking _ (by omega)

/-- Global additive decomposition of `maxCliquePacking G r` across connected components
(`2 ≤ r`). -/
theorem maxCliquePacking_eq_sum_connectedComponent {V : Type*} [Finite V]
    (G : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r) :
    maxCliquePacking G r =
      ∑ C ∈ @Finset.univ G.ConnectedComponent (Fintype.ofFinite _),
        maxCliquePacking (G.induce C.supp) r := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have huniv : (componentUnionFinset G Finset.univ : Set V) = Set.univ := by
    ext v
    simp
  have hpack := maxCliquePacking_induce_componentUnionFinset G Finset.univ hr
  have hiso : G.induce (componentUnionFinset G Finset.univ : Set V) ≃g G := by
    rw [huniv]
    exact G.induceUnivIso
  have hle1 : maxCliquePacking G r ≤
      maxCliquePacking (G.induce (componentUnionFinset G Finset.univ : Set V)) r :=
    le_maxCliquePacking (by omega)
      ((cliqueUnion_maxCliquePacking_isContained G r).trans hiso.symm.isContained)
  have hle2 : maxCliquePacking (G.induce (componentUnionFinset G Finset.univ : Set V)) r ≤
      maxCliquePacking G r :=
    le_maxCliquePacking (by omega)
      ((cliqueUnion_maxCliquePacking_isContained
        (G.induce (componentUnionFinset G Finset.univ : Set V)) r).trans hiso.isContained)
  exact (le_antisymm hle1 hle2).trans (by convert hpack)

/-- Vertex-count partition identity across any partition of connected components. -/
theorem sum_card_componentUnionFinset_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} {P : Fin m → Finset G.ConnectedComponent}
    (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    (hcover : ∀ C : G.ConnectedComponent, ∃ i : Fin m, C ∈ P i) :
    ∑ i : Fin m, (componentUnionFinset G (P i)).card = Fintype.card V := by
  classical
  have hdisjU : Pairwise (fun i j ↦
      Disjoint (componentUnionFinset G (P i)) (componentUnionFinset G (P j))) :=
    fun i j hij ↦ componentUnionFinset_disjoint (hdisj hij)
  have hunivU : Finset.univ.biUnion (fun i ↦ componentUnionFinset G (P i)) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_componentUnionFinset, iff_true]
    exact hcover (G.connectedComponentMk v)
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisjU hij), hunivU, Finset.card_univ]

end CliquePacking

end SimpleGraph
