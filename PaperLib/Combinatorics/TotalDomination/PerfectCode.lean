module

public import PaperLib.Combinatorics.TotalDomination.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Total Perfect Codes and Efficient Open Dominating Sets in Simple Graphs

Reusable foundations for total perfect codes (also called efficient open dominating sets) on
canonical Mathlib `SimpleGraph` carriers: open-neighborhood partition characterizations, total
domination and isomorphism covariance on arbitrary (possibly infinite) graphs, extreme-graph
characterizations on `⊥` and `⊤`, finite parity via the induced $1$-regular handshaking argument,
minimum total-domination optimality $\gamma_t(G) = |C|$, the regular open-sphere-packing identity
$|C| k = |V|$, and concrete positive and negative cycle and complete-graph benchmarks.

## Main declarations

- **Definition and projections**: `SimpleGraph.IsTotalPerfectCode`,
  `SimpleGraph.isTotalPerfectCode_def`, `SimpleGraph.isTotalPerfectCode_iff`,
  `SimpleGraph.IsTotalPerfectCode.existsUnique_adj`,
  `SimpleGraph.IsTotalPerfectCode.isTotalDominatingSet`,
  `SimpleGraph.IsTotalPerfectCode.hasNoIsolatedVertices`.
- **Open-neighborhood characterizations and invariance**:
  `SimpleGraph.isTotalPerfectCode_iff_existsUnique_neighborSet`,
  `SimpleGraph.IsTotalPerfectCode.existsUnique_neighborSet`,
  `SimpleGraph.isTotalPerfectCode_iff_pairwiseDisjoint_neighborSet`,
  `SimpleGraph.IsTotalPerfectCode.pairwiseDisjoint_neighborSet`,
  `SimpleGraph.IsTotalPerfectCode.iUnion_neighborSet`,
  `SimpleGraph.IsTotalPerfectCode.setNeighborSet_eq_univ`,
  `SimpleGraph.IsTotalPerfectCode.sigmaNeighborSetEquiv`,
  `SimpleGraph.IsTotalPerfectCode.sigmaNeighborSetEquiv_apply`,
  `SimpleGraph.Iso.isTotalPerfectCode_image_iff`,
  `SimpleGraph.Iso.isTotalPerfectCode_preimage_iff`,
  `SimpleGraph.isTotalPerfectCode_empty_iff`,
  `SimpleGraph.not_isTotalPerfectCode_bot`,
  `SimpleGraph.isTotalPerfectCode_bot_iff`,
  `SimpleGraph.isTotalPerfectCode_top_pair`,
  `SimpleGraph.isTotalPerfectCode_top_univ`,
  `SimpleGraph.isTotalPerfectCode_top_iff`,
  `SimpleGraph.isTotalPerfectCode_top_iff_card`.
- **Finite structural bounds and regularity**:
  `SimpleGraph.IsTotalPerfectCode.even_natCard`,
  `SimpleGraph.IsTotalPerfectCode.even_card`,
  `SimpleGraph.IsTotalPerfectCode.natCard_le_of_isTotalDominatingSet`,
  `SimpleGraph.IsTotalPerfectCode.totalDominationNumber_eq`,
  `SimpleGraph.IsTotalPerfectCode.card_eq_totalDominationNumber`,
  `SimpleGraph.IsTotalPerfectCode.natCard_mul_eq_of_isRegularOfDegree`,
  `SimpleGraph.IsTotalPerfectCode.natCard_mul_eq_card_of_isRegularOfDegree`.
- **Cycle and complete-graph benchmarks**:
  `SimpleGraph.isTotalPerfectCode_cycleGraph_four_pair`,
  `SimpleGraph.not_isTotalPerfectCode_cycleGraph_of_not_four_dvd`,
  `SimpleGraph.not_isTotalPerfectCode_cycleGraph_three`,
  `SimpleGraph.not_isTotalPerfectCode_cycleGraph_six`,
  `SimpleGraph.not_isTotalPerfectCode_top_odd`,
  `SimpleGraph.not_isTotalPerfectCode_top_fin_three`.

## References

* Liao Qianfen, Liu Weijun, *Generalized Cayley graphs and perfect code*, arXiv:2401.11180
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Definition and Open-Neighborhood Characterizations -/

section ArbitraryGraph

variable {V W : Type*}

/-- A subset `C ⊆ V` is a **total perfect code** (also called an **efficient open dominating
set**) of a simple graph `G` if every vertex `v : V` (including vertices in `C`) is adjacent to a
unique vertex `c ∈ C`. -/
def IsTotalPerfectCode (G : SimpleGraph V) (C : Set V) : Prop :=
  ∀ v : V, ∃! c : V, c ∈ C ∧ G.Adj v c

/-- Definitional unfolding of `SimpleGraph.IsTotalPerfectCode`. -/
theorem isTotalPerfectCode_def (G : SimpleGraph V) (C : Set V) :
    G.IsTotalPerfectCode C = (∀ v : V, ∃! c : V, c ∈ C ∧ G.Adj v c) := rfl

@[simp, grind =]
theorem isTotalPerfectCode_iff {G : SimpleGraph V} {C : Set V} :
    G.IsTotalPerfectCode C ↔ ∀ v : V, ∃! c : V, c ∈ C ∧ G.Adj v c := Iff.rfl

/-- Every vertex of `G` has a unique neighbor in a total perfect code `C`. -/
theorem IsTotalPerfectCode.existsUnique_adj {G : SimpleGraph V} {C : Set V}
    (h : G.IsTotalPerfectCode C) (v : V) : ∃! c : V, c ∈ C ∧ G.Adj v c := h v

/-- Every total perfect code of `G` is a total dominating set of `G`. -/
theorem IsTotalPerfectCode.isTotalDominatingSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsTotalPerfectCode C) : IsTotalDominatingSet G C :=
  (isTotalDominatingSet_iff G C).mpr fun v ↦
    let ⟨c, hmem, _⟩ := h.existsUnique_adj v; ⟨c, hmem⟩

/-- Any graph admitting a total perfect code has no isolated vertices. -/
theorem IsTotalPerfectCode.hasNoIsolatedVertices {G : SimpleGraph V} {C : Set V}
    (h : G.IsTotalPerfectCode C) : G.HasNoIsolatedVertices :=
  h.isTotalDominatingSet.hasNoIsolatedVertices

/-- Open-neighborhood membership characterization of `SimpleGraph.IsTotalPerfectCode`: `C` is a
total perfect code of `G` if and only if every vertex `v : V` belongs to the open neighborhood
`G.neighborSet c` of a unique codeword `c ∈ C`. -/
theorem isTotalPerfectCode_iff_existsUnique_neighborSet {G : SimpleGraph V} {C : Set V} :
    G.IsTotalPerfectCode C ↔ ∀ v : V, ∃! c : V, c ∈ C ∧ v ∈ G.neighborSet c := by
  rw [isTotalPerfectCode_iff]
  refine forall_congr' fun v ↦ existsUnique_congr fun c ↦ ?_
  rw [mem_neighborSet, adj_comm]

/-- Every vertex of `G` lies in the open neighborhood of a unique vertex of a total perfect code
`C`. -/
theorem IsTotalPerfectCode.existsUnique_neighborSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsTotalPerfectCode C) (v : V) : ∃! c : V, c ∈ C ∧ v ∈ G.neighborSet c :=
  isTotalPerfectCode_iff_existsUnique_neighborSet.mp h v

/-- Open-neighborhood partition characterization of `SimpleGraph.IsTotalPerfectCode`: `C` is a
total perfect code of `G` if and only if the open neighborhoods `{G.neighborSet c}_{c ∈ C}` are
pairwise disjoint and cover `Set.univ`. -/
theorem isTotalPerfectCode_iff_pairwiseDisjoint_neighborSet {G : SimpleGraph V} {C : Set V} :
    G.IsTotalPerfectCode C ↔
      C.PairwiseDisjoint G.neighborSet ∧ (⋃ c ∈ C, G.neighborSet c) = Set.univ := by
  rw [isTotalPerfectCode_iff_existsUnique_neighborSet]
  refine ⟨fun h ↦ ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_, ?_⟩,
    fun ⟨hdisj, hcov⟩ v ↦ ?_⟩
  · obtain ⟨c, -, hcuniq⟩ := h v
    exact (hcuniq c₁ ⟨hc₁, hv₁⟩).trans (hcuniq c₂ ⟨hc₂, hv₂⟩).symm
  · refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    obtain ⟨c, ⟨hc, hv⟩, -⟩ := h v
    exact Set.mem_biUnion hc hv
  · have hv : v ∈ ⋃ c ∈ C, G.neighborSet c := hcov.symm ▸ Set.mem_univ v
    obtain ⟨c, hc, hvc⟩ := Set.mem_iUnion₂.mp hv
    refine ⟨c, ⟨hc, hvc⟩, fun c' ⟨hc', hvc'⟩ ↦ by_contra fun hne ↦ ?_⟩
    exact Set.disjoint_left.mp (hdisj hc' hc hne) hvc' hvc

/-- Open neighborhoods of distinct vertices in a total perfect code are disjoint. -/
theorem IsTotalPerfectCode.pairwiseDisjoint_neighborSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsTotalPerfectCode C) : C.PairwiseDisjoint G.neighborSet :=
  (isTotalPerfectCode_iff_pairwiseDisjoint_neighborSet.mp h).1

/-- The open neighborhoods of a total perfect code cover the entire vertex type. -/
theorem IsTotalPerfectCode.iUnion_neighborSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsTotalPerfectCode C) : (⋃ c ∈ C, G.neighborSet c) = Set.univ :=
  (isTotalPerfectCode_iff_pairwiseDisjoint_neighborSet.mp h).2

/-- The set open neighborhood `N(C)` of a total perfect code `C` equals `Set.univ`. -/
theorem IsTotalPerfectCode.setNeighborSet_eq_univ {G : SimpleGraph V} {C : Set V}
    (h : G.IsTotalPerfectCode C) : G.setNeighborSet C = Set.univ :=
  (isTotalDominatingSet_iff_setNeighborSet_eq_univ G C).mp h.isTotalDominatingSet

/-- A total perfect code `C` partitions `V` into the sigma type of open neighborhoods `(c : C)`
and `G.neighborSet c.1`. -/
noncomputable def IsTotalPerfectCode.sigmaNeighborSetEquiv {G : SimpleGraph V} {C : Set V}
    (h : G.IsTotalPerfectCode C) : ((c : C) × G.neighborSet c.val) ≃ V where
  toFun p := p.2.val
  invFun v :=
    ⟨⟨(h.existsUnique_neighborSet v).choose,
        (h.existsUnique_neighborSet v).choose_spec.1.1⟩,
      ⟨v, (h.existsUnique_neighborSet v).choose_spec.1.2⟩⟩
  left_inv := by
    rintro ⟨⟨c, hc⟩, ⟨v, hv⟩⟩
    have hEq : (h.existsUnique_neighborSet v).choose = c :=
      ((h.existsUnique_neighborSet v).choose_spec.2 c ⟨hc, hv⟩).symm
    ext
    · exact hEq
    · rfl
  right_inv _ := rfl

@[simp]
theorem IsTotalPerfectCode.sigmaNeighborSetEquiv_apply {G : SimpleGraph V} {C : Set V}
    (h : G.IsTotalPerfectCode C) (p : (c : C) × G.neighborSet c.val) :
    h.sigmaNeighborSetEquiv p = p.2.val := rfl

/-- Graph isomorphisms preserve and reflect total perfect codes under direct images. -/
theorem Iso.isTotalPerfectCode_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {C : Set V} : H.IsTotalPerfectCode (e '' C) ↔ G.IsTotalPerfectCode C := by
  simp only [isTotalPerfectCode_iff]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨_, ⟨⟨c, hc, rfl⟩, hadj⟩, hcuniq⟩ := h (e v)
    refine ⟨c, ⟨hc, e.map_adj_iff.mp hadj⟩, fun c₁ ⟨hc₁, hadj₁⟩ ↦ e.injective ?_⟩
    exact hcuniq (e c₁) ⟨⟨c₁, hc₁, rfl⟩, e.map_adj_iff.mpr hadj₁⟩
  · obtain ⟨c, ⟨hc, hadj⟩, hcuniq⟩ := h (e.symm w)
    refine ⟨e c, ⟨⟨c, hc, rfl⟩, ?_⟩, ?_⟩
    · exact (e.apply_symm_apply w) ▸ e.map_adj_iff.mpr hadj
    · rintro _ ⟨⟨c₁, hc₁, rfl⟩, hadj₁⟩
      have hadj' : G.Adj (e.symm w) c₁ := by
        rw [← e.map_adj_iff, e.apply_symm_apply]
        exact hadj₁
      exact congrArg e (hcuniq c₁ ⟨hc₁, hadj'⟩)

/-- Graph isomorphisms preserve and reflect total perfect codes under preimages. -/
theorem Iso.isTotalPerfectCode_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {D : Set W} : G.IsTotalPerfectCode (e ⁻¹' D) ↔ H.IsTotalPerfectCode D := by
  have hpre : e ⁻¹' D = e.symm '' D := Set.ext fun v ↦
    ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  rw [hpre, e.symm.isTotalPerfectCode_image_iff]

/-- The empty set is a total perfect code of `G` if and only if `V` is empty. Tagged `@[simp high]`
so it fires before `isTotalPerfectCode_iff` expands the predicate. -/
@[simp high]
theorem isTotalPerfectCode_empty_iff {G : SimpleGraph V} : G.IsTotalPerfectCode ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ (isTotalDominatingSet_empty_iff G).mp h.isTotalDominatingSet,
    fun _ ↦ isTotalPerfectCode_iff.mpr fun v ↦ isEmptyElim v⟩

/-- No subset of a nonempty edgeless graph `⊥` is a total perfect code. -/
theorem not_isTotalPerfectCode_bot [Nonempty V] (C : Set V) :
    ¬ (⊥ : SimpleGraph V).IsTotalPerfectCode C := by
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨_, ⟨_, hadj⟩, -⟩ := h.existsUnique_adj v
  exact hadj

/-- On the edgeless graph `⊥`, a subset `C` is a total perfect code if and only if `V` is empty.
Tagged `@[simp high]` so it fires before `isTotalPerfectCode_iff` expands the predicate. -/
@[simp high]
theorem isTotalPerfectCode_bot_iff {C : Set V} :
    (⊥ : SimpleGraph V).IsTotalPerfectCode C ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ not_isTotalPerfectCode_bot C h,
    fun _ ↦ isTotalPerfectCode_iff.mpr fun v ↦ isEmptyElim v⟩

/-- On a two-element vertex type `{u, v}` (`u ≠ v`), the pair `{u, v}` is a total perfect code
of the complete graph `⊤`. (Notice that `{u, v}` fails uniqueness on `⊤` whenever a third vertex
`w ∉ {u, v}` exists, since `w` is adjacent to both `u` and `v`.) -/
theorem isTotalPerfectCode_top_pair {u v : V} (huv : u ≠ v) (hcov : ∀ w : V, w = u ∨ w = v) :
    (⊤ : SimpleGraph V).IsTotalPerfectCode {u, v} := by
  rw [isTotalPerfectCode_iff]
  intro w
  rcases hcov w with rfl | rfl
  · refine ⟨v, ⟨Set.mem_insert_of_mem _ (Set.mem_singleton v), huv⟩, ?_⟩
    rintro c ⟨rfl | hc, hadj⟩
    · exact absurd rfl hadj
    · exact Set.mem_singleton_iff.mp hc
  · refine ⟨u, ⟨Set.mem_insert u _, huv.symm⟩, ?_⟩
    rintro c ⟨rfl | hc, hadj⟩
    · rfl
    · exact absurd (Set.mem_singleton_iff.mp hc).symm hadj

/-- On a nonempty complete graph `⊤`, `C` is a total perfect code if and only if `V` consists of
two distinct vertices `u ≠ v` and `C = {u, v}`. -/
theorem isTotalPerfectCode_top_iff [Nonempty V] {C : Set V} :
    (⊤ : SimpleGraph V).IsTotalPerfectCode C ↔
      ∃ u v : V, u ≠ v ∧ (∀ w : V, w = u ∨ w = v) ∧ C = {u, v} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨u, ⟨huC, -⟩, -⟩ := h.existsUnique_adj v₀
    obtain ⟨v, ⟨hvC, huv⟩, -⟩ := h.existsUnique_adj u
    have hcov : ∀ w : V, w = u ∨ w = v := fun w ↦ by
      by_contra hne
      rw [not_or] at hne
      obtain ⟨c, -, hcuniq⟩ := h.existsUnique_adj w
      exact huv ((hcuniq u ⟨huC, hne.1⟩).trans (hcuniq v ⟨hvC, hne.2⟩).symm)
    refine ⟨u, v, huv, hcov, Set.ext fun x ↦ ⟨fun _ ↦ ?_, fun hx ↦ ?_⟩⟩
    · exact hcov x
    · rcases hx with rfl | rfl
      · exact huC
      · exact hvC
  · rintro ⟨u, v, huv, hcov, rfl⟩
    exact isTotalPerfectCode_top_pair huv hcov

end ArbitraryGraph

/-! ### 2. Parity, Optimality, and Regular Open-Sphere Packing -/

private theorem even_natCard_of_finite_set {V : Type*} {G : SimpleGraph V} {C : Set V}
    [Finite C] (hC : G.IsTotalPerfectCode C) : Even (Nat.card C) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let H : SimpleGraph C := G.induce C
  have hdeg : ∀ x : C, H.degree x = 1 := fun x ↦ by
    rw [H.degree_eq_one_iff_existsUnique_adj]
    obtain ⟨c, ⟨hc, hadj⟩, hcuniq⟩ := hC.existsUnique_adj x.val
    exact ⟨⟨c, hc⟩, hadj, fun y hy ↦ Subtype.ext (hcuniq y.val ⟨y.property, hy⟩)⟩
  have hhs := H.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hhs
  refine ⟨H.edgeFinset.card, ?_⟩
  rw [Nat.card_eq_fintype_card, hhs, two_mul]

/-- Finset-cardinality parity of a total perfect code (via the induced $1$-regular subgraph). -/
theorem IsTotalPerfectCode.even_card {V : Type*} {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsTotalPerfectCode (C : Set V)) : Even C.card := by
  simpa [Nat.card_coe_set_eq, Set.ncard_coe_finset] using even_natCard_of_finite_set hC

section FiniteGraph

variable {V : Type*} [Finite V]

/-- **Parity of total perfect codes**: in any finite graph `G`, every total perfect code `C` has
even cardinality, because the induced subgraph `G.induce C` is $1$-regular. -/
theorem IsTotalPerfectCode.even_natCard {G : SimpleGraph V} {C : Set V}
    (hC : G.IsTotalPerfectCode C) : Even (Nat.card C) :=
  even_natCard_of_finite_set hC

/-- **Minimum total-domination optimality** (subset-cardinality form): in a finite graph `G`, any
total perfect code `C` has cardinality at most that of any total dominating set `D` of `G`. -/
theorem IsTotalPerfectCode.natCard_le_of_isTotalDominatingSet {G : SimpleGraph V} {C D : Set V}
    (hC : G.IsTotalPerfectCode C) (hD : IsTotalDominatingSet G D) : Nat.card C ≤ Nat.card D := by
  have hex : ∀ c : C, ∃ d : D, d.val ∈ G.neighborSet c.val := fun ⟨c, _⟩ ↦ by
    obtain ⟨d, hd, hadj⟩ := (isTotalDominatingSet_iff G D).mp hD c
    exact ⟨⟨d, hd⟩, hadj⟩
  choose f hf using hex
  refine Nat.card_le_card_of_injective f fun c₁ c₂ hEq ↦ Subtype.ext ?_
  by_contra hne
  have hd₁ : (f c₁).val ∈ G.neighborSet c₁.val := hf c₁
  have hd₂ : (f c₁).val ∈ G.neighborSet c₂.val := hEq ▸ hf c₂
  exact Set.disjoint_left.mp (hC.pairwiseDisjoint_neighborSet c₁.property c₂.property hne) hd₁ hd₂

/-- **Regular open-sphere-packing identity**: if `C` is a total perfect code of a finite
`k`-regular graph `G`, then `|C| * k = |V|`. -/
theorem IsTotalPerfectCode.natCard_mul_eq_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] {C : Set V} {k : ℕ} (hC : G.IsTotalPerfectCode C)
    (hreg : G.IsRegularOfDegree k) : Nat.card C * k = Nat.card V := by
  let eFib : ∀ c : C, G.neighborSet c.val ≃ Fin k := fun c ↦
    Finite.equivFinOfCardEq (by
      rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, hreg.degree_eq c.val])
  have eProd : (C × Fin k) ≃ V :=
    (Equiv.sigmaEquivProd C (Fin k)).symm.trans
      ((Equiv.sigmaCongrRight fun c ↦ (eFib c).symm).trans hC.sigmaNeighborSetEquiv)
  simpa [Nat.card_prod, Nat.card_fin] using Nat.card_congr eProd

end FiniteGraph

section FintypeGraph

variable {V : Type*} [Fintype V]

/-- **Minimum total-domination optimality** (`totalDominationNumber` form): in a finite graph `G`,
every total perfect code `C` achieves the total domination number `γ_t(G) = |C|`. -/
theorem IsTotalPerfectCode.totalDominationNumber_eq {G : SimpleGraph V} {C : Set V}
    (hC : G.IsTotalPerfectCode C) : totalDominationNumber G = Nat.card C := by
  classical
  refine le_antisymm ?_ ?_
  · have hdom : IsTotalDominatingSet G ((C.toFinset : Finset V) : Set V) := by
      simpa using hC.isTotalDominatingSet
    simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using
      totalDominationNumber_le_of_isTotalDominatingSet hdom
  · obtain ⟨S, hS, hcard⟩ :=
      exists_isTotalDominatingSet_card_eq_totalDominationNumber hC.hasNoIsolatedVertices
    exact (hC.natCard_le_of_isTotalDominatingSet hS).trans_eq
      (by simpa [Nat.card_eq_fintype_card] using hcard)

/-- Finset-cardinality form of `SimpleGraph.IsTotalPerfectCode.totalDominationNumber_eq`. -/
theorem IsTotalPerfectCode.card_eq_totalDominationNumber {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsTotalPerfectCode (C : Set V)) : C.card = totalDominationNumber G := by
  classical
  simpa [Nat.card_eq_fintype_card] using hC.totalDominationNumber_eq.symm

/-- **Regular open-sphere-packing identity** (`Fintype.card` form): if `C` is a total perfect code
of a finite `k`-regular graph `G`, then `|C| * k = Fintype.card V`. -/
theorem IsTotalPerfectCode.natCard_mul_eq_card_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] {C : Set V} {k : ℕ} (hC : G.IsTotalPerfectCode C)
    (hreg : G.IsRegularOfDegree k) : Nat.card C * k = Fintype.card V := by
  rw [hC.natCard_mul_eq_of_isRegularOfDegree hreg, Nat.card_eq_fintype_card]

/-- On a complete graph of order `2`, `Set.univ` is a total perfect code. -/
theorem isTotalPerfectCode_top_univ (hcard : Fintype.card V = 2) :
    (⊤ : SimpleGraph V).IsTotalPerfectCode Set.univ := by
  classical
  rw [← Finset.card_univ] at hcard
  obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp hcard
  have hcov : ∀ w : V, w = u ∨ w = v := fun w ↦ by
    have hw : w ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ w
    simpa using hw
  have hset : ({u, v} : Set V) = Set.univ := Set.eq_univ_iff_forall.mpr hcov
  simpa [hset] using isTotalPerfectCode_top_pair huv hcov

/-- Finite-cardinality characterization of total perfect codes in a nonempty complete graph `⊤`:
`C` is a total perfect code if and only if `Fintype.card V = 2` and `C = Set.univ`. -/
theorem isTotalPerfectCode_top_iff_card [Nonempty V] {C : Set V} :
    (⊤ : SimpleGraph V).IsTotalPerfectCode C ↔ Fintype.card V = 2 ∧ C = Set.univ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨hcard, hC⟩ ↦ hC ▸ isTotalPerfectCode_top_univ hcard⟩
  obtain ⟨u, v, huv, hcov, rfl⟩ := isTotalPerfectCode_top_iff.mp h
  have huniv : (Finset.univ : Finset V) = {u, v} := by
    ext w
    simpa using hcov w
  refine ⟨?_, Set.eq_univ_iff_forall.mpr hcov⟩
  rw [← Finset.card_univ, huniv, Finset.card_pair huv]

end FintypeGraph

/-! ### 3. Cycle and Complete-Graph Benchmarks -/

section CycleAndTopBenchmarks

/-- Non-degenerate benchmark witness on a graph neither `⊤` nor `⊥`: the adjacent pair `{0, 1}` is
a total perfect code of the `4`-cycle `cycleGraph 4`. -/
theorem isTotalPerfectCode_cycleGraph_four_pair :
    (cycleGraph 4).IsTotalPerfectCode ({0, 1} : Set (Fin 4)) := by
  rw [isTotalPerfectCode_iff]
  have hadj_iff (v c : Fin 4) :
      (c ∈ ({0, 1} : Set (Fin 4)) ∧ (cycleGraph 4).Adj v c) ↔
        (c = 0 ∨ c = 1) ∧ (v - c = 1 ∨ c - v = 1) := by
    simp [cycleGraph_adj]
  simp_rw [ExistsUnique, hadj_iff]
  decide

/-- Any cycle `cycleGraph n` ($n \ge 3$) with $4 \nmid n$ admits no total perfect code, by combining
the $2$-regularity identity $|C| \cdot 2 = n$ with the parity of $|C|$. -/
theorem not_isTotalPerfectCode_cycleGraph_of_not_four_dvd {n : ℕ} (hn : 3 ≤ n) (h4 : ¬ 4 ∣ n)
    (C : Set (Fin n)) : ¬ (cycleGraph n).IsTotalPerfectCode C := by
  intro hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le
  have hmul := hC.natCard_mul_eq_card_of_isRegularOfDegree hreg
  rw [Fintype.card_fin] at hmul
  obtain ⟨k, hk⟩ := hC.even_natCard
  apply h4
  refine ⟨k, ?_⟩
  omega

/-- The `3`-cycle `cycleGraph 3` admits no total perfect code. -/
theorem not_isTotalPerfectCode_cycleGraph_three (C : Set (Fin 3)) :
    ¬ (cycleGraph 3).IsTotalPerfectCode C :=
  not_isTotalPerfectCode_cycleGraph_of_not_four_dvd (by decide) (by decide) C

/-- The `6`-cycle `cycleGraph 6` (`2`-regular of order `6`, with `4 ∤ 6`) admits no total perfect
code, illustrating the `even_natCard` parity obstruction beyond regular sphere packing. -/
theorem not_isTotalPerfectCode_cycleGraph_six (C : Set (Fin 6)) :
    ¬ (cycleGraph 6).IsTotalPerfectCode C :=
  not_isTotalPerfectCode_cycleGraph_of_not_four_dvd (by decide) (by decide) C

/-- A complete graph of odd order admits no total perfect code. -/
theorem not_isTotalPerfectCode_top_odd {V : Type*} [Fintype V] (hodd : Odd (Fintype.card V))
    (C : Set V) : ¬ (⊤ : SimpleGraph V).IsTotalPerfectCode C := by
  classical
  intro hC
  have hmul := hC.natCard_mul_eq_card_of_isRegularOfDegree IsRegularOfDegree.top
  have heven : Even (Fintype.card V) := by
    rw [← hmul]
    exact hC.even_natCard.mul_right (Fintype.card V - 1)
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- Concrete negative witness: `K_3` (`⊤` on `Fin 3`) admits no total perfect code. -/
theorem not_isTotalPerfectCode_top_fin_three (C : Set (Fin 3)) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsTotalPerfectCode C :=
  not_isTotalPerfectCode_top_odd (by decide) C

end CycleAndTopBenchmarks

end SimpleGraph
