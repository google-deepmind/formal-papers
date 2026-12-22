module

public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Hamiltonian Cycle and Path Counts, Unique Hamiltonicity, and Twin Obstructions

This module defines canonical edge-set counts for Hamiltonian cycles and Hamiltonian paths between
prescribed vertices in finite simple graphs, develops their isomorphism and cycle-graph
properties, and proves the twin-swap obstruction for graphs of order at least `5`.

## Main declarations

* `SimpleGraph.hamCycleEdgeSets`, `SimpleGraph.hamCycleCount`, `SimpleGraph.HasHamiltonianCycle`,
  `SimpleGraph.IsUniquelyHamiltonian`: canonical Hamiltonian cycle edge sets, counts, and unique
  Hamiltonicity.
* `SimpleGraph.hamPathEdgeSets`, `SimpleGraph.hamPathCount`,
  `SimpleGraph.Walk.IsPath.eq_of_mem_edges_iff`, `SimpleGraph.hamPathCount_eq_natCard`,
  `SimpleGraph.hamPathCount_le_hamCycleCount`: Hamiltonian path edge sets and injection into
  Hamiltonian cycles when the endpoints are adjacent on at least three vertices.
* `SimpleGraph.isUniquelyHamiltonian_cycleGraph`: every cycle graph $C_n$ ($n \ge 3$) is uniquely
  Hamiltonian.
* `SimpleGraph.HasTwinPair.not_isUniquelyHamiltonian`: a Hamiltonian graph on at least `5`
  vertices with a twin pair has at least two distinct Hamiltonian cycle edge sets.
* `SimpleGraph.isUniquelyHamiltonian_top_fin_three`,
  `SimpleGraph.not_isUniquelyHamiltonian_top_fin_four`: concrete `K_3` and `K_4` witnesses.

## References

* Jorik Jooken, Carol T. Zamfirescu, *Counting Hamiltonian paths between prescribed vertices in
  traceable graphs with a forbidden induced subgraph*, arXiv:2606.02279 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

section CountingDefs

variable {V : Type*}

/-- A simple graph `G` has a Hamiltonian cycle if there exists a vertex `a` and a cycle walk
`c : G.Walk a a` visiting every vertex. Unlike `SimpleGraph.IsHamiltonian`, this excludes the
`1`-vertex convention and forces `3 ≤ Fintype.card V`. -/
def HasHamiltonianCycle (G : SimpleGraph V) : Prop :=
  ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ ∀ v, v ∈ c.support

lemma hasHamiltonianCycle_def (G : SimpleGraph V) :
    G.HasHamiltonianCycle = ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ ∀ v, v ∈ c.support := rfl

@[grind =]
theorem hasHamiltonianCycle_iff [DecidableEq V] (G : SimpleGraph V) :
    G.HasHamiltonianCycle ↔ ∃ (a : V) (c : G.Walk a a), c.IsHamiltonianCycle := by
  simp only [hasHamiltonianCycle_def, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]

theorem HasHamiltonianCycle.three_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.HasHamiltonianCycle) : 3 ≤ Fintype.card V := by
  classical
  obtain ⟨_, c, hc, hsupp⟩ := hG
  have hhc : c.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hc, hsupp⟩
  simpa [hhc.length_eq] using hc.three_le_length

theorem HasHamiltonianCycle.isHamiltonian [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.HasHamiltonianCycle) : G.IsHamiltonian := by
  obtain ⟨_, _, hc, hsupp⟩ := hG
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hc, hsupp⟩).isHamiltonian

theorem hasHamiltonianCycle_iff_isHamiltonian_of_three_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V) :
    G.HasHamiltonianCycle ↔ G.IsHamiltonian := by
  refine ⟨HasHamiltonianCycle.isHamiltonian, fun h ↦ ?_⟩
  obtain ⟨a, c, hc⟩ := h (by omega)
  exact (hasHamiltonianCycle_iff G).mpr ⟨a, c, hc⟩

variable [Fintype V]

/-- The finset of undirected edge sets realized by Hamiltonian cycles of `G`. -/
noncomputable def hamCycleEdgeSets (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  @Finset.filter (Finset (Sym2 V))
    (fun S ↦ ∃ (a : V) (c : G.Walk a a),
      c.IsCycle ∧ (∀ v, v ∈ c.support) ∧ ∀ e, e ∈ S ↔ e ∈ c.edges)
    (Classical.decPred _) (Finset.univ.powerset : Finset (Finset (Sym2 V)))

lemma hamCycleEdgeSets_def (G : SimpleGraph V) :
    G.hamCycleEdgeSets =
      @Finset.filter (Finset (Sym2 V))
        (fun S ↦ ∃ (a : V) (c : G.Walk a a),
          c.IsCycle ∧ (∀ v, v ∈ c.support) ∧ ∀ e, e ∈ S ↔ e ∈ c.edges)
        (Classical.decPred _) (Finset.univ.powerset : Finset (Finset (Sym2 V))) := rfl

@[simp, grind =]
theorem mem_hamCycleEdgeSets_iff {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    S ∈ G.hamCycleEdgeSets ↔
      ∃ (a : V) (c : G.Walk a a),
        c.IsCycle ∧ (∀ v, v ∈ c.support) ∧ ∀ e, e ∈ S ↔ e ∈ c.edges := by
  rw [hamCycleEdgeSets_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
  exact and_iff_right (Finset.subset_univ S)

theorem mem_hamCycleEdgeSets_iff_isHamiltonianCycle [DecidableEq V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} :
    S ∈ G.hamCycleEdgeSets ↔
      ∃ (a : V) (c : G.Walk a a), c.IsHamiltonianCycle ∧ ∀ e, e ∈ S ↔ e ∈ c.edges := by
  simp only [mem_hamCycleEdgeSets_iff, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support,
    and_assoc]

/-- The number of distinct Hamiltonian cycle edge sets of `G`. -/
noncomputable def hamCycleCount (G : SimpleGraph V) : ℕ :=
  G.hamCycleEdgeSets.card

lemma hamCycleCount_def (G : SimpleGraph V) : G.hamCycleCount = G.hamCycleEdgeSets.card := rfl

theorem hasHamiltonianCycle_iff_nonempty (G : SimpleGraph V) :
    G.HasHamiltonianCycle ↔ G.hamCycleEdgeSets.Nonempty := by
  classical
  constructor
  · rintro ⟨a, c, hc, hsupp⟩
    exact ⟨c.edges.toFinset, mem_hamCycleEdgeSets_iff.mpr
      ⟨a, c, hc, hsupp, fun _ ↦ List.mem_toFinset⟩⟩
  · rintro ⟨_, hS⟩
    obtain ⟨a, c, hc, hsupp, _⟩ := mem_hamCycleEdgeSets_iff.mp hS
    exact ⟨a, c, hc, hsupp⟩

theorem hasHamiltonianCycle_iff_one_le_hamCycleCount (G : SimpleGraph V) :
    G.HasHamiltonianCycle ↔ 1 ≤ G.hamCycleCount := by
  rw [hasHamiltonianCycle_iff_nonempty, ← Finset.one_le_card, hamCycleCount_def]

/-- A finite simple graph `G` is **uniquely Hamiltonian** if it possesses exactly one Hamiltonian
cycle edge set. -/
def IsUniquelyHamiltonian (G : SimpleGraph V) : Prop :=
  G.hamCycleEdgeSets.card = 1

lemma isUniquelyHamiltonian_def (G : SimpleGraph V) :
    G.IsUniquelyHamiltonian = (G.hamCycleEdgeSets.card = 1) := rfl

@[grind =]
theorem isUniquelyHamiltonian_iff [DecidableEq V] {G : SimpleGraph V} :
    G.IsUniquelyHamiltonian ↔
      ∃ (a : V) (c : G.Walk a a), c.IsHamiltonianCycle ∧
        ∀ (b : V) (c' : G.Walk b b), c'.IsHamiltonianCycle →
          ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := by
  classical
  rw [isUniquelyHamiltonian_def, Finset.card_eq_one]
  constructor
  · rintro ⟨S, hS⟩
    have hmem : S ∈ G.hamCycleEdgeSets := hS ▸ Finset.mem_singleton_self S
    obtain ⟨a, c, hc, hSc⟩ := mem_hamCycleEdgeSets_iff_isHamiltonianCycle.mp hmem
    refine ⟨a, c, hc, fun b c' hc' e ↦ ?_⟩
    have hmem' : c'.edges.toFinset ∈ G.hamCycleEdgeSets :=
      mem_hamCycleEdgeSets_iff_isHamiltonianCycle.mpr ⟨b, c', hc', fun _ ↦ List.mem_toFinset⟩
    rw [hS, Finset.mem_singleton] at hmem'
    rw [← List.mem_toFinset (a := e), hmem', hSc]
  · rintro ⟨a, c, hc, huniq⟩
    refine ⟨c.edges.toFinset, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_hamCycleEdgeSets_iff_isHamiltonianCycle.mpr ⟨a, c, hc, fun _ ↦ List.mem_toFinset⟩,
        fun S hS ↦ ?_⟩⟩
    obtain ⟨b, c', hc', hSc'⟩ := mem_hamCycleEdgeSets_iff_isHamiltonianCycle.mp hS
    ext e
    rw [List.mem_toFinset, hSc' e]
    exact huniq b c' hc' e

theorem IsUniquelyHamiltonian.hasHamiltonianCycle {G : SimpleGraph V}
    (hG : G.IsUniquelyHamiltonian) : G.HasHamiltonianCycle := by
  classical
  obtain ⟨a, c, hc, _⟩ := isUniquelyHamiltonian_iff.mp hG
  exact (hasHamiltonianCycle_iff G).mpr ⟨a, c, hc⟩

theorem IsUniquelyHamiltonian.three_le_card {G : SimpleGraph V}
    (hG : G.IsUniquelyHamiltonian) : 3 ≤ Fintype.card V :=
  hG.hasHamiltonianCycle.three_le_card

/-- The finset of undirected edge sets realized by Hamiltonian `a`-`b` paths in `G`. -/
noncomputable def hamPathEdgeSets (G : SimpleGraph V) (a b : V) : Finset (Finset (Sym2 V)) :=
  @Finset.filter (Finset (Sym2 V))
    (fun S ↦ ∃ p : G.Walk a b, p.IsPath ∧ (∀ v, v ∈ p.support) ∧ ∀ e, e ∈ S ↔ e ∈ p.edges)
    (Classical.decPred _) (Finset.univ.powerset : Finset (Finset (Sym2 V)))

lemma hamPathEdgeSets_def (G : SimpleGraph V) (a b : V) :
    G.hamPathEdgeSets a b =
      @Finset.filter (Finset (Sym2 V))
        (fun S ↦ ∃ p : G.Walk a b, p.IsPath ∧ (∀ v, v ∈ p.support) ∧ ∀ e, e ∈ S ↔ e ∈ p.edges)
        (Classical.decPred _) (Finset.univ.powerset : Finset (Finset (Sym2 V))) := rfl

@[simp, grind =]
theorem mem_hamPathEdgeSets_iff {G : SimpleGraph V} {a b : V} {S : Finset (Sym2 V)} :
    S ∈ G.hamPathEdgeSets a b ↔
      ∃ p : G.Walk a b, p.IsPath ∧ (∀ v, v ∈ p.support) ∧ ∀ e, e ∈ S ↔ e ∈ p.edges := by
  classical
  rw [hamPathEdgeSets_def, Finset.mem_filter, Finset.mem_powerset]
  exact and_iff_right (Finset.subset_univ S)

theorem mem_hamPathEdgeSets_iff_isHamiltonian [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {S : Finset (Sym2 V)} :
    S ∈ G.hamPathEdgeSets a b ↔
      ∃ p : G.Walk a b, p.IsHamiltonian ∧ ∀ e, e ∈ S ↔ e ∈ p.edges := by
  simp only [mem_hamPathEdgeSets_iff, Walk.isHamiltonian_iff_isPath_and_forall_mem_support,
    and_assoc]

/-- The number of distinct Hamiltonian `a`-`b` paths in `G`. -/
noncomputable def hamPathCount (G : SimpleGraph V) (a b : V) : ℕ :=
  (G.hamPathEdgeSets a b).card

lemma hamPathCount_def (G : SimpleGraph V) (a b : V) :
    G.hamPathCount a b = (G.hamPathEdgeSets a b).card := rfl

end CountingDefs

section PathWalkInj

private lemma notMem_edges_of_notMem_support {V : Type*} {G : SimpleGraph V} {u v w : V}
    {q : G.Walk u v} (hw : w ∉ q.support) {z : V} : s(w, z) ∉ q.edges := fun h ↦
  hw (q.fst_mem_support_of_mem_edges h)

/-- Two simple paths in `G` with the same endpoints `a, b` and the same undirected edge set are
identical walks. -/
theorem Walk.IsPath.eq_of_mem_edges_iff {V : Type*} {G : SimpleGraph V}
    {a b : V} {p₁ p₂ : G.Walk a b} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (heq : ∀ e, e ∈ p₁.edges ↔ e ∈ p₂.edges) : p₁ = p₂ := by
  induction p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | @cons _ w _ _ q₂ =>
      exfalso
      exact hp₂.start_notMem_tail_support (by simp [q₂.end_mem_support])
  | @cons a v₁ b h₁ q₁ ih =>
    cases p₂ with
    | nil =>
      exfalso
      exact hp₁.start_notMem_tail_support (by simp [q₁.end_mem_support])
    | @cons _ v₂ _ h₂ q₂ =>
      have haq₁ : a ∉ q₁.support := fun h ↦ hp₁.start_notMem_tail_support (by simpa using h)
      have haq₂ : a ∉ q₂.support := fun h ↦ hp₂.start_notMem_tail_support (by simpa using h)
      have he_mem : s(a, v₁) ∈ (Walk.cons h₂ q₂).edges :=
        (heq s(a, v₁)).mp (by rw [Walk.edges_cons]; exact List.mem_cons_self)
      rw [Walk.edges_cons, List.mem_cons] at he_mem
      rcases he_mem with hsym | hq₂_mem
      · have hv_eq : v₁ = v₂ := by
          rcases Sym2.eq_iff.mp hsym with ⟨_, hv⟩ | ⟨_, ha₁⟩
          · exact hv
          · exact absurd ha₁.symm h₁.ne
        subst hv_eq
        have heq_q : ∀ e, e ∈ q₁.edges ↔ e ∈ q₂.edges := fun e ↦ by
          by_cases he : e = s(a, v₁)
          · subst he
            simp [notMem_edges_of_notMem_support haq₁, notMem_edges_of_notMem_support haq₂]
          · simpa [Walk.edges_cons, List.mem_cons, he] using heq e
        rw [ih hp₁.of_cons hp₂.of_cons heq_q]
      · exact absurd hq₂_mem (notMem_edges_of_notMem_support haq₂)

/-- `hamPathCount G a b` equals the cardinality of the type of Hamiltonian `a`-`b` walks. -/
theorem hamPathCount_eq_natCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V) :
    G.hamPathCount a b = Nat.card { p : G.Walk a b // p.IsHamiltonian } := by
  classical
  let φ : { p : G.Walk a b // p.IsHamiltonian } → G.hamPathEdgeSets a b :=
    fun p ↦ ⟨p.val.edges.toFinset, mem_hamPathEdgeSets_iff_isHamiltonian.mpr
      ⟨p.val, p.property, fun _ ↦ List.mem_toFinset⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun p q hpq ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
    · have hset : p.val.edges.toFinset = q.val.edges.toFinset := congrArg Subtype.val hpq
      refine Subtype.ext (p.property.isPath.eq_of_mem_edges_iff q.property.isPath fun e ↦ ?_)
      simpa [List.mem_toFinset] using Finset.ext_iff.mp hset e
    · obtain ⟨p, hp, hSp⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS
      refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
      ext e
      simpa [φ, List.mem_toFinset] using (hSp e).symm
  rw [hamPathCount_def, ← Fintype.card_coe (G.hamPathEdgeSets a b), ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm

/-- On at least `3` vertices, no Hamiltonian `a`-`b` path contains the chord `s(a, b)`. -/
theorem Walk.IsHamiltonian.notMem_edges_endpoints {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V) {a b : V} {p : G.Walk a b}
    (hp : p.IsHamiltonian) : s(a, b) ∉ p.edges := by
  intro hmem
  obtain ⟨k, hk_lt, hk⟩ := List.mem_iff_getElem.mp hmem
  have hlen : p.edges.length = Fintype.card V - 1 := by
    rw [Walk.length_edges]; exact hp.length_eq
  have hdart : p.edges[k] = s(p.getVert k, p.getVert (k + 1)) := Walk.getElem_edges hk_lt
  have hpair : s(p.getVert k, p.getVert (k + 1)) = s(a, b) := hdart.symm.trans hk
  have hk_le : k ≤ p.length := by rw [hp.length_eq]; omega
  have hkp1_le : k + 1 ≤ p.length := by rw [hp.length_eq]; omega
  rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have h0 := (hp.isPath.getVert_eq_start_iff hk_le).mp ha
    have h1 := (hp.isPath.getVert_eq_end_iff hkp1_le).mp hb
    rw [hp.length_eq] at h1
    omega
  · have h0 := (hp.isPath.getVert_eq_start_iff hkp1_le).mp ha
    omega

/-- Closing a Hamiltonian `a`-`b` path with an edge `G.Adj b a` yields a Hamiltonian cycle on
`3 ≤ Fintype.card V` vertices. -/
theorem Walk.IsHamiltonian.cons_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V) {a b : V} {p : G.Walk a b}
    (hp : p.IsHamiltonian) (hba : G.Adj b a) :
    (Walk.cons hba p).IsHamiltonianCycle := by
  have hnotmem : s(b, a) ∉ p.edges := by
    rw [Sym2.eq_swap]; exact hp.notMem_edges_endpoints hn
  have hcyc : (Walk.cons hba p).IsCycle :=
    (Walk.cons_isCycle_iff p hba).mpr ⟨hp.isPath, hnotmem⟩
  exact Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨hcyc, by rw [Walk.length_cons, hp.length_eq]; omega⟩

/-- On at least `3` vertices, if `G.Adj a b`, then every Hamiltonian `a`-`b` path extends uniquely
by `s(a, b)` to a Hamiltonian cycle edge set, so `G.hamPathCount a b ≤ G.hamCycleCount`. -/
theorem hamPathCount_le_hamCycleCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V) {a b : V} (hab : G.Adj a b) :
    G.hamPathCount a b ≤ G.hamCycleCount := by
  classical
  rw [hamPathCount_def, hamCycleCount_def]
  refine Finset.card_le_card_of_injOn (insert s(a, b)) ?_ ?_
  · intro S hS
    obtain ⟨p, hp, hSp⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS
    have hc := hp.cons_of_adj hn hab.symm
    refine mem_hamCycleEdgeSets_iff_isHamiltonianCycle.mpr
      ⟨b, Walk.cons hab.symm p, hc, fun e ↦ ?_⟩
    rw [Finset.mem_insert, Walk.edges_cons, List.mem_cons, Sym2.eq_swap, hSp e]
  · intro S₁ hS₁ S₂ hS₂ hEq
    obtain ⟨p₁, hp₁, hSp₁⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS₁
    obtain ⟨p₂, hp₂, hSp₂⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS₂
    have hn₁ : s(a, b) ∉ S₁ := (hSp₁ s(a, b)).not.mpr (hp₁.notMem_edges_endpoints hn)
    have hn₂ : s(a, b) ∉ S₂ := (hSp₂ s(a, b)).not.mpr (hp₂.notMem_edges_endpoints hn)
    ext e
    by_cases he : e = s(a, b)
    · subst he; simp [hn₁, hn₂]
    · have := Finset.ext_iff.mp hEq e
      simpa [Finset.mem_insert, he] using this

/-- Switching endpoints of a Hamiltonian `a`-`b` path preserves `hamPathCount`. -/
theorem hamPathCount_comm {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a b : V) : G.hamPathCount a b = G.hamPathCount b a := by
  have heq : G.hamPathEdgeSets a b = G.hamPathEdgeSets b a := by
    ext S
    simp only [mem_hamPathEdgeSets_iff]
    constructor
    · rintro ⟨p, hp, hsupp, hSp⟩
      exact ⟨p.reverse, hp.reverse, fun v ↦ by simpa using hsupp v,
        fun e ↦ by simpa [Walk.edges_reverse] using hSp e⟩
    · rintro ⟨p, hp, hsupp, hSp⟩
      exact ⟨p.reverse, hp.reverse, fun v ↦ by simpa using hsupp v,
        fun e ↦ by simpa [Walk.edges_reverse] using hSp e⟩
  rw [hamPathCount_def, hamPathCount_def, heq]

/-- Two vertices `a, b` with an edge along a Hamiltonian cycle have `1 ≤ G.hamPathCount a b`. -/
theorem one_le_hamPathCount_of_mem_edges_isHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} {c : G.Walk r r} (hc : c.IsHamiltonianCycle)
    {a b : V} (he : s(a, b) ∈ c.edges) : 1 ≤ G.hamPathCount a b := by
  classical
  have ha_mem : a ∈ c.support := hc.mem_support a
  let c' := c.rotate a ha_mem
  have hc' : c'.IsHamiltonianCycle := hc.rotate ha_mem
  have he' : s(a, b) ∈ c'.edges := (c.rotate_edges a ha_mem).mem_iff.mpr he
  rcases hc'.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he' with
    hsnd | hpen
  · let p : G.Walk a b := c'.tail.reverse.copy rfl hsnd.symm
    have hp : p.IsHamiltonian := (hc'.isHamiltonian_tail.reverse).copy rfl hsnd.symm
    rw [hamPathCount_def, Finset.one_le_card]
    exact ⟨p.edges.toFinset, mem_hamPathEdgeSets_iff_isHamiltonian.mpr
      ⟨p, hp, fun _ ↦ List.mem_toFinset⟩⟩
  · let p : G.Walk a b := c'.dropLast.copy rfl hpen.symm
    have hp : p.IsHamiltonian := hc'.isHamiltonian_dropLast.copy rfl hpen.symm
    rw [hamPathCount_def, Finset.one_le_card]
    exact ⟨p.edges.toFinset, mem_hamPathEdgeSets_iff_isHamiltonian.mpr
      ⟨p, hp, fun _ ↦ List.mem_toFinset⟩⟩

end PathWalkInj

section IsoTransfer

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Isomorphisms map Hamiltonian cycle edge sets bijectively. -/
theorem Iso.hamCycleEdgeSets_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.hamCycleEdgeSets = G.hamCycleEdgeSets.map
      ⟨Finset.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩,
        Finset.map_injective _⟩ := by
  classical
  ext T
  simp only [mem_hamCycleEdgeSets_iff_isHamiltonianCycle, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨b, c, hc, hTc⟩
    let c₀ : G.Walk (e.symm b) (e.symm b) := c.map e.symm.toHom
    have hc₀ : c₀.IsHamiltonianCycle := hc.map e.symm.bijective
    refine ⟨c₀.edges.toFinset, ⟨e.symm b, c₀, hc₀, fun _ ↦ List.mem_toFinset⟩, ?_⟩
    ext x
    simp only [Finset.mem_map, List.mem_toFinset, Function.Embedding.coeFn_mk,
      c₀, Walk.edges_map, List.mem_map]
    rw [hTc x]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      have hcomp : Sym2.map (⇑e) (Sym2.map (⇑e.symm.toHom) z) = z := by
        induction z using Sym2.ind with | _ u v => simp
      rwa [hcomp]
    · intro hx
      refine ⟨Sym2.map (⇑e.symm.toHom) x, ⟨x, hx, rfl⟩, ?_⟩
      induction x using Sym2.ind with | _ u v => simp
  · rintro ⟨S, ⟨a, c, hc, hSc⟩, rfl⟩
    refine ⟨e a, c.map e.toHom, hc.map e.bijective, fun x ↦ ?_⟩
    simp only [Finset.mem_map, Walk.edges_map, List.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hyS, rfl⟩
      exact ⟨y, (hSc y).mp hyS, rfl⟩
    · rintro ⟨y, hyc, rfl⟩
      exact ⟨y, (hSc y).mpr hyc, rfl⟩

/-- Graph isomorphisms preserve `hamCycleCount`. -/
theorem Iso.hamCycleCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.hamCycleCount = H.hamCycleCount := by
  rw [hamCycleCount_def, hamCycleCount_def, e.hamCycleEdgeSets_map, Finset.card_map]

/-- Graph isomorphisms preserve `IsUniquelyHamiltonian`. -/
theorem Iso.isUniquelyHamiltonian_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsUniquelyHamiltonian ↔ H.IsUniquelyHamiltonian := by
  rw [isUniquelyHamiltonian_def, isUniquelyHamiltonian_def, ← hamCycleCount_def,
    ← hamCycleCount_def, e.hamCycleCount_eq]

/-- Isomorphisms map Hamiltonian `a`-`b` path edge sets bijectively. -/
theorem Iso.hamPathEdgeSets_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (a b : V) :
    H.hamPathEdgeSets (e a) (e b) = (G.hamPathEdgeSets a b).map
      ⟨Finset.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩,
        Finset.map_injective _⟩ := by
  classical
  ext T
  simp only [mem_hamPathEdgeSets_iff_isHamiltonian, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨p, hp, hTp⟩
    let p₀ : G.Walk a b := (p.map e.symm.toHom).copy (e.symm_apply_apply a) (e.symm_apply_apply b)
    have hp₀ : p₀.IsHamiltonian := (hp.map e.symm.bijective).copy _ _
    refine ⟨p₀.edges.toFinset, ⟨p₀, hp₀, fun _ ↦ List.mem_toFinset⟩, ?_⟩
    ext x
    simp only [Finset.mem_map, List.mem_toFinset, Function.Embedding.coeFn_mk,
      p₀, Walk.edges_copy, Walk.edges_map, List.mem_map]
    rw [hTp x]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      have hcomp : Sym2.map (⇑e) (Sym2.map (⇑e.symm.toHom) z) = z := by
        induction z using Sym2.ind with | _ u v => simp
      rwa [hcomp]
    · intro hx
      refine ⟨Sym2.map (⇑e.symm.toHom) x, ⟨x, hx, rfl⟩, ?_⟩
      induction x using Sym2.ind with | _ u v => simp
  · rintro ⟨S, ⟨p, hp, hSp⟩, rfl⟩
    refine ⟨p.map e.toHom, hp.map e.bijective, fun x ↦ ?_⟩
    simp only [Finset.mem_map, Walk.edges_map, List.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hyS, rfl⟩
      exact ⟨y, (hSp y).mp hyS, rfl⟩
    · rintro ⟨y, hyp, rfl⟩
      exact ⟨y, (hSp y).mpr hyp, rfl⟩

/-- Graph isomorphisms preserve `hamPathCount`. -/
theorem Iso.hamPathCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (a b : V) :
    G.hamPathCount a b = H.hamPathCount (e a) (e b) := by
  rw [hamPathCount_def, hamPathCount_def, e.hamPathEdgeSets_map, Finset.card_map]

end IsoTransfer

section CyclesAndTwinObstruction

/-- For every `n ≥ 3`, the cycle graph `cycleGraph n` is uniquely Hamiltonian. -/
theorem isUniquelyHamiltonian_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsUniquelyHamiltonian := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hcyc : (cycleGraph.cycle m).IsHamiltonianCycle := Walk.IsHamiltonianCycle.cycleGraph_cycle m
  refine isUniquelyHamiltonian_iff.mpr ⟨0, cycleGraph.cycle m, hcyc, fun b c' hc' e ↦ ?_⟩
  have hedge_card : (cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
    have hhand := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 := fun v ↦
      cycleGraph_degree_three_le
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
    omega
  have hc_sub : c'.edges.toFinset ⊆ (cycleGraph (m + 3)).edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c'.edges_subset_edgeSet he)
  have hc₀_sub : (cycleGraph.cycle m).edges.toFinset ⊆ (cycleGraph (m + 3)).edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    exact mem_edgeFinset.mpr ((cycleGraph.cycle m).edges_subset_edgeSet he)
  have hc_card : c'.edges.toFinset.card = m + 3 := by
    rw [List.toFinset_card_of_nodup hc'.isCycle.edges_nodup, Walk.length_edges, hc'.length_eq,
      Fintype.card_fin]
  have hc₀_card : (cycleGraph.cycle m).edges.toFinset.card = m + 3 := by
    rw [List.toFinset_card_of_nodup hcyc.isCycle.edges_nodup, Walk.length_edges, hcyc.length_eq,
      Fintype.card_fin]
  have heq1 := Finset.eq_of_subset_of_card_le hc_sub (by omega)
  have heq2 := Finset.eq_of_subset_of_card_le hc₀_sub (by omega)
  rw [← List.mem_toFinset (a := e), ← List.mem_toFinset (a := e), heq1, heq2]

/-- Swapping a pair of twin vertices `u, v` gives an automorphism of `G`. -/
def AreTwins.swapIso {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : G.AreTwins u v) : G ≃g G where
  toEquiv := Equiv.swap u v
  map_rel_iff' {x y} := by
    change G.Adj (Equiv.swap u v x) (Equiv.swap u v y) ↔ G.Adj x y
    by_cases hxu : x = u
    · rw [hxu, Equiv.swap_apply_left]
      by_cases hyu : y = u
      · rw [hyu, Equiv.swap_apply_left]; simp
      · by_cases hyv : y = v
        · rw [hyv, Equiv.swap_apply_right, G.adj_comm]
        · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact (huv.adj_iff hyu hyv).symm
    · by_cases hxv : x = v
      · rw [hxv, Equiv.swap_apply_right]
        by_cases hyu : y = u
        · rw [hyu, Equiv.swap_apply_left, G.adj_comm]
        · by_cases hyv : y = v
          · rw [hyv, Equiv.swap_apply_right]; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact huv.adj_iff hyu hyv
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
        by_cases hyu : y = u
        · rw [hyu, Equiv.swap_apply_left, G.adj_comm x v, G.adj_comm x u]
          exact (huv.adj_iff hxu hxv).symm
        · by_cases hyv : y = v
          · rw [hyv, Equiv.swap_apply_right, G.adj_comm x u, G.adj_comm x v]
            exact huv.adj_iff hxu hxv
          · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]

@[simp]
theorem AreTwins.swapIso_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : G.AreTwins u v) (x : V) : huv.swapIso x = Equiv.swap u v x := rfl

private lemma cycle_adj_only_step {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (he : s(c.getVert i, c.getVert j) ∈ c.edges) :
    (i + 1) % c.length = j ∨ (j + 1) % c.length = i := by
  obtain ⟨k, hk_lt, hk⟩ := List.mem_iff_getElem.mp he
  have hlen : c.edges.length = c.length := Walk.length_edges c
  have hdart : c.edges[k] = s(c.getVert k, c.getVert (k + 1)) := Walk.getElem_edges hk_lt
  have hpair : s(c.getVert k, c.getVert (k + 1)) = s(c.getVert i, c.getVert j) :=
    hdart.symm.trans hk
  have hinj : ∀ a b, a < c.length → b < c.length → c.getVert a = c.getVert b → a = b :=
    fun a b ha hb hab ↦ hc.getVert_injOn' (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr hb) hab
  have hkp1 : (k + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
  have hvert_kp1 : c.getVert (k + 1) = c.getVert ((k + 1) % c.length) := by
    by_cases hlast : k + 1 = c.length
    · rw [hlast, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hvert_kp1] at hpair
  rcases Sym2.eq_iff.mp hpair with ⟨hk_i, hk_j⟩ | ⟨hk_j, hk_i⟩
  · have hki := hinj k i (by omega) hi hk_i
    have hkj := hinj ((k + 1) % c.length) j hkp1 hj hk_j
    left; rw [← hki, hkj]
  · have hkj := hinj k j (by omega) hj hk_j
    have hki := hinj ((k + 1) % c.length) i hkp1 hi hk_i
    right; rw [← hkj, hki]

/-- A Hamiltonian graph on at least `5` vertices containing a pair of twins has at least two
distinct Hamiltonian cycles and is therefore not uniquely Hamiltonian. -/
theorem HasTwinPair.not_isUniquelyHamiltonian {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 5 ≤ Fintype.card V) (hH : G.HasHamiltonianCycle)
    (hT : G.HasTwinPair) : ¬ G.IsUniquelyHamiltonian := by
  classical
  intro hU
  obtain ⟨u, v, huv⟩ := hT
  obtain ⟨r, c₀, hc₀⟩ := (hasHamiltonianCycle_iff G).mp hH
  let c := c₀.rotate u (hc₀.mem_support u)
  have hc : c.IsHamiltonianCycle := hc₀.rotate (hc₀.mem_support u)
  let φ := huv.swapIso
  have hφu : φ u = v := by simp [φ]
  let c' : G.Walk v v := (c.map φ.toHom).copy hφu hφu
  have hc' : c'.IsHamiltonianCycle := (hc.map φ.bijective).copy hφu
  obtain ⟨_, _, _, huniq⟩ := isUniquelyHamiltonian_iff.mp hU
  have heq : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e ↦
    (huniq v c' hc' e).trans (huniq u c hc e).symm
  have hlen : c.length = Fintype.card V := hc.length_eq
  have hx1_edge : s(u, c.getVert 1) ∈ c.edges := by
    have hlt0 : 0 < c.edges.length := by rw [Walk.length_edges]; omega
    have h01 : s(u, c.getVert 1) = c.edges[0] := by
      rw [Walk.getElem_edges hlt0, Walk.getVert_zero]
    exact h01 ▸ List.getElem_mem hlt0
  have hx2_edge : s(u, c.getVert (c.length - 1)) ∈ c.edges := by
    have hltm : c.length - 1 < c.edges.length := by rw [Walk.length_edges]; omega
    have hm0 : s(u, c.getVert (c.length - 1)) = c.edges[c.length - 1] := by
      rw [Walk.getElem_edges hltm, Sym2.eq_swap,
        show c.length - 1 + 1 = c.length by omega, Walk.getVert_length]
    exact hm0 ▸ List.getElem_mem hltm
  have hmap_in_c : ∀ w, s(u, w) ∈ c.edges → s(v, φ w) ∈ c.edges := fun w hw ↦ by
    have h1 : s(v, φ w) ∈ c'.edges := by
      dsimp only [c']
      rw [Walk.edges_copy, Walk.edges_map, List.mem_map]
      exact ⟨s(u, w), hw, by simp [φ]⟩
    exact (heq s(v, φ w)).mp h1
  have hv1 := hmap_in_c _ hx1_edge
  have hv2 := hmap_in_c _ hx2_edge
  obtain ⟨k, hk, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hc.mem_support v)
  have hk_lt : k < c.length :=
    lt_of_le_of_ne hk_le fun h ↦ huv.ne (hk.symm.trans (h ▸ c.getVert_length)).symm
  have hk_ne0 : k ≠ 0 := by
    rintro rfl
    rw [Walk.getVert_zero] at hk
    exact huv.ne hk
  have hinj := hc.isCycle.getVert_injOn'
  have h1_lt : 1 < c.length := by omega
  have hm1_lt : c.length - 1 < c.length := by omega
  have hne_0_m1 : c.getVert (c.length - 1) ≠ u := fun heq0 ↦ by
    have := hinj (Set.mem_Iio.mpr hm1_lt) (Set.mem_Iio.mpr (by omega))
      (heq0.trans (Walk.getVert_zero c).symm)
    omega
  have hne_0_1 : c.getVert 1 ≠ u := fun heq0 ↦ by
    have := hinj (Set.mem_Iio.mpr h1_lt) (Set.mem_Iio.mpr (by omega))
      (heq0.trans (Walk.getVert_zero c).symm)
    omega
  by_cases hk1 : k = 1
  · have hv_eq : c.getVert 1 = v := hk1 ▸ hk
    have hφx2 : φ (c.getVert (c.length - 1)) = c.getVert (c.length - 1) := by
      simp only [φ, AreTwins.swapIso_apply]
      refine Equiv.swap_apply_of_ne_of_ne hne_0_m1 fun heqv ↦ ?_
      have := hinj (Set.mem_Iio.mpr hm1_lt) (Set.mem_Iio.mpr h1_lt) (heqv.trans hv_eq.symm)
      omega
    rw [hφx2, ← hk] at hv2
    rcases cycle_adj_only_step hc.isCycle hk_lt hm1_lt hv2 with h | h
    · rw [hk1, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [show c.length - 1 + 1 = c.length by omega, Nat.mod_self] at h; omega
  · by_cases hkm1 : k = c.length - 1
    · have hv_eq : c.getVert (c.length - 1) = v := hkm1 ▸ hk
      have hφx1 : φ (c.getVert 1) = c.getVert 1 := by
        simp only [φ, AreTwins.swapIso_apply]
        refine Equiv.swap_apply_of_ne_of_ne hne_0_1 fun heqv ↦ ?_
        have := hinj (Set.mem_Iio.mpr h1_lt) (Set.mem_Iio.mpr hm1_lt) (heqv.trans hv_eq.symm)
        omega
      rw [hφx1, ← hk] at hv1
      rcases cycle_adj_only_step hc.isCycle hk_lt h1_lt hv1 with h | h
      · rw [hkm1, show c.length - 1 + 1 = c.length by omega, Nat.mod_self] at h; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · have hφx1 : φ (c.getVert 1) = c.getVert 1 := by
        simp only [φ, AreTwins.swapIso_apply]
        refine Equiv.swap_apply_of_ne_of_ne hne_0_1 fun heqv ↦ ?_
        have := hinj (Set.mem_Iio.mpr h1_lt) (Set.mem_Iio.mpr hk_lt) (heqv.trans hk.symm)
        omega
      have hφx2 : φ (c.getVert (c.length - 1)) = c.getVert (c.length - 1) := by
        simp only [φ, AreTwins.swapIso_apply]
        refine Equiv.swap_apply_of_ne_of_ne hne_0_m1 fun heqv ↦ ?_
        have := hinj (Set.mem_Iio.mpr hm1_lt) (Set.mem_Iio.mpr hk_lt) (heqv.trans hk.symm)
        omega
      rw [hφx1, ← hk] at hv1
      rw [hφx2, ← hk] at hv2
      have hk1' := cycle_adj_only_step hc.isCycle hk_lt h1_lt hv1
      have hk2' := cycle_adj_only_step hc.isCycle hk_lt hm1_lt hv2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hk1'
      rw [Nat.mod_eq_of_lt (by omega), show c.length - 1 + 1 = c.length by omega,
        Nat.mod_self] at hk2'
      omega

/-- Positive witness: `K₃ = ⊤ : SimpleGraph (Fin 3)` is uniquely Hamiltonian. -/
theorem isUniquelyHamiltonian_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsUniquelyHamiltonian := by
  have heq : (cycleGraph 3) = (⊤ : SimpleGraph (Fin 3)) := by ext a b; revert a b; decide
  exact heq ▸ isUniquelyHamiltonian_cycleGraph (by decide)

/-- Negative witness: `K₄ = ⊤ : SimpleGraph (Fin 4)` is Hamiltonian but not uniquely
Hamiltonian. -/
theorem not_isUniquelyHamiltonian_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).HasHamiltonianCycle ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsUniquelyHamiltonian := by
  let f₁ : cycleGraph 4 →g (⊤ : SimpleGraph (Fin 4)) := Hom.ofLE (by simp)
  let c₁ : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 := (cycleGraph.cycle 1).map f₁
  have hc₁ : c₁.IsHamiltonianCycle :=
    (Walk.IsHamiltonianCycle.cycleGraph_cycle 1).map (f := f₁) bijective_id
  refine ⟨(hasHamiltonianCycle_iff _).mpr ⟨0, c₁, hc₁⟩, fun hU ↦ ?_⟩
  obtain ⟨_, _, _, huniq⟩ := isUniquelyHamiltonian_iff.mp hU
  let σ : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)) :=
    { toEquiv := Equiv.swap (1 : Fin 4) 2, map_rel_iff' := by simp }
  have hσ0 : σ 0 = 0 := by
    change Equiv.swap (1 : Fin 4) 2 0 = 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hσ1 : σ 1 = 2 := by
    change Equiv.swap (1 : Fin 4) 2 1 = 2
    rw [Equiv.swap_apply_left]
  let c₂ : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 := (c₁.map σ.toHom).copy hσ0 hσ0
  have hc₂ : c₂.IsHamiltonianCycle := (hc₁.map σ.bijective).copy hσ0
  have heq : ∀ e, e ∈ c₂.edges ↔ e ∈ c₁.edges := fun e ↦
    (huniq 0 c₂ hc₂ e).trans (huniq 0 c₁ hc₁ e).symm
  have hs02 : s((0 : Fin 4), 2) ∈ c₂.edges := by
    dsimp only [c₂]
    rw [Walk.edges_copy, Walk.edges_map, List.mem_map]
    refine ⟨s(0, 1), ?_, ?_⟩
    · dsimp only [c₁]
      rw [Walk.edges_map, List.mem_map]
      refine ⟨s(0, 1), ?_, by simp [f₁]⟩
      have hlt3 : 3 < (cycleGraph.cycle 1).edges.length := by
        rw [Walk.length_edges, cycleGraph.length_cycle]
        decide
      have h3 : (cycleGraph.cycle 1).edges[3] = s((0 : Fin 4), 1) := by
        rw [Walk.getElem_edges hlt3, cycleGraph.getVert_cycle (by decide),
          cycleGraph.getVert_cycle (by decide)]
        decide
      exact h3 ▸ List.getElem_mem hlt3
    · change s(σ 0, σ 1) = s(0, 2)
      rw [hσ0, hσ1]
  have hs02' : s((0 : Fin 4), 2) ∈ c₁.edges := (heq s(0, 2)).mp hs02
  have hs02'' : s((0 : Fin 4), 2) ∈ (cycleGraph.cycle 1).edges := by
    simpa [c₁, f₁, Walk.edges_map] using hs02'
  exact absurd ((cycleGraph.cycle 1).edges_subset_edgeSet hs02'') (by decide)

end CyclesAndTwinObstruction

end SimpleGraph
