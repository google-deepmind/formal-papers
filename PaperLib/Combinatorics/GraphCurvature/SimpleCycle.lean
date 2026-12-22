module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Sym2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unoriented Simple Cycles, Edge Ordering, Alignment, and Cycle Count Matrices

This module develops foundational Layer 3 infrastructure on `SimpleGraph V` for unoriented simple
cycles, alphabetical edge ordering on `Sym2 V`, signed walk and cycle 1-chains, cycle-edge
alignment, and the cycle-alignment count matrix $\Gamma_{\mathcal{C}}(e, e')$.

## Main declarations
- `SimpleGraph.IsSimpleCycleEdgeSet`, `SimpleGraph.SimpleCycle`, `SimpleGraph.SimpleCycle.ofWalk`,
  `SimpleGraph.SimpleCycle.ofWalk_eq_ofWalk_iff`,
  `SimpleGraph.SimpleCycle.card_edges_incident_of_mem`: canonical representation of unoriented
  simple cycles by their edge sets, dihedral invariance and uniqueness up to rotation and
  reversal, and the 2-regularity of incident cycle edges at each vertex on the cycle.
- `SimpleGraph.allSimpleCycles`, `SimpleGraph.cyclesOfLengthLe`,
  `SimpleGraph.IsAcyclic.allSimpleCycles_eq_empty`: finite collections of unoriented simple cycles
  and length-bounded subcollections.
- `SimpleGraph.edgeLexLt`, `SimpleGraph.edgeLexLinearOrder`: lexicographic ("alphabetical") edge
  order on `Sym2 V` induced by a linear order on $V$.
- `SimpleGraph.vertexIncidenceSign`, `SimpleGraph.dartOrderSign`, `SimpleGraph.walkSignedChain`,
  `SimpleGraph.cycleSignedBoundary`, `SimpleGraph.sum_cycleSignedBoundary_incident_eq_zero`,
  `SimpleGraph.AreAlignedInCycle`, `SimpleGraph.areAlignedInCycle_ofWalk_iff`: signed cellular
  1-chains of walks and simple cycles, the cellular boundary identity $\partial_1(\partial_2 \gamma)
  = 0$, and orientation-invariant alignment of two edges in a cycle.
- `SimpleGraph.cycleCountMatrix`, `SimpleGraph.cycleCountMatrix_add_symm_of_ne`,
  `SimpleGraph.abs_cycleCountMatrix_sub_eq_abs_sum`: the cycle-alignment count matrix
  $\Gamma_{\mathcal{C}}(e, e')$ and its symmetric sum and skew-difference identities.

## References

* Reza Jafarpour-Golzari, *Graphs whose all maximal induced forests are of the same order*,
  arXiv:2105.14339 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Unoriented Simple Cycles -/

section UnorientedSimpleCycles

variable {V : Type*}

/-- Characteristic predicate asserting that a finite edge set $s \subseteq \mathrm{Sym2}(V)$ is the
unordered edge set of a simple cycle in $G$. -/
def IsSimpleCycleEdgeSet (G : SimpleGraph V) (s : Finset (Sym2 V)) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ e : Sym2 V, e ∈ s ↔ e ∈ c.edges

@[simp, grind =]
lemma isSimpleCycleEdgeSet_iff (G : SimpleGraph V) (s : Finset (Sym2 V)) :
    G.IsSimpleCycleEdgeSet s ↔
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ e : Sym2 V, e ∈ s ↔ e ∈ c.edges := Iff.rfl

lemma isSimpleCycleEdgeSet_iff_exists_toFinset [DecidableEq V] (G : SimpleGraph V)
    (s : Finset (Sym2 V)) :
    G.IsSimpleCycleEdgeSet s ↔
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.edges.toFinset = s := by
  refine ⟨fun ⟨u, c, hc, hm⟩ ↦ ⟨u, c, hc, by ext e; simp [hm e]⟩,
    fun ⟨u, c, hc, heq⟩ ↦ ⟨u, c, hc, fun e ↦ by rw [← heq, List.mem_toFinset]⟩⟩

/-- An unoriented simple cycle of a simple graph $G$, represented canonically by its unordered
edge set $s : \mathrm{Finset}(\mathrm{Sym2}\, V)$ satisfying `SimpleGraph.IsSimpleCycleEdgeSet`. -/
def SimpleCycle (G : SimpleGraph V) : Type _ :=
  {s : Finset (Sym2 V) // G.IsSimpleCycleEdgeSet s}

lemma simpleCycle_def (G : SimpleGraph V) :
    SimpleCycle G = {s : Finset (Sym2 V) // G.IsSimpleCycleEdgeSet s} := rfl

namespace SimpleCycle

variable {G : SimpleGraph V}

/-- Finite set of edges forming an unoriented simple cycle $\gamma$. -/
def edges (γ : SimpleCycle G) : Finset (Sym2 V) := γ.val

lemma edges_def (γ : SimpleCycle G) : γ.edges = γ.val := rfl

@[simp, defeq, grind =]
lemma edges_mk (s : Finset (Sym2 V)) (hs : G.IsSimpleCycleEdgeSet s) :
    edges (⟨s, hs⟩ : SimpleCycle G) = s := rfl

@[ext]
lemma ext {γ₁ γ₂ : SimpleCycle G} (h : γ₁.edges = γ₂.edges) : γ₁ = γ₂ := Subtype.ext h

/-- Length (number of edges) of an unoriented simple cycle $\gamma$. -/
def length (γ : SimpleCycle G) : ℕ := γ.edges.card

lemma length_def (γ : SimpleCycle G) : γ.length = γ.edges.card := rfl

@[simp, defeq, grind =]
lemma length_mk (s : Finset (Sym2 V)) (hs : G.IsSimpleCycleEdgeSet s) :
    length (⟨s, hs⟩ : SimpleCycle G) = s.card := rfl

lemma isSimpleCycleEdgeSet (γ : SimpleCycle G) : G.IsSimpleCycleEdgeSet γ.edges := γ.property

/-- Construct an unoriented `SimpleCycle G` from a closed cycle walk `c : G.Walk u u`. -/
def ofWalk {u : V} (c : G.Walk u u) (hc : c.IsCycle) : SimpleCycle G :=
  ⟨⟨↑c.edges, Multiset.coe_nodup.mpr hc.isTrail.edges_nodup⟩, u, c, hc, fun _ ↦ Iff.rfl⟩

lemma ofWalk_def {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    ofWalk c hc =
      ⟨⟨↑c.edges, Multiset.coe_nodup.mpr hc.isTrail.edges_nodup⟩, u, c, hc, fun _ ↦ Iff.rfl⟩ := rfl

lemma edges_ofWalk {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    (ofWalk c hc).edges = ⟨↑c.edges, Multiset.coe_nodup.mpr hc.isTrail.edges_nodup⟩ := rfl

@[simp, grind =]
lemma mem_edges_ofWalk_iff {u : V} (c : G.Walk u u) (hc : c.IsCycle) (e : Sym2 V) :
    e ∈ (ofWalk c hc).edges ↔ e ∈ c.edges := Iff.rfl

lemma edges_ofWalk_eq_toFinset [DecidableEq V] {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    (ofWalk c hc).edges = c.edges.toFinset := by
  ext e; simp only [mem_edges_ofWalk_iff, List.mem_toFinset]

@[simp, grind =]
lemma length_ofWalk {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    (ofWalk c hc).length = c.length := by
  rw [length_def, edges_ofWalk, Finset.card_mk, Multiset.coe_card, c.length_edges]

lemma exists_ofWalk_eq (γ : SimpleCycle G) :
    ∃ (u : V) (c : G.Walk u u) (hc : c.IsCycle), ofWalk c hc = γ := by
  obtain ⟨u, c, hc, hm⟩ := γ.isSimpleCycleEdgeSet
  exact ⟨u, c, hc, ext (by ext e; exact (hm e).symm)⟩

/-- Every unoriented simple cycle has length at least $3$. -/
lemma three_le_length (γ : SimpleCycle G) : 3 ≤ γ.length := by
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  simpa using hc.three_le_length

/-- Every unoriented simple cycle in a finite graph on $V$ has length at most $|V|$. -/
lemma length_le_card [Fintype V] (γ : SimpleCycle G) : γ.length ≤ Fintype.card V := by
  classical
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [length_ofWalk]
  have hle : c.support.tail.length ≤ Fintype.card V := hc.support_nodup.length_le_card
  rwa [List.length_tail, c.length_support, Nat.add_sub_cancel] at hle

/-- Every edge of an unoriented simple cycle $\gamma$ belongs to `G.edgeSet`. -/
lemma edges_subset_edgeSet (γ : SimpleCycle G) {e : Sym2 V} (he : e ∈ γ.edges) :
    e ∈ G.edgeSet := by
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  exact c.edges_subset_edgeSet he

lemma not_isDiag_of_mem_edges (γ : SimpleCycle G) {e : Sym2 V} (he : e ∈ γ.edges) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (γ.edges_subset_edgeSet he)

@[simp, grind =]
lemma ofWalk_reverse {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    ofWalk c.reverse hc.reverse = ofWalk c hc := by
  ext e; simp

@[simp, grind =]
lemma ofWalk_rotate [DecidableEq V] {u w : V} (c : G.Walk u u) (hc : c.IsCycle)
    (hw : w ∈ c.support) :
    ofWalk (c.rotate w hw) (hc.rotate hw) = ofWalk c hc := by
  ext e; exact (c.rotate_edges w hw).mem_iff

private lemma isPath_eq_of_mem_edges_iff {a b : V} {p₁ p₂ : G.Walk a b}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (he : ∀ e : Sym2 V, e ∈ p₁.edges ↔ e ∈ p₂.edges) :
    p₁ = p₂ := by
  induction p₁ with
  | @nil u₀ =>
    cases p₂ with
    | nil => rfl
    | @cons _ c _ h₂ q₂ =>
      exact absurd ((he _).mpr (by simp : s(u₀, c) ∈ (Walk.cons h₂ q₂).edges)) (by simp)
  | @cons a c b h₁ q₁ ih =>
    have hnot₁ : s(a, c) ∉ q₁.edges := ((Walk.isTrail_cons h₁ q₁).mp hp₁.isTrail).2
    have hm₂ : s(a, c) ∈ p₂.edges := (he _).mp (by simp)
    have hsnd : c = p₂.snd := hp₂.eq_snd_of_mem_edges hm₂
    cases p₂ with
    | nil => simp at hm₂
    | @cons _ c' _ h₂ q₂ =>
      have hcc' : c = c' := by simpa using hsnd
      subst hcc'
      have hnot₂ : s(a, c) ∉ q₂.edges := ((Walk.isTrail_cons h₂ q₂).mp hp₂.isTrail).2
      congr 1
      refine ih hp₁.of_cons hp₂.of_cons fun e ↦ ?_
      by_cases hec : e = s(a, c)
      · exact hec ▸ ⟨fun h ↦ (hnot₁ h).elim, fun h ↦ (hnot₂ h).elim⟩
      · simpa [hec] using he e

private lemma exists_cons_of_isCycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ (v : V) (h : G.Adj u v) (q : G.Walk v u), c = Walk.cons h q := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons h q => exact ⟨_, h, q, rfl⟩

private lemma isCycle_eq_of_same_snd {u : V} {a b : G.Walk u u}
    (ha : a.IsCycle) (hb : b.IsCycle) (hsnd : a.snd = b.snd)
    (hab : ∀ e : Sym2 V, e ∈ a.edges ↔ e ∈ b.edges) : a = b := by
  obtain ⟨v₁, h₁, q₁, rfl⟩ := exists_cons_of_isCycle ha
  obtain ⟨v₂, h₂, q₂, rfl⟩ := exists_cons_of_isCycle hb
  have hv : v₁ = v₂ := by simpa using hsnd
  subst hv
  rcases (Walk.cons_isCycle_iff q₁ h₁).mp ha with ⟨hq₁, hnot₁⟩
  rcases (Walk.cons_isCycle_iff q₂ h₂).mp hb with ⟨hq₂, hnot₂⟩
  congr 1
  refine isPath_eq_of_mem_edges_iff hq₁ hq₂ fun e ↦ ?_
  by_cases hev : e = s(u, v₁)
  · exact hev ▸ ⟨fun h ↦ (hnot₁ h).elim, fun h ↦ (hnot₂ h).elim⟩
  · simpa [hev] using hab e

private lemma not_reverse_eq_nil {u v : V} {q : G.Walk u v} (hq : ¬ q.Nil) :
    ∀ h : v = u, q.reverse ≠ h ▸ Walk.nil := by
  rintro rfl hrev; apply hq; rw [← Walk.length_eq_zero_iff, ← Walk.length_reverse, hrev]; rfl

private lemma isCycle_same_base_eq_or_eq_reverse {u : V} {a b : G.Walk u u}
    (ha : a.IsCycle) (hb : b.IsCycle)
    (hab : ∀ e : Sym2 V, e ∈ a.edges ↔ e ∈ b.edges) : b = a ∨ b = a.reverse := by
  obtain ⟨v₁, h₁, q₁, rfl⟩ := exists_cons_of_isCycle ha
  obtain ⟨v₂, h₂, q₂, rfl⟩ := exists_cons_of_isCycle hb
  rcases (Walk.cons_isCycle_iff q₁ h₁).mp ha with ⟨hq₁, _⟩
  have hm : s(u, v₂) ∈ (Walk.cons h₁ q₁).edges := (hab _).mpr (by simp)
  simp only [Walk.edges_cons, List.mem_cons] at hm
  rcases hm with heq | hmem_q₁
  · have hv : v₂ = v₁ :=
      (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2) (fun h ↦ (h₁.ne h.1).elim)
    exact Or.inl (isCycle_eq_of_same_snd hb ha (by simpa using hv) fun e ↦ (hab e).symm)
  · have hv_rev : v₂ = q₁.reverse.snd := hq₁.reverse.eq_snd_of_mem_edges
      (by rwa [Walk.edges_reverse, List.mem_reverse])
    have hrev_snd : (Walk.cons h₁ q₁).reverse.snd = q₁.reverse.snd := by
      rw [Walk.reverse_cons]
      cases hqr : q₁.reverse with
      | nil => exact (not_reverse_eq_nil (Walk.not_nil_of_isCycle_cons ha) rfl hqr).elim
      | cons _ _ => simp
    exact Or.inr (isCycle_eq_of_same_snd hb ha.reverse
      (by simp only [Walk.snd_cons, hrev_snd, hv_rev]) fun e ↦ by
        rw [(hab e).symm, Walk.edges_reverse, List.mem_reverse])

/-- **Dihedral Uniqueness of Unoriented Simple Cycles**: two closed cycle walks `c₁` and `c₂`
define the same `SimpleCycle G` if and only if `c₂` is obtained from `c₁` by cyclic rotation to
`u₂` and optional reversal. -/
theorem ofWalk_eq_ofWalk_iff [DecidableEq V] {u₁ u₂ : V}
    (c₁ : G.Walk u₁ u₁) (hc₁ : c₁.IsCycle) (c₂ : G.Walk u₂ u₂) (hc₂ : c₂.IsCycle) :
    ofWalk c₁ hc₁ = ofWalk c₂ hc₂ ↔
      ∃ hw : u₂ ∈ c₁.support, c₂ = c₁.rotate u₂ hw ∨ c₂ = (c₁.rotate u₂ hw).reverse := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have he : ∀ e : Sym2 V, e ∈ c₁.edges ↔ e ∈ c₂.edges := fun e ↦ by
      simpa using congr_arg (fun γ : SimpleCycle G ↦ e ∈ γ.edges) heq
    have hu₂ : u₂ ∈ c₁.support := by
      cases c₂ with
      | nil => exact (hc₂.ne_nil rfl).elim
      | @cons _ v₂ _ _ _ =>
        exact c₁.fst_mem_support_of_mem_edges ((he s(u₂, v₂)).mpr (by simp))
    refine ⟨hu₂, isCycle_same_base_eq_or_eq_reverse (hc₁.rotate hu₂) hc₂ fun e ↦ ?_⟩
    rw [(c₁.rotate_edges u₂ hu₂).mem_iff]
    exact he e
  · rintro ⟨hw, rfl | rfl⟩
    · exact (ofWalk_rotate c₁ hc₁ hw).symm
    · rw [ofWalk_reverse _ (hc₁.rotate hw), ofWalk_rotate]

private lemma card_edges_incident_of_isCycle_base [DecidableEq V] {v : V}
    (c' : G.Walk v v) (hc' : c'.IsCycle) :
    ((ofWalk c' hc').edges.filter fun e ↦ v ∈ e).card = 2 := by
  cases c' with
  | nil => exact (hc'.ne_nil rfl).elim
  | @cons _ w₁ _ h₁ q =>
    rcases (Walk.cons_isCycle_iff q h₁).mp hc' with ⟨hq, hnot₁⟩
    cases hqr : q.reverse with
    | nil => exact (not_reverse_eq_nil (Walk.not_nil_of_isCycle_cons hc') rfl hqr).elim
    | @cons _ w₂ _ h₂ r =>
      have hw₂_mem : s(v, w₂) ∈ q.edges := by
        rw [← List.mem_reverse, ← Walk.edges_reverse, hqr]; simp
      have hlast : ∀ z, s(v, z) ∈ q.edges → z = w₂ := fun z hz ↦ by
        have hx := (hqr ▸ hq.reverse).eq_snd_of_mem_edges
          (by rwa [← hqr, Walk.edges_reverse, List.mem_reverse])
        simpa using hx
      have hfilter : ((ofWalk (Walk.cons h₁ q) hc').edges.filter fun e ↦ v ∈ e) =
          {s(v, w₁), s(v, w₂)} := by
        ext e
        simp only [Finset.mem_filter, mem_edges_ofWalk_iff, Walk.edges_cons, List.mem_cons,
          Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, fun h ↦ h.elim (fun he ↦ ⟨Or.inl he, he ▸ Sym2.mem_mk_left v w₁⟩)
          (fun he ↦ ⟨Or.inr (he ▸ hw₂_mem), he ▸ Sym2.mem_mk_left v w₂⟩)⟩
        rintro ⟨rfl | heq, hve⟩
        · exact Or.inl rfl
        · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hve
          exact Or.inr (congr_arg (fun t ↦ s(v, t)) (hlast z heq))
      rw [hfilter, Finset.card_pair (fun h : s(v, w₁) = s(v, w₂) ↦ hnot₁ (h.symm ▸ hw₂_mem))]

/-- At every vertex $v$ incident to an unoriented simple cycle $\gamma$, exactly $2$ edges of
$\gamma$ contain $v$. -/
theorem card_edges_incident_of_mem [DecidableEq V] (γ : SimpleCycle G) {v : V}
    (hv : ∃ e ∈ γ.edges, v ∈ e) :
    (γ.edges.filter fun e ↦ v ∈ e).card = 2 := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rcases hv with ⟨e₀, he₀, hve₀⟩
  have hvc : v ∈ c.support := by
    induction e₀ using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hve₀ with rfl | rfl
      · exact c.fst_mem_support_of_mem_edges he₀
      · exact c.snd_mem_support_of_mem_edges he₀
  rw [← ofWalk_rotate c hc hvc]
  exact card_edges_incident_of_isCycle_base (c.rotate v hvc) (hc.rotate hvc)

end SimpleCycle

/-- Decidable equality on `SimpleCycle G` inherited from `Finset (Sym2 V)`. -/
@[instance_reducible]
def instDecidableEqSimpleCycle [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (SimpleCycle G) :=
  fun a b ↦ decidable_of_iff (a.edges = b.edges) SimpleCycle.ext_iff.symm

attribute [instance] instDecidableEqSimpleCycle

/-- Finiteness of the type of unoriented simple cycles on a finite vertex type. -/
instance instFiniteSimpleCycle [Finite V] (G : SimpleGraph V) : Finite (SimpleCycle G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finite.of_injective SimpleCycle.edges fun _ _ ↦ SimpleCycle.ext

/-- Canonical finite set of all unoriented simple cycles of a finite simple graph $G$. -/
noncomputable def allSimpleCycles (G : SimpleGraph V) [Fintype V] : Finset (SimpleCycle G) :=
  @Finset.univ (SimpleCycle G) (Fintype.ofFinite (SimpleCycle G))

lemma allSimpleCycles_def (G : SimpleGraph V) [Fintype V] :
    G.allSimpleCycles = @Finset.univ (SimpleCycle G) (Fintype.ofFinite (SimpleCycle G)) := rfl

@[simp]
lemma mem_allSimpleCycles (G : SimpleGraph V) [Fintype V] (γ : SimpleCycle G) :
    γ ∈ G.allSimpleCycles :=
  @Finset.mem_univ (SimpleCycle G) (Fintype.ofFinite (SimpleCycle G)) γ

/-- Canonical finite set of all unoriented simple cycles of $G$ of length at most $n$. -/
noncomputable def cyclesOfLengthLe (G : SimpleGraph V) [Fintype V] (n : ℕ) :
    Finset (SimpleCycle G) :=
  G.allSimpleCycles.filter fun γ ↦ γ.length ≤ n

lemma cyclesOfLengthLe_def (G : SimpleGraph V) [Fintype V] (n : ℕ) :
    G.cyclesOfLengthLe n = G.allSimpleCycles.filter fun γ ↦ γ.length ≤ n := rfl

@[simp, grind =]
lemma mem_cyclesOfLengthLe_iff (G : SimpleGraph V) [Fintype V] (n : ℕ) (γ : SimpleCycle G) :
    γ ∈ G.cyclesOfLengthLe n ↔ γ.length ≤ n := by
  simp [cyclesOfLengthLe_def]

/-- For $n < 3$, `cyclesOfLengthLe G n` is empty because every simple cycle has length $\ge 3$. -/
lemma cyclesOfLengthLe_eq_empty_of_lt_three (G : SimpleGraph V) [Fintype V] {n : ℕ} (hn : n < 3) :
    G.cyclesOfLengthLe n = ∅ := by
  ext γ; simp only [mem_cyclesOfLengthLe_iff, Finset.notMem_empty, iff_false]
  have h3 := γ.three_le_length; omega

/-- When $|V| \le n$, `cyclesOfLengthLe G n` coincides with `allSimpleCycles G`. -/
lemma cyclesOfLengthLe_eq_allSimpleCycles_of_card_le (G : SimpleGraph V) [Fintype V] {n : ℕ}
    (hn : Fintype.card V ≤ n) :
    G.cyclesOfLengthLe n = G.allSimpleCycles := by
  ext γ; simp only [mem_cyclesOfLengthLe_iff, mem_allSimpleCycles, iff_true]
  exact γ.length_le_card.trans hn

/-- An acyclic finite simple graph has no unoriented simple cycles. -/
theorem IsAcyclic.allSimpleCycles_eq_empty {G : SimpleGraph V} [Fintype V] (hG : G.IsAcyclic) :
    G.allSimpleCycles = ∅ := by
  ext γ; simp only [mem_allSimpleCycles, Finset.notMem_empty, true_iff]
  obtain ⟨_, c, hc, _⟩ := γ.exists_ofWalk_eq
  exact hG c hc

lemma IsAcyclic.cyclesOfLengthLe_eq_empty {G : SimpleGraph V} [Fintype V] (hG : G.IsAcyclic)
    (n : ℕ) : G.cyclesOfLengthLe n = ∅ := by
  rw [cyclesOfLengthLe_def, hG.allSimpleCycles_eq_empty, Finset.filter_empty]

end UnorientedSimpleCycles

/-! ### Lexicographic (Alphabetical) Edge Order -/

section LexicographicEdgeOrder

variable {V : Type*} [LinearOrder V]

/-- Lexicographic ("alphabetical two-letter word") strict order on unordered vertex pairs `Sym2 V`
induced by a linear order on $V$: writing each pair $e$ in sorted order $(e.\mathrm{inf},
e.\mathrm{sup})$, `edgeLexLt e e'` holds iff $e.\mathrm{inf} < e'.\mathrm{inf}$ or
$e.\mathrm{inf} = e'.\mathrm{inf} \wedge e.\mathrm{sup} < e'.\mathrm{sup}$. -/
def edgeLexLt (e e' : Sym2 V) : Prop :=
  e.inf < e'.inf ∨ (e.inf = e'.inf ∧ e.sup < e'.sup)

@[simp, grind =]
lemma edgeLexLt_iff (e e' : Sym2 V) :
    edgeLexLt e e' ↔ e.inf < e'.inf ∨ (e.inf = e'.inf ∧ e.sup < e'.sup) := Iff.rfl

/-- Decidability of the lexicographic strict edge order `edgeLexLt`. -/
instance instDecidableRelEdgeLexLt : DecidableRel (@edgeLexLt V _) :=
  fun e e' ↦ inferInstanceAs (Decidable (e.inf < e'.inf ∨ (e.inf = e'.inf ∧ e.sup < e'.sup)))

lemma edgeLexLt_mk_of_le {a b c d : V} (hab : a ≤ b) (hcd : c ≤ d) :
    edgeLexLt s(a, b) s(c, d) ↔ a < c ∨ (a = c ∧ b < d) := by
  simp [edgeLexLt_iff, inf_eq_left.mpr hab, sup_eq_right.mpr hab,
    inf_eq_left.mpr hcd, sup_eq_right.mpr hcd]

lemma edgeLexLt_irrefl (e : Sym2 V) : ¬ edgeLexLt e e := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma edgeLexLt_asymm {e e' : Sym2 V} (h : edgeLexLt e e') : ¬ edgeLexLt e' e := by
  rcases h with h1 | ⟨heq1, h2⟩ <;> rintro (h1' | ⟨heq1', h2'⟩)
  · exact lt_asymm h1 h1'
  · exact h1.ne heq1'.symm
  · exact h1'.ne heq1.symm
  · exact lt_asymm h2 h2'

lemma edgeLexLt_trans {e₁ e₂ e₃ : Sym2 V} (h₁₂ : edgeLexLt e₁ e₂) (h₂₃ : edgeLexLt e₂ e₃) :
    edgeLexLt e₁ e₃ := by
  rcases h₁₂ with h1 | ⟨heq1, h2⟩ <;> rcases h₂₃ with h3 | ⟨heq2, h4⟩
  · exact Or.inl (h1.trans h3)
  · exact Or.inl (heq2 ▸ h1)
  · exact Or.inl (heq1.symm ▸ h3)
  · exact Or.inr ⟨heq1.trans heq2, h2.trans h4⟩

lemma edgeLexLt_trichotomy {e e' : Sym2 V} (hne : e ≠ e') :
    edgeLexLt e e' ∨ edgeLexLt e' e := by
  rcases lt_trichotomy e.inf e'.inf with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy e.sup e'.sup with hlt2 | heq2 | hgt2
    · exact Or.inl (Or.inr ⟨heq, hlt2⟩)
    · exact (hne (Sym2.inf_eq_inf_and_sup_eq_sup.mp ⟨heq, heq2⟩)).elim
    · exact Or.inr (Or.inr ⟨heq.symm, hgt2⟩)
  · exact Or.inr (Or.inl hgt)

end LexicographicEdgeOrder

/-- Explicit `LinearOrder` structure on `Sym2 V` given by the lexicographic two-letter word order
`edgeLexLt` (defined as a `def` rather than a global instance to avoid order diamonds). -/
@[instance_reducible]
def edgeLexLinearOrder (V : Type*) [LinearOrder V] : LinearOrder (Sym2 V) where
  le e e' := edgeLexLt e e' ∨ e = e'
  lt := edgeLexLt
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h₁ h₂ := h₁.elim
    (fun h₁ ↦ h₂.elim (fun h₂ ↦ Or.inl (edgeLexLt_trans h₁ h₂)) (fun h ↦ h ▸ Or.inl h₁))
    (fun h ↦ h.symm ▸ h₂)
  lt_iff_le_not_ge e _ :=
    ⟨fun h ↦ ⟨Or.inl h, fun g ↦ g.elim (edgeLexLt_asymm h) (fun q ↦ edgeLexLt_irrefl e (q ▸ h))⟩,
      fun ⟨hle, hnge⟩ ↦ hle.resolve_right fun heq ↦ hnge (Or.inr heq.symm)⟩
  le_antisymm _ _ h₁ h₂ :=
    h₁.elim (fun h₁ ↦ h₂.elim (fun h₂ ↦ (edgeLexLt_asymm h₁ h₂).elim) Eq.symm) id
  le_total e e' :=
    if h : e = e' then Or.inl (Or.inr h) else (edgeLexLt_trichotomy h).imp Or.inl Or.inl
  toDecidableLE e e' := inferInstanceAs (Decidable (edgeLexLt e e' ∨ e = e'))
  toDecidableEq := inferInstance
  toDecidableLT := instDecidableRelEdgeLexLt

@[simp, grind =]
lemma edgeLexLinearOrder_lt_iff {V : Type*} [LinearOrder V] (e e' : Sym2 V) :
    @LT.lt (Sym2 V) (edgeLexLinearOrder V).toLT e e' ↔ edgeLexLt e e' := Iff.rfl

@[simp, grind =]
lemma edgeLexLinearOrder_le_iff {V : Type*} [LinearOrder V] (e e' : Sym2 V) :
    @LE.le (Sym2 V) (edgeLexLinearOrder V).toLE e e' ↔ edgeLexLt e e' ∨ e = e' := Iff.rfl

/-! ### Signed Incidence, Walk Chains, Cycle Boundaries, and Alignment -/

section WalkSignedChainAndAlignment

variable {V : Type*} [LinearOrder V]

/-- Cellular 1-boundary incidence sign $\partial_1(e)_v \in \{-1, 0, +1\}$ of a vertex $v$ in an
unordered pair $e \in \mathrm{Sym2}(V)$ canonically oriented from $e.\mathrm{inf}$ to
$e.\mathrm{sup}$: equals $+1$ at $v = e.\mathrm{sup}$ and $-1$ at $v = e.\mathrm{inf}$ for
non-diagonal $e$, and $0$ otherwise (including on diagonal pairs). -/
def vertexIncidenceSign (v : V) (e : Sym2 V) : ℤ :=
  (if v = e.sup then 1 else 0) - (if v = e.inf then 1 else 0)

lemma vertexIncidenceSign_def (v : V) (e : Sym2 V) :
    vertexIncidenceSign v e = (if v = e.sup then 1 else 0) - (if v = e.inf then 1 else 0) := rfl

@[simp, grind =]
lemma vertexIncidenceSign_diag (v a : V) : vertexIncidenceSign v s(a, a) = 0 := by
  simp [vertexIncidenceSign_def]

lemma vertexIncidenceSign_of_lt {a b : V} (hab : a < b) (v : V) :
    vertexIncidenceSign v s(a, b) = (if v = b then 1 else 0) - (if v = a then 1 else 0) := by
  simp [vertexIncidenceSign_def, inf_eq_left.mpr hab.le, sup_eq_right.mpr hab.le]

lemma vertexIncidenceSign_of_notMem {v : V} {e : Sym2 V} (hv : v ∉ e) :
    vertexIncidenceSign v e = 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, not_or] at hv
    rcases le_total a b with hab | hba
    · simp [vertexIncidenceSign_def, inf_eq_left.mpr hab, sup_eq_right.mpr hab, hv.1, hv.2]
    · simp [vertexIncidenceSign_def, inf_eq_right.mpr hba, sup_eq_left.mpr hba, hv.1, hv.2]

lemma abs_vertexIncidenceSign_le_one (v : V) (e : Sym2 V) : |vertexIncidenceSign v e| ≤ 1 := by
  rw [vertexIncidenceSign_def]; split_ifs <;> decide

lemma vertexIncidenceSign_eq_ite_of_not_isDiag {v : V} {e : Sym2 V} (he : ¬ e.IsDiag) :
    vertexIncidenceSign v e = if v = e.inf then -1 else if v = e.sup then 1 else 0 := by
  have hne : e.inf ≠ e.sup := by
    induction e using Sym2.ind with
    | _ a b =>
      rcases lt_or_gt_of_ne (Sym2.mk_isDiag_iff.not.mp he) with h | h
      · simpa [inf_eq_left.mpr h.le, sup_eq_right.mpr h.le] using h.ne
      · simpa [inf_eq_right.mpr h.le, sup_eq_left.mpr h.le] using h.ne
  rw [vertexIncidenceSign_def]
  by_cases h1 : v = e.inf
  · simp [h1, hne]
  · by_cases h2 : v = e.sup <;> simp [h1, h2, hne.symm]

lemma vertexIncidenceSign_ne_zero_iff_of_not_isDiag {v : V} {e : Sym2 V} (he : ¬ e.IsDiag) :
    vertexIncidenceSign v e ≠ 0 ↔ v ∈ e := by
  rw [vertexIncidenceSign_eq_ite_of_not_isDiag he]
  induction e using Sym2.ind with
  | _ a b =>
    rcases lt_or_gt_of_ne (Sym2.mk_isDiag_iff.not.mp he) with h | h
    · simp only [Sym2.inf_mk, Sym2.sup_mk, inf_eq_left.mpr h.le, sup_eq_right.mpr h.le,
        Sym2.mem_iff]
      by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp [h1, h2, h.ne, h.ne']
    · simp only [Sym2.inf_mk, Sym2.sup_mk, inf_eq_right.mpr h.le, sup_eq_left.mpr h.le,
        Sym2.mem_iff]
      by_cases h1 : v = b <;> by_cases h2 : v = a <;> simp [h1, h2, h.ne, h.ne']

variable {G : SimpleGraph V}

/-- Orientation sign $\in \{-1, +1\}$ of a graph dart $d = (x \to y)$ with respect to a linear
order on $V$: $+1$ when traversed from smaller to larger vertex ($x < y$), and $-1$ otherwise. -/
def dartOrderSign (d : G.Dart) : ℤ := if d.fst < d.snd then 1 else -1

lemma dartOrderSign_def (d : G.Dart) : dartOrderSign d = if d.fst < d.snd then 1 else -1 := rfl

@[simp, defeq, grind =]
lemma dartOrderSign_mk (p : V × V) (h : G.Adj p.1 p.2) :
    dartOrderSign (⟨p, h⟩ : G.Dart) = if p.1 < p.2 then 1 else -1 := rfl

@[simp, grind =]
lemma dartOrderSign_of_lt {d : G.Dart} (h : d.fst < d.snd) : dartOrderSign d = 1 :=
  ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

@[simp, grind =]
lemma dartOrderSign_of_gt {d : G.Dart} (h : d.snd < d.fst) : dartOrderSign d = -1 :=
  ite_eq_right_iff.mpr fun h' ↦ (lt_asymm h h').elim

@[simp, grind =]
lemma dartOrderSign_symm (d : G.Dart) : dartOrderSign d.symm = -dartOrderSign d := by
  simp only [dartOrderSign_def, Dart.symm, Prod.swap]
  rcases lt_or_gt_of_ne d.adj.ne with h | h <;> simp [h, lt_asymm h]

/-- Signed edge-incidence 1-chain of a walk $p$ in $G$ with respect to a linear order on $V$,
summing `dartOrderSign d` over all darts of $p$ whose underlying edge is $e$. -/
def walkSignedChain {a b : V} (p : G.Walk a b) (e : Sym2 V) : ℤ :=
  (p.darts.map fun d ↦ if d.edge = e then dartOrderSign d else 0).sum

lemma walkSignedChain_def {a b : V} (p : G.Walk a b) (e : Sym2 V) :
    walkSignedChain p e = (p.darts.map fun d ↦ if d.edge = e then dartOrderSign d else 0).sum := rfl

@[simp, grind =]
lemma walkSignedChain_nil {a : V} (e : Sym2 V) :
    walkSignedChain (Walk.nil : G.Walk a a) e = 0 := rfl

@[simp, grind =]
lemma walkSignedChain_cons {a b c : V} (h : G.Adj a b) (p : G.Walk b c) (e : Sym2 V) :
    walkSignedChain (Walk.cons h p) e =
      (if s(a, b) = e then (if a < b then 1 else -1) else 0) + walkSignedChain p e := rfl

@[simp, grind =]
lemma walkSignedChain_append {a b c : V} (p : G.Walk a b) (q : G.Walk b c) (e : Sym2 V) :
    walkSignedChain (p.append q) e = walkSignedChain p e + walkSignedChain q e := by
  simp [walkSignedChain_def]

@[simp, grind =]
lemma walkSignedChain_reverse {a b : V} (p : G.Walk a b) (e : Sym2 V) :
    walkSignedChain p.reverse e = -walkSignedChain p e := by
  induction p with
  | nil => simp
  | @cons x y _ h rest ih =>
    rw [Walk.reverse_cons, walkSignedChain_append, ih, walkSignedChain_cons,
      walkSignedChain_cons, walkSignedChain_nil, add_zero, Sym2.eq_swap (a := y) (b := x)]
    by_cases hxe : s(x, y) = e
    · subst hxe; rcases lt_or_gt_of_ne h.ne with hlt | hlt <;> simp [hlt, lt_asymm hlt]
    · simp [hxe]

@[simp, grind =]
lemma walkSignedChain_rotate {u w : V} (c : G.Walk u u) (hw : w ∈ c.support) (e : Sym2 V) :
    walkSignedChain (c.rotate w hw) e = walkSignedChain c e :=
  ((c.rotate_darts w hw).perm.map _).sum_eq

lemma walkSignedChain_eq_zero_of_notMem_edges {a b : V} {p : G.Walk a b} {e : Sym2 V}
    (hnot : e ∉ p.edges) : walkSignedChain p e = 0 := by
  induction p with
  | nil => rfl
  | @cons x y _ _ rest ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
    rw [walkSignedChain_cons, ih hnot.2, add_zero, ite_eq_right_iff]
    exact fun heq ↦ (hnot.1 heq.symm).elim

lemma walkSignedChain_mul_self_of_isTrail_of_mem {a b : V} {p : G.Walk a b} (hp : p.IsTrail)
    {e : Sym2 V} (he : e ∈ p.edges) : walkSignedChain p e * walkSignedChain p e = 1 := by
  induction p with
  | nil => simp at he
  | @cons x y _ h rest ih =>
    rcases (Walk.isTrail_cons h rest).mp hp with ⟨hrest, hnot⟩
    simp only [Walk.edges_cons, List.mem_cons] at he
    rw [walkSignedChain_cons]
    by_cases hxe : s(x, y) = e
    · subst hxe; rw [walkSignedChain_eq_zero_of_notMem_edges hnot, add_zero]
      simp only [↓reduceIte]; split_ifs <;> decide
    · simp only [hxe, ↓reduceIte, zero_add]; exact ih hrest (he.resolve_left (Ne.symm hxe))

lemma abs_walkSignedChain_le_one_of_isTrail {a b : V} {p : G.Walk a b} (hp : p.IsTrail)
    (e : Sym2 V) : |walkSignedChain p e| ≤ 1 := by
  by_cases he : e ∈ p.edges
  · have habs : |walkSignedChain p e| * |walkSignedChain p e| = 1 := by
      rw [← abs_mul, walkSignedChain_mul_self_of_isTrail_of_mem hp he, abs_one]
    nlinarith [abs_nonneg (walkSignedChain p e)]
  · rw [walkSignedChain_eq_zero_of_notMem_edges he, abs_zero]; exact zero_le_one

lemma walkSignedChain_ne_zero_iff_of_isTrail {a b : V} {p : G.Walk a b} (hp : p.IsTrail)
    (e : Sym2 V) : walkSignedChain p e ≠ 0 ↔ e ∈ p.edges := by
  refine ⟨fun hne ↦ by_contra fun hnot ↦ hne (walkSignedChain_eq_zero_of_notMem_edges hnot),
    fun he h0 ↦ ?_⟩
  have hsq := walkSignedChain_mul_self_of_isTrail_of_mem hp he
  rw [h0, mul_zero] at hsq; exact zero_ne_one hsq

/-- Telescoping cellular 1-boundary identity for any walk $p : a \to b$: summing
`vertexIncidenceSign v e * walkSignedChain p e` over any finite edge set $s$ containing all edges
of $p$ yields $\mathbf{1}_{v = b} - \mathbf{1}_{v = a}$. -/
theorem sum_vertexIncidenceSign_mul_walkSignedChain {a b : V} (p : G.Walk a b)
    {s : Finset (Sym2 V)} (hs : ∀ e ∈ p.edges, e ∈ s) (v : V) :
    (∑ e ∈ s, vertexIncidenceSign v e * walkSignedChain p e) =
      (if v = b then 1 else 0) - (if v = a then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons x y z h rest ih =>
    simp_rw [walkSignedChain_cons, mul_add, Finset.sum_add_distrib,
      ih fun e he ↦ hs e (by simp [he])]
    have hsingle :
        (∑ e ∈ s, vertexIncidenceSign v e *
          (if s(x, y) = e then if x < y then (1 : ℤ) else -1 else 0)) =
        (if v = y then 1 else 0) - (if v = x then 1 else 0) := by
      rw [Finset.sum_eq_single s(x, y) (fun e _ hne ↦ by simp [hne.symm])
        (fun habs ↦ (habs (hs s(x, y) (by simp))).elim)]
      simp only [↓reduceIte]
      rcases lt_or_gt_of_ne h.ne with hlt | hgt
      · rw [vertexIncidenceSign_of_lt hlt, ite_eq_left_iff.mpr fun h' ↦ (h' hlt).elim, mul_one]
      · rw [Sym2.eq_swap (a := x) (b := y), vertexIncidenceSign_of_lt hgt,
          ite_eq_right_iff.mpr fun h' ↦ (lt_asymm hgt h').elim]; ring
    rw [hsingle]; ring

/-- Two edges $e, e'$ are *aligned* in an unoriented simple cycle $\gamma$ of $G$ (with respect to
a linear order on $V$) if along a cycle traversal representing $\gamma$ both $e$ and $e'$ are
traversed from smaller to larger vertex (both with `walkSignedChain` value $+1$), or both from
larger to smaller vertex (both with `walkSignedChain` value $-1$). -/
def AreAlignedInCycle (γ : SimpleCycle G) (e e' : Sym2 V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ (∀ x : Sym2 V, x ∈ γ.edges ↔ x ∈ c.edges) ∧
    ((walkSignedChain c e = 1 ∧ walkSignedChain c e' = 1) ∨
      (walkSignedChain c e = -1 ∧ walkSignedChain c e' = -1))

@[simp, grind =]
lemma areAlignedInCycle_iff (γ : SimpleCycle G) (e e' : Sym2 V) :
    AreAlignedInCycle γ e e' ↔
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ (∀ x : Sym2 V, x ∈ γ.edges ↔ x ∈ c.edges) ∧
        ((walkSignedChain c e = 1 ∧ walkSignedChain c e' = 1) ∨
          (walkSignedChain c e = -1 ∧ walkSignedChain c e' = -1)) := Iff.rfl

private lemma int_mul_eq_one_iff_of_abs_le_one {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    a * b = 1 ↔ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
  refine ⟨fun hmul ↦ ?_, fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩
  rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl <;> omega

/-- Orientation-invariant characterization of `AreAlignedInCycle`: for any representative cycle
walk `c` of $\gamma$, edges $e$ and $e'$ are aligned in $\gamma$ if and only if
`walkSignedChain c e * walkSignedChain c e' = 1`. -/
theorem areAlignedInCycle_ofWalk_iff {u : V} (c : G.Walk u u) (hc : c.IsCycle) (e e' : Sym2 V) :
    AreAlignedInCycle (SimpleCycle.ofWalk c hc) e e' ↔
      walkSignedChain c e * walkSignedChain c e' = 1 := by
  rw [areAlignedInCycle_iff]
  have hiff := int_mul_eq_one_iff_of_abs_le_one
    (abs_walkSignedChain_le_one_of_isTrail hc.isTrail e)
    (abs_walkSignedChain_le_one_of_isTrail hc.isTrail e')
  refine ⟨?_, fun hmul ↦ ⟨u, c, hc, fun _ ↦ Iff.rfl, hiff.mp hmul⟩⟩
  rintro ⟨u', c', hc', hmem, hsign⟩
  obtain ⟨hw, rfl | rfl⟩ :=
    (SimpleCycle.ofWalk_eq_ofWalk_iff c hc c' hc').mp (SimpleCycle.ext (by ext x; exact hmem x))
  · rw [walkSignedChain_rotate, walkSignedChain_rotate] at hsign
    exact hiff.mpr hsign
  · rw [walkSignedChain_reverse, walkSignedChain_reverse,
      walkSignedChain_rotate, walkSignedChain_rotate] at hsign
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · rw [← neg_mul_neg, h1, h2]; decide

lemma areAlignedInCycle_comm (γ : SimpleCycle G) (e e' : Sym2 V) :
    AreAlignedInCycle γ e e' ↔ AreAlignedInCycle γ e' e := by
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [areAlignedInCycle_ofWalk_iff, areAlignedInCycle_ofWalk_iff, mul_comm]

lemma AreAlignedInCycle.mem_edges_left {γ : SimpleCycle G} {e e' : Sym2 V}
    (h : AreAlignedInCycle γ e e') : e ∈ γ.edges := by
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [areAlignedInCycle_ofWalk_iff] at h
  rw [SimpleCycle.mem_edges_ofWalk_iff, ← walkSignedChain_ne_zero_iff_of_isTrail hc.isTrail]
  intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h

lemma AreAlignedInCycle.mem_edges_right {γ : SimpleCycle G} {e e' : Sym2 V}
    (h : AreAlignedInCycle γ e e') : e' ∈ γ.edges :=
  ((areAlignedInCycle_comm γ e e').mp h).mem_edges_left

lemma areAlignedInCycle_self_iff (γ : SimpleCycle G) (e : Sym2 V) :
    AreAlignedInCycle γ e e ↔ e ∈ γ.edges := by
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  exact ⟨AreAlignedInCycle.mem_edges_left, fun he ↦ by
    rw [areAlignedInCycle_ofWalk_iff]
    exact walkSignedChain_mul_self_of_isTrail_of_mem hc.isTrail he⟩

/-- Signed cellular 2-cell boundary 1-chain $\partial_2(\gamma) : \mathrm{Sym2}(V) \to \{-1, 0,
+1\}$ of an unoriented simple cycle $\gamma$, evaluated using a chosen representative cycle walk
of $\gamma$. The bilinear products $\partial_2(\gamma)(e) \cdot \partial_2(\gamma)(e')$ are
independent of the chosen representative. -/
noncomputable def cycleSignedBoundary (γ : SimpleCycle G) (e : Sym2 V) : ℤ :=
  walkSignedChain (Classical.choose (Classical.choose_spec γ.exists_ofWalk_eq)) e

lemma cycleSignedBoundary_def (γ : SimpleCycle G) (e : Sym2 V) :
    cycleSignedBoundary γ e =
      walkSignedChain (Classical.choose (Classical.choose_spec γ.exists_ofWalk_eq)) e := rfl

lemma abs_cycleSignedBoundary_le_one (γ : SimpleCycle G) (e : Sym2 V) :
    |cycleSignedBoundary γ e| ≤ 1 :=
  abs_walkSignedChain_le_one_of_isTrail
    (Classical.choose (Classical.choose_spec (Classical.choose_spec γ.exists_ofWalk_eq))).isTrail e

@[simp, grind =]
lemma cycleSignedBoundary_ne_zero_iff (γ : SimpleCycle G) (e : Sym2 V) :
    cycleSignedBoundary γ e ≠ 0 ↔ e ∈ γ.edges := by
  let c := Classical.choose (Classical.choose_spec γ.exists_ofWalk_eq)
  obtain ⟨hc, hγ⟩ := Classical.choose_spec (Classical.choose_spec γ.exists_ofWalk_eq)
  have hmem : e ∈ γ.edges ↔ e ∈ c.edges :=
    (Eq.to_iff (congr_arg (fun x : SimpleCycle G ↦ e ∈ x.edges) hγ)).symm.trans
      (SimpleCycle.mem_edges_ofWalk_iff c hc e)
  rw [cycleSignedBoundary_def, walkSignedChain_ne_zero_iff_of_isTrail hc.isTrail, hmem]

lemma cycleSignedBoundary_eq_zero_of_notMem_edges {γ : SimpleCycle G} {e : Sym2 V}
    (he : e ∉ γ.edges) : cycleSignedBoundary γ e = 0 :=
  not_not.mp (mt (cycleSignedBoundary_ne_zero_iff γ e).mp he)

/-- Independence of the representative walk: for any closed cycle walk `c` representing $\gamma$,
the pairwise boundary product `cycleSignedBoundary γ e * cycleSignedBoundary γ e'` equals
`walkSignedChain c e * walkSignedChain c e'`. -/
lemma cycleSignedBoundary_mul_eq_walkSignedChain_mul {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {γ : SimpleCycle G} (hγ : SimpleCycle.ofWalk c hc = γ) (e e' : Sym2 V) :
    cycleSignedBoundary γ e * cycleSignedBoundary γ e' =
      walkSignedChain c e * walkSignedChain c e' := by
  let c₀ := Classical.choose (Classical.choose_spec γ.exists_ofWalk_eq)
  obtain ⟨hc₀, hγ₀⟩ := Classical.choose_spec (Classical.choose_spec γ.exists_ofWalk_eq)
  obtain ⟨hw, hc₀_eq | hc₀_eq⟩ :=
    (SimpleCycle.ofWalk_eq_ofWalk_iff c hc c₀ hc₀).mp (hγ.trans hγ₀.symm)
  · change walkSignedChain c₀ e * walkSignedChain c₀ e' = _
    rw [hc₀_eq, walkSignedChain_rotate, walkSignedChain_rotate]
  · change walkSignedChain c₀ e * walkSignedChain c₀ e' = _
    rw [hc₀_eq, walkSignedChain_reverse, walkSignedChain_reverse,
      walkSignedChain_rotate, walkSignedChain_rotate, neg_mul_neg]

/-- Alignment characterization of the pairwise product of `cycleSignedBoundary`: equals $+1$ when
$e$ and $e'$ are aligned in $\gamma$, $-1$ when both lie in $\gamma$ and are anti-aligned, and $0$
when at least one edge is outside $\gamma$. -/
theorem cycleSignedBoundary_mul_eq (γ : SimpleCycle G) (e e' : Sym2 V)
    [Decidable (AreAlignedInCycle γ e e')] :
    cycleSignedBoundary γ e * cycleSignedBoundary γ e' =
      if e ∈ γ.edges ∧ e' ∈ γ.edges then
        if AreAlignedInCycle γ e e' then 1 else -1
      else 0 := by
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [cycleSignedBoundary_mul_eq_walkSignedChain_mul hc rfl]
  by_cases hmem : e ∈ (SimpleCycle.ofWalk c hc).edges ∧ e' ∈ (SimpleCycle.ofWalk c hc).edges
  · simp only [hmem]
    by_cases hal : AreAlignedInCycle (SimpleCycle.ofWalk c hc) e e'
    · simp only [hal, ↓reduceIte]; exact (areAlignedInCycle_ofWalk_iff c hc e e').mp hal
    · simp only [hal, ↓reduceIte]
      have hsq : (walkSignedChain c e * walkSignedChain c e') *
          (walkSignedChain c e * walkSignedChain c e') = 1 := by
        calc (walkSignedChain c e * walkSignedChain c e') *
              (walkSignedChain c e * walkSignedChain c e')
            = (walkSignedChain c e * walkSignedChain c e) *
                (walkSignedChain c e' * walkSignedChain c e') := by ring
          _ = 1 := by
              rw [walkSignedChain_mul_self_of_isTrail_of_mem hc.isTrail hmem.1,
                walkSignedChain_mul_self_of_isTrail_of_mem hc.isTrail hmem.2, mul_one]
      exact (mul_self_eq_one_iff.mp hsq).resolve_left
        (mt (areAlignedInCycle_ofWalk_iff c hc e e').mpr hal)
  · simp only [hmem, ↓reduceIte]
    rcases not_and_or.mp hmem with h1 | h2
    · rw [walkSignedChain_eq_zero_of_notMem_edges h1, zero_mul]
    · rw [walkSignedChain_eq_zero_of_notMem_edges h2, mul_zero]

/-- Cellular boundary identity $\partial_1(\partial_2 \gamma) = 0$: at every vertex $v$, the
incidence-signed boundary values of the edges of $\gamma$ sum to $0$. -/
theorem sum_cycleSignedBoundary_incident_eq_zero (γ : SimpleCycle G) (v : V) :
    (∑ e ∈ γ.edges, vertexIncidenceSign v e * cycleSignedBoundary γ e) = 0 := by
  let c := Classical.choose (Classical.choose_spec γ.exists_ofWalk_eq)
  obtain ⟨hc, hγ⟩ := Classical.choose_spec (Classical.choose_spec γ.exists_ofWalk_eq)
  simp_rw [cycleSignedBoundary_def]
  rw [sum_vertexIncidenceSign_mul_walkSignedChain c
    (fun e he ↦ by rwa [← hγ, SimpleCycle.mem_edges_ofWalk_iff]) v, sub_self]

/-- Cellular boundary identity $\partial_1(\partial_2 \gamma) = 0$ summed over any finite edge set
$s$ containing $\gamma.\mathrm{edges}$. -/
theorem sum_cycleSignedBoundary_incident_eq_zero_of_subset (γ : SimpleCycle G)
    {s : Finset (Sym2 V)} (hs : γ.edges ⊆ s) (v : V) :
    (∑ e ∈ s, vertexIncidenceSign v e * cycleSignedBoundary γ e) = 0 := by
  rw [← Finset.sum_subset hs (fun e _ he ↦ by
    rw [cycleSignedBoundary_eq_zero_of_notMem_edges he, mul_zero])]
  exact sum_cycleSignedBoundary_incident_eq_zero γ v

end WalkSignedChainAndAlignment

/-! ### Cycle Count Matrix -/

section CycleCountMatrix

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

/-- Cycle-alignment count matrix $\Gamma_{\mathcal{C}}(e, e')$ of a finite collection $\mathcal{C}$
of unoriented simple cycles of $G$:
- $\Gamma_{\mathcal{C}}(e, e) = \#\{\gamma \in \mathcal{C} \mid e \in \gamma\}$,
- $\Gamma_{\mathcal{C}}(e, e') = \#\{\gamma \in \mathcal{C} \mid e, e' \in \gamma \text{ and }
  \mathrm{AreAlignedInCycle}\, \gamma\, e\, e'\}$ when `edgeLexLt e e'`,
- $\Gamma_{\mathcal{C}}(e, e') = \#\{\gamma \in \mathcal{C} \mid e, e' \in \gamma \text{ and }
  \neg \mathrm{AreAlignedInCycle}\, \gamma\, e\, e'\}$ when `edgeLexLt e' e`. -/
noncomputable def cycleCountMatrix (C : Finset (SimpleCycle G)) (e e' : Sym2 V) : ℤ := by
  classical
  exact
    if e = e' then ((C.filter fun γ ↦ e ∈ γ.edges).card : ℤ)
    else if edgeLexLt e e' then
      ((C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges ∧ AreAlignedInCycle γ e e').card : ℤ)
    else
      ((C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges ∧ ¬ AreAlignedInCycle γ e e').card : ℤ)

lemma cycleCountMatrix_def (C : Finset (SimpleCycle G)) (e e' : Sym2 V)
    [DecidablePred fun γ : SimpleCycle G ↦ AreAlignedInCycle γ e e'] :
    cycleCountMatrix C e e' =
      if e = e' then ((C.filter fun γ ↦ e ∈ γ.edges).card : ℤ)
      else if edgeLexLt e e' then
        ((C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges ∧ AreAlignedInCycle γ e e').card : ℤ)
      else
        ((C.filter fun γ ↦
          e ∈ γ.edges ∧ e' ∈ γ.edges ∧ ¬ AreAlignedInCycle γ e e').card : ℤ) := by
  unfold cycleCountMatrix
  split_ifs <;> congr 2 <;> apply Finset.filter_congr_decidable

@[simp, grind =]
lemma cycleCountMatrix_self (C : Finset (SimpleCycle G)) (e : Sym2 V) :
    cycleCountMatrix C e e = ((C.filter fun γ ↦ e ∈ γ.edges).card : ℤ) := by
  classical rw [cycleCountMatrix_def]; simp only [↓reduceIte]

lemma cycleCountMatrix_of_edgeLexLt (C : Finset (SimpleCycle G)) {e e' : Sym2 V}
    (hlt : edgeLexLt e e') [DecidablePred fun γ : SimpleCycle G ↦ AreAlignedInCycle γ e e'] :
    cycleCountMatrix C e e' =
      ((C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges ∧ AreAlignedInCycle γ e e').card : ℤ) := by
  have hne : e ≠ e' := fun h ↦ edgeLexLt_irrefl e (h ▸ hlt)
  rw [cycleCountMatrix_def]; simp only [hne, hlt, ↓reduceIte]

lemma cycleCountMatrix_of_edgeLexGt (C : Finset (SimpleCycle G)) {e e' : Sym2 V}
    (hgt : edgeLexLt e' e) [DecidablePred fun γ : SimpleCycle G ↦ AreAlignedInCycle γ e e'] :
    cycleCountMatrix C e e' =
      ((C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges ∧ ¬ AreAlignedInCycle γ e e').card : ℤ) := by
  have hne : e ≠ e' := fun h ↦ edgeLexLt_irrefl e (h ▸ hgt)
  have hnlt : ¬ edgeLexLt e e' := edgeLexLt_asymm hgt
  rw [cycleCountMatrix_def]; simp only [hne, hnlt, ↓reduceIte]

lemma cycleCountMatrix_nonneg (C : Finset (SimpleCycle G)) (e e' : Sym2 V) :
    0 ≤ cycleCountMatrix C e e' := by
  classical rw [cycleCountMatrix_def]; split_ifs <;> exact Nat.cast_nonneg _

@[simp, grind =]
lemma cycleCountMatrix_empty (e e' : Sym2 V) :
    cycleCountMatrix (∅ : Finset (SimpleCycle G)) e e' = 0 := by
  classical rw [cycleCountMatrix_def]; split_ifs <;> simp

private lemma filter_areAlignedInCycle_comm (C : Finset (SimpleCycle G)) (e e' : Sym2 V)
    [DecidablePred fun γ : SimpleCycle G ↦ AreAlignedInCycle γ e e']
    [DecidablePred fun γ : SimpleCycle G ↦ AreAlignedInCycle γ e' e] :
    (C.filter fun γ ↦ e' ∈ γ.edges ∧ e ∈ γ.edges ∧ AreAlignedInCycle γ e' e) =
      C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges ∧ AreAlignedInCycle γ e e' := by
  ext γ; simp only [Finset.mem_filter, areAlignedInCycle_comm γ e' e]; tauto

private lemma filter_not_areAlignedInCycle_comm (C : Finset (SimpleCycle G)) (e e' : Sym2 V)
    [DecidablePred fun γ : SimpleCycle G ↦ AreAlignedInCycle γ e e']
    [DecidablePred fun γ : SimpleCycle G ↦ AreAlignedInCycle γ e' e] :
    (C.filter fun γ ↦ e' ∈ γ.edges ∧ e ∈ γ.edges ∧ ¬ AreAlignedInCycle γ e' e) =
      C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges ∧ ¬ AreAlignedInCycle γ e e' := by
  ext γ; simp only [Finset.mem_filter, areAlignedInCycle_comm γ e' e]; tauto

/-- For any two distinct unordered vertex pairs $e \ne e'$, the symmetric sum
$\Gamma_{\mathcal{C}}(e, e') + \Gamma_{\mathcal{C}}(e', e)$ counts the cycles in $\mathcal{C}$
that contain both $e$ and $e'$. -/
theorem cycleCountMatrix_add_symm_of_ne (C : Finset (SimpleCycle G)) {e e' : Sym2 V}
    (hne : e ≠ e') :
    cycleCountMatrix C e e' + cycleCountMatrix C e' e =
      ((C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges).card : ℤ) := by
  classical
  have hpart :
      ((C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges ∧ AreAlignedInCycle γ e e').card : ℤ) +
        ((C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges ∧ ¬ AreAlignedInCycle γ e e').card : ℤ) =
      ((C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges).card : ℤ) := by
    norm_cast
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun γ h₁ h₂ ↦
      (Finset.mem_filter.mp h₂).2.2.2 (Finset.mem_filter.mp h₁).2.2.2)]
    congr 1; ext γ; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases ha : AreAlignedInCycle γ e e' <;> tauto
  rcases edgeLexLt_trichotomy hne with hlt | hgt
  · rw [cycleCountMatrix_of_edgeLexLt C hlt, cycleCountMatrix_of_edgeLexGt C hlt,
      filter_not_areAlignedInCycle_comm]; exact hpart
  · rw [cycleCountMatrix_of_edgeLexGt C hgt, cycleCountMatrix_of_edgeLexLt C hgt,
      filter_areAlignedInCycle_comm, add_comm]; exact hpart

lemma sum_cycleSignedBoundary_mul (C : Finset (SimpleCycle G)) (e e' : Sym2 V)
    [DecidablePred fun γ : SimpleCycle G ↦ AreAlignedInCycle γ e e'] :
    (∑ γ ∈ C, cycleSignedBoundary γ e * cycleSignedBoundary γ e') =
      ((C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges ∧ AreAlignedInCycle γ e e').card : ℤ) -
        ((C.filter fun γ ↦
          e ∈ γ.edges ∧ e' ∈ γ.edges ∧ ¬ AreAlignedInCycle γ e e').card : ℤ) := by
  have hmul : ∀ γ ∈ C,
      cycleSignedBoundary γ e * cycleSignedBoundary γ e' =
        (if e ∈ γ.edges ∧ e' ∈ γ.edges ∧ AreAlignedInCycle γ e e' then (1 : ℤ) else 0) -
          (if e ∈ γ.edges ∧ e' ∈ γ.edges ∧ ¬ AreAlignedInCycle γ e e' then (1 : ℤ) else 0) := by
    intro γ _; rw [cycleSignedBoundary_mul_eq]
    by_cases hm : e ∈ γ.edges ∧ e' ∈ γ.edges
    · rcases hm with ⟨hm1, hm2⟩
      by_cases ha : AreAlignedInCycle γ e e' <;>
        simp only [hm1, hm2, ha, and_self, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
        decide
    · simp only [hm, ↓reduceIte]
      rw [ite_eq_right_iff.mpr fun h ↦ (hm ⟨h.1, h.2.1⟩).elim,
        ite_eq_right_iff.mpr fun h ↦ (hm ⟨h.1, h.2.1⟩).elim, sub_zero]
  rw [Finset.sum_congr rfl hmul, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]

/-- For any two distinct unordered vertex pairs $e \ne e'$, the skew difference
$|\Gamma_{\mathcal{C}}(e, e') - \Gamma_{\mathcal{C}}(e', e)|$ equals the absolute inner product
$|\sum_{\gamma \in \mathcal{C}} \partial_2(\gamma)(e) \, \partial_2(\gamma)(e')|$ of signed
cycle boundaries. -/
theorem abs_cycleCountMatrix_sub_eq_abs_sum (C : Finset (SimpleCycle G)) {e e' : Sym2 V}
    (hne : e ≠ e') :
    |cycleCountMatrix C e e' - cycleCountMatrix C e' e| =
      |∑ γ ∈ C, cycleSignedBoundary γ e * cycleSignedBoundary γ e'| := by
  classical
  rw [sum_cycleSignedBoundary_mul]
  rcases edgeLexLt_trichotomy hne with hlt | hgt
  · rw [cycleCountMatrix_of_edgeLexLt C hlt, cycleCountMatrix_of_edgeLexGt C hlt,
      filter_not_areAlignedInCycle_comm]
  · rw [cycleCountMatrix_of_edgeLexGt C hgt, cycleCountMatrix_of_edgeLexLt C hgt,
      filter_areAlignedInCycle_comm, abs_sub_comm]

end CycleCountMatrix

/-! ### Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def cycleGraphThreeWalk : (cycleGraph 3).Walk 0 0 :=
  Walk.cons (by decide : (cycleGraph 3).Adj 0 1)
    (Walk.cons (by decide : (cycleGraph 3).Adj 1 2)
      (Walk.cons (by decide : (cycleGraph 3).Adj 2 0) Walk.nil))

private lemma isCycle_cycleGraphThreeWalk : cycleGraphThreeWalk.IsCycle := by
  classical exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

/-- Positive non-vacuity witness for `IsSimpleCycleEdgeSet` on a nontrivial vertex type. -/
theorem exists_isSimpleCycleEdgeSet_nontrivial :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (s : Finset (Sym2 V)),
      G.IsSimpleCycleEdgeSet s :=
  ⟨Fin 3, inferInstance, cycleGraph 3,
    (SimpleCycle.ofWalk cycleGraphThreeWalk isCycle_cycleGraphThreeWalk).edges,
    (SimpleCycle.ofWalk cycleGraphThreeWalk isCycle_cycleGraphThreeWalk).isSimpleCycleEdgeSet⟩

/-- Negative non-tautology witness for `IsSimpleCycleEdgeSet` on a nontrivial vertex type: a
single edge is nonempty in `Sym2 (Fin 3)` but is not the edge set of any simple cycle. -/
theorem exists_not_isSimpleCycleEdgeSet_nontrivial :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (s : Finset (Sym2 V)),
      s.Nonempty ∧ ¬ G.IsSimpleCycleEdgeSet s := by
  refine ⟨Fin 3, inferInstance, cycleGraph 3, {s(0, 1)}, Finset.singleton_nonempty _, ?_⟩
  rintro ⟨_, c, hc, hmem⟩
  have hγ : (SimpleCycle.ofWalk c hc).edges = {s(0, 1)} := by ext e; exact (hmem e).symm
  have hlen : 3 ≤ (SimpleCycle.ofWalk c hc).length := (SimpleCycle.ofWalk c hc).three_le_length
  rw [SimpleCycle.length_def, hγ, Finset.card_singleton] at hlen; omega

/-- Positive non-vacuity witness for `edgeLexLt` on distinct unordered pairs over a nontrivial
carrier (`s(0, 1) < s(1, 2)` in `Fin 3`). -/
theorem exists_edgeLexLt_nontrivial :
    ∃ (V : Type) (_ : Nontrivial V) (_ : LinearOrder V) (e e' : Sym2 V),
      e ≠ e' ∧ edgeLexLt e e' :=
  ⟨Fin 3, inferInstance, inferInstance, s(0, 1), s(1, 2), by decide, by decide⟩

/-- Negative non-tautology witness for `edgeLexLt` on distinct unordered pairs over a nontrivial
carrier (`¬ edgeLexLt s(1, 2) s(0, 1)` in `Fin 3`). -/
theorem exists_not_edgeLexLt_nontrivial :
    ∃ (V : Type) (_ : Nontrivial V) (_ : LinearOrder V) (e e' : Sym2 V),
      e ≠ e' ∧ ¬ edgeLexLt e e' :=
  ⟨Fin 3, inferInstance, inferInstance, s(1, 2), s(0, 1), by decide, by decide⟩

/-- Positive non-vacuity witness for `AreAlignedInCycle` on distinct edges of a nontrivial graph. -/
theorem exists_areAlignedInCycle_nontrivial :
    ∃ (V : Type) (_ : Nontrivial V) (_ : LinearOrder V) (G : SimpleGraph V)
      (γ : SimpleCycle G) (e e' : Sym2 V), e ≠ e' ∧ AreAlignedInCycle γ e e' := by
  refine ⟨Fin 3, inferInstance, inferInstance, cycleGraph 3,
    SimpleCycle.ofWalk cycleGraphThreeWalk isCycle_cycleGraphThreeWalk, s(0, 1), s(1, 2),
    by decide, ?_⟩
  rw [areAlignedInCycle_ofWalk_iff]
  simp only [cycleGraphThreeWalk, walkSignedChain_cons, walkSignedChain_nil]; decide

/-- Negative non-tautology witness for `AreAlignedInCycle` on distinct edges belonging to the same
simple cycle over a nontrivial graph. -/
theorem exists_not_areAlignedInCycle_nontrivial :
    ∃ (V : Type) (_ : Nontrivial V) (_ : LinearOrder V) (G : SimpleGraph V)
      (γ : SimpleCycle G) (e e' : Sym2 V),
      e ≠ e' ∧ e ∈ γ.edges ∧ e' ∈ γ.edges ∧ ¬ AreAlignedInCycle γ e e' := by
  refine ⟨Fin 3, inferInstance, inferInstance, cycleGraph 3,
    SimpleCycle.ofWalk cycleGraphThreeWalk isCycle_cycleGraphThreeWalk, s(0, 1), s(0, 2),
    by decide, by simp [cycleGraphThreeWalk], by simp [cycleGraphThreeWalk], ?_⟩
  rw [areAlignedInCycle_ofWalk_iff]
  simp only [cycleGraphThreeWalk, walkSignedChain_cons, walkSignedChain_nil]; decide

end NonVacuityWitnesses

end SimpleGraph
