module

public import PaperLib.Combinatorics.SimpleGraph.EdgeFriendly
public import PaperLib.Combinatorics.SimpleGraph.Eulerian
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin

/-!
# Degree-Parity Partitions, Alternating Eulerian Labelings, and Parity Augmentation

Combines Euler's closed-circuit theorem (`PaperLib.Combinatorics.SimpleGraph.Eulerian`) with
binary edge-friendly and edge-balanced labeling theory
(`PaperLib.Combinatorics.SimpleGraph.EdgeFriendly`):

1. **Even/odd degree vertex partitions**: `oddDegreeFinset`, `evenDegreeFinset`, handshaking parity
   `even_card_oddDegreeFinset`, and `EdgeLabeling.unlabeledCount_le_card_evenDegreeFinset`.
2. **Alternating binary edge labelings along closed Eulerian trails**:
   `Walk.alternatingEdgeLabeling` assigns `(i : ZMod 2)` to the `i`-th edge of a walk, yielding
   `exists_unlabeled_stronglyEdgeBalanced_of_even_degree`.
3. **Chen–Huang–Lee–Liu parity-augmentation theorem**: pairing the `2k` odd-degree vertices of an
   actively connected even-size graph via `k` degree-`2` vertices on `V ⊕ Fin k` yields a strongly
   edge-balanced labeling leaving a vertex unlabeled iff its degree is even.
4. **Concrete `[Nontrivial]` witnesses**: `cycleGraph 4` and `(⊤ : SimpleGraph (Fin 4))`, plus an
   active-connectivity sharpness witness on `cycleGraph 3 ⊕g cycleGraph 3`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

private lemma zmod_two_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod_two_add_one_eq_iff (a b : ZMod 2) : a + 1 = b ↔ a = b + 1 := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> decide

private lemma zmod_two_add_one_add_one (c : ZMod 2) : c + 1 + 1 = c := by
  rcases zmod_two_cases c with rfl | rfl <;> decide

/-! ### 1. Even/Odd Degree Partitions -/

section DegreeParityFinsets
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The finite set of vertices of `G` having odd degree. -/
def oddDegreeFinset : Finset V := Finset.univ.filter fun v : V ↦ Odd (G.degree v)

/-- Definitional expansion of `SimpleGraph.oddDegreeFinset`. -/
theorem oddDegreeFinset_def :
    G.oddDegreeFinset = Finset.univ.filter fun v : V ↦ Odd (G.degree v) := rfl

/-- A vertex belongs to `G.oddDegreeFinset` iff its degree in `G` is odd. -/
@[simp, grind =] theorem mem_oddDegreeFinset (v : V) :
    v ∈ G.oddDegreeFinset ↔ Odd (G.degree v) := by simp [oddDegreeFinset]

/-- The finite set of vertices of `G` having even degree. -/
def evenDegreeFinset : Finset V := Finset.univ.filter fun v : V ↦ Even (G.degree v)

/-- Definitional expansion of `SimpleGraph.evenDegreeFinset`. -/
theorem evenDegreeFinset_def :
    G.evenDegreeFinset = Finset.univ.filter fun v : V ↦ Even (G.degree v) := rfl

/-- A vertex belongs to `G.evenDegreeFinset` iff its degree in `G` is even. -/
@[simp, grind =] theorem mem_evenDegreeFinset (v : V) :
    v ∈ G.evenDegreeFinset ↔ Even (G.degree v) := by simp [evenDegreeFinset]

/-- The even-degree and odd-degree vertex finsets of `G` are disjoint. -/
theorem disjoint_evenDegreeFinset_oddDegreeFinset :
    Disjoint G.evenDegreeFinset G.oddDegreeFinset :=
  Finset.disjoint_left.mpr fun v hev hodd ↦
    (Nat.not_odd_iff_even.mpr ((mem_evenDegreeFinset G v).mp hev))
      ((mem_oddDegreeFinset G v).mp hodd)

/-- The union of the even-degree and odd-degree vertex finsets is `Finset.univ`. -/
theorem evenDegreeFinset_union_oddDegreeFinset [DecidableEq V] :
    G.evenDegreeFinset ∪ G.oddDegreeFinset = Finset.univ := by
  ext v; simp [Nat.even_or_odd (G.degree v)]

/-- The cardinalities of `G.evenDegreeFinset` and `G.oddDegreeFinset` sum to `Fintype.card V`. -/
theorem card_evenDegreeFinset_add_card_oddDegreeFinset :
    #G.evenDegreeFinset + #G.oddDegreeFinset = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint G.disjoint_evenDegreeFinset_oddDegreeFinset,
    G.evenDegreeFinset_union_oddDegreeFinset, Finset.card_univ]

/-- `#G.evenDegreeFinset` equals `Fintype.card V - #G.oddDegreeFinset`. -/
theorem card_evenDegreeFinset_eq_sub :
    #G.evenDegreeFinset = Fintype.card V - #G.oddDegreeFinset := by
  have h := G.card_evenDegreeFinset_add_card_oddDegreeFinset; omega

/-- By the handshaking lemma, every finite simple graph has evenly many odd-degree vertices. -/
theorem even_card_oddDegreeFinset : Even #G.oddDegreeFinset := G.even_card_odd_degree_vertices

section EdgeLabeling
variable {G}
/-- Every vertex left unlabeled by a binary edge labeling `C` has even degree in `G`. -/
theorem EdgeLabeling.unlabeledFinset_subset_evenDegreeFinset (C : G.EdgeLabeling (ZMod 2)) :
    C.unlabeledFinset ⊆ G.evenDegreeFinset := fun v hv ↦
  (mem_evenDegreeFinset G v).mpr ((C.mem_unlabeledFinset v).mp hv).even_degree

/-- The number of unlabeled vertices under any binary edge labeling is at most
`#G.evenDegreeFinset`. -/
theorem EdgeLabeling.unlabeledCount_le_card_evenDegreeFinset (C : G.EdgeLabeling (ZMod 2)) :
    C.unlabeledCount ≤ #G.evenDegreeFinset := by
  rw [C.unlabeledCount_def]; exact Finset.card_le_card C.unlabeledFinset_subset_evenDegreeFinset
end EdgeLabeling
end DegreeParityFinsets

/-! ### 2. Alternating Binary Edge Labeling along an Eulerian Closed Trail -/

section EulerianAlternating
variable {V : Type*}

/-- Alternating binary edge labeling induced by a walk `p`: each edge `e` receives the parity
`(p.edges.idxOf e : ZMod 2)` of its first occurrence in `p.edges`. -/
def Walk.alternatingEdgeLabeling [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : G.EdgeLabeling (ZMod 2) := fun e ↦ (p.edges.idxOf e.val : ZMod 2)

/-- Definitional expansion of `SimpleGraph.Walk.alternatingEdgeLabeling`. -/
theorem Walk.alternatingEdgeLabeling_def [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    p.alternatingEdgeLabeling = fun e ↦ (p.edges.idxOf e.val : ZMod 2) := rfl

/-- Evaluation of `SimpleGraph.Walk.alternatingEdgeLabeling` at an edge `e : G.edgeSet`. -/
@[simp] theorem Walk.alternatingEdgeLabeling_apply [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : G.edgeSet) :
    p.alternatingEdgeLabeling e = (p.edges.idxOf e.val : ZMod 2) := rfl

private lemma sum_fin_two_mul {k : ℕ} (f : Fin (2 * k) → ℕ) :
    ∑ j : Fin (2 * k), f j =
      ∑ i : Fin k, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    { toFun := Sum.elim (fun i ↦ ⟨2 * i.val, by omega⟩) (fun i ↦ ⟨2 * i.val + 1, by omega⟩)
      invFun := fun j ↦
        if j.val % 2 = 0 then .inl ⟨j.val / 2, by omega⟩ else .inr ⟨j.val / 2, by omega⟩
      left_inv := by
        rintro (i | i) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
        · rw [ite_eq_left_iff.mpr fun _ ↦ by omega]; exact congrArg _ (Fin.ext (by dsimp; omega))
        · rw [ite_eq_right_iff.mpr fun _ ↦ by omega]; exact congrArg _ (Fin.ext (by dsimp; omega))
      right_inv := fun j ↦ by dsimp only; split_ifs with h <;> exact Fin.ext (by dsimp; omega) }
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]; rfl

private lemma Walk.IsEulerian.length_eq_card_edgeFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsEulerian) :
    p.length = #G.edgeFinset := by
  rw [← hp.edgesFinset_eq]; change p.length = Multiset.card (Multiset.ofList p.edges); simp

/-- Along any Eulerian trail `p` of a finite simple graph `G` with an even number of edges, the
alternating binary edge labeling assigns each label `k : ZMod 2` to `#G.edgeFinset / 2` edges. -/
theorem Walk.IsEulerian.edgeCount_alternatingEdgeLabeling [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsEulerian)
    (heven : Even #G.edgeFinset) (k : ZMod 2) :
    p.alternatingEdgeLabeling.edgeCount k = #G.edgeFinset / 2 := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hlen : p.length = 2 * m := by rw [hp.length_eq_card_edgeFinset, hm]; omega
  have hnd : p.edges.Nodup := hp.isTrail.edges_nodup
  rw [EdgeLabeling.edgeCount_eq_card_filter_edgeSet]
  have hcard : #{e : G.edgeSet | p.alternatingEdgeLabeling e = k} =
      #(Finset.univ.filter fun i : Fin (2 * m) ↦ (i.val : ZMod 2) = k) := by
    symm
    refine Finset.card_bij
      (fun i _ ↦ (⟨p.edges[i.val]'(by rw [Walk.length_edges, hlen]; exact i.isLt),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet))
      (fun i hi ↦ ?_)
      (fun _ _ _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Subtype.val hij)))
      fun e he ↦ ?_
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by
        rw [Walk.alternatingEdgeLabeling_apply, hnd.idxOf_getElem]; exact hi.2⟩
    · rw [Finset.mem_filter] at he
      exact ⟨⟨p.edges.idxOf e.val, by
          rw [← hlen, ← Walk.length_edges]
          exact List.idxOf_lt_length_of_mem (hp.mem_edges_iff.mpr e.property)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he.2⟩,
        Subtype.ext (List.getElem_idxOf _)⟩
  have hhalf : #(Finset.univ.filter fun i : Fin (2 * m) ↦ (i.val : ZMod 2) = k) = m := by
    rw [Finset.card_filter, sum_fin_two_mul]
    trans ∑ _i : Fin m, (1 : ℕ)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h0 : ((2 * i.val : ℕ) : ZMod 2) = 0 :=
          ZMod.natCast_eq_zero_iff_even.mpr ⟨i.val, by omega⟩
      have h1 : ((2 * i.val + 1 : ℕ) : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr ⟨i.val, rfl⟩
      dsimp only; rw [h0, h1]; rcases zmod_two_cases k with rfl | rfl <;> decide
    · simp
  rw [hcard, hhalf, hm]; omega

private lemma Walk.IsEulerian.degree_labelGraph_alternatingEdgeLabeling_eq_add [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} {p : G.Walk v₀ v₀}
    (hp : p.IsEulerian) (v : V) (k : ZMod 2) :
    (p.alternatingEdgeLabeling.labelGraph k).degree v =
      #(Finset.univ.filter fun i : Fin p.length ↦ p.getVert i.val = v ∧ (i.val : ZMod 2) = k) +
      #(Finset.univ.filter fun i : Fin p.length ↦
        p.getVert (i.val + 1) = v ∧ (i.val : ZMod 2) = k) := by
  classical
  have hnd : p.edges.Nodup := hp.isTrail.edges_nodup
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin p.length ↦ p.getVert i.val = v ∧ (i.val : ZMod 2) = k)
      (Finset.univ.filter fun i : Fin p.length ↦
        p.getVert (i.val + 1) = v ∧ (i.val : ZMod 2) = k) :=
    Finset.disjoint_left.mpr fun i hiA hiB ↦ by
      rw [Finset.mem_filter] at hiA hiB
      have hadj := p.adj_getVert_succ i.isLt; rw [hiA.2.1, hiB.2.1] at hadj
      exact G.loopless.irrefl v hadj
  rw [← Finset.card_union_of_disjoint hdisj, ← card_incidenceFinset_eq_degree]; symm
  refine Finset.card_bij (fun i _ ↦ p.edges[i.val]'(by rw [Walk.length_edges]; exact i.isLt))
    (fun i hi ↦ ?_) (fun _ _ _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij))
    fun e he ↦ ?_
  · rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hi
    have hmem_e : p.edges[i.val]'(by rw [Walk.length_edges]; exact i.isLt) ∈ G.edgeSet :=
      p.edges_subset_edgeSet (List.getElem_mem _)
    have hcol : p.alternatingEdgeLabeling
        ⟨p.edges[i.val]'(by rw [Walk.length_edges]; exact i.isLt), hmem_e⟩ = k := by
      rw [Walk.alternatingEdgeLabeling_apply, hnd.idxOf_getElem]
      rcases hi with ⟨_, _, hk⟩ | ⟨_, _, hk⟩ <;> exact hk
    have hv_in : v ∈ p.edges[i.val]'(by rw [Walk.length_edges]; exact i.isLt) := by
      rw [Walk.getElem_edges]; rcases hi with ⟨_, h1, _⟩ | ⟨_, h2, _⟩
      exacts [h1 ▸ Sym2.mem_mk_left _ _, h2 ▸ Sym2.mem_mk_right _ _]
    rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset]; refine ⟨?_, hv_in⟩
    generalize_proofs hpf at hmem_e hcol
    revert hmem_e hcol; generalize p.edges[i.val]'hpf = e'; intro hmem_e hcol
    induction e' using Sym2.ind with
    | _ x y => exact (EdgeLabeling.labelGraph_adj x y).mpr ⟨hmem_e, hcol⟩
  · rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset] at he
    have heG : e ∈ G.edgeSet := edgeSet_mono p.alternatingEdgeLabeling.labelGraph_le he.1
    have hcol : p.alternatingEdgeLabeling ⟨e, heG⟩ = k := by
      have he1 : e ∈ (p.alternatingEdgeLabeling.labelGraph k).edgeSet := he.1
      induction e using Sym2.ind with | _ x y => exact ((EdgeLabeling.labelGraph_adj x y).mp he1).2
    let i : Fin p.length := ⟨p.edges.idxOf e, by
      rw [← Walk.length_edges]; exact List.idxOf_lt_length_of_mem (hp.mem_edges_iff.mpr heG)⟩
    have he_eq : p.edges[i.val]'(by rw [Walk.length_edges]; exact i.isLt) = e :=
        List.getElem_idxOf _
    have hv_mem : v ∈ s(p.getVert i.val, p.getVert (i.val + 1)) := by
      rw [← Walk.getElem_edges (by rw [Walk.length_edges]; exact i.isLt), he_eq]; exact he.2
    refine ⟨i, ?_, he_eq⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases Sym2.mem_iff.mp hv_mem with hv1 | hv2
    exacts [Or.inl ⟨Finset.mem_univ _, hv1.symm, by simpa [i] using hcol⟩,
      Or.inr ⟨Finset.mem_univ _, hv2.symm, by simpa [i] using hcol⟩]

private lemma card_filter_closed_walk_succ_eq [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (p : G.Walk v₀ v₀) (hL_even : Even p.length) (hLpos : 0 < p.length) (v : V) (k : ZMod 2) :
    #(Finset.univ.filter fun i : Fin p.length ↦ p.getVert (i.val + 1) = v ∧ (i.val : ZMod 2) = k) =
      #(Finset.univ.filter fun i : Fin p.length ↦
        p.getVert i.val = v ∧ (i.val : ZMod 2) = k + 1) := by
  have hget : ∀ i : Fin p.length, p.getVert ((i.val + 1) % p.length) = p.getVert (i.val + 1) :=
    fun i ↦ by
      by_cases hlt : i.val + 1 < p.length
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [show i.val + 1 =
          p.length by omega, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]
  have hcast : ∀ i : Fin p.length,
      (((i.val + 1) % p.length : ℕ) : ZMod 2) = (i.val : ZMod 2) + 1 := fun i ↦ by
    by_cases hlt : i.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
    · have heq : i.val + 1 = p.length := by omega
      rw [heq, Nat.mod_self, Nat.cast_zero,
        show (i.val : ZMod 2) + 1 = ((i.val + 1 : ℕ) : ZMod 2) by push_cast; rfl, heq]
      exact (ZMod.natCast_eq_zero_iff_even.mpr hL_even).symm
  refine Finset.card_bij (fun i _ ↦ (⟨(i.val + 1) % p.length, Nat.mod_lt _ hLpos⟩ : Fin p.length))
    (fun i hi ↦ ?_) (fun i _ j _ hij ↦ ?_) fun j hj ↦ ?_
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by dsimp only; rw [hget i]; exact hi.2.1,
      by dsimp only; rw [hcast i, hi.2.2]⟩
  · have hval : (i.val + 1) % p.length = (j.val + 1) % p.length := congrArg Fin.val hij
    refine Fin.ext ?_
    by_cases hi : i.val + 1 < p.length <;> by_cases hj : j.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; omega
    · rw [Nat.mod_eq_of_lt hi, show j.val + 1 = p.length by omega, Nat.mod_self] at hval; omega
    · rw [show i.val + 1 = p.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
    · omega
  · rw [Finset.mem_filter] at hj
    let i : Fin p.length := ⟨if j.val = 0 then p.length - 1 else j.val - 1, by split_ifs <;> omega⟩
    have hstep : (i.val + 1) % p.length = j.val := by
      dsimp only [i]; split_ifs with hj0
      · rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self, hj0]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hget i, hstep]; exact hj.2.1, ?_⟩,
      Fin.ext hstep⟩
    have hc := hcast i; rw [hstep, hj.2.2] at hc
    exact ((zmod_two_add_one_eq_iff _ _).mp hc.symm).trans (zmod_two_add_one_add_one k)

/-- Along a closed Eulerian trail `p : G.Walk v₀ v₀` of even length, every vertex `v` has equal
`0`-degree and `1`-degree under `p.alternatingEdgeLabeling`. -/
theorem Walk.IsEulerian.degree_labelGraph_alternatingEdgeLabeling [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} {p : G.Walk v₀ v₀} (hp : p.IsEulerian)
    (heven : Even #G.edgeFinset) (v : V) :
    (p.alternatingEdgeLabeling.labelGraph 0).degree v =
      (p.alternatingEdgeLabeling.labelGraph 1).degree v := by
  have hlen : p.length = #G.edgeFinset := hp.length_eq_card_edgeFinset
  by_cases hL0 : p.length = 0
  · have := G.degree_le_card_edgeFinset v
    have := p.alternatingEdgeLabeling.degree_labelGraph_zero_add_one v; omega
  · have hL_even : Even p.length := hlen ▸ heven
    have hLpos : 0 < p.length := Nat.pos_of_ne_zero hL0
    rw [hp.degree_labelGraph_alternatingEdgeLabeling_eq_add v 0,
      hp.degree_labelGraph_alternatingEdgeLabeling_eq_add v 1,
      card_filter_closed_walk_succ_eq p hL_even hLpos v 0,
      card_filter_closed_walk_succ_eq p hL_even hLpos v 1,
      zero_add, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]

/-- Along a closed Eulerian trail of even length, every vertex is unlabeled under
`p.alternatingEdgeLabeling`. -/
theorem Walk.IsEulerian.isVertexUnlabeled_alternatingEdgeLabeling [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} {p : G.Walk v₀ v₀} (hp : p.IsEulerian)
    (heven : Even #G.edgeFinset) (v : V) : p.alternatingEdgeLabeling.IsVertexUnlabeled v :=
  (EdgeLabeling.isVertexUnlabeled_iff _ v).mpr
    (hp.degree_labelGraph_alternatingEdgeLabeling heven v)

/-- Along a closed Eulerian trail of even length, `p.alternatingEdgeLabeling` is strongly
edge-balanced. -/
theorem Walk.IsEulerian.isStronglyEdgeBalanced_alternatingEdgeLabeling [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} {p : G.Walk v₀ v₀} (hp : p.IsEulerian)
    (heven : Even #G.edgeFinset) : p.alternatingEdgeLabeling.IsStronglyEdgeBalanced := by
  have hunl := hp.isVertexUnlabeled_alternatingEdgeLabeling heven
  exact (EdgeLabeling.isStronglyEdgeBalanced_iff _).mpr
    ⟨(hp.edgeCount_alternatingEdgeLabeling heven 0).trans
        (hp.edgeCount_alternatingEdgeLabeling heven 1).symm,
      (EdgeLabeling.vertexLabelCount_eq_zero_of_forall_isVertexUnlabeled hunl 0).trans
        (EdgeLabeling.vertexLabelCount_eq_zero_of_forall_isVertexUnlabeled hunl 1).symm⟩

/-- Every actively connected finite simple graph `G` with all vertex degrees even and an even
number of edges admits a strongly edge-balanced binary edge labeling leaving every vertex
unlabeled and assigning `#G.edgeFinset / 2` edges to each label. -/
theorem exists_unlabeled_stronglyEdgeBalanced_of_even_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hact : G.IsActiveConnected) (heven_deg : ∀ v : V, Even (G.degree v))
    (heven_edges : Even #G.edgeFinset) :
    ∃ C : G.EdgeLabeling (ZMod 2),
      C.edgeCount 0 = #G.edgeFinset / 2 ∧ C.edgeCount 1 = #G.edgeFinset / 2 ∧
      (∀ v : V, C.IsVertexUnlabeled v) ∧ C.IsStronglyEdgeBalanced := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀, p, hp⟩ := exists_vertex_closed_isEulerian_iff.mpr ⟨hV, hact, heven_deg⟩
    exact ⟨p.alternatingEdgeLabeling, hp.edgeCount_alternatingEdgeLabeling heven_edges 0,
      hp.edgeCount_alternatingEdgeLabeling heven_edges 1,
      hp.isVertexUnlabeled_alternatingEdgeLabeling heven_edges,
      hp.isStronglyEdgeBalanced_alternatingEdgeLabeling heven_edges⟩
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
    let C : G.EdgeLabeling (ZMod 2) := fun _ ↦ 0
    have hedge0 : #G.edgeFinset = 0 := Finset.card_eq_zero.mpr <|
      Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦
        Sym2.ind (fun x _ ↦ hEmpty.false x) e
    have hsum := C.edgeCount_zero_add_one
    have hunl : ∀ v : V, C.IsVertexUnlabeled v := fun v ↦ hEmpty.elim v
    exact ⟨C, by omega, by omega, hunl, (EdgeLabeling.isStronglyEdgeBalanced_iff C).mpr ⟨by omega,
      (EdgeLabeling.vertexLabelCount_eq_zero_of_forall_isVertexUnlabeled hunl 0).trans
        (EdgeLabeling.vertexLabelCount_eq_zero_of_forall_isVertexUnlabeled hunl 1).symm⟩⟩

end EulerianAlternating

/-! ### 3. Chen–Huang–Lee–Liu Parity-Augmentation Theorem -/

section ParityAugmentation
variable {V : Type*}

private def parityAugment {k : ℕ} (G : SimpleGraph V) (u : Fin (2 * k) → V) :
    SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr i => x = u ⟨2 * i.val, by omega⟩ ∨ x = u ⟨2 * i.val + 1, by omega⟩
    | .inr i, .inl x => x = u ⟨2 * i.val, by omega⟩ ∨ x = u ⟨2 * i.val + 1, by omega⟩
    | .inr _, .inr _ => False
  symm := ⟨by rintro (x | i) (y | j); exacts [G.adj_symm, id, id, id]⟩
  loopless := ⟨by rintro (x | i); exacts [G.loopless.irrefl x, id]⟩

private instance instDecidableRelParityAugmentAdj [DecidableEq V] {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : Fin (2 * k) → V) : DecidableRel (parityAugment G u).Adj
  | .inl x, .inl y => ‹DecidableRel G.Adj› x y
  | .inl x, .inr i => inferInstanceAs (Decidable (_ ∨ _))
  | .inr i, .inl x => inferInstanceAs (Decidable (_ ∨ _))
  | .inr _, .inr _ => isFalse id

private def parityAugmentInlHom {k : ℕ} (G : SimpleGraph V) (u : Fin (2 * k) → V) :
    G →g parityAugment G u := ⟨Sum.inl, fun h ↦ h⟩

private lemma parityAugment_adj_u {k : ℕ} (G : SimpleGraph V) (u : Fin (2 * k) → V)
    (j : Fin (2 * k)) :
    (parityAugment G u).Adj (.inl (u j)) (.inr ⟨j.val / 2, by omega⟩) := by
  change u j = u ⟨2 * (j.val / 2), _⟩ ∨ u j = u ⟨2 * (j.val / 2) + 1, _⟩
  rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h1
  exacts [Or.inl (congrArg u (Fin.ext (by dsimp; omega))),
    Or.inr (congrArg u (Fin.ext (by dsimp; omega)))]

private lemma parityAugment_adj_inl_inr_iff_exists {k : ℕ} (G : SimpleGraph V)
    (u : Fin (2 * k) → V) (x : V) (i : Fin k) :
    (parityAugment G u).Adj (.inl x) (.inr i) ↔
      ∃ j : Fin (2 * k), u j = x ∧ i = ⟨j.val / 2, by omega⟩ :=
  ⟨fun h ↦ h.elim (fun hx ↦ ⟨⟨2 * i.val, by omega⟩, hx.symm, Fin.ext (by dsimp; omega)⟩)
      (fun hx ↦ ⟨⟨2 * i.val + 1, by omega⟩, hx.symm, Fin.ext (by dsimp; omega)⟩),
    fun ⟨j, hj, hi⟩ ↦ hj ▸ hi ▸ parityAugment_adj_u G u j⟩

private def parityAugmentCol {k : ℕ} {G : SimpleGraph V} {u : Fin (2 * k) → V}
    (Cstar : (parityAugment G u).EdgeLabeling (ZMod 2)) (j : Fin (2 * k)) : ZMod 2 :=
  Cstar.get (.inl (u j)) (.inr ⟨j.val / 2, by omega⟩) (parityAugment_adj_u G u j)

private lemma degree_inl_eq_add_sum [Fintype V] [DecidableEq V] {k : ℕ}
    {H : SimpleGraph (V ⊕ Fin k)} [DecidableRel H.Adj] {G' : SimpleGraph V} [DecidableRel G'.Adj]
    {u : Fin (2 * k) → V} (hu_inj : Function.Injective u) (P : Fin (2 * k) → Prop) [DecidablePred P]
    (hinl : ∀ x y : V, H.Adj (.inl x) (.inl y) ↔ G'.Adj x y)
    (hinr : ∀ (x : V) (i : Fin k), H.Adj (.inl x) (.inr i) ↔
      ∃ j : Fin (2 * k), u j = x ∧ i = ⟨j.val / 2, by omega⟩ ∧ P j) (x : V) :
    H.degree (.inl x) = G'.degree x + ∑ j : Fin (2 * k), if u j = x ∧ P j then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let S : Finset (V ⊕ Fin k) := (G'.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩
  have hmem_inl : ∀ y : V, Sum.inl y ∈ H.neighborFinset (.inl x) ↔ Sum.inl y ∈ S := fun y ↦ by
    simp only [S, mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
      exists_eq_right]; exact hinl x y
  by_cases hx : ∃ j : Fin (2 * k), u j = x ∧ P j
  · obtain ⟨j₀, rfl, hp0⟩ := hx
    have hset : H.neighborFinset (.inl (u j₀)) = insert (.inr ⟨j₀.val / 2, by omega⟩) S := by
      ext (y | i)
      · simp only [Finset.mem_insert, reduceCtorEq, false_or]; exact hmem_inl y
      · simp only [mem_neighborFinset, hinr, Finset.mem_insert, Sum.inr.injEq, Finset.mem_map, S,
          Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun ⟨j, hj, hi, _⟩ ↦ by subst hi; rw [hu_inj hj], fun hi ↦ ⟨j₀, rfl, hi, hp0⟩⟩
    have hsum : (∑ j : Fin (2 * k), if u j = u j₀ ∧ P j then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [hu_inj.ne hne]) (by simp)]; simp [hp0]
    rw [hset, Finset.card_insert_of_notMem (by simp [S]), Finset.card_map, hsum]
  · have hset : H.neighborFinset (.inl x) = S := by
      ext (y | i)
      · exact hmem_inl y
      · simp only [mem_neighborFinset, hinr, Finset.mem_map, S, Function.Embedding.coeFn_mk,
          reduceCtorEq, and_false, exists_false, iff_false]
        rintro ⟨j, hj, _, hp⟩; exact hx ⟨j, hj, hp⟩
    have hsum : (∑ j : Fin (2 * k), if u j = x ∧ P j then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ (hx ⟨j, h⟩).elim
    rw [hset, Finset.card_map, hsum, add_zero]

private lemma degree_parityAugment_inr [Fintype V] [DecidableEq V] {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : Fin (2 * k) → V} (hu_inj : Function.Injective u) (i : Fin k) :
    (parityAugment G u).degree (.inr i) = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (parityAugment G u).neighborFinset (.inr i) =
      {.inl (u ⟨2 * i.val, by omega⟩), .inl (u ⟨2 * i.val + 1, by omega⟩)} := by
    ext (x | j)
    · simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]; rfl
    · simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        or_self, iff_false]; exact id
  rw [hset, Finset.card_pair fun h ↦ by
    have := congrArg Fin.val (hu_inj (Sum.inl.inj h)); dsimp at this; omega]

private lemma degree_parityAugment_inl [Fintype V] [DecidableEq V] {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : Fin (2 * k) → V} (hu_inj : Function.Injective u) (x : V) :
    (parityAugment G u).degree (.inl x) =
      G.degree x + ∑ j : Fin (2 * k), if u j = x then 1 else 0 := by
  simpa only [and_true] using degree_inl_eq_add_sum hu_inj (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
    (fun y i ↦ by simpa only [and_true] using parityAugment_adj_inl_inr_iff_exists G u y i) x

private lemma degree_labelGraph_parityAugment_inl [Fintype V] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : Fin (2 * k) → V}
    (hu_inj : Function.Injective u) (Cstar : (parityAugment G u).EdgeLabeling (ZMod 2))
    (c : ZMod 2) (x : V) :
    (Cstar.labelGraph c).degree (.inl x) =
      ((Cstar.pullback (parityAugmentInlHom G u)).labelGraph c).degree x +
        ∑ j : Fin (2 * k), if u j = x ∧ parityAugmentCol Cstar j = c then 1 else 0 :=
  degree_inl_eq_add_sum hu_inj (fun j ↦ parityAugmentCol Cstar j = c)
    (fun _ _ ↦ by simp only [EdgeLabeling.labelGraph_adj]; rfl)
    (fun y i ↦ by
      rw [EdgeLabeling.labelGraph_adj]
      refine ⟨fun ⟨hadj, hc⟩ ↦ ?_, fun ⟨j, hj, hi, hc⟩ ↦ ?_⟩
      · obtain ⟨j, rfl, rfl⟩ := (parityAugment_adj_inl_inr_iff_exists G u y i).mp hadj
        exact ⟨j, rfl, rfl, hc⟩
      · subst hj hi; exact ⟨parityAugment_adj_u G u j, hc⟩) x

private lemma isActiveConnected_parityAugment [Fintype V] {k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : Fin (2 * k) → V}
    (hu_odd : ∀ j : Fin (2 * k), Odd (G.degree (u j)))
    (hact : G.IsActiveConnected) : (parityAugment G u).IsActiveConnected := by
  have hu_act : ∀ j : Fin (2 * k), ¬ G.IsIsolated (u j) := fun j hiso ↦ by
    have h0 : G.degree (u j) = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact fun w hw ↦ hiso w ((G.mem_neighborFinset _ _).mp hw)
    obtain ⟨m, hm⟩ := hu_odd j; omega
  have hreach : ∀ z : V ⊕ Fin k, ¬ (parityAugment G u).IsIsolated z →
      ∃ x : V, ¬ G.IsIsolated x ∧ (parityAugment G u).Reachable z (.inl x) := by
    rintro (x | i) hz
    · refine ⟨x, fun hiso ↦ hz ?_, .rfl⟩
      rintro (y | i) hadj
      · exact hiso y hadj
      · rcases hadj with rfl | rfl
        exacts [hu_act ⟨2 * i.val, by omega⟩ hiso, hu_act ⟨2 * i.val + 1, by omega⟩ hiso]
    · exact ⟨u ⟨2 * i.val, by omega⟩, hu_act ⟨2 * i.val, by omega⟩,
        (show (parityAugment G u).Adj (.inr i) (.inl (u ⟨2 * i.val, by omega⟩)) from
          Or.inl rfl).reachable⟩
  intro z₁ z₂ hz₁ hz₂
  obtain ⟨x₁, hx₁, hr₁⟩ := hreach z₁ hz₁; obtain ⟨x₂, hx₂, hr₂⟩ := hreach z₂ hz₂
  exact hr₁.trans (((hact hx₁ hx₂).map (parityAugmentInlHom G u)).trans hr₂.symm)

private lemma parityAugment_even_degree_and_edges [Fintype V] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : Fin (2 * k) → V}
    (hu_inj : Function.Injective u) (hu_iff : ∀ x : V, (∃ j, u j = x) ↔ Odd (G.degree x)) :
    (∀ z : V ⊕ Fin k, Even ((parityAugment G u).degree z)) ∧
      #(parityAugment G u).edgeFinset = #G.edgeFinset + 2 * k := by
  refine ⟨?_, ?_⟩
  · rintro (x | i)
    · rw [degree_parityAugment_inl G hu_inj x]
      by_cases hx : ∃ j : Fin (2 * k), u j = x
      · obtain ⟨j₀, rfl⟩ := hx
        have hsum : (∑ j : Fin (2 * k), if u j = u j₀ then (1 : ℕ) else 0) = 1 := by
          rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [hu_inj.ne hne]) (by simp)]; simp
        rw [hsum]; obtain ⟨m, hm⟩ := (hu_iff (u j₀)).mp ⟨j₀, rfl⟩; exact ⟨m + 1, by omega⟩
      · have hsum : (∑ j : Fin (2 * k), if u j = x then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ (hx ⟨j, h⟩).elim
        rw [hsum, add_zero]; exact Nat.not_odd_iff_even.mp fun hodd ↦ hx ((hu_iff x).mpr hodd)
    · rw [degree_parityAugment_inr G hu_inj i]; exact even_two
  · have hhs_star := (parityAugment G u).sum_degrees_eq_twice_card_edges
    have hhs := G.sum_degrees_eq_twice_card_edges; rw [Fintype.sum_sum_type] at hhs_star
    have hsum_inr : ∑ i : Fin k, (parityAugment G u).degree (.inr i) = 2 * k := by
      simp [degree_parityAugment_inr G hu_inj, mul_comm]
    have hsum_inl : ∑ x : V, (parityAugment G u).degree (.inl x) = 2 * #G.edgeFinset + 2 * k := by
      simp_rw [degree_parityAugment_inl G hu_inj]; rw [Finset.sum_add_distrib, hhs, Finset.sum_comm]
      simp
    omega

private lemma label_ne_of_degree_le_two_of_isVertexUnlabeled [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : G.EdgeLabeling (ZMod 2)} {v u w : V}
    (hdeg : G.degree v ≤ 2) (hunl : C.IsVertexUnlabeled v)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w) :
    C.get v u hvu ≠ C.get v w hvw := by
  classical
  intro heq; set c := C.get v u hvu
  have hsub : ({u, w} : Finset V) ⊆ (C.labelGraph c).neighborFinset v := fun x hx ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [EdgeLabeling.mem_neighborFinset_labelGraph]
    rcases hx with rfl | rfl
    exacts [⟨hvu, rfl⟩, ⟨hvw, heq.symm⟩]
  have hle : 2 ≤ (C.labelGraph c).degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_pair huw).symm.le.trans (Finset.card_le_card hsub)
  have hsum := C.degree_labelGraph_zero_add_one v
  have hunl_eq := (EdgeLabeling.isVertexUnlabeled_iff C v).mp hunl
  rcases zmod_two_cases c with hc | hc <;> rw [hc] at hle <;> omega

private lemma parityAugment_get_inr_eq {k : ℕ} {G : SimpleGraph V} {u : Fin (2 * k) → V}
    (Cstar : (parityAugment G u).EdgeLabeling (ZMod 2)) {i : Fin k} {j : Fin (2 * k)}
    (hij : i = ⟨j.val / 2, by omega⟩) (hadj : (parityAugment G u).Adj (.inr i) (.inl (u j))) :
    Cstar.get (.inr i) (.inl (u j)) hadj = parityAugmentCol Cstar j := by
  subst hij; exact Cstar.get_comm _ _ _

private lemma parityAugment_col_count [Fintype V] [DecidableEq V] {k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : Fin (2 * k) → V} (hu_inj : Function.Injective u)
    {Cstar : (parityAugment G u).EdgeLabeling (ZMod 2)}
    (hCstar_unl : ∀ z : V ⊕ Fin k, Cstar.IsVertexUnlabeled z) (c : ZMod 2) :
    (∑ j : Fin (2 * k), if parityAugmentCol Cstar j = c then (1 : ℕ) else 0) = k := by
  rw [sum_fin_two_mul]
  trans ∑ _i : Fin k, (1 : ℕ)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadj0 : (parityAugment G u).Adj (.inr i) (.inl (u ⟨2 * i.val, by omega⟩)) := Or.inl rfl
    have hadj1 :
        (parityAugment G u).Adj (.inr i) (.inl (u ⟨2 * i.val + 1, by omega⟩)) := Or.inr rfl
    have hne := label_ne_of_degree_le_two_of_isVertexUnlabeled
      (degree_parityAugment_inr G hu_inj i).le (hCstar_unl (.inr i)) hadj0 hadj1 (fun h ↦ by
        have := congrArg Fin.val (hu_inj (Sum.inl.inj h)); dsimp at this; omega)
    rw [parityAugment_get_inr_eq Cstar (Fin.ext (by dsimp; omega)) hadj0,
      parityAugment_get_inr_eq Cstar (Fin.ext (by dsimp; omega)) hadj1] at hne
    rcases zmod_two_cases (parityAugmentCol Cstar ⟨2 * i.val, by omega⟩) with h0 | h0 <;>
      rcases zmod_two_cases (parityAugmentCol Cstar ⟨2 * i.val + 1, by omega⟩) with h1 | h1 <;>
      rcases zmod_two_cases c with rfl | rfl <;> simp_all
  · simp

private lemma parityAugment_inducedLabel_u [Fintype V] [DecidableEq V] {k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : Fin (2 * k) → V} (hu_inj : Function.Injective u)
    {Cstar : (parityAugment G u).EdgeLabeling (ZMod 2)}
    (hCstar_unl : ∀ z : V ⊕ Fin k, Cstar.IsVertexUnlabeled z) (j : Fin (2 * k)) :
    (Cstar.pullback (parityAugmentInlHom G u)).inducedLabel (u j) =
      some (parityAugmentCol Cstar j + 1) := by
  rw [EdgeLabeling.inducedLabel_eq_some_iff]
  have hunl :=
    (EdgeLabeling.isVertexUnlabeled_iff Cstar (.inl (u j))).mp (hCstar_unl (.inl (u j)))
  have h0 := degree_labelGraph_parityAugment_inl hu_inj Cstar (parityAugmentCol Cstar j) (u j)
  have h1 :=
    degree_labelGraph_parityAugment_inl hu_inj Cstar (parityAugmentCol Cstar j + 1) (u j)
  have hsum0 : (∑ j' : Fin (2 * k),
      if u j' = u j ∧ parityAugmentCol Cstar j' = parityAugmentCol Cstar j
      then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single j (fun j' _ hne ↦ by simp [hu_inj.ne hne]) (by simp)]; simp
  have hsum1 : (∑ j' : Fin (2 * k),
      if u j' = u j ∧ parityAugmentCol Cstar j' = parityAugmentCol Cstar j + 1
      then (1 : ℕ) else 0) = 0 :=
    Finset.sum_eq_zero fun j' _ ↦ ite_eq_right_iff.mpr fun ⟨huj, hcj⟩ ↦ by
      rw [hu_inj huj] at hcj
      rcases zmod_two_cases (parityAugmentCol Cstar j) with h | h <;> rw [h] at hcj <;>
        exact absurd hcj (by decide)
  have hstar_eq : (Cstar.labelGraph (parityAugmentCol Cstar j)).degree (.inl (u j)) =
      (Cstar.labelGraph (parityAugmentCol Cstar j + 1)).degree (.inl (u j)) := by
    rcases zmod_two_cases (parityAugmentCol Cstar j) with hc | hc <;> rw [hc]
    exacts [hunl, (show (1 : ZMod 2) + 1 = 0 by decide) ▸ hunl.symm]
  rw [hsum0] at h0; rw [hsum1, add_zero] at h1; rw [zmod_two_add_one_add_one]; omega

/-- **Chen–Huang–Lee–Liu even-size theorem (active-connectivity form)**: every actively connected
finite simple graph `G` with an even number of edges admits a strongly edge-balanced binary edge
labeling `C` with `C.edgeCount 0 = C.edgeCount 1 = #G.edgeFinset / 2`,
`C.vertexLabelCount 0 = C.vertexLabelCount 1 = #G.oddDegreeFinset / 2`, and
`C.IsVertexUnlabeled v ↔ Even (G.degree v)` for every vertex `v`. -/
theorem exists_stronglyEdgeBalanced_of_isActiveConnected_of_even_card_edgeFinset
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hact : G.IsActiveConnected) (heven_edges : Even #G.edgeFinset) :
    ∃ C : G.EdgeLabeling (ZMod 2),
      C.edgeCount 0 = #G.edgeFinset / 2 ∧ C.edgeCount 1 = #G.edgeFinset / 2 ∧
      C.vertexLabelCount 0 = #G.oddDegreeFinset / 2 ∧
      C.vertexLabelCount 1 = #G.oddDegreeFinset / 2 ∧
      (∀ v : V, C.IsVertexUnlabeled v ↔ Even (G.degree v)) ∧ C.IsStronglyEdgeBalanced := by
  classical
  obtain ⟨k, hk_add⟩ := G.even_card_oddDegreeFinset
  have hk_card : Fintype.card G.oddDegreeFinset = 2 * k := by rw [Fintype.card_coe]; omega
  let e : Fin (2 * k) ≃ G.oddDegreeFinset := (Fintype.equivFinOfCardEq hk_card).symm
  let u : Fin (2 * k) → V := fun j ↦ (e j).val
  have hu_inj : Function.Injective u := Subtype.val_injective.comp e.injective
  have hu_odd : ∀ j : Fin (2 * k), Odd (G.degree (u j)) := fun j ↦
    (mem_oddDegreeFinset G (u j)).mp (e j).property
  have hu_iff : ∀ x : V, (∃ j : Fin (2 * k), u j = x) ↔ Odd (G.degree x) := fun x ↦
    ⟨fun ⟨j, hj⟩ ↦ hj ▸ hu_odd j, fun hodd ↦
      ⟨e.symm ⟨x, (mem_oddDegreeFinset G x).mpr hodd⟩, by simp [u]⟩⟩
  obtain ⟨hstar_deg, hstar_edges⟩ := parityAugment_even_degree_and_edges hu_inj hu_iff
  have hstar_even : Even #(parityAugment G u).edgeFinset := by
    obtain ⟨m, hm⟩ := heven_edges; exact ⟨m + k, by omega⟩
  obtain ⟨Cstar, hCstar0, hCstar1, hCstar_unl, _⟩ :=
    exists_unlabeled_stronglyEdgeBalanced_of_even_degree
      (isActiveConnected_parityAugment hu_odd hact) hstar_deg hstar_even
  let C : G.EdgeLabeling (ZMod 2) := Cstar.pullback (parityAugmentInlHom G u)
  have hcol_count := parityAugment_col_count hu_inj hCstar_unl
  have hedge_C : ∀ c : ZMod 2, C.edgeCount c = #G.edgeFinset / 2 := fun c ↦ by
    have hhs_star := Cstar.sum_degree_labelGraph_eq_two_mul_edgeCount c
    have hhs_C := C.sum_degree_labelGraph_eq_two_mul_edgeCount c
    rw [Fintype.sum_sum_type] at hhs_star
    have hsum_inr : ∑ i : Fin k, (Cstar.labelGraph c).degree (.inr i) = k := by
      have hdeg1 : ∀ i : Fin k, (Cstar.labelGraph c).degree (.inr i) = 1 := fun i ↦ by
        have := Cstar.degree_labelGraph_zero_add_one (.inr i)
        have := (EdgeLabeling.isVertexUnlabeled_iff Cstar (.inr i)).mp (hCstar_unl (.inr i))
        have := degree_parityAugment_inr G hu_inj i
        rcases zmod_two_cases c with rfl | rfl <;> omega
      simp [hdeg1]
    have hsum_inl : ∑ x : V, (Cstar.labelGraph c).degree (.inl x) = 2 * C.edgeCount c + k := by
      simp_rw [degree_labelGraph_parityAugment_inl hu_inj Cstar c]
      rw [Finset.sum_add_distrib, hhs_C, Finset.sum_comm]
      have hinner : ∀ j : Fin (2 * k),
          (∑ x : V, if u j = x ∧ parityAugmentCol Cstar j = c then (1 : ℕ) else 0) =
            if parityAugmentCol Cstar j = c then 1 else 0 := fun j ↦ by
        rw [Finset.sum_eq_single (u j)
          (fun x _ hne ↦ ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ (hne h.symm).elim) (by simp)]
        simp only [true_and]
      exact congrArg (2 * C.edgeCount c + ·)
        ((Finset.sum_congr rfl fun j _ ↦ hinner j).trans (hcol_count c))
    have hCstar_c : Cstar.edgeCount c = #(parityAugment G u).edgeFinset / 2 := by
      rcases zmod_two_cases c with rfl | rfl
      exacts [hCstar0, hCstar1]
    obtain ⟨m, hm⟩ := heven_edges; omega
  have hind_odd := parityAugment_inducedLabel_u hu_inj hCstar_unl
  have hunl_iff : ∀ v : V, C.IsVertexUnlabeled v ↔ Even (G.degree v) := fun v ↦
    ⟨EdgeLabeling.IsVertexUnlabeled.even_degree, fun hev ↦ by
      rw [EdgeLabeling.isVertexUnlabeled_iff]
      have hnot : ¬ ∃ j : Fin (2 * k), u j = v := fun h ↦
        (Nat.not_odd_iff_even.mpr hev) ((hu_iff v).mp h)
      have hdeg_eq : ∀ c : ZMod 2,
          (Cstar.labelGraph c).degree (.inl v) = (C.labelGraph c).degree v := fun c ↦ by
        have h := degree_labelGraph_parityAugment_inl hu_inj Cstar c v
        have hsum : (∑ j : Fin (2 * k),
            if u j = v ∧ parityAugmentCol Cstar j = c then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨hj, _⟩ ↦ (hnot ⟨j, hj⟩).elim
        rw [hsum, add_zero] at h; exact h
      rw [← hdeg_eq 0, ← hdeg_eq 1]
      exact (EdgeLabeling.isVertexUnlabeled_iff Cstar (.inl v)).mp (hCstar_unl (.inl v))⟩
  have hv_count : ∀ c : ZMod 2, C.vertexLabelCount c = #G.oddDegreeFinset / 2 := fun c ↦ by
    rw [EdgeLabeling.vertexLabelCount_def]
    have hcard_bij : #(C.vertexLabelFinset c) =
        #(Finset.univ.filter fun j : Fin (2 * k) ↦ parityAugmentCol Cstar j = c + 1) := by
      symm
      refine Finset.card_bij (fun j _ ↦ u j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ hu_inj h)
        fun v hv ↦ ?_
      · rw [Finset.mem_filter] at hj
        rw [EdgeLabeling.mem_vertexLabelFinset, hind_odd j, hj.2, zmod_two_add_one_add_one]
      · rw [EdgeLabeling.mem_vertexLabelFinset] at hv
        have hodd : Odd (G.degree v) := by
          rw [← Nat.not_even_iff_odd, ← hunl_iff v, EdgeLabeling.isVertexUnlabeled_def, hv]; simp
        obtain ⟨j, rfl⟩ := (hu_iff v).mpr hodd
        rw [hind_odd j, Option.some.injEq] at hv
        exact ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (zmod_two_add_one_eq_iff _ _).mp hv⟩, rfl⟩
    rw [hcard_bij, Finset.card_filter, hcol_count (c + 1)]; omega
  exact ⟨C, hedge_C 0, hedge_C 1, hv_count 0, hv_count 1, hunl_iff,
    (EdgeLabeling.isStronglyEdgeBalanced_iff C).mpr
      ⟨(hedge_C 0).trans (hedge_C 1).symm, (hv_count 0).trans (hv_count 1).symm⟩⟩

/-- **Chen–Huang–Lee–Liu even-size theorem (connected form)**: every connected finite simple graph
`G` of even size admits a strongly edge-balanced binary edge labeling leaving a vertex unlabeled
iff its degree is even, with equal counts `#G.edgeFinset / 2` and `#G.oddDegreeFinset / 2`. -/
theorem Connected.exists_stronglyEdgeBalanced_of_even_card_edgeFinset
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (heven_edges : Even #G.edgeFinset) :
    ∃ C : G.EdgeLabeling (ZMod 2),
      C.edgeCount 0 = #G.edgeFinset / 2 ∧ C.edgeCount 1 = #G.edgeFinset / 2 ∧
      C.vertexLabelCount 0 = #G.oddDegreeFinset / 2 ∧
      C.vertexLabelCount 1 = #G.oddDegreeFinset / 2 ∧
      (∀ v : V, C.IsVertexUnlabeled v ↔ Even (G.degree v)) ∧ C.IsStronglyEdgeBalanced :=
  exists_stronglyEdgeBalanced_of_isActiveConnected_of_even_card_edgeFinset
    hG.isActiveConnected heven_edges

/-- Every actively connected finite simple graph of even size is strongly edge-balanced. -/
theorem isStronglyEdgeBalanced_of_isActiveConnected_of_even_card_edgeFinset
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hact : G.IsActiveConnected) (heven_edges : Even #G.edgeFinset) : G.IsStronglyEdgeBalanced :=
  let ⟨C, _, _, _, _, _, hstrong⟩ :=
    exists_stronglyEdgeBalanced_of_isActiveConnected_of_even_card_edgeFinset hact heven_edges
  ⟨C, hstrong⟩

/-- Every connected finite simple graph of even size is strongly edge-balanced. -/
theorem Connected.isStronglyEdgeBalanced_of_even_card_edgeFinset
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (heven_edges : Even #G.edgeFinset) : G.IsStronglyEdgeBalanced :=
  isStronglyEdgeBalanced_of_isActiveConnected_of_even_card_edgeFinset
    hG.isActiveConnected heven_edges

/-- Every actively connected finite simple graph of even size is edge-balanced. -/
theorem isEdgeBalanced_of_isActiveConnected_of_even_card_edgeFinset
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hact : G.IsActiveConnected) (heven_edges : Even #G.edgeFinset) : G.IsEdgeBalanced :=
  (isStronglyEdgeBalanced_of_isActiveConnected_of_even_card_edgeFinset hact
    heven_edges).isEdgeBalanced

/-- Every connected finite simple graph of even size is edge-balanced. -/
theorem Connected.isEdgeBalanced_of_even_card_edgeFinset
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (heven_edges : Even #G.edgeFinset) : G.IsEdgeBalanced :=
  (hG.isStronglyEdgeBalanced_of_even_card_edgeFinset heven_edges).isEdgeBalanced

end ParityAugmentation

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Connectivity Sharpness -/

section Witnesses

/-- Positive `[Nontrivial]` even-degree witness: `cycleGraph 4` ($C_4$) is connected of even size
`4`, hence strongly edge-balanced with an all-unlabeled strongly edge-balanced labeling. -/
theorem isStronglyEdgeBalanced_cycleGraph_four :
    Nontrivial (Fin 4) ∧ (cycleGraph 4).IsStronglyEdgeBalanced ∧
      ∃ C : (cycleGraph 4).EdgeLabeling (ZMod 2),
        (∀ v : Fin 4, C.IsVertexUnlabeled v) ∧ C.IsStronglyEdgeBalanced := by
  have heven_edges : Even #(cycleGraph 4).edgeFinset := by
    rw [show #(cycleGraph 4).edgeFinset = 4 by decide]; exact ⟨2, rfl⟩
  obtain ⟨hact, heven_deg, _, _⟩ := eulerian_witness_cycleGraph_four
  obtain ⟨C, _, _, hunl, hstrong⟩ :=
    exists_unlabeled_stronglyEdgeBalanced_of_even_degree hact heven_deg heven_edges
  exact ⟨inferInstance, ⟨C, hstrong⟩, ⟨C, hunl, hstrong⟩⟩

/-- Positive `[Nontrivial]` odd-degree parity-augmentation witness: `(⊤ : SimpleGraph (Fin 4))`
($K_4$) is connected of even size `6` with `4` odd-degree vertices, hence strongly edge-balanced
with `2` vertices of each label and `0` unlabeled vertices. -/
theorem isStronglyEdgeBalanced_top_fin_four :
    Nontrivial (Fin 4) ∧ (⊤ : SimpleGraph (Fin 4)).IsStronglyEdgeBalanced ∧
      ∃ C : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling (ZMod 2),
        C.vertexLabelCount 0 = 2 ∧ C.vertexLabelCount 1 = 2 ∧
        C.unlabeledCount = 0 ∧ C.IsStronglyEdgeBalanced := by
  have heven_edges : Even #(⊤ : SimpleGraph (Fin 4)).edgeFinset := by
    rw [show #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 by decide]; exact ⟨3, rfl⟩
  have hodd_card : #(⊤ : SimpleGraph (Fin 4)).oddDegreeFinset = 4 := by
    rw [oddDegreeFinset_def]; decide
  obtain ⟨C, _, _, hv0, hv1, _, hstrong⟩ :=
    (connected_top (V := Fin 4)).exists_stronglyEdgeBalanced_of_even_card_edgeFinset heven_edges
  have hunl0 : C.unlabeledCount = 0 :=
    Nat.eq_zero_of_le_zero (C.unlabeledCount_le_card_evenDegreeFinset.trans_eq
      (by rw [evenDegreeFinset_def]; decide))
  rw [hodd_card] at hv0 hv1
  exact ⟨inferInstance, ⟨C, hstrong⟩, ⟨C, hv0, hv1, hunl0, hstrong⟩⟩

/-- Sharpness `[Nontrivial]` witness for active connectivity: `cycleGraph 3 ⊕g cycleGraph 3`
($C_3 \sqcup C_3$) has even size (`6`) and even degree (`2`) at every vertex, fails active
connectivity, and admits NO binary edge labeling leaving all even-degree vertices unlabeled. -/
theorem exists_not_isActiveConnected_even_card_edgeFinset :
    Nontrivial (Fin 3 ⊕ Fin 3) ∧ ¬ (cycleGraph 3 ⊕g cycleGraph 3).IsActiveConnected ∧
      Even #(cycleGraph 3 ⊕g cycleGraph 3).edgeFinset ∧
      (∀ v : Fin 3 ⊕ Fin 3, Even ((cycleGraph 3 ⊕g cycleGraph 3).degree v)) ∧
      ¬ ∃ C : (cycleGraph 3 ⊕g cycleGraph 3).EdgeLabeling (ZMod 2),
        ∀ v : Fin 3 ⊕ Fin 3, C.IsVertexUnlabeled v ↔
          Even ((cycleGraph 3 ⊕g cycleGraph 3).degree v) := by
  have heven_edges : Even #(cycleGraph 3 ⊕g cycleGraph 3).edgeFinset := by
    rw [show #(cycleGraph 3 ⊕g cycleGraph 3).edgeFinset = 6 by decide]; exact ⟨3, rfl⟩
  obtain ⟨heven_deg, _, hnot_act, _⟩ := eulerian_witness_sum_cycleGraph_three
  refine ⟨inferInstance, hnot_act, heven_edges, heven_deg, ?_⟩
  rintro ⟨C, hiff⟩
  have hadj01 : (cycleGraph 3 ⊕g cycleGraph 3).Adj (.inl 0) (.inl 1) := by decide
  have hadj12 : (cycleGraph 3 ⊕g cycleGraph 3).Adj (.inl 1) (.inl 2) := by decide
  have hadj20 : (cycleGraph 3 ⊕g cycleGraph 3).Adj (.inl 2) (.inl 0) := by decide
  have hdeg_inl : ∀ i : Fin 3,
      @degree _ (cycleGraph 3 ⊕g cycleGraph 3) (.inl i) (Subtype.fintype _) = 2 := fun i ↦ by
    rw [degree_sum_inl, cycleGraph_degree_three_le]
  have h1 := label_ne_of_degree_le_two_of_isVertexUnlabeled (hdeg_inl 0).le
    ((hiff _).mpr (heven_deg _)) hadj01 hadj20.symm (by decide)
  have h2 := label_ne_of_degree_le_two_of_isVertexUnlabeled (hdeg_inl 1).le
    ((hiff _).mpr (heven_deg _)) hadj01.symm hadj12 (by decide)
  have h3 := label_ne_of_degree_le_two_of_isVertexUnlabeled (hdeg_inl 2).le
    ((hiff _).mpr (heven_deg _)) hadj12.symm hadj20 (by decide)
  rw [C.get_comm (.inl 2) (.inl 0) hadj20.symm] at h1
  rw [C.get_comm (.inl 0) (.inl 1) hadj01.symm] at h2
  rw [C.get_comm (.inl 1) (.inl 2) hadj12.symm] at h3
  rcases zmod_two_cases (C.get (.inl 0) (.inl 1) hadj01) with hx | hx <;>
    rcases zmod_two_cases (C.get (.inl 1) (.inl 2) hadj12) with hy | hy <;>
    rcases zmod_two_cases (C.get (.inl 2) (.inl 0) hadj20) with hz | hz <;> simp_all

end Witnesses

end SimpleGraph
