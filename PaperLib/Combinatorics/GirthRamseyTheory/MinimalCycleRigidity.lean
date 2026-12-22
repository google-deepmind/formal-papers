module

public import PaperLib.Combinatorics.DenseGraphLimits.KernelOperations
public import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Minimal-Girth Cycle Rigidity for Spanning Edge Subgraphs

Given a finite simple graph `H` with extended girth `(k : ℕ∞) ≤ H.egirth` (`3 ≤ k`), this module
characterizes the spanning edge subgraphs `H[E] := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))`
(`E ⊆ H.edgeFinset`) having at most `k` non-isolated vertices:

1. Any `E ⊆ H.edgeFinset` with `E.card < k` defines an acyclic spanning subgraph `H[E]`.
2. Any non-acyclic `E ⊆ H.edgeFinset` whose non-isolated support `supp(H[E])` has size at most `k`
   satisfies `E.card = k`, equals the edge set `γ.edges` of an unoriented simple cycle
   `γ ∈ H.cyclesOfLength k`, and satisfies `H[E][supp(H[E])] ≃g cycleGraph k`.
3. Consequently, the finset `H.nonAcyclicEdgeSubsets k` of non-acyclic `E ⊆ H.edgeFinset` with
   `(H[E]).support.ncard ≤ k` coincides with `(H.cyclesOfLength k).image SimpleCycle.edges`.

## Main declarations

- `SimpleGraph.isAcyclic_fromEdgeSet_of_lt_egirth`
- `SimpleGraph.iso_cycleGraph_of_card_support_le_egirth`
- `SimpleGraph.nonAcyclicEdgeSubsets`, `SimpleGraph.nonAcyclicEdgeSubsets_def`,
  `SimpleGraph.mem_nonAcyclicEdgeSubsets`,
  `SimpleGraph.nonAcyclicEdgeSubsets_eq_image_cyclesOfLength`

## References

* Natalie Behague, Natasha Morrison, Jonathan A. Noel, *Common pairs of graphs*,
  arXiv:2208.02045 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset SimpleGraph

namespace SimpleGraph

section GirthRigidity

private lemma mem_support_of_mem_walk_edges {V : Type*} {F : SimpleGraph V}
    {a b : V} {w : F.Walk a b} {e : Sym2 V} (he : e ∈ w.edges) {u : V} (hu : u ∈ e) :
    u ∈ F.support := by
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : F.Adj x y := w.adj_of_mem_edges he
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact ⟨y, hadj⟩
    · exact ⟨x, hadj.symm⟩

private lemma mem_graphSupport_of_mem_walk_support {V : Type*} {F : SimpleGraph V}
    {a b : V} (w : F.Walk a b) (hlen : 0 < w.length) {z : V} (hz : z ∈ w.support) :
    z ∈ F.support := by
  induction w with
  | nil => simp at hlen
  | @cons a x b hadj q ih =>
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact ⟨x, hadj⟩
    · cases q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hzq
        rw [hzq]
        exact ⟨a, hadj.symm⟩
      | cons hadj' q' =>
        exact ih (by simp) hzq

private lemma mem_edges_of_length_eq_one {V : Type*} {F : SimpleGraph V} {x y : V}
    {q : F.Walk x y} (hq : q.length = 1) : s(x, y) ∈ q.edges := by
  cases q with
  | nil => simp at hq
  | cons hadj r =>
    cases r with
    | nil => simp
    | cons _ _ => simp at hq

/-- Any subgraph `H[E]` (`E ⊆ H.edgeFinset`) with `E.card < k` and `(k : ℕ∞) ≤ H.egirth` is
acyclic. -/
theorem isAcyclic_fromEdgeSet_of_lt_egirth {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk : (k : ℕ∞) ≤ H.egirth)
    {E : Finset (Sym2 V)} (hE : E ⊆ H.edgeFinset) (hlt : E.card < k) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsAcyclic := by
  classical
  let F := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hFH : F ≤ H := fun u v huv ↦ by
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    exact SimpleGraph.mem_edgeFinset.mp (hE huv.1)
  have hkF : (k : ℕ∞) ≤ F.egirth := hk.trans (SimpleGraph.egirth_anti hFH)
  by_contra hnot
  obtain ⟨a, w, hw⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot
  have hlen_ge : k ≤ w.length := Nat.cast_le.mp (hkF.trans hw.egirth_le_length)
  have hsub : w.edges.toFinset ⊆ F.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hedgeF : F.edgeFinset = E := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet_of_subset
      (fun x hx ↦ SimpleGraph.mem_edgeFinset.mp (hE hx)), Finset.mem_coe]
  have hlen_le : w.length ≤ E.card := by
    calc w.length = w.edges.length := w.length_edges.symm
      _ = w.edges.toFinset.card := (List.toFinset_card_of_nodup hw.edges_nodup).symm
      _ ≤ F.edgeFinset.card := Finset.card_le_card hsub
      _ = E.card := by rw [hedgeF]
  omega

private lemma cycleGraph_eq_of_isCycle_of_edges_eq {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {k : ℕ} (hk : 3 ≤ k)
    {a : V} {w : F.Walk a a} (hw : w.IsCycle) (hlen : w.length = k)
    (hs : (w.support.tail.toFinset : Set V) = F.support)
    (he : F.edgeFinset = w.edges.toFinset) :
    Nonempty ((F.induce F.support) ≃g SimpleGraph.cycleGraph k) := by
  have : NeZero k := ⟨by omega⟩
  have hcard_tail : w.support.tail.toFinset.card = k := by
    rw [List.toFinset_card_of_nodup hw.support_nodup, List.length_tail, w.length_support,
      Nat.add_sub_cancel, hlen]
  have hget_mem : ∀ i : Fin k, w.getVert i.val ∈ F.support := fun i ↦ by
    rw [← hs, Finset.mem_coe, List.mem_toFinset]
    have hmem_supp : w.getVert i.val ∈ w.support := w.getVert_mem_support _
    cases hw_eq : w with
    | nil => exact False.elim (hw.ne_nil hw_eq)
    | cons hadj q =>
      rw [hw_eq, Walk.support_cons, List.mem_cons] at hmem_supp
      rw [Walk.support_cons, List.tail_cons]
      rcases hmem_supp with h_eq | hmem_q
      · rw [h_eq]
        exact q.end_mem_support
      · exact hmem_q
  let f : Fin k → F.support := fun i ↦ ⟨w.getVert i.val, hget_mem i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : w.getVert i.val = w.getVert j.val := congrArg Subtype.val hij
    have hlen_gt_i : i.val ∈ Set.Iio w.length := hlen.symm ▸ i.isLt
    have hlen_gt_j : j.val ∈ Set.Iio w.length := hlen.symm ▸ j.isLt
    exact Fin.ext (hw.getVert_injOn' hlen_gt_i hlen_gt_j hval)
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩
    have hsupp_card : Fintype.card F.support = k := by
      rw [Fintype.card_of_subtype w.support.tail.toFinset (fun v ↦ by
        rw [← Finset.mem_coe, ← hs])]
      exact hcard_tail
    rw [Fintype.card_fin, hsupp_card]
  let eEquiv := Equiv.ofBijective f hbij
  have hget_zero : w.getVert k = w.getVert 0 := by
    rw [← hlen, w.getVert_length, w.getVert_zero]
  have hsucc_adj : ∀ i : Fin k, F.Adj (w.getVert i.val) (w.getVert (i + 1).val) := by
    intro i
    by_cases hi : i.val + 1 < k
    · have hi1 : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_eq_of_lt hi]
      rw [hi1]
      exact w.adj_getVert_succ (by omega)
    · have hik : i.val + 1 = k := by omega
      have h0 : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one_of_two_le (by omega), hik, Nat.mod_self]
      rw [h0, ← hget_zero]
      nth_rw 2 [← hik]
      exact w.adj_getVert_succ (by omega)
  have hedges_w : ∀ {u v : V}, F.Adj u v →
      ∃ i : Fin k, s(u, v) = s(w.getVert i.val, w.getVert (i + 1).val) := by
    intro u v huv
    have hmem : s(u, v) ∈ w.edges := by
      rw [← List.mem_toFinset, ← he, SimpleGraph.mem_edgeFinset]
      exact huv
    obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hmem
    have hmlen : m < k := by simpa [w.length_edges, hlen] using hm
    refine ⟨⟨m, hmlen⟩, ?_⟩
    rw [← hm_eq, w.getElem_edges hm]
    by_cases hm1 : m + 1 < k
    · have hval1 : ((⟨m, hmlen⟩ : Fin k) + 1).val = m + 1 := by
        rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_eq_of_lt hm1]
      rw [hval1]
    · have hmk : m + 1 = k := by omega
      have hval0 : ((⟨m, hmlen⟩ : Fin k) + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one_of_two_le (by omega), hmk, Nat.mod_self]
      rw [hmk, hval0, hget_zero]
  refine ⟨⟨eEquiv.symm, fun {u v} ↦ ?_⟩⟩
  suffices hfwd : ∀ i j : Fin k,
      (cycleGraph k).Adj i j ↔ F.Adj (w.getVert i.val) (w.getVert j.val) by
    have hu : w.getVert (eEquiv.symm u).val = u.val :=
      congrArg Subtype.val (eEquiv.apply_symm_apply u)
    have hv : w.getVert (eEquiv.symm v).val = v.val :=
      congrArg Subtype.val (eEquiv.apply_symm_apply v)
    change (cycleGraph k).Adj (eEquiv.symm u) (eEquiv.symm v) ↔ F.Adj u.val v.val
    rw [← hu, ← hv]
    exact hfwd (eEquiv.symm u) (eEquiv.symm v)
  intro i j
  constructor
  · intro hij
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with h | h
    · rw [h]
      exact hsucc_adj i
    · rw [h]
      exact (hsucc_adj j).symm
  · intro hij
    obtain ⟨m, hm⟩ := hedges_w hij
    rcases Sym2.eq_iff.mp hm with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi' : i = m := hinj (Subtype.ext hi)
      have hj' : j = m + 1 := hinj (Subtype.ext hj)
      rw [hi', hj']
      exact TauCeti.cycleGraph_adj_add_one hk m
    · have hi' : i = m + 1 := hinj (Subtype.ext hi)
      have hj' : j = m := hinj (Subtype.ext hj)
      rw [hi', hj']
      exact (TauCeti.cycleGraph_adj_add_one hk m).symm

/-- **Minimal-girth cycle rigidity:** if `(k : ℕ∞) ≤ H.egirth` (`3 ≤ k`) and `E ⊆ H.edgeFinset`
defines a non-acyclic subgraph `F = H[E]` with `F.support.ncard ≤ k`, then `E.card = k`, `E` is
the edge set of a `k`-cycle `γ ∈ H.cyclesOfLength k`, and `F.induce F.support ≃g cycleGraph k`.
-/
theorem iso_cycleGraph_of_card_support_le_egirth {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk3 : 3 ≤ k) (hk : (k : ℕ∞) ≤ H.egirth)
    {E : Finset (Sym2 V)} (hE : E ⊆ H.edgeFinset)
    (hsupp : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support.ncard ≤ k)
    (hcyc : ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsAcyclic) :
    E.card = k ∧
      (∃ γ ∈ H.cyclesOfLength k, γ.edges = E) ∧
      Nonempty (((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support) ≃g SimpleGraph.cycleGraph k) := by
  classical
  let F := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hFH : F ≤ H := fun u v huv ↦ by
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    exact SimpleGraph.mem_edgeFinset.mp (hE huv.1)
  have hkF : (k : ℕ∞) ≤ F.egirth := hk.trans (SimpleGraph.egirth_anti hFH)
  obtain ⟨a, w, hw⟩ := not_isAcyclic_iff_exists_isCycle.mp hcyc
  have htail_sub : ∀ v ∈ w.support.tail.toFinset, v ∈ F.support := by
    intro v hv
    have hv' : v ∈ w.support := List.tail_subset w.support (List.mem_toFinset.mp hv)
    exact mem_graphSupport_of_mem_walk_support w
      (Nat.lt_of_lt_of_le (by omega) hw.three_le_length) hv'
  have hsupp_card_eq : F.support.ncard = Fintype.card F.support := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hlen_le_supp : w.length ≤ Fintype.card F.support := by
    calc w.length = w.support.tail.length := by rw [List.length_tail, w.length_support]; omega
      _ = w.support.tail.toFinset.card := (List.toFinset_card_of_nodup hw.support_nodup).symm
      _ ≤ Fintype.card F.support := by
        have hinj : Function.Injective (fun x : w.support.tail.toFinset ↦
            (⟨x.val, htail_sub x.val x.property⟩ : F.support)) :=
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  have hlen_ge : k ≤ w.length := Nat.cast_le.mp (hkF.trans hw.egirth_le_length)
  have hsupp_fin : Fintype.card F.support ≤ k := hsupp_card_eq ▸ hsupp
  have hlen_eq : w.length = k := by omega
  have hsupp_eq_card : Fintype.card F.support = k := by omega
  have hsupp_set_eq : (w.support.tail.toFinset : Set V) = F.support := by
    let sSupp : Finset V := Finset.univ.filter fun v ↦ v ∈ F.support
    have hs_sub : w.support.tail.toFinset ⊆ sSupp := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail_sub v hv⟩
    have hs_card : sSupp.card = w.support.tail.toFinset.card := by
      have h1 : sSupp.card = Fintype.card F.support :=
        (Fintype.card_coe sSupp).symm.trans
          (Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp [sSupp]))
      rw [h1, hsupp_eq_card, List.toFinset_card_of_nodup hw.support_nodup, List.length_tail,
        w.length_support, Nat.add_sub_cancel, hlen_eq]
    have hfin_eq : w.support.tail.toFinset = sSupp :=
      Finset.eq_of_subset_of_card_le hs_sub hs_card.le
    ext v
    rw [Finset.mem_coe, hfin_eq]
    simp [sSupp]
  have hedgeF : F.edgeFinset = E := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet_of_subset
      (fun x hx ↦ SimpleGraph.mem_edgeFinset.mp (hE hx)), Finset.mem_coe]
  have he_sub : w.edges.toFinset ⊆ E := fun e he ↦ by
    rw [← hedgeF, SimpleGraph.mem_edgeFinset]
    exact w.edges_subset_edgeSet (List.mem_toFinset.mp he)
  have he_eq : E = w.edges.toFinset := by
    refine Finset.Subset.antisymm (fun e heE ↦ ?_) he_sub
    by_contra henot
    induction e using Sym2.ind with
    | _ u v =>
      have huv : F.Adj u v := SimpleGraph.mem_edgeFinset.mp (hedgeF ▸ heE)
      have hu_supp : u ∈ F.support := ⟨v, huv⟩
      have hv_supp : v ∈ F.support := ⟨u, huv.symm⟩
      have hu_w : u ∈ w.support := by
        have hu' : u ∈ w.support.tail.toFinset := by
          rw [← Finset.mem_coe, hsupp_set_eq]; exact hu_supp
        exact List.tail_subset w.support (List.mem_toFinset.mp hu')
      have hv_w : v ∈ w.support := by
        have hv' : v ∈ w.support.tail.toFinset := by
          rw [← Finset.mem_coe, hsupp_set_eq]; exact hv_supp
        exact List.tail_subset w.support (List.mem_toFinset.mp hv')
      let w' := w.rotate u hu_w
      have hw' : w'.IsCycle := hw.rotate hu_w
      have hw'_len : w'.length = k := (w.length_rotate u hu_w).trans hlen_eq
      have hnot_w' : s(u, v) ∉ w'.edges := by
        intro hmem
        exact henot (List.mem_toFinset.mpr ((w.rotate_edges u hu_w).mem_iff.mp hmem))
      have hv_w' : v ∈ w'.support := (w.mem_support_rotate_iff u hu_w).mpr hv_w
      let p₁ := w'.takeUntil v hv_w'
      let p₂ := w'.dropUntil v hv_w'
      have hp₁_path : p₁.IsPath := hw'.isPath_takeUntil hv_w'
      have hsum_len : p₁.length + p₂.length = k := by
        rw [← Walk.length_append, w'.take_spec hv_w', hw'_len]
      have hp₁_pos : 0 < p₁.length := by
        by_contra! hp10
        have heq0 : p₁.length = 0 := by omega
        have huv_eq : u = v := by
          cases hp1_eq : p₁ with
          | nil => rfl
          | cons _ _ => simp [hp1_eq] at heq0
        exact huv.ne huv_eq
      have hp₂_pos : 0 < p₂.length := by
        by_contra! hp20
        have heq0 : p₂.length = 0 := by omega
        have hvu_eq : v = u := by
          cases hp2_eq : p₂ with
          | nil => rfl
          | cons _ _ => simp [hp2_eq] at heq0
        exact huv.ne hvu_eq.symm
      have hp₁_ge2 : 2 ≤ p₁.length := by
        by_contra! hp1lt
        have hp1eq : p₁.length = 1 := by omega
        apply hnot_w'
        rw [← w'.take_spec hv_w', Walk.edges_append]
        exact List.mem_append_left _ (mem_edges_of_length_eq_one hp1eq)
      have hp₂_ge2 : 2 ≤ p₂.length := by
        by_contra! hp2lt
        have hp2eq : p₂.length = 1 := by omega
        apply hnot_w'
        rw [← w'.take_spec hv_w', Walk.edges_append, Sym2.eq_swap]
        exact List.mem_append_right _ (mem_edges_of_length_eq_one hp2eq)
      let q := Walk.cons huv.symm p₁
      have hnot_p1 : s(v, u) ∉ p₁.edges := by
        intro hmem
        apply hnot_w'
        rw [← w'.take_spec hv_w', Walk.edges_append, Sym2.eq_swap]
        exact List.mem_append_left _ hmem
      have hq_cyc : q.IsCycle := (Walk.cons_isCycle_iff p₁ huv.symm).mpr ⟨hp₁_path, hnot_p1⟩
      have hq_ge : k ≤ q.length := Nat.cast_le.mp (hkF.trans hq_cyc.egirth_le_length)
      have hq_len : q.length = p₁.length + 1 := rfl
      omega
  have hw_edge_card : E.card = k := by
    rw [he_eq, List.toFinset_card_of_nodup hw.edges_nodup, w.length_edges, hlen_eq]
  let wH : H.Walk a a := w.mapLe hFH
  have hwH : wH.IsCycle := hw.mapLe hFH
  let γ : SimpleCycle H := SimpleCycle.ofWalk wH hwH
  have hγ_mem : γ ∈ H.cyclesOfLength k := by
    rw [SimpleGraph.mem_cyclesOfLength, SimpleCycle.length_ofWalk, Walk.length_mapLe, hlen_eq]
  have hγ_edges : γ.edges = E := by
    rw [he_eq]
    ext e
    rw [SimpleCycle.mem_edges_ofWalk_iff, List.mem_toFinset, Walk.edges_mapLe_eq_edges]
  exact ⟨hw_edge_card, ⟨γ, hγ_mem, hγ_edges⟩,
    cycleGraph_eq_of_isCycle_of_edges_eq hk3 hw hlen_eq hsupp_set_eq
      (by convert hedgeF.trans he_eq)⟩

/-- The finset of edge subsets `E ⊆ H.edgeFinset` forming a non-acyclic subgraph `H[E]` with
at most `k` non-isolated vertices. -/
noncomputable def nonAcyclicEdgeSubsets {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (k : ℕ) : Finset (Finset (Sym2 V)) := by
  classical
  exact H.edgeFinset.powerset.filter fun E ↦
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support.ncard ≤ k ∧
      ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsAcyclic

/-- Definitional unfolding of `SimpleGraph.nonAcyclicEdgeSubsets`. -/
theorem nonAcyclicEdgeSubsets_def {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (k : ℕ) :
    H.nonAcyclicEdgeSubsets k = by
      classical
      exact H.edgeFinset.powerset.filter fun E ↦
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support.ncard ≤ k ∧
          ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsAcyclic := by
  rfl

/-- Membership characterization for `SimpleGraph.nonAcyclicEdgeSubsets`. -/
@[simp, grind =]
theorem mem_nonAcyclicEdgeSubsets {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (k : ℕ) (E : Finset (Sym2 V)) :
    E ∈ H.nonAcyclicEdgeSubsets k ↔
      E ⊆ H.edgeFinset ∧
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support.ncard ≤ k ∧
          ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsAcyclic := by
  classical
  rw [nonAcyclicEdgeSubsets]
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- When `(k : ℕ∞) ≤ H.egirth` (`3 ≤ k`), the edge subsets `E ⊆ H.edgeFinset` forming a
non-acyclic subgraph `H[E]` with `(H[E]).support.ncard ≤ k` coincide exactly with
`(H.cyclesOfLength k).image SimpleCycle.edges`. -/
theorem nonAcyclicEdgeSubsets_eq_image_cyclesOfLength
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {k : ℕ} (hk3 : 3 ≤ k) (hk : (k : ℕ∞) ≤ H.egirth) :
    H.nonAcyclicEdgeSubsets k = (H.cyclesOfLength k).image SimpleCycle.edges := by
  classical
  ext E
  rw [mem_nonAcyclicEdgeSubsets, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hsupp, hcyc⟩
    obtain ⟨-, ⟨γ, hγ, rfl⟩, -⟩ :=
      iso_cycleGraph_of_card_support_le_egirth hk3 hk hsub hsupp hcyc
    exact ⟨γ, hγ, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    rw [mem_cyclesOfLength] at hγ
    obtain ⟨a, w, hw, hγeq⟩ := γ.exists_ofWalk_eq
    have hw_len : w.length = k := by
      rw [← SimpleCycle.length_ofWalk w hw, hγeq, hγ]
    have hEsub : γ.edges ⊆ H.edgeFinset := fun e he ↦ by
      rw [← hγeq, SimpleCycle.mem_edges_ofWalk_iff] at he
      exact SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet he)
    let F := SimpleGraph.fromEdgeSet (γ.edges : Set (Sym2 V))
    have hFH : F ≤ H := fun u v huv ↦ by
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      exact SimpleGraph.mem_edgeFinset.mp (hEsub huv.1)
    have hwp : ∀ e ∈ w.edges, e ∈ F.edgeSet := fun e he ↦ by
      have hsubSet : (γ.edges : Set (Sym2 V)) ⊆ H.edgeSet := fun x hx ↦
        SimpleGraph.mem_edgeFinset.mp (hEsub hx)
      rw [SimpleGraph.edgeSet_fromEdgeSet_of_subset hsubSet, Finset.mem_coe, ← hγeq,
        SimpleCycle.mem_edges_ofWalk_iff]
      exact he
    let wF : F.Walk a a := w.transfer F hwp
    have hwf_edges : ∀ e ∈ wF.edges, e ∈ H.edgeSet := fun e he ↦
      SimpleGraph.edgeSet_mono hFH (wF.edges_subset_edgeSet he)
    have hmap_eq : wF.map ⟨id, fun {u v} h ↦ hFH h⟩ = w := by
      change wF.mapLe hFH = w
      rw [← Walk.transfer_eq_mapLe wF hwf_edges, Walk.transfer_transfer]
      exact w.transfer_self
    have hwF_cyc : wF.IsCycle := Walk.IsCycle.of_map (f := ⟨id, fun {u v} h ↦ hFH h⟩)
      (by rwa [hmap_eq])
    have hnot_acyc : ¬ F.IsAcyclic := not_isAcyclic_iff_exists_isCycle.mpr ⟨a, wF, hwF_cyc⟩
    have hsupp_sub : ∀ v : F.support, v.val ∈ w.support.tail.toFinset := by
      rintro ⟨v, x, hvx⟩
      have hsubSet : (γ.edges : Set (Sym2 V)) ⊆ H.edgeSet := fun z hz ↦
        SimpleGraph.mem_edgeFinset.mp (hEsub hz)
      have hmem : s(v, x) ∈ γ.edges := by
        rw [← Finset.mem_coe, ← SimpleGraph.edgeSet_fromEdgeSet_of_subset hsubSet,
          SimpleGraph.mem_edgeSet]
        exact hvx
      rw [← hγeq, SimpleCycle.mem_edges_ofWalk_iff] at hmem
      have hv_w : v ∈ w.support := w.fst_mem_support_of_mem_edges hmem
      cases hw_eq : w with
      | nil => exact False.elim (hw.ne_nil hw_eq)
      | cons _ q =>
        rw [hw_eq, Walk.support_cons, List.mem_cons] at hv_w
        rw [List.mem_toFinset, Walk.support_cons, List.tail_cons]
        rcases hv_w with rfl | hq
        · exact q.end_mem_support
        · exact hq
    have hcard_supp : F.support.ncard ≤ k := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      let f : F.support → w.support.tail.toFinset := fun v ↦ ⟨v.val, hsupp_sub v⟩
      have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      have hle := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_coe, List.toFinset_card_of_nodup hw.support_nodup, List.length_tail,
        w.length_support, Nat.add_sub_cancel, hw_len] at hle
      exact hle
    exact ⟨hEsub, hcard_supp, hnot_acyc⟩

end GirthRigidity

end SimpleGraph
