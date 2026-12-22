/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.MatroidConnectivity

/-!
# Graphic Binary Sums and Cycle-Space Formulas

This module proves:
1. Binary cycle-space characterization of `Graph.cycleMatroid` and binary deletion/contraction
   cycle-space formulas.
2. Closure of `Matroid.IsGraphic` under disjoint sums (`1`-sums) and valid binary `2`-sums.

## Main declarations

- `Matroid.graphIncVec`, `Matroid.cycleMatroid_eq_vectorMatroid_zmod_two`,
  `Matroid.mem_cycleMatroid_binaryCycleSpace_iff`: binary incidence representation of cycle
  matroids.
- `Matroid.mem_delete_binaryCycleSpace_iff`, `Matroid.mem_contract_binaryCycleSpace_iff`:
  deletion and contraction cycle-space formulas for finite binary matroids.
- `Matroid.IsGraphic.disjointSum`, `Matroid.IsGraphic.binarySum_of_isBinaryTwoSum`: graphicness
  closure under `1`-sums and valid binary `2`-sums.
-/

@[expose] public section

open Set Function Submodule
open scoped Graph symmDiff

namespace Matroid

/-! ### 1. Binary Cycle Spaces of Graphs and Minors -/

section BinaryGraphCycleSpace

variable {α β : Type*}

/-- Binary vertex-edge incidence vector of an edge `e` in a multigraph `G : Graph α β`: entry `1`
at both endpoints if `e` is a non-loop link of `G`, and `0` everywhere for loops or non-edges. -/
noncomputable def graphIncVec (G : Graph α β) (e : β) (v : α) : ZMod 2 := by
  classical exact if G.Inc e v ∧ ¬ G.IsLoopAt e v then 1 else 0

@[simp]
lemma graphIncVec_of_notMem {G : Graph α β} {e : β} (he : e ∉ E(G)) (v : α) :
    graphIncVec G e v = 0 := by
  classical
  simp only [graphIncVec, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  exact fun hinc ↦ (he hinc.edge_mem).elim

lemma graphIncVec_of_isLink {G : Graph α β} {e : β} {u w : α} (h : G.IsLink e u w) (v : α) :
    graphIncVec G e v =
      (by classical exact (if v = u then (1 : ZMod 2) else 0) + (if v = w then 1 else 0)) := by
  classical
  by_cases huw : u = w
  · subst huw
    have hloop : G.IsLoopAt e u := h
    by_cases hvu : v = u
    · subst hvu
      simp only [graphIncVec, hloop, not_true_eq_false, and_false, ↓reduceIte]
      decide
    · have hni : ¬ G.Inc e v := fun hi ↦ hvu ((hi.eq_or_eq_of_isLink h).elim id id)
      simp [graphIncVec, hni, hvu]
  · have hnl : ∀ x, ¬ G.IsLoopAt e x := fun x hl ↦ by
      have h1 : u = x := (h.left_eq_or_eq hl).elim id id
      have h2 : w = x := (h.symm.left_eq_or_eq hl).elim id id
      exact huw (h1.trans h2.symm)
    by_cases hvu : v = u
    · subst hvu
      simp [graphIncVec, h.inc_left, hnl, huw]
    · by_cases hvw : v = w
      · subst hvw
        simp [graphIncVec, h.inc_right, hnl, Ne.symm huw]
      · have hni : ¬ G.Inc e v := fun hi ↦ (hi.eq_or_eq_of_isLink h).elim hvu hvw
        simp [graphIncVec, hni, hvu, hvw]

lemma graphIncVec_sum_over_verts {G : Graph α β} [Fintype V(G)] (e : β) :
    ∑ v : V(G), graphIncVec G e v.val = 0 := by
  classical
  by_cases he : e ∈ E(G)
  · obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet he
    simp_rw [graphIncVec_of_isLink huw]
    rw [Finset.sum_add_distrib]
    have h1 : ∀ a : V(G),
        ∑ v : V(G), (if v.val = a.val then (1 : ZMod 2) else 0) = 1 := fun a ↦ by
      rw [Finset.sum_eq_single a
        (fun v _ hne ↦ by simp [show v.val ≠ a.val from fun h ↦ hne (Subtype.ext h)])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    rw [h1 ⟨u, huw.left_mem⟩, h1 ⟨w, huw.right_mem⟩]
    decide
  · exact Finset.sum_eq_zero fun v _ ↦ graphIncVec_of_notMem he v.val

private lemma zmod2_ne_zero_iff {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  revert x; decide

private lemma active_induce_props (G : Graph α β) [Finite E(G)] :
    let W : Set α := {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}
    W.Finite ∧ E(G.induce W) = E(G) ∧ (G.induce W).cycleMatroid = G.cycleMatroid := by
  classical
  dsimp only
  let W : Set α := {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}
  have hWfin : W.Finite := by
    choose x y hxy using fun e : E(G) ↦ G.exists_isLink_of_mem_edgeSet e.property
    exact (finite_iUnion fun e : E(G) ↦ (finite_singleton (y e)).insert (x e)).subset
      fun v ⟨_, e, heG, hv⟩ ↦
        mem_iUnion.mpr ⟨⟨e, heG⟩, by simpa using hv.eq_or_eq_of_isLink (hxy ⟨e, heG⟩)⟩
  have hEH : E(G.induce W) = E(G) := by
    ext e; simp only [Graph.edgeSet_induce, mem_ofPred_eq]
    refine ⟨fun ⟨_, _, hxy, _, _⟩ ↦ hxy.edge_mem, fun he ↦ ?_⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ⟨x, y, hxy, ⟨hxy.left_mem, e, he, hxy.inc_left⟩,
      ⟨hxy.right_mem, e, he, hxy.inc_right⟩⟩
  refine ⟨hWfin, hEH, ext_indep (by rw [Graph.cycleMatroid_ground, Graph.cycleMatroid_ground, hEH])
    fun I hIE ↦ ?_⟩
  rw [Graph.cycleMatroid_ground, hEH] at hIE
  rw [Graph.cycleMatroid_indep_iff, Graph.cycleMatroid_indep_iff, hEH,
    and_iff_right hIE, and_iff_right hIE]
  have hle : (G.induce W).restrict I ≤ G.restrict I :=
    Graph.restrict_mono_left (Graph.induce_le (X := W) fun _ h ↦ h.1) I
  refine ⟨fun hF ↦ Graph.isForest_def.mpr fun _ p hp ↦ ?_, fun hF ↦ hF.anti hle⟩
  have hpH : ∀ e, e ∈ p.edges → e ∈ E((G.induce W).restrict I) := fun e he ↦ by
    rw [Graph.edgeSet_restrict, hEH]; exact p.edges_subset_edgeSet he
  exact Graph.isForest_def.mp hF (p.transfer hle hpH)
    ((Graph.Walk.isCycle_transfer hle p hpH).mpr hp)

/-- Over `ZMod 2`, `G.cycleMatroid` equals the vector matroid of `graphIncVec G` on `E(G)`. -/
theorem cycleMatroid_eq_vectorMatroid_zmod_two (G : Graph α β) [Finite E(G)] :
    G.cycleMatroid = vectorMatroid (ZMod 2) (graphIncVec G) E(G) := by
  classical
  let W : Set α := {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}
  obtain ⟨hWfin, hEH, hH_mat⟩ := active_induce_props G
  let H : Graph α β := G.induce W
  refine ext_indep (by simp) fun I hIE ↦ ?_
  rw [Graph.cycleMatroid_ground] at hIE
  rw [Graph.cycleMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
  have hfor_H : (G.restrict I).IsForest ↔ (H.restrict I).IsForest := by
    have := congr_arg (fun M : Matroid β ↦ M.Indep I) hH_mat
    simpa [Graph.cycleMatroid_indep_iff, hEH, hIE] using this.symm
  rw [hfor_H]
  constructor
  · intro hF
    refine linearIndependent_iff'.mpr fun s c hsum e₀ he₀s ↦ by_contra fun hc₀ ↦ ?_
    let supp : Finset I := s.filter fun e ↦ c e ≠ 0
    let t : Set β := (↑) '' (supp : Set I)
    have ht_sub : t ⊆ E(H) := by rintro _ ⟨e, -, rfl⟩; exact hEH ▸ hIE e.property
    have ht_fin : t.Finite := supp.finite_toSet.image Subtype.val
    have ht_ne : t.Nonempty := ⟨e₀.val, e₀, Finset.mem_filter.mpr ⟨he₀s, hc₀⟩, rfl⟩
    have ht_for : (H.restrict t).IsForest :=
      hF.anti (H.restrict_mono_right (by rintro _ ⟨e, -, rfl⟩; exact e.property))
    -- Find a leaf vertex in `H.restrict t`
    let W' : Set α := {v ∈ V(H) | ∃ e ∈ t, H.Inc e v}
    have hW'sub : W' ⊆ V(H) := fun _ h ↦ h.1
    have hW'fin : W'.Finite := hWfin.subset hW'sub
    let K : Graph α β := (H.restrict t).induce W'
    have hEK : E(K) = t := by
      ext e; simp only [K, Graph.edgeSet_induce, Graph.restrict_isLink, mem_ofPred_eq]
      refine ⟨fun ⟨_, _, ⟨het, _⟩, _, _⟩ ↦ het, fun het ↦ ?_⟩
      obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet (ht_sub het)
      exact ⟨x, y, ⟨het, hxy⟩, ⟨hxy.left_mem, e, het, hxy.inc_left⟩,
        ⟨hxy.right_mem, e, het, hxy.inc_right⟩⟩
    have hK_for : K.IsForest := ht_for.anti (Graph.induce_le hW'sub)
    have : Finite V(K) := hW'fin.to_subtype; have : Finite E(K) := (hEK ▸ ht_fin).to_subtype
    let _ : Fintype V(K) := hW'fin.fintype
    have hc_pos : 1 ≤ K.componentCount := by
      obtain ⟨e, het⟩ := ht_ne
      obtain ⟨x, _, hxy⟩ := H.exists_isLink_of_mem_edgeSet (ht_sub het)
      have : Nonempty K.toSimpleGraph.ConnectedComponent :=
        ⟨K.toSimpleGraph.connectedComponentMk ⟨x, hxy.left_mem, e, het, hxy.inc_left⟩⟩
      have : Finite K.toSimpleGraph.ConnectedComponent :=
        Finite.of_equiv _ K.connectedComponentEquiv
      rw [Graph.componentCount_eq_natCard_toSimpleGraph]; exact Nat.card_pos
    have hfor_eq := hK_for.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    have hsum_deg := K.sum_degree_eq_two_mul_ncard_edgeSet
    have hcardV : Fintype.card V(K) = V(K).ncard := Set.fintypeCard_eq_ncard V(K)
    obtain ⟨v, hv_lt⟩ : ∃ v : V(K), K.degree v.val < 2 := by_contra fun hall ↦ by
      push Not at hall
      have hge : 2 * Fintype.card V(K) ≤ ∑ v : V(K), K.degree v.val :=
        (by simp [mul_comm] : 2 * Fintype.card V(K) = ∑ _v : V(K), 2).trans_le
          (Finset.sum_le_sum fun v _ ↦ hall v)
      omega
    have hinc_iff : ∀ e, K.Inc e v.val ↔ e ∈ t ∧ H.Inc e v.val := fun e ↦
      ⟨fun ⟨w, ⟨het, hvw⟩, _, _⟩ ↦ ⟨het, w, hvw⟩, fun ⟨het, w, hvw⟩ ↦
        ⟨w, ⟨het, hvw⟩, v.property, ⟨hvw.right_mem, e, het, hvw.inc_right⟩⟩⟩
    have hinc_fin : (K.incidenceSet v.val).Finite := (hEK ▸ ht_fin).subset fun _ h ↦ h.edge_mem
    have hdeg_ne0 : K.degree v.val ≠ 0 := fun h0 ↦ by
      rw [K.degree_eq_zero_iff hinc_fin] at h0; obtain ⟨-, e₁, he₁t, he₁v⟩ := v.property
      exact notMem_empty e₁ (h0 ▸ (hinc_iff e₁).mpr ⟨he₁t, he₁v⟩)
    obtain ⟨⟨e₁, he₁_inc, he₁_uniq⟩, _⟩ :=
      Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp
        ((K.isLeaf_iff_degree_eq_one hinc_fin).mpr (by omega))
    obtain ⟨⟨x₁, hx₁_supp, rfl⟩, he₁_Hinc⟩ := (hinc_iff e₁).mp he₁_inc
    have hvW : v.val ∈ W := v.property.1
    have hval := congr_fun hsum v.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    have hsum_supp : ∑ e ∈ supp, c e * graphIncVec G e.val v.val = 0 := by
      have h0 : ∑ e ∈ s.filter (fun e ↦ ¬ c e ≠ 0), c e * graphIncVec G e.val v.val = 0 :=
        Finset.sum_eq_zero fun e he ↦ by rw [not_not.mp (Finset.mem_filter.mp he).2, zero_mul]
      rw [← hval, ← Finset.sum_filter_add_sum_filter_not s (fun e ↦ c e ≠ 0), h0, add_zero]
    rw [Finset.sum_eq_single x₁ (fun e he hne ↦ by
      have hni : ¬ G.Inc e.val v.val := fun hinc ↦ by
        have hHinc : H.Inc e.val v.val := by
          obtain ⟨w, hvw⟩ := hinc
          exact ⟨w, hvw, hvW, ⟨hvw.right_mem, e.val, hIE e.property, hvw.inc_right⟩⟩
        exact hne (Subtype.ext (he₁_uniq e.val ((hinc_iff e.val).mpr ⟨⟨e, he, rfl⟩, hHinc⟩)))
      simp [graphIncVec, hni])
      (fun h ↦ (h hx₁_supp).elim), mul_eq_zero] at hsum_supp
    have hA0 : graphIncVec G x₁.val v.val = 0 :=
      hsum_supp.resolve_left (Finset.mem_filter.mp hx₁_supp).2
    have hnl : ¬ G.IsLoopAt x₁.val v.val := fun hl ↦
      ht_for.loopless.not_isLoopAt x₁.val v.val ⟨⟨x₁, hx₁_supp, rfl⟩, hl, hvW, hvW⟩
    have hGinc : G.Inc x₁.val v.val := let ⟨w, hvw⟩ := he₁_Hinc; ⟨w, hvw.1⟩
    simp [graphIncVec, hGinc, hnl] at hA0
  · intro hli
    refine Graph.isForest_def.mpr fun u p hp ↦ ?_
    have hwalk_sum : ∀ {a b : α} (q : (H.restrict I).Walk a b), q.IsTrail →
        ∀ v : α, ∑ e ∈ q.edges.toFinset, graphIncVec G e v =
          (if v = b then 1 else 0) + (if v = a then 1 else 0) := by
      intro a b q hq
      induction q with
      | nil =>
        intro v
        rw [Graph.Walk.edges_nil, List.toFinset_nil, Finset.sum_empty]
        split_ifs <;> decide
      | @cons a x b f hf r ih =>
        have hnodup : (f :: r.edges).Nodup := by
          simpa only [Graph.Walk.edges_cons] using (Graph.Walk.isTrail_def _).mp hq
        have hf_not_r : f ∉ r.edges := (List.nodup_cons.mp hnodup).1
        have hr_sum := ih ((Graph.Walk.isTrail_def _).mpr (List.nodup_cons.mp hnodup).2)
        intro v
        rw [Graph.Walk.edges_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hf_not_r),
          hr_sum v, graphIncVec_of_isLink hf.2.1 v]
        have h1 : (if v = a then (1 : ZMod 2) else 0) + (if v = x then 1 else 0) +
            ((if v = b then 1 else 0) + (if v = x then 1 else 0)) =
            (if v = b then 1 else 0) + (if v = a then 1 else 0) := by
          ring_nf
          have h2 : (2 : ZMod 2) = 0 := by decide
          simp [h2]
        exact h1
    let sp : Finset I := p.edges.toFinset.subtype (· ∈ I)
    have hsum0 : ∑ e ∈ sp, (1 : ZMod 2) • graphIncVec G e.val = 0 := by
      ext v
      simp only [Finset.sum_apply, one_smul, Pi.zero_apply]
      have heq : ∑ e ∈ sp, graphIncVec G e.val v = ∑ e ∈ p.edges.toFinset, graphIncVec G e v := by
        refine Finset.sum_bij (fun e _ ↦ e.val) (fun e he ↦ Finset.mem_subtype.mp he)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun e he ↦ ⟨⟨e, (p.edges_subset_edgeSet (List.mem_toFinset.mp he)).2⟩,
            Finset.mem_subtype.mpr he, rfl⟩)
          fun _ _ ↦ rfl
      rw [heq, hwalk_sum p hp.isTrail v]
      by_cases h : v = u
      · simp only [h, ↓reduceIte]; decide
      · simp [h]
    obtain ⟨f, hf_edges⟩ := List.exists_mem_of_ne_nil p.edges fun hnil ↦
      hp.not_nil (Graph.Walk.length_eq_zero_iff.mp (by simpa using congr_arg List.length hnil))
    exact one_ne_zero (linearIndependent_iff'.mp hli sp (fun _ ↦ 1) hsum0
      ⟨f, (p.edges_subset_edgeSet hf_edges).2⟩
      (Finset.mem_subtype.mpr (List.mem_toFinset.mpr hf_edges)))

/-- **Cycle-Space Uniqueness**: if a finite matroid `M` equals `ofBinaryCycleSpace M.E Z`, then
its canonical binary cycle space `M.binaryCycleSpace` coincides with `Z`. -/
theorem binaryCycleSpace_eq_of_ofBinaryCycleSpace_eq {M : Matroid α} [M.Finite]
    {Z : Submodule (ZMod 2) (M.E → ZMod 2)} (hEq : ofBinaryCycleSpace M.E Z = M) :
    M.binaryCycleSpace = Z := by
  classical
  have : Finite M.E := M.ground_finite.to_subtype
  have hbin : M.IsBinary := hEq ▸ isBinary_ofBinaryCycleSpace M.E Z
  have hle : M.binaryCycleSpace ≤ Z := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨C, hC, -, hz⟩
    have hCE : C ⊆ M.E := hC.subset_ground
    have hdep : ¬ (ofBinaryCycleSpace M.E Z).Indep C := by rw [hEq]; exact hC.not_indep
    rw [ofBinaryCycleSpace_indep_iff, and_iff_right hCE] at hdep
    push Not at hdep
    obtain ⟨w, hwZ, hsupp, hwne⟩ := hdep
    have hw_eq : w = z := funext fun e ↦ by
      by_cases heC : e.val ∈ C
      · have hw_ne : w e ≠ 0 := fun hwe0 ↦ by
          have hind : (ofBinaryCycleSpace M.E Z).Indep (C \ {e.val}) := by
            rw [hEq]; exact hC.sdiff_singleton_indep heC
          exact hwne ((ofBinaryCycleSpace_indep_iff.mp hind).2 w hwZ fun f hf ↦
            ⟨hsupp f hf, fun hfe ↦ hf (by rwa [show f = e from Subtype.ext hfe])⟩)
        simp only [hz e, heC, ↓reduceIte, zmod2_ne_zero_iff.mp hw_ne]
      · have hw0 : w e = 0 := by_contra fun hne ↦ heC (hsupp e hne)
        simp only [hz e, heC, ↓reduceIte, hw0]
    exact hw_eq ▸ hwZ
  have hdim1 := ofBinaryCycleSpace_rank_add_finrank (E := M.E) M.binaryCycleSpace
  have hdim2 := ofBinaryCycleSpace_rank_add_finrank (E := M.E) Z
  rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin] at hdim1
  rw [hEq] at hdim2
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- **Euler's binary cycle-space characterization**: on a finite graph `G`, a binary edge vector
`z : G.cycleMatroid.E → ZMod 2` lies in `G.cycleMatroid.binaryCycleSpace` if and only if every
vertex `v` has even `z`-weighted degree (`∑ e, z e * graphIncVec G e v = 0`). -/
theorem mem_cycleMatroid_binaryCycleSpace_iff (G : Graph α β) [Fintype G.cycleMatroid.E]
    {z : G.cycleMatroid.E → ZMod 2} :
    z ∈ G.cycleMatroid.binaryCycleSpace ↔
      ∀ v : α, ∑ e : G.cycleMatroid.E, z e * graphIncVec G e.val v = 0 := by
  classical
  have hEG_fin : E(G).Finite := by
    rw [← Graph.cycleMatroid_ground]; exact Set.toFinite G.cycleMatroid.E
  have : Finite E(G) := hEG_fin.to_subtype
  have hMfin : G.cycleMatroid.Finite := ⟨Set.toFinite _⟩
  let Z : Submodule (ZMod 2) (G.cycleMatroid.E → ZMod 2) :=
    { carrier := {w | ∀ v : α, ∑ e : G.cycleMatroid.E, w e * graphIncVec G e.val v = 0}
      add_mem' := fun {x y} hx hy v ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx v, hy v, add_zero]
      zero_mem' := fun v ↦ by simp
      smul_mem' := fun c {x} hx v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx v, mul_zero] }
  have hEq : ofBinaryCycleSpace G.cycleMatroid.E Z = G.cycleMatroid := by
    refine ext_indep (by rw [ofBinaryCycleSpace_ground]) fun I hIE ↦ ?_
    rw [ofBinaryCycleSpace_ground] at hIE
    have hIE' : I ⊆ E(G) := by rwa [Graph.cycleMatroid_ground] at hIE
    have hMv := congr_arg (fun N : Matroid β ↦ N.Indep I) (cycleMatroid_eq_vectorMatroid_zmod_two G)
    rw [ofBinaryCycleSpace_indep_iff, and_iff_right hIE, hMv, vectorMatroid_indep_iff,
      and_iff_right hIE']
    let _ : Fintype I := (Set.toFinite G.cycleMatroid.E |>.subset hIE).fintype
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro hZ g hsum x
      let w : G.cycleMatroid.E → ZMod 2 := fun e ↦ if h : e.val ∈ I then g ⟨e.val, h⟩ else 0
      have hwZ : w ∈ Z := fun v ↦ by
        have hv := congr_fun hsum v
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun e : G.cycleMatroid.E ↦ e.val ∈ I)]
        have h0 : ∑ e ∈ Finset.univ.filter (fun e : G.cycleMatroid.E ↦ ¬ e.val ∈ I),
            w e * graphIncVec G e.val v = 0 :=
          Finset.sum_eq_zero fun e he ↦ by simp [w, (Finset.mem_filter.mp he).2]
        rw [h0, add_zero, ← hv]
        exact Finset.sum_bij (fun e he ↦ ⟨e.val, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun y _ ↦ ⟨⟨y.val, hIE y.property⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, Subtype.ext rfl⟩)
          fun e he ↦ by simp [w, (Finset.mem_filter.mp he).2]
      have hw0 := hZ w hwZ fun e he ↦ by
        by_contra hn; exact he (by simp [w, hn])
      have := congr_fun hw0 ⟨x.val, hIE x.property⟩
      simpa [w, x.property] using this
    · intro hli w hwZ hsupp
      let g : I → ZMod 2 := fun x ↦ w ⟨x.val, hIE x.property⟩
      have hsum : ∑ x : I, g x • graphIncVec G x.val = 0 := by
        ext v
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hv := hwZ v
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun e : G.cycleMatroid.E ↦ e.val ∈ I)] at hv
        have h0 : ∑ e ∈ Finset.univ.filter (fun e : G.cycleMatroid.E ↦ ¬ e.val ∈ I),
            w e * graphIncVec G e.val v = 0 :=
          Finset.sum_eq_zero fun e he ↦ by
            have hwe : w e = 0 := by_contra fun hne ↦ (Finset.mem_filter.mp he).2 (hsupp e hne)
            rw [hwe, zero_mul]
        rw [h0, add_zero] at hv
        rw [← hv]
        exact Finset.sum_bij (fun x _ ↦ ⟨x.val, hIE x.property⟩)
          (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun e he ↦ ⟨⟨e.val, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          fun _ _ ↦ rfl
      have hg0 := hli g hsum
      ext e
      by_cases he : e.val ∈ I
      · exact hg0 ⟨e.val, he⟩
      · exact by_contra fun hne ↦ he (hsupp e hne)
  rw [binaryCycleSpace_eq_of_ofBinaryCycleSpace_eq hEq]
  rfl

/-- Deletion cycle space of a finite binary matroid: `z ∈ (M ＼ D).binaryCycleSpace` iff its
zero-extension to `M.E` lies in `M.binaryCycleSpace`. -/
theorem mem_delete_binaryCycleSpace_iff {M : Matroid α} [M.Finite] (hbin : M.IsBinary)
    (D : Set α) {z : (M ＼ D).E → ZMod 2} :
    z ∈ (M ＼ D).binaryCycleSpace ↔
      (fun e : M.E ↦ by classical exact if h : e.val ∈ (M ＼ D).E then z ⟨e.val, h⟩ else 0) ∈
        M.binaryCycleSpace := by
  classical
  have hDsub : (M ＼ D).E ⊆ M.E := by rw [delete_ground]; exact sdiff_subset
  have : Finite M.E := M.ground_finite.to_subtype
  have : Finite (M ＼ D).E := (M ＼ D).ground_finite.to_subtype
  let Z' : Submodule (ZMod 2) ((M ＼ D).E → ZMod 2) :=
    { carrier := {w | (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then w ⟨e.val, h⟩ else 0) ∈
        M.binaryCycleSpace}
      add_mem' := fun {x y} hx hy ↦ by
        change (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then (x + y) ⟨e.val, h⟩ else 0) ∈
          M.binaryCycleSpace
        have heq : (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then (x + y) ⟨e.val, h⟩ else 0) =
            (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then x ⟨e.val, h⟩ else 0) +
            (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then y ⟨e.val, h⟩ else 0) := by
          ext e; by_cases h : e.val ∈ (M ＼ D).E <;>
            simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
        rw [heq]; exact M.binaryCycleSpace.add_mem hx hy
      zero_mem' := by
        change (fun e : M.E ↦
            if h : e.val ∈ (M ＼ D).E then (0 : (M ＼ D).E → ZMod 2) ⟨e.val, h⟩ else 0) ∈
          M.binaryCycleSpace
        have heq : (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then
            (0 : (M ＼ D).E → ZMod 2) ⟨e.val, h⟩ else 0) = 0 := by
          ext e; by_cases h : e.val ∈ (M ＼ D).E <;> simp only [h, ↓reduceDIte, Pi.zero_apply]
        rw [heq]; exact M.binaryCycleSpace.zero_mem
      smul_mem' := fun c {x} hx ↦ by
        change (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then (c • x) ⟨e.val, h⟩ else 0) ∈
          M.binaryCycleSpace
        have heq : (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then (c • x) ⟨e.val, h⟩ else 0) =
            c • (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then x ⟨e.val, h⟩ else 0) := by
          ext e; by_cases h : e.val ∈ (M ＼ D).E <;>
            simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_zero]
        rw [heq]; exact M.binaryCycleSpace.smul_mem c hx }
  have hEq : ofBinaryCycleSpace (M ＼ D).E Z' = M ＼ D := by
    refine ext_indep (ofBinaryCycleSpace_ground _ _) fun I hI ↦ ?_
    rw [ofBinaryCycleSpace_ground] at hI
    have hIE : I ⊆ M.E := hI.trans hDsub
    have hdisj : Disjoint I D := by
      rw [delete_ground] at hI; exact disjoint_left.mpr fun x hx ↦ (hI hx).2
    rw [ofBinaryCycleSpace_indep_iff, and_iff_right hI, delete_indep_iff, and_iff_left hdisj]
    have hM := congr_arg (fun N : Matroid α ↦ N.Indep I)
      (ofBinaryCycleSpace_binaryCycleSpace_eq hbin)
    rw [← hM, ofBinaryCycleSpace_indep_iff, and_iff_right hIE]
    constructor
    · intro hZ' w hw hsupp
      let z' : (M ＼ D).E → ZMod 2 := fun e ↦ w ⟨e.val, hDsub e.property⟩
      have hz'_eq : (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then z' ⟨e.val, h⟩ else 0) = w := by
        ext e; by_cases h : e.val ∈ (M ＼ D).E
        · simp only [h, ↓reduceDIte, z']
        · simp only [h, ↓reduceDIte]
          exact (by_contra fun hne ↦ h (hI (hsupp e hne))).symm
      have hz'mem : z' ∈ Z' := by change _ ∈ M.binaryCycleSpace; rwa [hz'_eq]
      have hz'0 := hZ' z' hz'mem fun e he ↦ hsupp ⟨e.val, hDsub e.property⟩ he
      rw [← hz'_eq, hz'0]; ext e; by_cases h : e.val ∈ (M ＼ D).E <;>
        simp only [h, ↓reduceDIte, Pi.zero_apply]
    · intro hM' w hw hsupp
      have h0 := hM' _ hw fun e he ↦ by
        by_cases h : e.val ∈ (M ＼ D).E
        · simp only [h, ↓reduceDIte] at he
          exact hsupp ⟨e.val, h⟩ he
        · simp only [h, ↓reduceDIte, ne_eq, not_true_eq_false] at he
      ext e
      have h1 := congr_fun h0 ⟨e.val, hDsub e.property⟩
      simp only [e.property, ↓reduceDIte, Pi.zero_apply] at h1
      exact h1
  rw [binaryCycleSpace_eq_of_ofBinaryCycleSpace_eq hEq]
  rfl

/-- Contraction cycle space of a finite binary matroid: `z ∈ (M ／ C).binaryCycleSpace` iff `z` is
the restriction of some `w ∈ M.binaryCycleSpace` to `(M ／ C).E`. -/
theorem mem_contract_binaryCycleSpace_iff {M : Matroid α} [M.Finite] (hbin : M.IsBinary)
    (C : Set α) {z : (M ／ C).E → ZMod 2} :
    z ∈ (M ／ C).binaryCycleSpace ↔
      ∃ w ∈ M.binaryCycleSpace, ∀ e : (M ／ C).E, w ⟨e.val, e.property.1⟩ = z e := by
  classical
  have hCsub : (M ／ C).E ⊆ M.E := by rw [contract_ground]; exact sdiff_subset
  have : Finite M.E := M.ground_finite.to_subtype
  have : Finite (M ／ C).E := (M ／ C).ground_finite.to_subtype
  let _ : Fintype M.E := Fintype.ofFinite M.E
  let res : (M.E → ZMod 2) →ₗ[ZMod 2] ((M ／ C).E → ZMod 2) :=
    { toFun := fun w e ↦ w ⟨e.val, e.property.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Z' : Submodule (ZMod 2) ((M ／ C).E → ZMod 2) := M.binaryCycleSpace.map res
  have hmemZ' : ∀ w, w ∈ Z' ↔
      ∃ u ∈ M.binaryCycleSpace, ∀ e : (M ／ C).E, u ⟨e.val, e.property.1⟩ = w e :=
    fun w ↦ by simp only [Z', Submodule.mem_map, res, LinearMap.coe_mk, AddHom.coe_mk, funext_iff]
  have hEq : ofBinaryCycleSpace (M ／ C).E Z' = M ／ C := by
    refine ext_indep (ofBinaryCycleSpace_ground _ _) fun I hI ↦ ?_
    rw [ofBinaryCycleSpace_ground] at hI
    obtain ⟨J, hJ⟩ := M.exists_isBasis' C
    have hCI_disj : Disjoint C I := by
      rw [contract_ground] at hI
      exact disjoint_right.mpr fun x hxI ↦ (hI hxI).2
    have hIUJ : I ∪ J ⊆ M.E := union_subset (hI.trans hCsub) hJ.indep.subset_ground
    rw [ofBinaryCycleSpace_indep_iff, and_iff_right hI, hJ.contract_indep_iff,
      and_iff_left hCI_disj]
    have hM := congr_arg (fun N : Matroid α ↦ N.Indep (I ∪ J))
      (ofBinaryCycleSpace_binaryCycleSpace_eq hbin)
    rw [← hM, ofBinaryCycleSpace_indep_iff, and_iff_right hIUJ]
    constructor
    · intro hZ' w hw hsupp
      have hres_supp : ∀ e : (M ／ C).E, res w e ≠ 0 → e.val ∈ I := fun e he ↦
        (hsupp ⟨e.val, e.property.1⟩ he).elim id fun heJ ↦ (e.property.2 (hJ.subset heJ)).elim
      have hres0 : res w = 0 := hZ' (res w) ⟨w, hw, rfl⟩ hres_supp
      have hMJ := congr_arg (fun N : Matroid α ↦ N.Indep J)
        (ofBinaryCycleSpace_binaryCycleSpace_eq hbin)
      have hJind : (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep J := hMJ.symm ▸ hJ.indep
      refine (ofBinaryCycleSpace_indep_iff.mp hJind).2 w hw fun e he ↦ ?_
      rcases hsupp e he with heI | heJ
      · have heC : e.val ∈ (M ／ C).E := hI heI
        have h0 := congr_fun hres0 ⟨e.val, heC⟩
        exact (he h0).elim
      · exact heJ
    · intro hM' u hu hsupp
      obtain ⟨w, hw, rfl⟩ := hu
      suffices hcancel : ∀ n : ℕ, ∀ v ∈ M.binaryCycleSpace,
          (∀ e : (M ／ C).E, res v e ≠ 0 → e.val ∈ I) →
          (Finset.univ.filter fun e : M.E ↦ e.val ∈ C ∧ e.val ∉ J ∧ v e ≠ 0).card = n →
          res v = 0 by
        exact hcancel _ w hw hsupp rfl
      intro n
      induction n with
      | zero =>
        intro v hv hvI hcard0
        have hv_supp : ∀ e : M.E, v e ≠ 0 → e.val ∈ I ∪ J := fun e he ↦ by
          by_cases heC : e.val ∈ C
          · by_cases heJ : e.val ∈ J
            · exact Or.inr heJ
            · have hmem : e ∈ Finset.univ.filter (fun e : M.E ↦ e.val ∈ C ∧ e.val ∉ J ∧ v e ≠ 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC, heJ, he⟩
              rw [Finset.card_eq_zero.mp hcard0] at hmem; simp at hmem
          · exact Or.inl (hvI ⟨e.val, e.property, heC⟩ he)
        have hv0 := hM' v hv hv_supp
        rw [hv0, map_zero]
      | succ k ih =>
        intro v hv hvI hcard
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega :
          0 < (Finset.univ.filter fun e : M.E ↦ e.val ∈ C ∧ e.val ∉ J ∧ v e ≠ 0).card)
        obtain ⟨-, he₀C, he₀J, hve₀⟩ := Finset.mem_filter.mp he₀
        have hdep : M.Dep (insert e₀.val J) := by
          refine ⟨fun hind ↦ he₀J ?_, insert_subset e₀.property hJ.indep.subset_ground⟩
          have hss : insert e₀.val J ⊆ C := insert_subset he₀C hJ.subset
          exact hJ.eq_of_subset_indep hind (subset_insert _ _) hss ▸ mem_insert _ _
        obtain ⟨K, hKsub, hK⟩ := hdep.exists_isCircuit_subset
        have he₀K : e₀.val ∈ K := by_contra fun hn ↦
          hK.not_indep (hJ.indep.subset fun x hx ↦
            (hKsub hx).elim (fun h ↦ (hn (h ▸ hx)).elim) id)
        let zK : M.E → ZMod 2 := fun e ↦ if e.val ∈ K then 1 else 0
        have hzK_mem : zK ∈ M.binaryCycleSpace :=
          Submodule.subset_span ⟨K, hK, M.ground_finite.subset hK.subset_ground, fun _ ↦ rfl⟩
        have hres_zK : res zK = 0 := by
          ext e
          have heK : e.val ∉ K :=
              fun h ↦ e.property.2 ((hKsub h).elim (· ▸ he₀C) (fun hj ↦ hJ.subset hj))
          change zK ⟨e.val, e.property.1⟩ = 0
          simp [zK, heK]
        have hres_eq : res (v + zK) = res v := by rw [map_add, hres_zK, add_zero]
        have hcard_lt : (Finset.univ.filter fun e : M.E ↦
            e.val ∈ C ∧ e.val ∉ J ∧ (v + zK) e ≠ 0).card = k := by
          have hsub : (Finset.univ.filter fun e : M.E ↦
              e.val ∈ C ∧ e.val ∉ J ∧ (v + zK) e ≠ 0) =
              (Finset.univ.filter fun e : M.E ↦ e.val ∈ C ∧ e.val ∉ J ∧ v e ≠ 0).erase e₀ := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              Pi.add_apply]
            constructor
            · rintro ⟨heC, heJ, hne⟩
              have hne0 : e ≠ e₀ := fun h ↦ by
                rw [h] at hne
                have hv1 : v e₀ = 1 := zmod2_ne_zero_iff.mp hve₀
                have hz1 : zK e₀ = 1 := by simp [zK, he₀K]
                rw [hv1, hz1] at hne
                exact hne (by decide)
              refine ⟨hne0, heC, heJ, ?_⟩
              have heK : e.val ∉ K := fun h ↦ (hKsub h).elim
                (fun h1 ↦ hne0 (Subtype.ext h1)) heJ
              simpa [zK, heK] using hne
            · rintro ⟨hne0, heC, heJ, hvne⟩
              have heK : e.val ∉ K := fun h ↦ (hKsub h).elim
                (fun h1 ↦ hne0 (Subtype.ext h1)) heJ
              exact ⟨heC, heJ, by simpa [zK, heK] using hvne⟩
          rw [hsub, Finset.card_erase_of_mem he₀, hcard]; omega
        rw [← hres_eq]
        exact ih (v + zK) (M.binaryCycleSpace.add_mem hv hzK_mem)
          (by rwa [hres_eq]) hcard_lt
  rw [binaryCycleSpace_eq_of_ofBinaryCycleSpace_eq hEq, hmemZ']

end BinaryGraphCycleSpace

/-! ### 2. Closure of `IsGraphic` Under 1-Sums and Valid Binary 2-Sums -/

section GraphicSums

variable {α : Type*}

/-- Disjoint direct sums (`1`-sums) of graphic matroids are graphic. -/
theorem IsGraphic.disjointSum {M₁ M₂ : Matroid α} (hdisj : Disjoint M₁.E M₂.E)
    (h₁ : M₁.IsGraphic) (h₂ : M₂.IsGraphic) : (M₁.disjointSum M₂ hdisj).IsGraphic := by
  classical
  obtain ⟨G₁, rfl⟩ := h₁
  obtain ⟨G₂, rfl⟩ := h₂
  have hEdisj : Disjoint E(G₁) E(G₂) := by simpa using hdisj
  let G : Graph ((α × Bool) ⊕ (α × Bool)) α :=
    { vertexSet := Sum.inl '' V(G₁) ∪ Sum.inr '' V(G₂)
      edgeSet := E(G₁) ∪ E(G₂)
      IsLink := fun e u v ↦
        (∃ u₁ v₁, u = Sum.inl u₁ ∧ v = Sum.inl v₁ ∧ G₁.IsLink e u₁ v₁) ∨
        (∃ u₂ v₂, u = Sum.inr u₂ ∧ v = Sum.inr v₂ ∧ G₂.IsLink e u₂ v₂)
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.elim
        (fun ⟨u₁, v₁, hu, hv, hl⟩ ↦ Or.inl ⟨v₁, u₁, hv, hu, hl.symm⟩)
        (fun ⟨u₂, v₂, hu, hv, hl⟩ ↦ Or.inr ⟨v₂, u₂, hv, hu, hl.symm⟩)⟩
      eq_or_eq_of_isLink_of_isLink := fun e _ _ _ _ h₁ h₂ ↦ by
        rcases h₁ with ⟨u₁, v₁, rfl, rfl, hl₁⟩ | ⟨u₁, v₁, rfl, rfl, hl₁⟩ <;>
        rcases h₂ with ⟨u₂, v₂, rfl, rfl, hl₂⟩ | ⟨u₂, v₂, rfl, rfl, hl₂⟩
        · exact (hl₁.left_eq_or_eq hl₂).elim (Or.inl ∘ congr_arg Sum.inl)
            (Or.inr ∘ congr_arg Sum.inl)
        · exact (disjoint_left.mp hEdisj hl₁.edge_mem hl₂.edge_mem).elim
        · exact (disjoint_left.mp hEdisj hl₂.edge_mem hl₁.edge_mem).elim
        · exact (hl₁.left_eq_or_eq hl₂).elim (Or.inl ∘ congr_arg Sum.inr)
            (Or.inr ∘ congr_arg Sum.inr)
      edge_mem_iff_exists_isLink := fun e ↦ ⟨fun he ↦ he.elim
        (fun h1 ↦ let ⟨u, v, huv⟩ := G₁.exists_isLink_of_mem_edgeSet h1
          ⟨Sum.inl u, Sum.inl v, Or.inl ⟨u, v, rfl, rfl, huv⟩⟩)
        (fun h2 ↦ let ⟨u, v, huv⟩ := G₂.exists_isLink_of_mem_edgeSet h2
          ⟨Sum.inr u, Sum.inr v, Or.inr ⟨u, v, rfl, rfl, huv⟩⟩),
        fun ⟨_, _, h⟩ ↦ h.elim (fun ⟨_, _, _, _, hl⟩ ↦ Or.inl hl.edge_mem)
          (fun ⟨_, _, _, _, hl⟩ ↦ Or.inr hl.edge_mem)⟩
      left_mem_of_isLink := fun _ _ _ h ↦ h.elim
        (fun ⟨u₁, _, hu, _, hl⟩ ↦ Or.inl ⟨u₁, hl.left_mem, hu.symm⟩)
        (fun ⟨u₂, _, hu, _, hl⟩ ↦ Or.inr ⟨u₂, hl.left_mem, hu.symm⟩) }
  suffices hEq : G₁.cycleMatroid.disjointSum G₂.cycleMatroid hdisj = G.cycleMatroid from
    hEq ▸ IsGraphic.of_cycleMatroid G
  refine ext_indep (by simp [G]) fun I hIE ↦ ?_
  rw [disjointSum_ground_eq, Graph.cycleMatroid_ground, Graph.cycleMatroid_ground] at hIE
  rw [disjointSum_indep_iff, Graph.cycleMatroid_indep_iff, Graph.cycleMatroid_indep_iff,
    Graph.cycleMatroid_indep_iff, Graph.cycleMatroid_ground, Graph.cycleMatroid_ground,
    and_iff_left hIE, and_iff_right hIE, and_iff_right inter_subset_right,
    and_iff_right inter_subset_right]
  have hle1 : (G₁.restrict (I ∩ E(G₁))).map Sum.inl ≤ G.restrict I :=
    ⟨by rintro _ ⟨u, hu, rfl⟩; exact Or.inl ⟨u, hu, rfl⟩,
     by rintro e _ _ ⟨u, v, ⟨heI, huv⟩, rfl, rfl⟩
        exact ⟨heI.1, Or.inl ⟨u, v, rfl, rfl, huv⟩⟩⟩
  have hle2 : (G₂.restrict (I ∩ E(G₂))).map Sum.inr ≤ G.restrict I :=
    ⟨by rintro _ ⟨u, hu, rfl⟩; exact Or.inr ⟨u, hu, rfl⟩,
     by rintro e _ _ ⟨u, v, ⟨heI, huv⟩, rfl, rfl⟩
        exact ⟨heI.1, Or.inr ⟨u, v, rfl, rfl, huv⟩⟩⟩
  constructor
  · rintro ⟨hF₁, hF₂⟩
    have hside : ∀ {H : Graph (α × Bool) α} {f : (α × Bool) → (α × Bool) ⊕ (α × Bool)},
        Injective f → H.IsForest →
        (∀ e u₁ y, (G.restrict I).IsLink e (f u₁) y →
          ∃ v₁, y = f v₁ ∧ H.IsLink e u₁ v₁) →
        ∀ x₁ (p : (G.restrict I).Walk (f x₁) (f x₁)), p.IsCycle → False := by
      intro H f hf hFH hlift x₁ p hp
      have hwalk : ∀ {a b : (α × Bool) ⊕ (α × Bool)} (q : (G.restrict I).Walk a b),
          ∀ a₁, a = f a₁ →
            ∃ (b₁ : α × Bool) (hb : b = f b₁) (q₁ : H.Walk a₁ b₁),
              q₁.edges = q.edges ∧ q₁.support.map f = q.support := by
        intro a b q
        induction q with
        | nil =>
          intro a₁ rfl
          exact ⟨a₁, rfl, .nil, by simp [Graph.Walk.edges_nil], by simp [Graph.Walk.support_nil]⟩
        | @cons a y b e he r ih =>
          intro a₁ rfl
          obtain ⟨v₁, rfl, hl⟩ := hlift e a₁ y he
          obtain ⟨b₁, hb, r₁, hr_e, hr_s⟩ := ih v₁ rfl
          exact ⟨b₁, hb, .cons e hl r₁,
            by rw [Graph.Walk.edges_cons, Graph.Walk.edges_cons, hr_e],
            by rw [Graph.Walk.support_cons, Graph.Walk.support_cons, List.map_cons, hr_s]⟩
      obtain ⟨b₁, hb, p₁, hp_e, hp_s⟩ := hwalk p x₁ rfl
      obtain rfl : b₁ = x₁ := (hf hb).symm
      have hp₁_cyc : p₁.IsCycle := by
        rw [Graph.Walk.isCycle_def] at hp ⊢
        refine ⟨fun hnil ↦ hp.1 (by
            subst hnil
            cases p with
            | nil => rfl
            | cons e h r =>
              rw [Graph.Walk.edges_nil, Graph.Walk.edges_cons] at hp_e
              cases hp_e),
          by rw [hp_e]; exact hp.2.1,
          by
            have hnod := hp.2.2
            have htm : ∀ l : List (α × Bool), (l.map f).tail = l.tail.map f := fun l ↦ by
              cases l <;> rfl
            rw [← hp_s, htm] at hnod
            exact List.Nodup.of_map f hnod⟩
      exact Graph.isForest_def.mp hFH p₁ hp₁_cyc
    refine Graph.isForest_def.mpr fun x p hp ↦ ?_
    cases x with
    | inl x₁ =>
      exact hside Sum.inl_injective hF₁ (fun e u₁ y he ↦ by
        rcases he.2 with ⟨a₁, b₁, hu, rfl, hl⟩ | ⟨_, _, hu, _, _⟩
        · obtain rfl : u₁ = a₁ := Sum.inl.inj hu
          exact ⟨b₁, rfl, ⟨he.1, hl.edge_mem⟩, hl⟩
        · cases hu) x₁ p hp
    | inr x₂ =>
      exact hside Sum.inr_injective hF₂ (fun e u₂ y he ↦ by
        rcases he.2 with ⟨_, _, hu, _, _⟩ | ⟨a₂, b₂, hu, rfl, hl⟩
        · cases hu
        · obtain rfl : u₂ = a₂ := Sum.inr.inj hu
          exact ⟨b₂, rfl, ⟨he.1, hl.edge_mem⟩, hl⟩) x₂ p hp
  · intro hFG
    have hmap_for : ∀ {H : Graph (α × Bool) α} {f : (α × Bool) → (α × Bool) ⊕ (α × Bool)},
        Injective f → H.map f ≤ G.restrict I → H.IsForest := fun {H f} hf hle ↦ by
      have hF : (H.map f).IsForest := hFG.anti hle
      refine Graph.isForest_def.mpr fun x p hp ↦ ?_
      have hwalk : ∀ {a b : α × Bool} (q : H.Walk a b),
          ∃ q' : (H.map f).Walk (f a) (f b), q'.edges = q.edges ∧ q'.support = q.support.map f := by
        intro a b q
        induction q with
        | nil =>
          exact ⟨.nil, by simp [Graph.Walk.edges_nil], by simp [Graph.Walk.support_nil]⟩
        | @cons a y b e he r ih =>
          obtain ⟨r', hr_e, hr_s⟩ := ih
          refine ⟨.cons e (by rw [Graph.map_isLink]; exact ⟨a, y, he, rfl, rfl⟩) r',
            by rw [Graph.Walk.edges_cons, Graph.Walk.edges_cons, hr_e],
            by rw [Graph.Walk.support_cons, Graph.Walk.support_cons, List.map_cons, hr_s]⟩
      obtain ⟨p', hp_e, hp_s⟩ := hwalk p
      have hp'_cyc : p'.IsCycle := by
        rw [Graph.Walk.isCycle_def] at hp ⊢
        refine ⟨fun hnil ↦ hp.1 (by
            subst hnil
            cases p with
            | nil => rfl
            | cons e h r =>
              rw [Graph.Walk.edges_nil, Graph.Walk.edges_cons] at hp_e
              cases hp_e),
          by rw [hp_e]; exact hp.2.1,
          by
            have htm : ∀ l : List (α × Bool), (l.map f).tail = l.tail.map f := fun l ↦ by
              cases l <;> rfl
            rw [hp_s, htm]
            exact hp.2.2.map hf⟩
      exact Graph.isForest_def.mp hF p' hp'_cyc
    exact ⟨hmap_for Sum.inl_injective hle1, hmap_for Sum.inr_injective hle2⟩

private lemma ofBinaryCycleSpace_congr {E₁ E₂ : Set α} [Finite E₁] [Finite E₂]
    {Z₁ : Submodule (ZMod 2) (E₁ → ZMod 2)} {Z₂ : Submodule (ZMod 2) (E₂ → ZMod 2)}
    (hE : E₁ = E₂)
    (hZ : ∀ z : E₂ → ZMod 2, (fun e : E₁ ↦ z ⟨e.val, hE ▸ e.property⟩) ∈ Z₁ ↔ z ∈ Z₂) :
    ofBinaryCycleSpace E₁ Z₁ = ofBinaryCycleSpace E₂ Z₂ := by
  refine ext_indep (by rw [ofBinaryCycleSpace_ground, ofBinaryCycleSpace_ground, hE]) fun I hI ↦ ?_
  rw [ofBinaryCycleSpace_ground] at hI
  rw [ofBinaryCycleSpace_indep_iff, ofBinaryCycleSpace_indep_iff, and_iff_right hI,
    and_iff_right (hE ▸ hI)]
  constructor
  · intro h1 z hz hsupp
    have h0 := h1 (fun e : E₁ ↦ z ⟨e.val, hE ▸ e.property⟩) ((hZ z).mpr hz)
      fun e he ↦ hsupp ⟨e.val, hE ▸ e.property⟩ he
    ext e; exact congr_fun h0 ⟨e.val, hE.symm ▸ e.property⟩
  · intro h2 z hz hsupp
    let z₂ : E₂ → ZMod 2 := fun e ↦ z ⟨e.val, hE.symm ▸ e.property⟩
    have hz₂ : z₂ ∈ Z₂ := (hZ z₂).mp (by convert hz)
    have h0 := h2 z₂ hz₂ fun e he ↦ hsupp ⟨e.val, hE.symm ▸ e.property⟩ he
    ext e; exact congr_fun h0 ⟨e.val, hE ▸ e.property⟩

/-- **Valid binary `2`-sums of graphic matroids are graphic**: gluing two realizations `G₁` and `G₂`
along the endpoints of the shared non-loop edge `p` and deleting `p` yields a multigraph whose cycle
matroid equals `binarySum M₁ M₂`. -/
theorem IsGraphic.binarySum_of_isBinaryTwoSum {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) (h₁ : M₁.IsGraphic) (h₂ : M₂.IsGraphic) :
    (binarySum M₁ M₂).IsGraphic := by
  classical
  have hfin₁ : M₁.Finite := h.1
  have hfin₂ : M₂.Finite := h.2.1
  have hbin₁ : M₁.IsBinary := h.2.2.1
  have hbin₂ : M₂.IsBinary := h.2.2.2.1
  have hinter : M₁.E ∩ M₂.E = {p} := h.2.2.2.2.1
  have hnl₁ : ¬ M₁.IsLoop p := h.2.2.2.2.2.2.2.1
  have hnl₂ : ¬ M₂.IsLoop p := h.2.2.2.2.2.2.2.2.2.1
  obtain ⟨G₁_raw, hG₁_eq⟩ := h₁
  obtain ⟨G₂_raw, hG₂_eq⟩ := h₂
  have hE₁_raw_fin : E(G₁_raw).Finite := by
    rw [← Graph.cycleMatroid_ground, ← hG₁_eq]; exact hfin₁.ground_finite
  have hE₂_raw_fin : E(G₂_raw).Finite := by
    rw [← Graph.cycleMatroid_ground, ← hG₂_eq]; exact hfin₂.ground_finite
  have : Finite E(G₁_raw) := hE₁_raw_fin.to_subtype
  have : Finite E(G₂_raw) := hE₂_raw_fin.to_subtype
  let W₁ : Set (α × Bool) := {v ∈ V(G₁_raw) | ∃ e ∈ E(G₁_raw), G₁_raw.Inc e v}
  let W₂ : Set (α × Bool) := {v ∈ V(G₂_raw) | ∃ e ∈ E(G₂_raw), G₂_raw.Inc e v}
  let G₁ : Graph (α × Bool) α := G₁_raw.induce W₁
  let G₂ : Graph (α × Bool) α := G₂_raw.induce W₂
  obtain ⟨hV₁fin, hE₁_raw, hM₁_raw⟩ := active_induce_props G₁_raw
  obtain ⟨hV₂fin, hE₂_raw, hM₂_raw⟩ := active_induce_props G₂_raw
  have hE₁ : E(G₁) = M₁.E := by rw [hE₁_raw, ← Graph.cycleMatroid_ground, ← hG₁_eq]
  have hE₂ : E(G₂) = M₂.E := by rw [hE₂_raw, ← Graph.cycleMatroid_ground, ← hG₂_eq]
  have hM₁ : M₁ = G₁.cycleMatroid := hG₁_eq.trans hM₁_raw.symm
  have hM₂ : M₂ = G₂.cycleMatroid := hG₂_eq.trans hM₂_raw.symm
  have hE₁fin : E(G₁).Finite := hE₁ ▸ hfin₁.ground_finite
  have hE₂fin : E(G₂).Finite := hE₂ ▸ hfin₂.ground_finite
  have : Finite E(G₁) := hE₁fin.to_subtype
  have : Finite E(G₂) := hE₂fin.to_subtype
  have hp₁ : p ∈ E(G₁) := hE₁ ▸ (hinter.symm.subset rfl).1
  have hp₂ : p ∈ E(G₂) := hE₂ ▸ (hinter.symm.subset rfl).2
  obtain ⟨u₁, v₁, hp₁_link⟩ := G₁.exists_isLink_of_mem_edgeSet hp₁
  obtain ⟨u₂, v₂, hp₂_link⟩ := G₂.exists_isLink_of_mem_edgeSet hp₂
  have huv₁ : u₁ ≠ v₁ := fun hEq ↦ hnl₁ (hM₁ ▸ Graph.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr
    ⟨u₁, hEq ▸ hp₁_link⟩)
  have huv₂ : u₂ ≠ v₂ := fun hEq ↦ hnl₂ (hM₂ ▸ Graph.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr
    ⟨u₂, hEq ▸ hp₂_link⟩)
  -- Vertex map identifying `inr u₂ ↦ inl u₁` and `inr v₂ ↦ inl v₁` on `(α × Bool) ⊕ (α × Bool)`.
  let φ : (α × Bool) ⊕ (α × Bool) → (α × Bool) ⊕ (α × Bool) := fun x ↦
    match x with
    | Sum.inl a => Sum.inl a
    | Sum.inr b => if b = u₂ then Sum.inl u₁ else if b = v₂ then Sum.inl v₁ else Sum.inr b
  have hAdisj : Disjoint (M₁.E \ {p}) (M₂.E \ {p}) := h.disjoint_sdiff
  have hE_eq : M₁.E ∆ M₂.E = (M₁.E \ {p}) ∪ (M₂.E \ {p}) := h.ground_eq_union
  let G : Graph ((α × Bool) ⊕ (α × Bool)) α :=
    { vertexSet := φ '' (Sum.inl '' V(G₁) ∪ Sum.inr '' V(G₂))
      edgeSet := M₁.E ∆ M₂.E
      IsLink := fun e x y ↦
        (e ∈ M₁.E \ {p} ∧ ∃ a b, x = φ (Sum.inl a) ∧ y = φ (Sum.inl b) ∧ G₁.IsLink e a b) ∨
        (e ∈ M₂.E \ {p} ∧ ∃ a b, x = φ (Sum.inr a) ∧ y = φ (Sum.inr b) ∧ G₂.IsLink e a b)
      isLink_symm := fun _ _ ↦ ⟨fun _ _ hl ↦ hl.elim
        (fun ⟨he, a, b, hx, hy, h1⟩ ↦ Or.inl ⟨he, b, a, hy, hx, h1.symm⟩)
        (fun ⟨he, a, b, hx, hy, h2⟩ ↦ Or.inr ⟨he, b, a, hy, hx, h2.symm⟩)⟩
      eq_or_eq_of_isLink_of_isLink := fun e _ _ _ _ hl₁ hl₂ ↦ by
        rcases hl₁ with ⟨he₁, a₁, b₁, rfl, rfl, h1⟩ | ⟨he₁, a₁, b₁, rfl, rfl, h1⟩ <;>
        rcases hl₂ with ⟨he₂, a₂, b₂, rfl, rfl, h2⟩ | ⟨he₂, a₂, b₂, rfl, rfl, h2⟩
        · exact (h1.left_eq_or_eq h2).elim (fun h ↦ Or.inl (by rw [h])) (fun h ↦ Or.inr (by rw [h]))
        · exact (disjoint_left.mp hAdisj he₁ he₂).elim
        · exact (disjoint_left.mp hAdisj he₂ he₁).elim
        · exact (h1.left_eq_or_eq h2).elim (fun h ↦ Or.inl (by rw [h])) (fun h ↦ Or.inr (by rw [h]))
      edge_mem_iff_exists_isLink := fun e ↦ by
        rw [hE_eq]; refine ⟨fun he ↦ he.elim
          (fun he1 ↦ let ⟨a, b, hab⟩ := G₁.exists_isLink_of_mem_edgeSet (hE₁ ▸ he1.1)
            ⟨φ (Sum.inl a), φ (Sum.inl b), Or.inl ⟨he1, a, b, rfl, rfl, hab⟩⟩)
          (fun he2 ↦ let ⟨a, b, hab⟩ := G₂.exists_isLink_of_mem_edgeSet (hE₂ ▸ he2.1)
            ⟨φ (Sum.inr a), φ (Sum.inr b), Or.inr ⟨he2, a, b, rfl, rfl, hab⟩⟩),
          fun ⟨_, _, hl⟩ ↦ hl.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)⟩
      left_mem_of_isLink := fun _ _ _ hl ↦ hl.elim
        (fun ⟨_, a, _, hx, _, h1⟩ ↦ ⟨Sum.inl a, Or.inl ⟨a, h1.left_mem, rfl⟩, hx.symm⟩)
        (fun ⟨_, a, _, hx, _, h2⟩ ↦ ⟨Sum.inr a, Or.inr ⟨a, h2.left_mem, rfl⟩, hx.symm⟩) }
  suffices hEq : binarySum M₁ M₂ = G.cycleMatroid from hEq ▸ IsGraphic.of_cycleMatroid G
  have hEG_fin : E(G).Finite := by
    change (M₁.E ∆ M₂.E).Finite; rw [hE_eq]
    exact hfin₁.ground_finite.sdiff.union hfin₂.ground_finite.sdiff
  have : Finite E(G) := hEG_fin.to_subtype
  have hGE_fin : G.cycleMatroid.E.Finite := by rw [Graph.cycleMatroid_ground]; exact hEG_fin
  have hG1E_fin : G₁.cycleMatroid.E.Finite := by rw [Graph.cycleMatroid_ground]; exact hE₁fin
  have hG2E_fin : G₂.cycleMatroid.E.Finite := by rw [Graph.cycleMatroid_ground]; exact hE₂fin
  have hDelta_fin : (M₁.E ∆ M₂.E).Finite := hEG_fin
  have : Finite ↑(M₁.E ∆ M₂.E) := hDelta_fin.to_subtype
  have : Finite G.cycleMatroid.E := hGE_fin.to_subtype
  let _ : Fintype G.cycleMatroid.E := hGE_fin.fintype
  let _ : Fintype G₁.cycleMatroid.E := hG1E_fin.fintype
  let _ : Fintype G₂.cycleMatroid.E := hG2E_fin.fintype
  let _ : Fintype V(G₁) := hV₁fin.fintype
  -- Compute `graphIncVec G` for edges of `M₁.E \ {p}` and `M₂.E \ {p}`.
  have hinc1 : ∀ {e}, e ∈ M₁.E \ {p} → ∀ x,
      graphIncVec G e x =
        match x with
        | Sum.inl a => graphIncVec G₁ e a
        | Sum.inr _ => 0 := fun {e} he x ↦ by
    obtain ⟨a, b, hab⟩ := G₁.exists_isLink_of_mem_edgeSet (hE₁ ▸ he.1)
    have hGl : G.IsLink e (Sum.inl a) (Sum.inl b) := Or.inl ⟨he, a, b, rfl, rfl, hab⟩
    rw [graphIncVec_of_isLink hGl x]
    cases x with
    | inl c =>
      dsimp only
      rw [graphIncVec_of_isLink hab c]
      simp only [Sum.inl.injEq]
      convert rfl
    | inr c => simp
  have hinc2 : ∀ {e}, e ∈ M₂.E \ {p} → ∀ x,
      graphIncVec G e x =
        if x = Sum.inl u₁ then graphIncVec G₂ e u₂
        else if x = Sum.inl v₁ then graphIncVec G₂ e v₂
        else match x with
          | Sum.inl _ => 0
          | Sum.inr c => if c = u₂ ∨ c = v₂ then 0 else graphIncVec G₂ e c := fun {e} he x ↦ by
    obtain ⟨a, b, hab⟩ := G₂.exists_isLink_of_mem_edgeSet (hE₂ ▸ he.1)
    have hGl : G.IsLink e (φ (Sum.inr a)) (φ (Sum.inr b)) := Or.inr ⟨he, a, b, rfl, rfl, hab⟩
    rw [graphIncVec_of_isLink hGl x]
    have hφ_eq_u1 : ∀ c, Sum.inl u₁ = φ (Sum.inr c) ↔ u₂ = c := fun c ↦ by
      dsimp [φ]; split_ifs with h1 h2
      · simp [h1]
      · exact ⟨fun h ↦ (huv₁ (Sum.inl.inj h)).elim, fun h ↦ (h1 h.symm).elim⟩
      · exact ⟨fun h ↦ (by cases h), fun h ↦ (h1 h.symm).elim⟩
    have hφ_eq_v1 : ∀ c, Sum.inl v₁ = φ (Sum.inr c) ↔ v₂ = c := fun c ↦ by
      dsimp [φ]; split_ifs with h1 h2
      · exact ⟨fun h ↦ (huv₁ (Sum.inl.inj h).symm).elim, fun h ↦ (huv₂ (h.trans h1).symm).elim⟩
      · simp [h2]
      · exact ⟨fun h ↦ (by cases h), fun h ↦ (h2 h.symm).elim⟩
    by_cases hx1 : x = Sum.inl u₁
    · subst hx1; rw [graphIncVec_of_isLink hab u₂]; simp only [↓reduceIte, hφ_eq_u1]; convert rfl
    · by_cases hx2 : x = Sum.inl v₁
      · subst hx2
        rw [graphIncVec_of_isLink hab v₂]
        simp only [hx1, ↓reduceIte, hφ_eq_v1]
        convert rfl
      · simp only [hx1, hx2, ↓reduceIte]
        cases x with
        | inl c =>
          have hne : ∀ d, Sum.inl c ≠ φ (Sum.inr d) := fun d h ↦ by
            dsimp [φ] at h
            by_cases h1 : d = u₂
            · simp only [h1, ↓reduceIte] at h; exact hx1 h
            · simp only [h1, ↓reduceIte] at h
              by_cases h2 : d = v₂
              · simp only [h2, ↓reduceIte] at h; exact hx2 h
              · simp only [h2, ↓reduceIte] at h; cases h
          simp [hne]
        | inr c =>
          by_cases hc : c = u₂ ∨ c = v₂
          · simp only [hc, ↓reduceIte]
            have hne : ∀ d, Sum.inr c ≠ φ (Sum.inr d) := fun d h ↦ by
              dsimp [φ] at h
              by_cases h1 : d = u₂
              · simp only [h1, ↓reduceIte] at h; cases h
              · simp only [h1, ↓reduceIte] at h
                by_cases h2 : d = v₂
                · simp only [h2, ↓reduceIte] at h; cases h
                · simp only [h2, ↓reduceIte] at h
                  have hcd : c = d := Sum.inr.inj h
                  exact hc.elim (fun h' ↦ h1 (hcd ▸ h')) (fun h' ↦ h2 (hcd ▸ h'))
            simp [hne]
          · push Not at hc
            simp only [hc.1, hc.2, or_self, ↓reduceIte]
            rw [graphIncVec_of_isLink hab c]
            have hiff : ∀ d, Sum.inr c = φ (Sum.inr d) ↔ c = d := fun d ↦ by
              dsimp [φ]
              by_cases h1 : d = u₂
              · simp only [h1, ↓reduceIte]; exact ⟨fun h ↦ (by cases h), fun h ↦ (hc.1 h).elim⟩
              · simp only [h1, ↓reduceIte]
                by_cases h2 : d = v₂
                · simp only [h2, ↓reduceIte]; exact ⟨fun h ↦ (by cases h), fun h ↦ (hc.2 h).elim⟩
                · simp only [h2, ↓reduceIte, Sum.inr.injEq]
            simp only [hiff]
            convert rfl
  -- Compare `G.cycleMatroid.binaryCycleSpace` and `binarySumCycleSpace M₁ M₂`!
  rw [← ofBinaryCycleSpace_binaryCycleSpace_eq (cycleMatroid_isRegular G).isBinary]
  change ofBinaryCycleSpace (M₁.E ∆ M₂.E) (binarySumCycleSpace M₁ M₂) =
    ofBinaryCycleSpace G.cycleMatroid.E G.cycleMatroid.binaryCycleSpace
  have hGE_eq : M₁.E ∆ M₂.E = G.cycleMatroid.E := (Graph.cycleMatroid_ground G).symm
  have hE₁' : G₁.cycleMatroid.E = M₁.E := (Graph.cycleMatroid_ground G₁).trans hE₁
  have hE₂' : G₂.cycleMatroid.E = M₂.E := (Graph.cycleMatroid_ground G₂).trans hE₂
  have hp₁' : p ∈ G₁.cycleMatroid.E := (Graph.cycleMatroid_ground G₁).symm ▸ hp₁
  have hp₂' : p ∈ G₂.cycleMatroid.E := (Graph.cycleMatroid_ground G₂).symm ▸ hp₂
  have hmem_cast : ∀ {N₁ N₂ : Matroid α} (hEq : N₁ = N₂) (x : N₁.E → ZMod 2),
      x ∈ N₁.binaryCycleSpace ↔
          (fun e : N₂.E ↦ x ⟨e.val, hEq.symm ▸ e.property⟩) ∈ N₂.binaryCycleSpace := by
    rintro N₁ N₂ rfl x; rfl
  refine ofBinaryCycleSpace_congr hGE_eq fun z ↦ ?_
  rw [mem_binarySumCycleSpace, mem_cycleMatroid_binaryCycleSpace_iff G]
  have hz_ext : zeroExt (fun e : ↑(M₁.E ∆ M₂.E) ↦ z ⟨e.val, hGE_eq ▸ e.property⟩) = zeroExt z := by
    ext a
    by_cases ha : a ∈ M₁.E ∆ M₂.E
    · have ha' : a ∈ G.cycleMatroid.E := hGE_eq ▸ ha
      simp [zeroExt_of_mem _ ha, zeroExt_of_mem _ ha']
    · have ha' : a ∉ G.cycleMatroid.E := by rwa [← hGE_eq]
      simp [zeroExt_of_notMem _ ha, zeroExt_of_notMem _ ha']
  rw [hz_ext]
  -- Split `∑ e : G.cycleMatroid.E` into `M₁.E \ {p}` and `M₂.E \ {p}`!
  have hsplit : ∀ f : G.cycleMatroid.E → ZMod 2,
      ∑ e : G.cycleMatroid.E, f e =
        (∑ e ∈ Finset.univ.filter (fun e : G.cycleMatroid.E ↦ e.val ∈ M₁.E \ {p}), f e) +
        (∑ e ∈ Finset.univ.filter (fun e : G.cycleMatroid.E ↦ e.val ∈ M₂.E \ {p}), f e) :=
            fun f ↦ by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun e _ h1 h2 ↦
      disjoint_left.mp hAdisj h1 h2)]
    congr 1; ext e; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    have he : e.val ∈ M₁.E ∆ M₂.E := hGE_eq.symm ▸ e.property
    rw [hE_eq] at he; exact ⟨fun _ ↦ he, fun _ ↦ trivial⟩
  have hp₁_inc := graphIncVec_of_isLink hp₁_link
  have hp₂_inc := graphIncVec_of_isLink hp₂_link
  let A₁ : Finset G.cycleMatroid.E :=
    Finset.univ.filter (fun e : G.cycleMatroid.E ↦ e.val ∈ M₁.E \ {p})
  let A₂ : Finset G.cycleMatroid.E :=
    Finset.univ.filter (fun e : G.cycleMatroid.E ↦ e.val ∈ M₂.E \ {p})
  let S₁ : (α × Bool) → ZMod 2 := fun a ↦ ∑ e ∈ A₁, z e * graphIncVec G₁ e.val a
  let S₂ : (α × Bool) → ZMod 2 := fun b ↦ ∑ e ∈ A₂, z e * graphIncVec G₂ e.val b
  have hsumG : ∀ x : (α × Bool) ⊕ (α × Bool),
      (∑ e : G.cycleMatroid.E, z e * graphIncVec G e.val x) =
        match x with
        | Sum.inl a =>
            S₁ a + (if a = u₁ then S₂ u₂ else 0) + (if a = v₁ then S₂ v₂ else 0)
        | Sum.inr c =>
            if c = u₂ ∨ c = v₂ then 0 else S₂ c := fun x ↦ by
    rw [hsplit]
    have ht1 : ∑ e ∈ A₁, z e * graphIncVec G e.val x =
        match x with | Sum.inl a => S₁ a | Sum.inr _ => 0 := by
      cases x with
      | inl a =>
        exact Finset.sum_congr rfl fun e he ↦ by rw [hinc1 (Finset.mem_filter.mp he).2]
      | inr c =>
        exact Finset.sum_eq_zero fun e he ↦ by rw [hinc1 (Finset.mem_filter.mp he).2, mul_zero]
    have ht2 : ∑ e ∈ A₂, z e * graphIncVec G e.val x =
        match x with
        | Sum.inl a => (if a = u₁ then S₂ u₂ else 0) + (if a = v₁ then S₂ v₂ else 0)
        | Sum.inr c => if c = u₂ ∨ c = v₂ then 0 else S₂ c := by
      cases x with
      | inl a =>
        by_cases ha1 : a = u₁
        · subst ha1
          simp only [↓reduceIte, huv₁, add_zero]
          exact Finset.sum_congr rfl fun e he ↦ by
            rw [hinc2 (Finset.mem_filter.mp he).2]; simp
        · by_cases ha2 : a = v₁
          · subst ha2
            simp only [ha1, ↓reduceIte, zero_add]
            exact Finset.sum_congr rfl fun e he ↦ by
              rw [hinc2 (Finset.mem_filter.mp he).2]; simp [ha1]
          · simp only [ha1, ha2, ↓reduceIte, add_zero]
            exact Finset.sum_eq_zero fun e he ↦ by
              rw [hinc2 (Finset.mem_filter.mp he).2]; simp [ha1, ha2]
      | inr c =>
        by_cases hc : c = u₂ ∨ c = v₂
        · simp only [hc, ↓reduceIte]
          exact Finset.sum_eq_zero fun e he ↦ by
            rw [hinc2 (Finset.mem_filter.mp he).2]; simp [hc]
        · simp only [hc, ↓reduceIte]
          exact Finset.sum_congr rfl fun e he ↦ by
            rw [hinc2 (Finset.mem_filter.mp he).2]; simp [hc]
    rw [ht1, ht2]
    cases x <;> simp [add_assoc]
  have hS₁_hand : ∑ a : V(G₁), S₁ a.val = 0 := by
    simp only [S₁]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [← Finset.mul_sum, graphIncVec_sum_over_verts, mul_zero]
  have hsum1 : ∀ (x₁ : M₁.E → ZMod 2),
      (∀ e : G.cycleMatroid.E, (he : e.val ∈ M₁.E \ {p}) → x₁ ⟨e.val, he.1⟩ = z e) →
      ∀ a : α × Bool,
        (∑ e : G₁.cycleMatroid.E, x₁ ⟨e.val, hE₁' ▸ e.property⟩ * graphIncVec G₁ e.val a) =
          x₁ ⟨p, hE₁' ▸ hp₁'⟩ * graphIncVec G₁ p a + S₁ a := fun x₁ hx₁ a ↦ by
    let p₁ : G₁.cycleMatroid.E := ⟨p, hp₁'⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₁)]
    congr 1
    refine Finset.sum_bij (fun e he ↦ ⟨e.val, by
        have hne : e.val ≠ p := fun h ↦ (Finset.mem_erase.mp he).1 (Subtype.ext h)
        rw [← hGE_eq, hE_eq]; exact Or.inl ⟨hE₁' ▸ e.property, hne⟩⟩)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hE₁'.subset e.property, fun h ↦ (Finset.mem_erase.mp he).1 (Subtype.ext h)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun e he ↦ by
        have he1 : e.val ∈ M₁.E \ {p} := (Finset.mem_filter.mp he).2
        refine ⟨⟨e.val, hE₁'.symm.subset he1.1⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ he1.2 (congr_arg Subtype.val h), Finset.mem_univ _⟩,
          Subtype.ext rfl⟩)
      fun e he ↦ by
        have he1 : e.val ∈ M₁.E \ {p} :=
          ⟨hE₁'.subset e.property, fun h ↦ (Finset.mem_erase.mp he).1 (Subtype.ext h)⟩
        rw [hx₁ ⟨e.val, by rw [← hGE_eq, hE_eq]; exact Or.inl he1⟩ he1]
  have hsum2 : ∀ (x₂ : M₂.E → ZMod 2),
      (∀ e : G.cycleMatroid.E, (he : e.val ∈ M₂.E \ {p}) → x₂ ⟨e.val, he.1⟩ = z e) →
      ∀ b : α × Bool,
        (∑ e : G₂.cycleMatroid.E, x₂ ⟨e.val, hE₂' ▸ e.property⟩ * graphIncVec G₂ e.val b) =
          x₂ ⟨p, hE₂' ▸ hp₂'⟩ * graphIncVec G₂ p b + S₂ b := fun x₂ hx₂ b ↦ by
    let p₂ : G₂.cycleMatroid.E := ⟨p, hp₂'⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₂)]
    congr 1
    refine Finset.sum_bij (fun e he ↦ ⟨e.val, by
        have hne : e.val ≠ p := fun h ↦ (Finset.mem_erase.mp he).1 (Subtype.ext h)
        rw [← hGE_eq, hE_eq]; exact Or.inr ⟨hE₂'.subset e.property, hne⟩⟩)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hE₂'.subset e.property, fun h ↦ (Finset.mem_erase.mp he).1 (Subtype.ext h)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun e he ↦ by
        have he2 : e.val ∈ M₂.E \ {p} := (Finset.mem_filter.mp he).2
        refine ⟨⟨e.val, hE₂'.symm.subset he2.1⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ he2.2 (congr_arg Subtype.val h), Finset.mem_univ _⟩,
          Subtype.ext rfl⟩)
      fun e he ↦ by
        have he2 : e.val ∈ M₂.E \ {p} :=
          ⟨hE₂'.subset e.property, fun h ↦ (Finset.mem_erase.mp he).1 (Subtype.ext h)⟩
        rw [hx₂ ⟨e.val, by rw [← hGE_eq, hE_eq]; exact Or.inr he2⟩ he2]
  have hchar2 : ∀ y : ZMod 2, y + y = 0 := by decide
  have hneg2 : ∀ y : ZMod 2, -y = y := by decide
  have hmem1_iff : ∀ x₁ : M₁.E → ZMod 2,
      x₁ ∈ M₁.binaryCycleSpace ↔
        ∀ a : α × Bool,
          ∑ e : G₁.cycleMatroid.E, x₁ ⟨e.val, hE₁' ▸ e.property⟩ * graphIncVec G₁ e.val a = 0 := by
    intro x₁
    rw [hmem_cast hM₁ x₁, mem_cycleMatroid_binaryCycleSpace_iff G₁]
  have hmem2_iff : ∀ x₂ : M₂.E → ZMod 2,
      x₂ ∈ M₂.binaryCycleSpace ↔
        ∀ b : α × Bool,
          ∑ e : G₂.cycleMatroid.E, x₂ ⟨e.val, hE₂' ▸ e.property⟩ * graphIncVec G₂ e.val b = 0 := by
    intro x₂
    rw [hmem_cast hM₂ x₂, mem_cycleMatroid_binaryCycleSpace_iff G₂]
  have hp_notG : p ∉ G.cycleMatroid.E := by
    rw [← hGE_eq, hE_eq]; rintro (h1 | h2)
    · exact h1.2 rfl
    · exact h2.2 rfl
  constructor
  · rintro ⟨x₁, hx₁, x₂, hx₂, hxz⟩
    have hx₁_val : ∀ e : G.cycleMatroid.E, (he : e.val ∈ M₁.E \ {p}) → x₁ ⟨e.val, he.1⟩ = z e := by
      intro e he
      have hnot2 : e.val ∉ M₂.E := fun h2 ↦ he.2 (hinter.subset ⟨he.1, h2⟩)
      have hv := congr_fun hxz e.val
      simp only [Pi.add_apply, zeroExt_of_mem _ he.1, zeroExt_of_notMem _ hnot2, add_zero] at hv
      have hze : zeroExt z e.val = z e := zeroExt_of_mem z e.property
      exact hv.trans hze
    have hx₂_val : ∀ e : G.cycleMatroid.E, (he : e.val ∈ M₂.E \ {p}) → x₂ ⟨e.val, he.1⟩ = z e := by
      intro e he
      have hnot1 : e.val ∉ M₁.E := fun h1 ↦ he.2 (hinter.subset ⟨h1, he.1⟩)
      have hv := congr_fun hxz e.val
      simp only [Pi.add_apply, zeroExt_of_notMem _ hnot1, zeroExt_of_mem _ he.1, zero_add] at hv
      have hze : zeroExt z e.val = z e := zeroExt_of_mem z e.property
      exact hv.trans hze
    have hxp : x₁ ⟨p, hE₁' ▸ hp₁'⟩ = x₂ ⟨p, hE₂' ▸ hp₂'⟩ := by
      have hv := congr_fun hxz p
      simp only [Pi.add_apply, zeroExt_of_mem _ (hE₁' ▸ hp₁'), zeroExt_of_mem _ (hE₂' ▸ hp₂'),
        zeroExt_of_notMem _ hp_notG] at hv
      have := eq_neg_of_add_eq_zero_left hv
      rwa [hneg2] at this
    have hdeg1 := (hmem1_iff x₁).mp hx₁
    have hdeg2 := (hmem2_iff x₂).mp hx₂
    have hS1_eq : ∀ a, S₁ a = x₁ ⟨p, hE₁' ▸ hp₁'⟩ * graphIncVec G₁ p a := fun a ↦ by
      have h0 := hdeg1 a
      rw [hsum1 x₁ hx₁_val a] at h0
      have := eq_neg_of_add_eq_zero_right h0
      rwa [hneg2] at this
    have hS2_eq : ∀ b, S₂ b = x₂ ⟨p, hE₂' ▸ hp₂'⟩ * graphIncVec G₂ p b := fun b ↦ by
      have h0 := hdeg2 b
      rw [hsum2 x₂ hx₂_val b] at h0
      have := eq_neg_of_add_eq_zero_right h0
      rwa [hneg2] at this
    intro x
    rw [hsumG x]
    cases x with
    | inl a =>
      dsimp only
      rw [hS1_eq a, hS2_eq u₂, hS2_eq v₂, hxp, hp₁_inc a, hp₂_inc u₂, hp₂_inc v₂]
      by_cases ha1 : a = u₁
      · subst ha1; simp [huv₁, huv₂, hchar2]
      · by_cases ha2 : a = v₁
        · subst ha2; simp [ha1, huv₂.symm, hchar2]
        · simp [ha1, ha2]
    | inr c =>
      by_cases hc : c = u₂ ∨ c = v₂
      · simp [hc]
      · push Not at hc
        simp [hc.1, hc.2, hS2_eq c, hp₂_inc c]
  · intro hall
    have hS1_other : ∀ a, a ≠ u₁ → a ≠ v₁ → S₁ a = 0 := fun a ha1 ha2 ↦ by
      have h0 := hall (Sum.inl a)
      rw [hsumG] at h0
      simpa [ha1, ha2] using h0
    have hS2_other : ∀ b, b ≠ u₂ → b ≠ v₂ → S₂ b = 0 := fun b hb1 hb2 ↦ by
      have h0 := hall (Sum.inr b)
      rw [hsumG] at h0
      simpa [hb1, hb2] using h0
    have hu1_eq : S₁ u₁ = S₂ u₂ := by
      have h0 := hall (Sum.inl u₁)
      rw [hsumG] at h0
      simp only [↓reduceIte, huv₁, add_zero] at h0
      have := eq_neg_of_add_eq_zero_left h0
      rwa [hneg2] at this
    have hv1_eq : S₁ v₁ = S₂ v₂ := by
      have h0 := hall (Sum.inl v₁)
      rw [hsumG] at h0
      simp only [huv₁.symm, ↓reduceIte, add_zero] at h0
      have := eq_neg_of_add_eq_zero_left h0
      rwa [hneg2] at this
    have hS1_uv : S₁ u₁ = S₁ v₁ := by
      let u₁V : V(G₁) := ⟨u₁, hp₁_link.left_mem⟩
      let v₁V : V(G₁) := ⟨v₁, hp₁_link.right_mem⟩
      have hneV : u₁V ≠ v₁V := fun h ↦ huv₁ (congr_arg Subtype.val h)
      have hsum_pair : ∑ a : V(G₁), S₁ a.val = S₁ u₁ + S₁ v₁ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₁V),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hneV.symm, Finset.mem_univ v₁V⟩)]
        have hrest : ∑ a ∈ (Finset.univ.erase u₁V).erase v₁V, S₁ a.val = 0 :=
          Finset.sum_eq_zero fun a ha ↦ hS1_other a.val
            (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Subtype.ext h))
            (fun h ↦ (Finset.mem_erase.mp ha).1 (Subtype.ext h))
        rw [hrest, add_zero]
      rw [hS₁_hand] at hsum_pair
      have := eq_neg_of_add_eq_zero_left hsum_pair.symm
      rwa [hneg2] at this
    let c : ZMod 2 := S₁ u₁
    let x₁ : M₁.E → ZMod 2 := fun e ↦
      if he : e.val =
          p then c else z ⟨e.val, by rw [← hGE_eq, hE_eq]; exact Or.inl ⟨e.property, he⟩⟩
    let x₂ : M₂.E → ZMod 2 := fun e ↦
      if he : e.val =
          p then c else z ⟨e.val, by rw [← hGE_eq, hE_eq]; exact Or.inr ⟨e.property, he⟩⟩
    refine ⟨x₁, (hmem1_iff x₁).mpr fun a ↦ ?_, x₂, (hmem2_iff x₂).mpr fun b ↦ ?_, ?_⟩
    · rw [hsum1 x₁ (fun e he ↦ by
        have hne : e.val ≠ p := he.2
        simp only [x₁, hne, ↓reduceDIte]) a]
      simp only [x₁, ↓reduceDIte, hp₁_inc a]
      by_cases ha1 : a = u₁
      · subst ha1; simp [huv₁, c, hchar2]
      · by_cases ha2 : a = v₁
        · subst ha2; simp [ha1, c, hS1_uv, hchar2]
        · simp [ha1, ha2, hS1_other a ha1 ha2]
    · rw [hsum2 x₂ (fun e he ↦ by
        have hne : e.val ≠ p := he.2
        simp only [x₂, hne, ↓reduceDIte]) b]
      simp only [x₂, ↓reduceDIte, hp₂_inc b]
      by_cases hb1 : b = u₂
      · subst hb1; simp [huv₂, c, hu1_eq, hchar2]
      · by_cases hb2 : b = v₂
        · subst hb2; simp [hb1, c, hS1_uv, hv1_eq, hchar2]
        · simp [hb1, hb2, hS2_other b hb1 hb2]
    · ext a
      simp only [Pi.add_apply]
      by_cases hap : a = p
      · rw [hap]
        simp [zeroExt_of_mem _ (hE₁' ▸ hp₁'), zeroExt_of_mem _ (hE₂' ▸ hp₂'),
          zeroExt_of_notMem _ hp_notG, x₁, x₂, hchar2]
      · by_cases ha1 : a ∈ M₁.E
        · have ha2 : a ∉ M₂.E := fun h2 ↦ hap (hinter.subset ⟨ha1, h2⟩)
          have haG : a ∈ G.cycleMatroid.E := hGE_eq ▸ hE_eq ▸ Or.inl ⟨ha1, hap⟩
          simp [zeroExt_of_mem _ ha1, zeroExt_of_notMem _ ha2, zeroExt_of_mem _ haG, x₁, hap]
        · by_cases ha2 : a ∈ M₂.E
          · have haG : a ∈ G.cycleMatroid.E := hGE_eq ▸ hE_eq ▸ Or.inr ⟨ha2, hap⟩
            simp [zeroExt_of_notMem _ ha1, zeroExt_of_mem _ ha2, zeroExt_of_mem _ haG, x₂, hap]
          · have haG : a ∉ G.cycleMatroid.E := by
              rw [← hGE_eq, hE_eq]; rintro (h1 | h2)
              · exact ha1 h1.1
              · exact ha2 h2.1
            simp [zeroExt_of_notMem _ ha1, zeroExt_of_notMem _ ha2, zeroExt_of_notMem _ haG]

end GraphicSums

end Matroid
