module

public import PaperLib.Dynamics.Homeostasis.Factorization

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Network.Menger.SetToSet

/-!
# Cycle Separation and Unique Interval Attachment in Homeostasis Networks

This module establishes the cycle separation and unique interval attachment laws for appendage
path components in single-input single-output (SISO) homeostasis networks (`Digraph V`):

1. **Unidirectional walk and cycle separation in `G \ Σ`**:
   directed walks in `G.induce {x | ¬ IsSuperSimpleNode G ι o x}` from `w ∈ simpleInterval k` to
   `u ∈ simpleInterval j` satisfy `j ≤ k` (`Dynamics.le_of_reflTransGen_not_superSimple`), forcing
   mutual reachability classes and directed cycles in `G \ Σ` to meet at most one simple interval
   (`Dynamics.eq_of_mutually_reachable_not_superSimple`, `Dynamics.eq_of_cycle_not_superSimple`).
2. **Cut-set cycle characterization and unique interval attachment**:
   Menger's set-to-set theorem characterizes appendage components violating the no-cycle condition
   by simple directed cycles in `G \ Σ` (`Dynamics.not_satisfiesNoCycleCondition_iff`), yielding
   unique interval attachment (`Dynamics.existsUnique_interval_of_not_satisfiesNoCycle`,
   `Dynamics.attachedStructuralIdx`), super-simple structural subnetworks
   (`Dynamics.superSimpleStructuralVertexSet`, `Dynamics.superSimpleStructuralSubnetwork`), the
   disjoint partition of `V \ Σ` (`Dynamics.union_appendage_structural_compl_superSimple`), and
   path/node invariance of `Dynamics.structuralSubnetwork`
   (`Dynamics.isIOPath_structuralSubnetwork_iff`,
   `Dynamics.isSimpleNode_and_isSuperSimpleNode_structuralSubnetwork_iff`).
3. **Non-vacuity and sharpness witnesses**:
   core SISO networks witnessing simultaneous no-cycle and cycle-attached appendage components
   (`Dynamics.cycleAttachmentWitnessDigraph`, `Dynamics.cycleAttachment_witness`) and one-way walk
   reversal `L_1 → L_0` in `G \ Σ` (`Dynamics.walkSeparationWitnessDigraph`,
   `Dynamics.walkSeparationCounterexample_witness`).

## Main declarations

- `Dynamics.le_of_reflTransGen_not_superSimple`,
  `Dynamics.eq_of_mutually_reachable_not_superSimple`, `Dynamics.eq_of_cycle_not_superSimple`,
  `Dynamics.not_satisfiesNoCycleCondition_iff`
- `Dynamics.existsUnique_interval_of_not_satisfiesNoCycle`, `Dynamics.attachedStructuralIdx`,
  `Dynamics.attachedStructuralIdx_eq_some_iff`, `Dynamics.exists_attachedStructuralIdx_eq_some`,
  `Dynamics.attachedStructuralIdx_eq_none_of_satisfies`
- `Dynamics.superSimpleStructuralVertexSet`, `Dynamics.superSimpleStructuralSubnetwork`,
  `Dynamics.union_appendage_structural_compl_superSimple`, `Dynamics.input_mem_structuralVertexSet`,
  `Dynamics.output_mem_structuralVertexSet`, `Dynamics.isIOPath_structuralSubnetwork_iff`,
  `Dynamics.isSimpleNode_and_isSuperSimpleNode_structuralSubnetwork_iff`
- `Dynamics.cycleAttachmentWitnessDigraph`, `Dynamics.cycleAttachment_witness`,
  `Dynamics.walkSeparationWitnessDigraph`, `Dynamics.walkSeparationCounterexample_witness`

## References

* Xinni Lin, Fernando Antoneli, Yangyang Wang, *Automated Classification of Homeostasis
  Structure in Input-Output Networks*, arXiv:2603.08882 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function Relation

namespace Dynamics

section CycleSeparationAndAttachment
variable {V : Type*}

private lemma map_val_pmap_subtype {α : Type*} {P : α → Prop} :
    ∀ (L : List α) (h : ∀ x ∈ L, P x), (List.pmap Subtype.mk L h).map Subtype.val = L
  | [], _ => rfl
  | _ :: t, h => congrArg (_ :: ·) (map_val_pmap_subtype t fun x hx ↦ h x (.tail _ hx))

private lemma pmap_subtype_map_val {α : Type*} {Q : α → Prop} :
    ∀ (L : List {x : α // Q x}) (h : ∀ w ∈ L.map Subtype.val, Q w),
      List.pmap Subtype.mk (L.map Subtype.val) h = L
  | [], _ => rfl
  | ⟨_, _⟩ :: t, h => congrArg (_ :: ·) (pmap_subtype_map_val t fun w hw ↦ h w (.tail _ hw))

private lemma isDirectedPathFromTo_pmap_induce {D : Digraph V} {S : Set V}
    {P : List V} {a b : V} (hP : D.IsDirectedPathFromTo P a b)
    (hS : ∀ v ∈ P, v ∈ S) (ha : a ∈ S) (hb : b ∈ S) :
    (D.induce S).IsDirectedPathFromTo (List.pmap Subtype.mk P hS) ⟨a, ha⟩ ⟨b, hb⟩ := by
  set P_sub : List S := List.pmap Subtype.mk P hS
  have hmap : P_sub.map Subtype.val = P := map_val_pmap_subtype P hS
  have hne : P_sub ≠ [] := fun h ↦ hP.1.ne_nil (by rw [← hmap, h]; rfl)
  have hch : P_sub.IsChain (D.induce S).Adj := by
    have hch_val : (P_sub.map Subtype.val).IsChain D.Adj := hmap ▸ hP.1.isChain
    rw [List.isChain_map] at hch_val; exact hch_val.imp fun _ _ h ↦ Digraph.induce_adj.mpr h
  have hhd : P_sub.head? = some ⟨a, ha⟩ := by
    have hh := congrArg List.head? hmap; rw [List.head?_map, hP.2.1] at hh
    cases hs : P_sub.head? with
    | none => exact absurd (List.head?_eq_none_iff.mp hs) hne
    | some u => rw [hs] at hh; exact congrArg some (Subtype.ext (Option.some.inj hh))
  have hlt : P_sub.getLast? = some ⟨b, hb⟩ := by
    have hl := congrArg List.getLast? hmap; rw [List.getLast?_map, hP.2.2] at hl
    cases hs : P_sub.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hs) hne
    | some u => rw [hs] at hl; exact congrArg some (Subtype.ext (Option.some.inj hl))
  exact ⟨⟨hne, (hmap ▸ hP.1.nodup).of_map _, hch⟩, hhd, hlt⟩

private lemma isDirectedCycle_pmap_induce {D : Digraph V} {S : Set V}
    {C : List V} (hC : D.IsDirectedCycle C) (hS : ∀ v ∈ C, v ∈ S) :
    (D.induce S).IsDirectedCycle (List.pmap Subtype.mk C hS) := by
  set C_sub : List S := List.pmap Subtype.mk C hS
  have hmap : C_sub.map Subtype.val = C := map_val_pmap_subtype C hS
  have hne : C_sub ≠ [] := fun h ↦ hC.ne_nil (by rw [← hmap, h]; rfl)
  have hch : C_sub.IsChain (D.induce S).Adj := by
    have hch_val : (C_sub.map Subtype.val).IsChain D.Adj := hmap ▸ hC.isChain
    rw [List.isChain_map] at hch_val; exact hch_val.imp fun _ _ h ↦ Digraph.induce_adj.mpr h
  have hclose : (D.induce S).Adj (C_sub.getLast hne) (C_sub.head hne) := by
    rw [Digraph.induce_adj]
    have hl := congrArg List.getLast? hmap
    rw [List.getLast?_map, List.getLast?_eq_some_getLast hne,
      List.getLast?_eq_some_getLast hC.ne_nil] at hl
    have hh := congrArg List.head? hmap
    rw [List.head?_map, List.head?_eq_some_head hne, List.head?_eq_some_head hC.ne_nil] at hh
    rw [Option.some.inj hl, Option.some.inj hh]; exact hC.adj_getLast_head
  exact ⟨hne, (hmap ▸ hC.nodup).of_map _, hch, hclose⟩

private lemma reflTransGen_induce_mono_set {D : Digraph V} {S T : Set V} (hsub : S ⊆ T)
    {u v : S} (h : ReflTransGen (D.induce S).Adj u v) :
    ReflTransGen (D.induce T).Adj ⟨u.val, hsub u.property⟩ ⟨v.val, hsub v.property⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih =>
    have hadj' : D.Adj _ _ := Digraph.induce_adj.mp hadj
    exact ih.tail (Digraph.induce_adj.mpr hadj')

private lemma reflTransGen_of_chain {D : Digraph V} {L : List V}
    (hch : L.IsChain D.Adj) {a b : V} (ha : L.head? = some a) (hb : L.getLast? = some b) :
    ReflTransGen D.Adj a b := by
  induction L generalizing a with
  | nil => simp at ha
  | cons x t ih =>
    obtain rfl : x = a := Option.some.inj ha
    cases t with
    | nil => obtain rfl : x = b := Option.some.inj hb; exact .refl
    | cons y rest =>
      rw [List.isChain_cons_cons] at hch
      exact .head hch.1 (ih hch.2 rfl (by simpa [List.getLast?_cons_cons] using hb))

private lemma reflTransGen_induce_of_chain {D : Digraph V} {S : Set V} {L : List V}
    (hch : L.IsChain D.Adj) (hmem : ∀ x ∈ L, x ∈ S) {a b : V}
    (ha : L.head? = some a) (hb : L.getLast? = some b) :
    ReflTransGen (D.induce S).Adj ⟨a, hmem a (List.mem_of_head? ha)⟩
      ⟨b, hmem b (List.mem_of_getLast? hb)⟩ := by
  induction L generalizing a with
  | nil => simp at ha
  | cons x t ih =>
    obtain rfl : x = a := Option.some.inj ha
    cases t with
    | nil => obtain rfl : x = b := Option.some.inj hb; exact .refl
    | cons y rest =>
      rw [List.isChain_cons_cons] at hch
      exact .head (Digraph.induce_adj.mpr hch.1) (ih hch.2
        (fun z hz ↦ hmem z (List.mem_cons_of_mem x hz)) rfl
        (by simpa [List.getLast?_cons_cons] using hb))

private lemma exists_directedPathFromTo_of_chain_induce {D : Digraph V} {S : Set V}
    {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (h : ReflTransGen (D.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ P : List V, D.IsDirectedPathFromTo P a b ∧ ∀ x ∈ P, x ∈ S := by
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr h
  obtain ⟨q, hq, -⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset p
  have hP : (D.induce S).IsDirectedPathFromTo q.vertices ⟨a, ha⟩ ⟨b, hb⟩ :=
    ⟨⟨@Quiver.Path.vertices_ne_nil S ⟨(D.induce S).AdjHom⟩ ⟨a, ha⟩ ⟨b, hb⟩ q,
      (TauCeti.ArrowWalk.isPath_def q).mp hq, Digraph.isChain_vertices q⟩,
      @Quiver.Path.vertices_head? S ⟨(D.induce S).AdjHom⟩ ⟨a, ha⟩ ⟨b, hb⟩ q,
      q.vertices_getLast?⟩
  refine ⟨q.vertices.map Subtype.val, hP.map_subtypeVal, fun x hx ↦ ?_⟩
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.property

private lemma reflTransGen_cycle_of_mem {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    ReflTransGen D.Adj u v := by
  have h1 : ReflTransGen D.Adj u (C.getLast hC.ne_nil) := by
    obtain ⟨L, R, hEq⟩ := List.mem_iff_append.mp hu
    have h := hC.isChain; rw [hEq] at h
    refine reflTransGen_of_chain (List.isChain_append.mp h).2.1 rfl ?_
    rw [← List.getLast?_eq_some_getLast hC.ne_nil, hEq]
    exact (List.getLast?_append_of_ne_nil L (List.cons_ne_nil _ _)).symm
  have h2 : ReflTransGen D.Adj (C.head hC.ne_nil) v := by
    obtain ⟨L, R, hEq⟩ := List.mem_iff_append.mp hv
    have hEq' : C = (L ++ [v]) ++ R := by simp [hEq]
    have h := hC.isChain; rw [hEq'] at h
    have hhead : (L ++ [v]).head? = some (C.head hC.ne_nil) := by
      rw [← List.head?_eq_some_head hC.ne_nil, hEq']
      exact (List.head?_append_of_ne_nil (L ++ [v]) (by simp)).symm
    exact reflTransGen_of_chain (List.isChain_append.mp h).1 hhead (by simp)
  exact (h1.trans (.single hC.adj_getLast_head)).trans h2

private lemma idxOf_lt_idxOf_of_append {α : Type*} [DecidableEq α] {P L M R : List α}
    (hnd : P.Nodup) {u v : α} (hEq : P = L ++ u :: M ++ v :: R) :
    P.idxOf u < P.idxOf v := by
  subst hEq
  have hi : (L ++ u :: M ++ v :: R).idxOf u = L.length := by
    have h := hnd.idxOf_getElem L.length (by simp); simpa using h
  have hj : (L ++ u :: M ++ v :: R).idxOf v = (L ++ u :: M).length := by
    have h := hnd.idxOf_getElem (L ++ u :: M).length (by simp); simpa using h
  rw [hi, hj]; simp only [List.length_append, List.length_cons]; omega

private lemma exists_prefix_avoiding_succ {G : Digraph V} {ι o : V}
    {j : Fin (superSimpleOrderCount G ι o)} {u : V} (hu : u ∈ simpleInterval G ι o j) :
    ∃ A : List V, A.IsChain G.Adj ∧ A.head? = some ι ∧ A.getLast? = some u ∧
      superSimpleSeq G ι o j.succ ∉ A := by
  obtain ⟨_, _, P, hP, L, M₁, M₂, R, hEq⟩ := hu
  set ρ := superSimpleSeq G ι o j.succ
  set A := (L ++ (superSimpleSeq G ι o j.castSucc :: M₁)) ++ [u]
  have hA_ne : A ≠ [] := by simp [A]
  have hlastA : A.getLast? = some u := List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u [])
  have hEq' : P = A ++ (M₂ ++ ρ :: R) := by simp [A, hEq, List.append_assoc, ρ]
  have hnd := hP.1.1.nodup; have hch := hP.1.1.isChain
  rw [hEq'] at hnd hch
  refine ⟨A, (List.isChain_append.mp hch).1, ?_, hlastA, fun hmem ↦
    (List.nodup_append.mp hnd).2.2 ρ hmem ρ (by simp) rfl⟩
  rw [← hP.1.2.1, hEq']; exact (List.head?_append_of_ne_nil A hA_ne).symm

private lemma exists_suffix_avoiding_of_mem_interval_gt [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    {j k : Fin (superSimpleOrderCount G ι o)} (hjk : j < k)
    {w : V} (hw : w ∈ simpleInterval G ι o k) :
    ∃ B : List V, B.IsChain G.Adj ∧ B.head? = some w ∧ B.getLast? = some o ∧
      superSimpleSeq G ι o j.succ ∉ B := by
  classical
  obtain ⟨_, hw_not_ss, P, hP, L, M₁, M₂, R, hEq⟩ := hw
  set ρ := superSimpleSeq G ι o j.succ with hρ_def
  have hρ_ss : IsSuperSimpleNode G ι o ρ :=
    (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩
  have hρ_mem : ρ ∈ P := (isSuperSimpleNode_iff.mp hρ_ss).2 P hP
  have hEq' : P = (L ++ superSimpleSeq G ι o k.castSucc :: M₁) ++
      (w :: (M₂ ++ superSimpleSeq G ι o k.succ :: R)) := by rw [hEq]; simp [List.append_assoc]
  have hw_ne_ρ : w ≠ ρ := fun h ↦ hw_not_ss (h ▸ hρ_ss)
  have hle_succ : j.succ ≤ k.castSucc := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hjk)
  have hρ_in_left : ρ ∈ L ++ superSimpleSeq G ι o k.castSucc :: M₁ := by
    rcases eq_or_lt_of_le hle_succ with heq | hlt_succ
    · simp [ρ, (Fin.ext (Fin.mk.inj heq) : j.succ = k.castSucc)]
    · rcases List.mem_append.mp (hEq' ▸ hρ_mem) with hL | hR
      · exact hL
      · exfalso
        have hR' : ρ ∈ M₂ ++ superSimpleSeq G ι o k.succ :: R :=
          (List.mem_cons.mp hR).resolve_left fun hρw ↦ hw_ne_ρ hρw.symm
        obtain ⟨A, B, hAB⟩ := List.mem_iff_append.mp hR'
        have hEq'' : P = L ++ superSimpleSeq G ι o k.castSucc :: (M₁ ++ w :: A) ++ ρ :: B := by
          rw [hEq', hAB]; simp [List.append_assoc]
        have hlt := idxOf_lt_idxOf_of_append hP.1.1.nodup hEq''
        obtain ⟨A', B', C', hEq_pre⟩ := isIOPath_superSimpleSeq_precedes hne hdown hP hlt_succ
        have hlt2 := idxOf_lt_idxOf_of_append hP.1.1.nodup hEq_pre
        rw [← hρ_def] at hlt2; omega
  have hnd := hP.1.1.nodup; have hch := hP.1.1.isChain
  rw [hEq'] at hnd hch
  refine ⟨w :: (M₂ ++ superSimpleSeq G ι o k.succ :: R), (List.isChain_append.mp hch).2.1,
    rfl, ?_, fun hmem ↦ (List.nodup_append.mp hnd).2.2 ρ hρ_in_left ρ hmem rfl⟩
  rw [← hP.1.2.2, hEq']; exact (List.getLast?_append_of_ne_nil _ (by simp)).symm

/-- **Unidirectional walk separation in `G \ Σ`**: if `u ∈ simpleInterval G ι o j`,
`w ∈ simpleInterval G ι o k`, and there exists a directed walk from `w` to `u` in
`G.induce {x | ¬ IsSuperSimpleNode G ι o x}`, then `j ≤ k`. -/
theorem le_of_reflTransGen_not_superSimple [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    {j k : Fin (superSimpleOrderCount G ι o)} {u w : {x : V // ¬ IsSuperSimpleNode G ι o x}}
    (hu : u.val ∈ simpleInterval G ι o j) (hw : w.val ∈ simpleInterval G ι o k)
    (hreach : ReflTransGen (G.induce {x : V | ¬ IsSuperSimpleNode G ι o x}).Adj w u) :
    j ≤ k := by
  by_contra hlt
  have hkj : k < j := lt_of_not_ge hlt
  obtain ⟨A, hchA, hhdA, hltA, hρA⟩ := exists_prefix_avoiding_succ hw
  obtain ⟨B, hchB, hhdB, hltB, hρB⟩ := exists_suffix_avoiding_of_mem_interval_gt hne hdown hkj hu
  set ρ := superSimpleSeq G ι o k.succ
  have hρ_ss : IsSuperSimpleNode G ι o ρ :=
    (mem_range_superSimpleSeq_iff hne hdown).mp ⟨k.succ, rfl⟩
  have huρ : u.val ∉ ({ρ} : Set V) := fun h ↦ u.property (by rwa [Set.mem_singleton_iff.mp h])
  have hwρ : w.val ∉ ({ρ} : Set V) := fun h ↦ w.property (by rwa [Set.mem_singleton_iff.mp h])
  have hρι : ι ∉ ({ρ} : Set V) := fun h ↦
    hρA (by rw [← Set.mem_singleton_iff.mp h]; exact List.mem_of_head? hhdA)
  have hρo : o ∉ ({ρ} : Set V) := fun h ↦
    hρB (by rw [← Set.mem_singleton_iff.mp h]; exact List.mem_of_getLast? hltB)
  have h1 : ReflTransGen (G.induce {x : V | x ∉ ({ρ} : Set V)}).Adj ⟨ι, hρι⟩ ⟨w.val, hwρ⟩ :=
    reflTransGen_induce_of_chain hchA
      (fun x _ hxr ↦ hρA (by rwa [← Set.mem_singleton_iff.mp hxr])) hhdA hltA
  have h2 : ReflTransGen (G.induce {x : V | x ∉ ({ρ} : Set V)}).Adj ⟨u.val, huρ⟩ ⟨o, hρo⟩ :=
    reflTransGen_induce_of_chain hchB
      (fun x _ hxr ↦ hρB (by rwa [← Set.mem_singleton_iff.mp hxr])) hhdB hltB
  have hsub : {x : V | ¬ IsSuperSimpleNode G ι o x} ⊆ {x : V | x ∉ ({ρ} : Set V)} :=
    fun _ hx hxr ↦ hx (by rwa [Set.mem_singleton_iff.mp hxr])
  have hιo : ReflTransGen (G.induce {x : V | x ∉ ({ρ} : Set V)}).Adj ⟨ι, hρι⟩ ⟨o, hρo⟩ :=
    (h1.trans (reflTransGen_induce_mono_set hsub hreach)).trans h2
  have hne' : (⟨ι, hρι⟩ : {x : V | x ∉ ({ρ} : Set V)}) ≠ ⟨o, hρo⟩ :=
    fun h ↦ hne (congrArg Subtype.val h)
  obtain ⟨P', hP'⟩ := exists_isIOPath_of_isDownstream hne' hιo
  have hP_io : IsIOPath G ι o (P'.map Subtype.val) :=
    ⟨hP'.1.map_subtypeVal, by have := hP'.2; rwa [List.length_map]⟩
  obtain ⟨x, _, hxρ⟩ := List.mem_map.mp ((isSuperSimpleNode_iff.mp hρ_ss).2 _ hP_io)
  exact x.property hxρ

/-- **Mutual reachability separation in `G \ Σ`**: if `u` and `w` are mutually reachable in
`G \ Σ` with `u.1 ∈ simpleInterval G ι o j` and `w.1 ∈ simpleInterval G ι o k`, then `j = k`. -/
theorem eq_of_mutually_reachable_not_superSimple [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    {j k : Fin (superSimpleOrderCount G ι o)} {u w : {x : V // ¬ IsSuperSimpleNode G ι o x}}
    (hu : u.val ∈ simpleInterval G ι o j) (hw : w.val ∈ simpleInterval G ι o k)
    (huv : ReflTransGen (G.induce {x : V | ¬ IsSuperSimpleNode G ι o x}).Adj u w)
    (hvu : ReflTransGen (G.induce {x : V | ¬ IsSuperSimpleNode G ι o x}).Adj w u) :
    j = k :=
  le_antisymm (le_of_reflTransGen_not_superSimple hne hdown hu hw hvu)
    (le_of_reflTransGen_not_superSimple hne hdown hw hu huv)

/-- **Cycle separation in `G \ Σ`**: if `C` is a directed cycle in
`G.induce {x | ¬ IsSuperSimpleNode G ι o x}` containing `u` and `w` with
`u.1 ∈ simpleInterval G ι o j` and `w.1 ∈ simpleInterval G ι o k`, then `j = k`. -/
theorem eq_of_cycle_not_superSimple [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    {j k : Fin (superSimpleOrderCount G ι o)}
    {C : List {x : V // ¬ IsSuperSimpleNode G ι o x}}
    (hC : (G.induce {x : V | ¬ IsSuperSimpleNode G ι o x}).IsDirectedCycle C)
    {u w : {x : V // ¬ IsSuperSimpleNode G ι o x}} (huC : u ∈ C) (hwC : w ∈ C)
    (hu : u.val ∈ simpleInterval G ι o j) (hw : w.val ∈ simpleInterval G ι o k) :
    j = k :=
  eq_of_mutually_reachable_not_superSimple hne hdown hu hw
    (reflTransGen_cycle_of_mem hC huC hwC) (reflTransGen_cycle_of_mem hC hwC huC)

private lemma exists_prefix_not_mem {α : Type*} {P : Set α}
    (L : List α) (h : ∃ x ∈ L, x ∉ P) :
    ∃ (A : List α) (y : α) (B : List α), L = A ++ y :: B ∧ (∀ z ∈ A, z ∈ P) ∧ y ∉ P := by
  classical
  induction L with
  | nil => obtain ⟨x, hx, _⟩ := h; simp at hx
  | cons a t ih =>
    by_cases ha : a ∈ P
    · obtain ⟨x, hx, hxP⟩ := h
      obtain ⟨A, y, B, rfl, hA, hy⟩ :=
        ih ⟨x, (List.mem_cons.mp hx).resolve_left fun hxa ↦ hxP (hxa ▸ ha), hxP⟩
      exact ⟨a :: A, y, B, rfl, fun z hz ↦
        (List.mem_cons.mp hz).elim (fun hza ↦ hza ▸ ha) (hA z), hy⟩
    · exact ⟨[], a, t, rfl, fun _ hz ↦ by simp at hz, ha⟩

private lemma exists_prefix_mem {α : Type*} {P : Set α}
    (L : List α) (h : ∃ x ∈ L, x ∈ P) :
    ∃ (A : List α) (b : α) (B : List α), L = A ++ b :: B ∧ (∀ z ∈ A, z ∉ P) ∧ b ∈ P := by
  obtain ⟨x, hx, hxP⟩ := h
  obtain ⟨A, b, B, rfl, hA, hb⟩ := exists_prefix_not_mem (P := Pᶜ) L ⟨x, hx, fun hxc ↦ hxc hxP⟩
  exact ⟨A, b, B, rfl, hA, Classical.not_not.mp hb⟩

private lemma exists_exit_entry_on_cycle {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {K : Set V}
    (hx : ∃ x ∈ C, x ∈ K) (hy : ∃ y ∈ C, y ∉ K) :
    ∃ (b_out y x b_in : V) (Q : List V),
      b_out ∈ K ∧ b_in ∈ K ∧ y ∉ K ∧ x ∉ K ∧ D.Adj b_out y ∧ D.Adj x b_in ∧
      D.IsDirectedPathFromTo Q y x ∧ (∀ v ∈ Q, v ∈ C) ∧ (∀ v ∈ Q, v ∉ K) := by
  classical
  obtain ⟨x₀, hx₀C, hx₀K⟩ := hx; obtain ⟨y₀, hy₀C, hy₀K⟩ := hy
  let k := C.idxOf x₀; let R := C.rotate k
  have hR : D.IsDirectedCycle R := hC.rotate k
  have hR_mem : ∀ v, v ∈ R ↔ v ∈ C := fun _ ↦ List.mem_rotate
  have hidx : k < C.length := List.idxOf_lt_length_iff.mpr hx₀C
  have hlenR : 0 < R.length := by simp [R]; omega
  have hhead_x₀ : R.head? = some x₀ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlenR]; congr 1
    simp only [R, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hidx, k,
      List.getElem_idxOf hidx]
  obtain ⟨A, y, B, hRA, hAK, hyK⟩ :=
    exists_prefix_not_mem (P := K) R ⟨y₀, (hR_mem y₀).mpr hy₀C, hy₀K⟩
  have hA_ne : A ≠ [] := fun hnil ↦ by
    rw [hnil] at hRA
    exact hyK (Option.some.inj (hhead_x₀.symm.trans (by rw [hRA]; rfl)) ▸ hx₀K)
  let b_out := A.getLast hA_ne
  have hb_out_K : b_out ∈ K := hAK b_out (List.getLast_mem hA_ne)
  have hch_R := hR.isChain; rw [hRA] at hch_R
  have hbo_y : D.Adj b_out y :=
    (List.isChain_append.mp hch_R).2.2 b_out (List.getLast?_eq_some_getLast hA_ne) y rfl
  by_cases hBK : ∃ z ∈ B, z ∈ K
  · obtain ⟨T, b_in, B', hBT, hTK, hb_in_K⟩ := exists_prefix_mem (P := K) B hBK
    let Q := y :: T; have hQ_ne : Q ≠ [] := List.cons_ne_nil _ _; let x := Q.getLast hQ_ne
    have hRQ : R = (A ++ Q) ++ (b_in :: B') := by rw [hRA, hBT]; simp [Q, List.append_assoc]
    have hnd := hR.nodup; have hch := hR.isChain; rw [hRQ] at hnd hch
    have hQK : ∀ v ∈ Q, v ∉ K := fun v hv ↦
      (List.mem_cons.mp hv).elim (fun hvy ↦ hvy ▸ hyK) (hTK v)
    refine ⟨b_out, y, x, b_in, Q, hb_out_K, hb_in_K, hyK, hQK x (List.getLast_mem hQ_ne), hbo_y,
      (List.isChain_append.mp hch).2.2 x
        ((List.getLast?_append_of_ne_nil A hQ_ne).trans (List.getLast?_eq_some_getLast hQ_ne))
        b_in rfl,
      ⟨⟨hQ_ne, (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1,
        (List.isChain_append.mp (List.isChain_append.mp hch).1).2.1⟩,
        rfl, List.getLast?_eq_some_getLast hQ_ne⟩,
      fun v hv ↦ (hR_mem v).mp (by rw [hRQ]; simp [hv]), hQK⟩
  · push Not at hBK
    let Q := y :: B; have hQ_ne : Q ≠ [] := List.cons_ne_nil _ _; let x := Q.getLast hQ_ne
    have hnd := hR.nodup; have hch := hR.isChain; rw [hRA] at hnd hch
    have hx_eq_last : x = R.getLast hR.ne_nil := by
      have h1 : Q.getLast? = R.getLast? := by
        rw [hRA]; exact (List.getLast?_append_of_ne_nil A hQ_ne).symm
      rw [List.getLast?_eq_some_getLast hQ_ne, List.getLast?_eq_some_getLast hR.ne_nil] at h1
      exact Option.some.inj h1
    have hx₀_eq_head : x₀ = R.head hR.ne_nil :=
      Option.some.inj (hhead_x₀.symm.trans (List.head?_eq_some_head hR.ne_nil))
    have hQK : ∀ v ∈ Q, v ∉ K := fun v hv ↦
      (List.mem_cons.mp hv).elim (fun hvy ↦ hvy ▸ hyK) (hBK v)
    refine ⟨b_out, y, x, x₀, Q, hb_out_K, hx₀K, hyK, hQK x (List.getLast_mem hQ_ne), hbo_y,
      by rw [hx_eq_last, hx₀_eq_head]; exact hR.adj_getLast_head,
      ⟨⟨hQ_ne, (List.nodup_append.mp hnd).2.1, (List.isChain_append.mp hch).2.1⟩,
        rfl, List.getLast?_eq_some_getLast hQ_ne⟩,
      fun v hv ↦ (hR_mem v).mp (by rw [hRA]; simp [Q, hv]), hQK⟩

private lemma reachableAvoiding_of_directedPathFromTo {D : Digraph V} {X : Set V}
    {P : List V} {a b : V} (hP : D.IsDirectedPathFromTo P a b) (hX : ∀ v ∈ P, v ∉ X) :
    TauCeti.ReachableAvoiding D.AdjHom X a b := by
  obtain ⟨p, hp⟩ := TauCeti.ArrowWalk.exists_vertices_eq_of_isChain (Q := D.AdjHom)
    (hP.1.isChain.imp fun _ _ h ↦ ⟨⟨h⟩⟩) hP.2.1 hP.2.2
  exact TauCeti.reachableAvoiding_def.mpr ⟨p, hp ▸ hX⟩

private lemma isDirectedPathFromTo_of_arrowWalk_induce {D : Digraph V} {S : Set V}
    {a b : S} (p : TauCeti.ArrowWalk (D.induce S).AdjHom a b) (hp : p.IsPath) :
    D.IsDirectedPathFromTo (p.vertices.map Subtype.val) a.val b.val ∧
      ∀ v ∈ p.vertices.map Subtype.val, v ∈ S := by
  have hP : (D.induce S).IsDirectedPathFromTo p.vertices a b :=
    ⟨⟨@Quiver.Path.vertices_ne_nil S ⟨(D.induce S).AdjHom⟩ a b p,
      (TauCeti.ArrowWalk.isPath_def p).mp hp, Digraph.isChain_vertices p⟩,
      @Quiver.Path.vertices_head? S ⟨(D.induce S).AdjHom⟩ a b p, p.vertices_getLast?⟩
  refine ⟨hP.map_subtypeVal, fun v hv ↦ ?_⟩
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv; exact y.property

private def arrowWalk_cast {W : Type*} {Q : W → W → Type*} {a a' b b' : W}
    (ha : a = a') (hb : b = b') (p : TauCeti.ArrowWalk Q a b) : TauCeti.ArrowWalk Q a' b' :=
  ha ▸ hb ▸ p

private lemma arrowWalk_cast_vertices {W : Type*} {Q : W → W → Type*} {a a' b b' : W}
    (ha : a = a') (hb : b = b') (p : TauCeti.ArrowWalk Q a b) :
    (arrowWalk_cast ha hb p).vertices = p.vertices := by subst ha; subst hb; rfl

private lemma arrowWalk_cast_isPath {W : Type*} {Q : W → W → Type*} {a a' b b' : W}
    (ha : a = a') (hb : b = b') {p : TauCeti.ArrowWalk Q a b} (hp : p.IsPath) :
    (arrowWalk_cast ha hb p).IsPath := by subst ha; subst hb; exact hp

private lemma isIOPath_of_isDirectedPathFromTo_ne {G : Digraph V} {ι o : V} {S : List V}
    (hne : ι ≠ o) (hS : G.IsDirectedPathFromTo S ι o) : IsIOPath G ι o S := by
  refine ⟨hS, ?_⟩; rcases S with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact absurd rfl hS.1.ne_nil
  · exact absurd ((Option.some.inj hS.2.1).symm.trans (Option.some.inj hS.2.2)) hne
  · simp

/-- **Cut-set cycle characterization of the no-cycle condition**: an appendage path component `K`
violates `SatisfiesNoCycleCondition G ι o K` if and only if there exists a simple directed cycle in
`G \ Σ` meeting both `K.vertexSet` and `V \ K.vertexSet`. -/
theorem not_satisfiesNoCycleCondition_iff [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) (K : AppendageComponent G ι o) :
    ¬ SatisfiesNoCycleCondition G ι o K ↔
      ∃ C : List {x : V // ¬ IsSuperSimpleNode G ι o x},
        (G.induce {x : V | ¬ IsSuperSimpleNode G ι o x}).IsDirectedCycle C ∧
        (∃ x ∈ C, x.val ∈ K.vertexSet) ∧ (∃ y ∈ C, y.val ∉ K.vertexSet) := by
  classical
  constructor
  · intro hnot; by_contra hno_cyc; apply hnot
    intro P hP C hC ⟨x, hxC, hxK⟩ ⟨y, hyC, hyK⟩
    have hsub : ∀ v ∈ C.map Subtype.val, ¬ IsSuperSimpleNode G ι o v := fun v hv hv_ss ↦ by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
      exact w.property ((isSuperSimpleNode_iff.mp hv_ss).2 P hP)
    exact hno_cyc ⟨List.pmap Subtype.mk (C.map Subtype.val) hsub,
      isDirectedCycle_pmap_induce hC.map_subtypeVal hsub,
      ⟨⟨x.val, hsub x.val (List.mem_map.mpr ⟨x, hxC, rfl⟩)⟩,
        List.mem_pmap.mpr ⟨x.val, List.mem_map.mpr ⟨x, hxC, rfl⟩, rfl⟩, hxK⟩,
      ⟨⟨y.val, hsub y.val (List.mem_map.mpr ⟨y, hyC, rfl⟩)⟩,
        List.mem_pmap.mpr ⟨y.val, List.mem_map.mpr ⟨y, hyC, rfl⟩, rfl⟩, hyK⟩⟩
  · rintro ⟨C_non, hC_non, ⟨x_c, hxC, hxK⟩, ⟨y_c, hyC, hyK⟩⟩ hsat
    let C : List V := C_non.map Subtype.val
    have hC_full : G.IsDirectedCycle C := hC_non.map_subtypeVal
    have hC_not_ss : ∀ v ∈ C, ¬ IsSuperSimpleNode G ι o v := fun v hv ↦ by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv; exact w.property
    obtain ⟨b_out, y, x, b_in, Q₀, hb_out, hb_in, hyK', hxK',
        hadj_out, hadj_in, hQ₀, hQ₀C, hQ₀K⟩ :=
      exists_exit_entry_on_cycle hC_full ⟨x_c.val, List.mem_map.mpr ⟨x_c, hxC, rfl⟩, hxK⟩
        ⟨y_c.val, List.mem_map.mpr ⟨y_c, hyC, rfl⟩, hyK⟩
    have hx_ss : ¬ IsSuperSimpleNode G ι o x := hC_not_ss x (hQ₀C x (List.mem_of_getLast? hQ₀.2.2))
    have hK_not_simp : ∀ z ∈ K.vertexSet, ¬ IsSimpleNode G ι o z := fun z hz ↦
      isAppendageNode_iff.mp (K.vertexSet_subset hz)
    have hι_not_K : ι ∉ K.vertexSet := fun h ↦ hK_not_simp ι h (isSuperSimpleNode_input hne hdown).1
    have ho_not_K : o ∉ K.vertexSet :=
      fun h ↦ hK_not_simp o h (isSuperSimpleNode_output hne hdown).1
    have hK_path : ∃ P_K : List V, G.IsDirectedPathFromTo P_K b_in b_out ∧
        ∀ v ∈ P_K, v ∈ K.vertexSet := by
      obtain ⟨hb_in_app, hb_in_car⟩ := AppendageComponent.mem_vertexSet_iff.mp hb_in
      obtain ⟨hb_out_app, hb_out_car⟩ := AppendageComponent.mem_vertexSet_iff.mp hb_out
      obtain ⟨P_K, hP_K, hP_K_app⟩ := exists_directedPathFromTo_of_chain_induce hb_in_app hb_out_app
        (Digraph.SCC.reflTransGen_of_mem_carrier hb_in_car hb_out_car)
      refine ⟨P_K, hP_K, fun v hv ↦ ?_⟩
      obtain ⟨A, B, hEq⟩ := List.mem_iff_append.mp hv
      have hEq1 : P_K = (A ++ [v]) ++ B := by rw [hEq]; simp [List.append_assoc]
      have hch1 := hP_K.1.isChain; rw [hEq1] at hch1
      have hhead : (A ++ [v]).head? = some b_in := by
        rw [← hP_K.2.1, hEq1]; exact (List.head?_append_of_ne_nil (A ++ [v]) (by simp)).symm
      have hreach1 := reflTransGen_induce_of_chain (List.isChain_append.mp hch1).1
        (fun w hw ↦ hP_K_app w (by rw [hEq1]; exact List.mem_append_left _ hw)) hhead
        (List.getLast?_append_of_ne_nil A (List.cons_ne_nil v []))
      have hch2 := hP_K.1.isChain; rw [hEq] at hch2
      have hlast : (v :: B).getLast? = some b_out := by
        rw [← hP_K.2.2, hEq]; exact (List.getLast?_append_of_ne_nil A (List.cons_ne_nil _ _)).symm
      have hreach2 := reflTransGen_induce_of_chain (List.isChain_append.mp hch2).2.1
        (fun w hw ↦ hP_K_app w (by rw [hEq]; exact List.mem_append_right _ hw)) rfl hlast
      exact AppendageComponent.mem_vertexSet_iff.mpr ⟨hP_K_app v hv,
        Digraph.SCC.mem_carrier_of_reflTransGen_between hb_in_car hb_out_car hreach1 hreach2⟩
    obtain ⟨P_K, hP_K, hP_K_mem⟩ := hK_path
    by_cases hxy : x = y
    · subst hxy
      have hy_not_app : ¬ IsAppendageNode G ι o x := fun hx_app ↦ by
        obtain ⟨_, hb_in_car⟩ := AppendageComponent.mem_vertexSet_iff.mp hb_in
        obtain ⟨_, hb_out_car⟩ := AppendageComponent.mem_vertexSet_iff.mp hb_out
        exact hxK' (AppendageComponent.mem_vertexSet_iff.mpr ⟨hx_app,
          Digraph.SCC.mem_carrier_of_reflTransGen_between hb_out_car hb_in_car
            (.single (Digraph.induce_adj.mpr hadj_out)) (.single (Digraph.induce_adj.mpr hadj_in))⟩)
      have hy_simp : IsSimpleNode G ι o x :=
        Classical.not_not.mp fun hns ↦ hy_not_app (isAppendageNode_iff.mpr hns)
      obtain ⟨S, hS, hxS⟩ : ∃ S, IsIOPath G ι o S ∧ x ∉ S := by
        by_contra hall; push Not at hall; exact hx_ss (isSuperSimpleNode_iff.mpr ⟨hy_simp, hall⟩)
      have hPK_disj_S : ∀ v ∈ P_K, v ∉ S := fun v hv hvS ↦
        hK_not_simp v (hP_K_mem v hv) (isSimpleNode_iff.mpr ⟨S, hS, hvS⟩)
      let cyc_list : List V := P_K ++ [x]
      have hcyc_ne : cyc_list ≠ [] := by simp [cyc_list]
      have hcyc_nd : cyc_list.Nodup :=
        List.nodup_append.mpr ⟨hP_K.1.nodup, List.nodup_singleton _, fun u hu v hv heq ↦
          hxK' ((heq.trans (by simpa using hv)) ▸ hP_K_mem u hu)⟩
      have hcyc_ch : cyc_list.IsChain G.Adj := by
        dsimp only [cyc_list]; rw [List.isChain_append]
        refine ⟨hP_K.1.isChain, List.isChain_singleton _, fun u hu v hv ↦ ?_⟩
        rw [Option.some.inj (hu.symm.trans hP_K.2.2), Option.some.inj hv.symm]; exact hadj_out
      have hcyc_close : G.Adj (cyc_list.getLast hcyc_ne) (cyc_list.head hcyc_ne) := by
        dsimp only [cyc_list]
        rw [List.getLast_append_singleton, List.head_append_of_ne_nil hP_K.1.ne_nil,
          Option.some.inj ((List.head?_eq_some_head hP_K.1.ne_nil).symm.trans hP_K.2.1)]
        exact hadj_in
      have hcyc_disj : ∀ v ∈ cyc_list, v ∉ S := fun v hv ↦
        (List.mem_append.mp hv).elim (hPK_disj_S v) fun hvx ↦ (List.mem_singleton.mp hvx) ▸ hxS
      have hbin_cyc : b_in ∈ cyc_list := List.mem_append_left _ (List.mem_of_head? hP_K.2.1)
      have hx_cyc : x ∈ cyc_list := by simp [cyc_list]
      exact hsat S hS (List.pmap Subtype.mk cyc_list hcyc_disj)
        (isDirectedCycle_pmap_induce ⟨hcyc_ne, hcyc_nd, hcyc_ch, hcyc_close⟩ hcyc_disj)
        ⟨⟨b_in, hcyc_disj b_in hbin_cyc⟩, List.mem_pmap.mpr ⟨b_in, hbin_cyc, rfl⟩, hb_in⟩
        ⟨⟨x, hcyc_disj x hx_cyc⟩, List.mem_pmap.mpr ⟨x, hx_cyc, rfl⟩, hxK'⟩
    · let GK : Digraph {v : V // v ∉ K.vertexSet} := G.induce {v : V | v ∉ K.vertexSet}
      let ιK : {v : V // v ∉ K.vertexSet} := ⟨ι, hι_not_K⟩
      let oK : {v : V // v ∉ K.vertexSet} := ⟨o, ho_not_K⟩
      let yK : {v : V // v ∉ K.vertexSet} := ⟨y, hyK'⟩
      let xK : {v : V // v ∉ K.vertexSet} := ⟨x, hxK'⟩
      let A_set : Finset {v : V // v ∉ K.vertexSet} := {ιK, yK}
      let B_set : Finset {v : V // v ∉ K.vertexSet} := {oK, xK}
      have hMenger_hyp : ∀ X : Finset {v : V // v ∉ K.vertexSet}, X.card < 2 →
          ∃ a ∈ A_set, ∃ b ∈ B_set, TauCeti.ReachableAvoiding GK.AdjHom (X : Set _) a b := by
        intro X hX
        by_cases hX0 : X = ∅
        · subst hX0
          obtain ⟨S, hS⟩ := exists_isIOPath_of_isDownstream hne hdown
          have hS_K : ∀ v ∈ S, v ∉ K.vertexSet := fun v hv hvK ↦
            hK_not_simp v hvK (isSimpleNode_iff.mpr ⟨S, hS, hv⟩)
          exact ⟨ιK, by simp [A_set], oK, by simp [B_set], reachableAvoiding_of_directedPathFromTo
            (isDirectedPathFromTo_pmap_induce hS.1 hS_K hι_not_K ho_not_K) (by simp)⟩
        · obtain ⟨z, hzX⟩ := Finset.ne_empty_iff_nonempty.mp hX0
          have hXeq : X = {z} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hzX, fun w hw ↦ Finset.card_le_one.mp (Nat.lt_succ_iff.mp hX) w hw z hzX⟩
          by_cases hz_ss : IsSuperSimpleNode G ι o z.val
          · refine ⟨yK, by simp [A_set], xK, by simp [B_set],
              reachableAvoiding_of_directedPathFromTo
                (isDirectedPathFromTo_pmap_induce hQ₀ hQ₀K hyK' hxK') fun w hw hwX ↦ ?_⟩
            obtain rfl : w = z := Finset.mem_singleton.mp (hXeq ▸ hwX)
            obtain ⟨u, huQ, hu_eq⟩ := List.mem_pmap.mp hw
            exact hC_not_ss w.val (hQ₀C w.val ((congrArg Subtype.val hu_eq) ▸ huQ)) hz_ss
          · obtain ⟨S, hS, hzS⟩ : ∃ S, IsIOPath G ι o S ∧ z.val ∉ S := by
              by_cases hz_simp : IsSimpleNode G ι o z.val
              · by_contra hall; push Not at hall
                exact hz_ss (isSuperSimpleNode_iff.mpr ⟨hz_simp, hall⟩)
              · obtain ⟨S, hS⟩ := exists_isIOPath_of_isDownstream hne hdown
                exact ⟨S, hS, fun hzS ↦ hz_simp (isSimpleNode_iff.mpr ⟨S, hS, hzS⟩)⟩
            have hS_K : ∀ v ∈ S, v ∉ K.vertexSet := fun v hv hvK ↦
              hK_not_simp v hvK (isSimpleNode_iff.mpr ⟨S, hS, hv⟩)
            refine ⟨ιK, by simp [A_set], oK, by simp [B_set],
              reachableAvoiding_of_directedPathFromTo
                (isDirectedPathFromTo_pmap_induce hS.1 hS_K hι_not_K ho_not_K) fun w hw hwX ↦ ?_⟩
            obtain rfl : w = z := Finset.mem_singleton.mp (hXeq ▸ hwX)
            obtain ⟨u, huS, hu_eq⟩ := List.mem_pmap.mp hw
            exact hzS ((congrArg Subtype.val hu_eq) ▸ huS)
      obtain ⟨a, b, P, haA, hbB, hP_path, _, hP_disj⟩ :=
        (TauCeti.forall_exists_reachableAvoiding_iff_exists_paths
          (Q := GK.AdjHom) A_set B_set 2).mp hMenger_hyp
      have ha_ne : a 0 ≠ a 1 := fun heq ↦
        (hP_disj (by decide : (0 : Fin 2) ≠ 1))
          (@Quiver.Path.start_mem_vertices _ ⟨GK.AdjHom⟩ _ _ (P 0))
          (by rw [heq]; exact @Quiver.Path.start_mem_vertices _ ⟨GK.AdjHom⟩ _ _ (P 1))
      have hb_ne : b 0 ≠ b 1 := fun heq ↦
        (hP_disj (by decide : (0 : Fin 2) ≠ 1))
          (@Quiver.Path.end_mem_vertices _ ⟨GK.AdjHom⟩ _ _ (P 0))
          (by rw [heq]; exact @Quiver.Path.end_mem_vertices _ ⟨GK.AdjHom⟩ _ _ (P 1))
      have ha0 : a 0 = ιK ∨ a 0 = yK := by simpa [A_set] using haA 0
      have ha1 : a 1 = ιK ∨ a 1 = yK := by simpa [A_set] using haA 1
      have hb0 : b 0 = oK ∨ b 0 = xK := by simpa [B_set] using hbB 0
      have hb1 : b 1 = oK ∨ b 1 = xK := by simpa [B_set] using hbB 1
      have h_unpack :
          (∃ (P_ι : TauCeti.ArrowWalk GK.AdjHom ιK oK) (P_y : TauCeti.ArrowWalk GK.AdjHom yK xK),
            P_ι.IsPath ∧ P_y.IsPath ∧ P_ι.vertices.Disjoint P_y.vertices) ∨
          (∃ (P_ι : TauCeti.ArrowWalk GK.AdjHom ιK xK) (P_y : TauCeti.ArrowWalk GK.AdjHom yK oK),
            P_ι.IsPath ∧ P_y.IsPath ∧ P_ι.vertices.Disjoint P_y.vertices) := by
        rcases ha0 with h0ι | h0y
        · have h1y : a 1 = yK := ha1.resolve_left fun h1 ↦ ha_ne (h0ι.trans h1.symm)
          rcases hb0 with hbo | hbx
          · have hbx : b 1 = xK := hb1.resolve_left fun h1o ↦ hb_ne (hbo.trans h1o.symm)
            refine .inl ⟨arrowWalk_cast h0ι hbo (P 0), arrowWalk_cast h1y hbx (P 1),
              arrowWalk_cast_isPath h0ι hbo (hP_path 0),
              arrowWalk_cast_isPath h1y hbx (hP_path 1), ?_⟩
            rw [arrowWalk_cast_vertices, arrowWalk_cast_vertices]; exact hP_disj (by decide)
          · have hbo : b 1 = oK := hb1.resolve_right fun h1x ↦ hb_ne (hbx.trans h1x.symm)
            refine .inr ⟨arrowWalk_cast h0ι hbx (P 0), arrowWalk_cast h1y hbo (P 1),
              arrowWalk_cast_isPath h0ι hbx (hP_path 0),
              arrowWalk_cast_isPath h1y hbo (hP_path 1), ?_⟩
            rw [arrowWalk_cast_vertices, arrowWalk_cast_vertices]; exact hP_disj (by decide)
        · have h1ι : a 1 = ιK := ha1.resolve_right fun h1 ↦ ha_ne (h0y.trans h1.symm)
          rcases hb1 with hbo | hbx
          · have hbx : b 0 = xK := hb0.resolve_left fun h0o ↦ hb_ne (h0o.trans hbo.symm)
            refine .inl ⟨arrowWalk_cast h1ι hbo (P 1), arrowWalk_cast h0y hbx (P 0),
              arrowWalk_cast_isPath h1ι hbo (hP_path 1),
              arrowWalk_cast_isPath h0y hbx (hP_path 0), ?_⟩
            rw [arrowWalk_cast_vertices, arrowWalk_cast_vertices]; exact hP_disj (by decide)
          · have hbo : b 0 = oK := hb0.resolve_right fun h0x ↦ hb_ne (h0x.trans hbx.symm)
            refine .inr ⟨arrowWalk_cast h1ι hbx (P 1), arrowWalk_cast h0y hbo (P 0),
              arrowWalk_cast_isPath h1ι hbx (hP_path 1),
              arrowWalk_cast_isPath h0y hbo (hP_path 0), ?_⟩
            rw [arrowWalk_cast_vertices, arrowWalk_cast_vertices]; exact hP_disj (by decide)
      rcases h_unpack with ⟨P_ι, P_y, hP_ι_path, hP_y_path, hdisj⟩ |
          ⟨P_ι, P_y, hP_ι_path, hP_y_path, hdisj⟩
      · obtain ⟨hS_p, hS_K⟩ := isDirectedPathFromTo_of_arrowWalk_induce P_ι hP_ι_path
        obtain ⟨hQ_p, hQ_K⟩ := isDirectedPathFromTo_of_arrowWalk_induce P_y hP_y_path
        let S := P_ι.vertices.map Subtype.val; let Q := P_y.vertices.map Subtype.val
        have hS_io : IsIOPath G ι o S := isIOPath_of_isDirectedPathFromTo_ne hne hS_p
        have hSQ_disj : List.Disjoint S Q := fun v hvS hvQ ↦ by
          obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hvS
          obtain ⟨u₂, hu₂, heq⟩ := List.mem_map.mp hvQ
          exact hdisj hu₁ (Subtype.ext heq.symm ▸ hu₂)
        have hPK_disj_S : ∀ v ∈ P_K, v ∉ S := fun v hv hvS ↦
          hK_not_simp v (hP_K_mem v hv) (isSimpleNode_iff.mpr ⟨S, hS_io, hvS⟩)
        have hQ_disj_PK : List.Disjoint Q P_K := fun v hvQ hvPK ↦ hQ_K v hvQ (hP_K_mem v hvPK)
        let cyc_list : List V := Q ++ P_K
        have hcyc_disj : ∀ v ∈ cyc_list, v ∉ S := fun v hv ↦
          (List.mem_append.mp hv).elim (fun hvQ hvS ↦ hSQ_disj hvS hvQ) (hPK_disj_S v)
        have hcyc_ne : cyc_list ≠ [] := List.append_ne_nil_of_left_ne_nil hQ_p.1.ne_nil P_K
        have hcyc_nd : cyc_list.Nodup := List.nodup_append.mpr
          ⟨hQ_p.1.nodup, hP_K.1.nodup, fun a ha b hb heq ↦ hQ_disj_PK ha (heq ▸ hb)⟩
        have hcyc_ch : cyc_list.IsChain G.Adj := by
          dsimp only [cyc_list]; rw [List.isChain_append]
          refine ⟨hQ_p.1.isChain, hP_K.1.isChain, fun u hu v hv ↦ ?_⟩
          rw [Option.some.inj (hu.symm.trans hQ_p.2.2), Option.some.inj (hv.symm.trans hP_K.2.1)]
          exact hadj_in
        have hcyc_close : G.Adj (cyc_list.getLast hcyc_ne) (cyc_list.head hcyc_ne) := by
          have hlast_Q : some (cyc_list.getLast hcyc_ne) = some b_out :=
            (List.getLast?_eq_some_getLast hcyc_ne).symm.trans
              ((List.getLast?_append_of_ne_nil Q hP_K.1.ne_nil).trans hP_K.2.2)
          have hhead_Q : some (cyc_list.head hcyc_ne) = some y :=
            (List.head?_eq_some_head hcyc_ne).symm.trans
              ((List.head?_append_of_ne_nil Q hQ_p.1.ne_nil).trans hQ_p.2.1)
          rw [Option.some.inj hlast_Q, Option.some.inj hhead_Q]; exact hadj_out
        have hb_mem_cyc : b_out ∈ cyc_list :=
          List.mem_append_right Q (List.mem_of_getLast? hP_K.2.2)
        have hy_mem_cyc : y ∈ cyc_list := List.mem_append_left P_K (List.mem_of_head? hQ_p.2.1)
        exact hsat S hS_io (List.pmap Subtype.mk cyc_list hcyc_disj)
          (isDirectedCycle_pmap_induce ⟨hcyc_ne, hcyc_nd, hcyc_ch, hcyc_close⟩ hcyc_disj)
          ⟨⟨b_out, hcyc_disj b_out hb_mem_cyc⟩, List.mem_pmap.mpr ⟨b_out, hb_mem_cyc, rfl⟩, hb_out⟩
          ⟨⟨y, hcyc_disj y hy_mem_cyc⟩, List.mem_pmap.mpr ⟨y, hy_mem_cyc, rfl⟩, hyK'⟩
      · obtain ⟨hPι_p, hPι_K⟩ := isDirectedPathFromTo_of_arrowWalk_induce P_ι hP_ι_path
        obtain ⟨hPy_p, hPy_K⟩ := isDirectedPathFromTo_of_arrowWalk_induce P_y hP_y_path
        let P₁ := P_ι.vertices.map Subtype.val; let P₂ := P_y.vertices.map Subtype.val
        have hP₁_disj_P₂ : List.Disjoint P₁ P₂ := fun v hv₁ hv₂ ↦ by
          obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hv₁
          obtain ⟨u₂, hu₂, heq⟩ := List.mem_map.mp hv₂
          exact hdisj hu₁ (Subtype.ext heq.symm ▸ hu₂)
        have hP₁_disj_PK : List.Disjoint P₁ P_K := fun v hv₁ hvK ↦ hPι_K v hv₁ (hP_K_mem v hvK)
        have hPK_disj_P₂ : List.Disjoint P_K P₂ := fun v hvK hv₂ ↦ hPy_K v hv₂ (hP_K_mem v hvK)
        let P_full := (P₁ ++ P_K) ++ P₂
        have h12_ne : P₁ ++ P_K ≠ [] := List.append_ne_nil_of_left_ne_nil hPι_p.1.ne_nil P_K
        have hP_full_ne : P_full ≠ [] := List.append_ne_nil_of_left_ne_nil h12_ne P₂
        have hP_full_nd : P_full.Nodup :=
          List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hPι_p.1.nodup, hP_K.1.nodup,
            fun a ha b hb heq ↦ hP₁_disj_PK ha (heq ▸ hb)⟩, hPy_p.1.nodup,
            fun a ha b hb heq ↦ (List.mem_append.mp ha).elim
              (fun ha1 ↦ hP₁_disj_P₂ ha1 (heq ▸ hb)) (fun haK ↦ hPK_disj_P₂ haK (heq ▸ hb))⟩
        have hP_full_ch : P_full.IsChain G.Adj := by
          dsimp only [P_full]; rw [List.isChain_append]
          refine ⟨List.isChain_append.mpr ⟨hPι_p.1.isChain, hP_K.1.isChain, fun u hu v hv ↦ ?_⟩,
            hPy_p.1.isChain, fun u hu v hv ↦ ?_⟩
          · rw [Option.some.inj (hu.symm.trans hPι_p.2.2), Option.some.inj (hv.symm.trans hP_K.2.1)]
            exact hadj_in
          · have hlast_12 := List.getLast?_append_of_ne_nil P₁ hP_K.1.ne_nil
            rw [Option.some.inj (hu.symm.trans (hlast_12.trans hP_K.2.2)),
              Option.some.inj (hv.symm.trans hPy_p.2.1)]
            exact hadj_out
        have hP_full_head : P_full.head? = some ι :=
          (List.head?_append_of_ne_nil (P₁ ++ P_K) h12_ne).trans
            ((List.head?_append_of_ne_nil P₁ hPι_p.1.ne_nil).trans hPι_p.2.1)
        have hP_full_last : P_full.getLast? = some o :=
          (List.getLast?_append_of_ne_nil (P₁ ++ P_K) hPy_p.1.ne_nil).trans hPy_p.2.2
        have hP_full_io : IsIOPath G ι o P_full := isIOPath_of_isDirectedPathFromTo_ne hne
          ⟨⟨hP_full_ne, hP_full_nd, hP_full_ch⟩, hP_full_head, hP_full_last⟩
        have hb_mem_full : b_in ∈ P_full :=
          List.mem_append_left P₂ (List.mem_append_right P₁ (List.mem_of_head? hP_K.2.1))
        exact hK_not_simp b_in hb_in (isSimpleNode_iff.mpr ⟨P_full, hP_full_io, hb_mem_full⟩)

/-- **Unique interval attachment**: for every appendage path component `K` violating
`SatisfiesNoCycleCondition`, there exists a unique super-simple interval index
`j : Fin (superSimpleOrderCount G ι o)` such that `K` lies on a directed cycle in `G \ Σ` meeting
`simpleInterval G ι o j`. -/
theorem existsUnique_interval_of_not_satisfiesNoCycle [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) {K : AppendageComponent G ι o}
    (hnot : ¬ SatisfiesNoCycleCondition G ι o K) :
    ∃! j : Fin (superSimpleOrderCount G ι o),
      ∃ C : List {x : V // ¬ IsSuperSimpleNode G ι o x},
        (G.induce {x : V | ¬ IsSuperSimpleNode G ι o x}).IsDirectedCycle C ∧
        (∃ x ∈ C, x.val ∈ K.vertexSet) ∧
        (∃ v ∈ C, v.val ∈ simpleInterval G ι o j) := by
  obtain ⟨C, hC, hxC, ⟨y, hyC, hyK⟩⟩ :=
    (not_satisfiesNoCycleCondition_iff hne hdown K).mp hnot
  have hv_simp : ∃ v ∈ C, IsSimpleNode G ι o v.val := by
    by_contra hall; push Not at hall
    have hC_app : ∀ z ∈ C.map Subtype.val, z ∈ appendageVertexSet G ι o := by
      intro z hz; obtain ⟨w, hwC, rfl⟩ := List.mem_map.mp hz
      exact isAppendageNode_iff.mpr (hall w hwC)
    obtain ⟨x, hxC', hxK⟩ := hxC
    obtain ⟨hx_app, hx_car⟩ := AppendageComponent.mem_vertexSet_iff.mp hxK
    have hy_app : y.val ∈ appendageVertexSet G ι o := hC_app y.val (List.mem_map.mpr ⟨y, hyC, rfl⟩)
    have hC_app_cyc := isDirectedCycle_pmap_induce hC.map_subtypeVal hC_app
    have hx_mem : (⟨x.val, hx_app⟩ : appendageVertexSet G ι o) ∈
        List.pmap Subtype.mk (C.map Subtype.val) hC_app :=
      List.mem_pmap.mpr ⟨x.val, List.mem_map.mpr ⟨x, hxC', rfl⟩, rfl⟩
    have hy_mem : (⟨y.val, hy_app⟩ : appendageVertexSet G ι o) ∈
        List.pmap Subtype.mk (C.map Subtype.val) hC_app :=
      List.mem_pmap.mpr ⟨y.val, List.mem_map.mpr ⟨y, hyC, rfl⟩, rfl⟩
    exact hyK (AppendageComponent.mem_vertexSet_iff.mpr ⟨hy_app,
      Digraph.SCC.mem_carrier_of_reflTransGen_between hx_car hx_car
        (reflTransGen_cycle_of_mem hC_app_cyc hx_mem hy_mem)
        (reflTransGen_cycle_of_mem hC_app_cyc hy_mem hx_mem)⟩)
  obtain ⟨v, hvC, hv_simp'⟩ := hv_simp
  have hv_mem_union : v.val ∈ {w : V | IsSimpleNode G ι o w ∧ ¬ IsSuperSimpleNode G ι o w} :=
    ⟨hv_simp', v.property⟩
  rw [← iUnion_simpleInterval_eq hne hdown, Set.mem_iUnion] at hv_mem_union
  obtain ⟨j, hj⟩ := hv_mem_union
  refine ⟨j, ⟨C, hC, hxC, v, hvC, hj⟩, fun k ⟨C', hC', hxC', w, hwC', hw⟩ ↦ ?_⟩
  obtain ⟨x₁, hx₁C, hx₁K⟩ := hxC
  obtain ⟨x₂, hx₂C', hx₂K⟩ := hxC'
  have hsub_app : appendageVertexSet G ι o ⊆ {z : V | ¬ IsSuperSimpleNode G ι o z} :=
    fun z hz hss ↦ (isAppendageNode_iff.mp hz) hss.1
  obtain ⟨hx₁_app, hx₁_car⟩ := AppendageComponent.mem_vertexSet_iff.mp hx₁K
  obtain ⟨hx₂_app, hx₂_car⟩ := AppendageComponent.mem_vertexSet_iff.mp hx₂K
  have hx₁₂ := reflTransGen_induce_mono_set hsub_app
    (Digraph.SCC.reflTransGen_of_mem_carrier hx₁_car hx₂_car)
  have hx₂₁ := reflTransGen_induce_mono_set hsub_app
    (Digraph.SCC.reflTransGen_of_mem_carrier hx₂_car hx₁_car)
  exact (eq_of_mutually_reachable_not_superSimple hne hdown hj hw
    (((reflTransGen_cycle_of_mem hC hvC hx₁C).trans hx₁₂).trans
      (reflTransGen_cycle_of_mem hC' hx₂C' hwC'))
    (((reflTransGen_cycle_of_mem hC' hwC' hx₂C').trans hx₂₁).trans
      (reflTransGen_cycle_of_mem hC hx₁C hvC))).symm

/-- Canonical attachment index `some j` (`j : Fin (superSimpleOrderCount G ι o)`) when `[Finite V]`,
`ι ≠ o`, `IsDownstream G ι o`, and `K` violates `SatisfiesNoCycleCondition G ι o K`; otherwise
`none`. -/
noncomputable def attachedStructuralIdx (G : Digraph V) (ι o : V)
    (K : AppendageComponent G ι o) : Option (Fin (superSimpleOrderCount G ι o)) := by
  classical
  exact if h : ∃ _ : Finite V, ∃ _ : ι ≠ o, ∃ _ : IsDownstream G ι o,
      ¬ SatisfiesNoCycleCondition G ι o K then
    let _ : Finite V := h.1
    some (existsUnique_interval_of_not_satisfiesNoCycle h.2.1 h.2.2.1 h.2.2.2).choose
  else none

/-- Specification of `Dynamics.attachedStructuralIdx`: `attachedStructuralIdx G ι o K = some j`
iff `K` violates `SatisfiesNoCycleCondition` and attaches via a cycle in `G \ Σ` to interval `j`. -/
theorem attachedStructuralIdx_eq_some_iff [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) (K : AppendageComponent G ι o)
    (j : Fin (superSimpleOrderCount G ι o)) :
    attachedStructuralIdx G ι o K = some j ↔
      ¬ SatisfiesNoCycleCondition G ι o K ∧
        ∃ C : List {x : V // ¬ IsSuperSimpleNode G ι o x},
          (G.induce {x : V | ¬ IsSuperSimpleNode G ι o x}).IsDirectedCycle C ∧
          (∃ x ∈ C, x.val ∈ K.vertexSet) ∧
          (∃ v ∈ C, v.val ∈ simpleInterval G ι o j) := by
  classical
  constructor
  · intro h; rw [attachedStructuralIdx] at h; split_ifs at h with hex
    exact ⟨hex.2.2.2, (Option.some.inj h) ▸
      (existsUnique_interval_of_not_satisfiesNoCycle hex.2.1 hex.2.2.1 hex.2.2.2).choose_spec.1⟩
  · rintro ⟨hnot, hC⟩
    have hex : ∃ _ : Finite V, ∃ _ : ι ≠ o, ∃ _ : IsDownstream G ι o,
        ¬ SatisfiesNoCycleCondition G ι o K := ⟨‹Finite V›, hne, hdown, hnot⟩
    simp only [attachedStructuralIdx, hex, ↓reduceDIte]
    exact congrArg some
      ((existsUnique_interval_of_not_satisfiesNoCycle hne hdown hnot).choose_spec.2 j hC).symm

/-- When `K` violates `SatisfiesNoCycleCondition`, `attachedStructuralIdx G ι o K = some j` for
some `j`. -/
theorem exists_attachedStructuralIdx_eq_some [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) {K : AppendageComponent G ι o}
    (hnot : ¬ SatisfiesNoCycleCondition G ι o K) :
    ∃ j : Fin (superSimpleOrderCount G ι o), attachedStructuralIdx G ι o K = some j := by
  obtain ⟨j, hj, -⟩ := existsUnique_interval_of_not_satisfiesNoCycle hne hdown hnot
  exact ⟨j, (attachedStructuralIdx_eq_some_iff hne hdown K j).mpr ⟨hnot, hj⟩⟩

/-- When `K` satisfies `SatisfiesNoCycleCondition`, `attachedStructuralIdx G ι o K = none`. -/
theorem attachedStructuralIdx_eq_none_of_satisfies {G : Digraph V} {ι o : V}
    {K : AppendageComponent G ι o} (hsat : SatisfiesNoCycleCondition G ι o K) :
    attachedStructuralIdx G ι o K = none := by
  classical
  rw [attachedStructuralIdx]; split_ifs with hex
  · exact absurd hsat hex.2.2.2
  · rfl

/-- The vertex set of the `j`-th super-simple structural subnetwork `L'(ρ_j, ρ_{j+1})`:
`{ρ_j, ρ_{j+1}} ∪ simpleInterval G ι o j` together with `K.vertexSet` for every appendage component
`K` with `attachedStructuralIdx G ι o K = some j`. -/
@[expose] def superSimpleStructuralVertexSet (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) : Set V :=
  {v : V | v = superSimpleSeq G ι o j.castSucc ∨ v = superSimpleSeq G ι o j.succ ∨
    v ∈ simpleInterval G ι o j ∨
    ∃ K : AppendageComponent G ι o, attachedStructuralIdx G ι o K = some j ∧ v ∈ K.vertexSet}

lemma superSimpleStructuralVertexSet_def (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) :
    superSimpleStructuralVertexSet G ι o j =
      {v : V | v = superSimpleSeq G ι o j.castSucc ∨ v = superSimpleSeq G ι o j.succ ∨
        v ∈ simpleInterval G ι o j ∨
        ∃ K : AppendageComponent G ι o,
          attachedStructuralIdx G ι o K = some j ∧ v ∈ K.vertexSet} := rfl

@[simp, grind =] theorem mem_superSimpleStructuralVertexSet_iff {G : Digraph V} {ι o : V}
    {j : Fin (superSimpleOrderCount G ι o)} {v : V} :
    v ∈ superSimpleStructuralVertexSet G ι o j ↔
      v = superSimpleSeq G ι o j.castSucc ∨ v = superSimpleSeq G ι o j.succ ∨
        v ∈ simpleInterval G ι o j ∨
        ∃ K : AppendageComponent G ι o,
          attachedStructuralIdx G ι o K = some j ∧ v ∈ K.vertexSet := .rfl

/-- The `j`-th super-simple structural subnetwork `L'(ρ_j, ρ_{j+1})`, induced by `G` on
`superSimpleStructuralVertexSet G ι o j`. -/
@[expose] def superSimpleStructuralSubnetwork (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) :
    Digraph (superSimpleStructuralVertexSet G ι o j) :=
  G.induce (superSimpleStructuralVertexSet G ι o j)

lemma superSimpleStructuralSubnetwork_def (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) :
    superSimpleStructuralSubnetwork G ι o j = G.induce (superSimpleStructuralVertexSet G ι o j) :=
  rfl

@[simp, grind =] theorem superSimpleStructuralSubnetwork_adj {G : Digraph V} {ι o : V}
    {j : Fin (superSimpleOrderCount G ι o)}
    {u v : superSimpleStructuralVertexSet G ι o j} :
    (superSimpleStructuralSubnetwork G ι o j).Adj u v ↔ G.Adj u.val v.val := Digraph.induce_adj

/-- **Disjoint partition of `V \ Σ`**: the no-cycle appendage components `K.vertexSet` together
with the augmented interval sets
`simpleInterval G ι o j ∪ ⋃ {K | attachedStructuralIdx G ι o K = some j} K.vertexSet`
partition `{v : V | ¬ IsSuperSimpleNode G ι o v}` pairwise disjointly. -/
theorem union_appendage_structural_compl_superSimple [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    (⋃ K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}, K.val.vertexSet) ∪
      (⋃ j : Fin (superSimpleOrderCount G ι o),
        simpleInterval G ι o j ∪
          ⋃ K : {K : AppendageComponent G ι o // attachedStructuralIdx G ι o K = some j},
            K.val.vertexSet) =
      {v : V | ¬ IsSuperSimpleNode G ι o v} ∧
    Disjoint
      (⋃ K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}, K.val.vertexSet)
      (⋃ j : Fin (superSimpleOrderCount G ι o),
        simpleInterval G ι o j ∪
          ⋃ K : {K : AppendageComponent G ι o // attachedStructuralIdx G ι o K = some j},
            K.val.vertexSet) ∧
    Pairwise (fun K₁ K₂ : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K} ↦
      Disjoint K₁.val.vertexSet K₂.val.vertexSet) ∧
    Pairwise (fun j₁ j₂ : Fin (superSimpleOrderCount G ι o) ↦
      Disjoint
        (simpleInterval G ι o j₁ ∪
          ⋃ K : {K : AppendageComponent G ι o // attachedStructuralIdx G ι o K = some j₁},
            K.val.vertexSet)
        (simpleInterval G ι o j₂ ∪
          ⋃ K : {K : AppendageComponent G ι o // attachedStructuralIdx G ι o K = some j₂},
            K.val.vertexSet)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
    refine ⟨?_, fun hv_not_ss ↦ ?_⟩
    · rintro (⟨K, _, hvK⟩ | ⟨j, hvj | ⟨K, _, hvK⟩⟩)
      · exact fun hv_ss ↦ (isAppendageNode_iff.mp (K.vertexSet_subset hvK)) hv_ss.1
      · exact not_isSuperSimpleNode_of_mem_simpleInterval hvj
      · exact fun hv_ss ↦ (isAppendageNode_iff.mp (K.vertexSet_subset hvK)) hv_ss.1
    · by_cases hv_simp : IsSimpleNode G ι o v
      · have hv_u : v ∈ {w : V | IsSimpleNode G ι o w ∧ ¬ IsSuperSimpleNode G ι o w} :=
          ⟨hv_simp, hv_not_ss⟩
        rw [← iUnion_simpleInterval_eq hne hdown, Set.mem_iUnion] at hv_u
        obtain ⟨j, hj⟩ := hv_u; exact .inr ⟨j, .inl hj⟩
      · have hv_app : v ∈ appendageVertexSet G ι o := isAppendageNode_iff.mpr hv_simp
        rw [← AppendageComponent.iUnion_vertexSet_eq G ι o, Set.mem_iUnion] at hv_app
        obtain ⟨K, hvK⟩ := hv_app
        by_cases hsat : SatisfiesNoCycleCondition G ι o K
        · exact .inl ⟨K, hsat, hvK⟩
        · obtain ⟨j, hj⟩ := exists_attachedStructuralIdx_eq_some hne hdown hsat
          exact .inr ⟨j, .inr ⟨K, hj, hvK⟩⟩
  · rw [Set.disjoint_left]; rintro v hv1 hv2
    simp only [Set.mem_iUnion, Set.mem_union, Subtype.exists] at hv1 hv2
    obtain ⟨K₁, hsat₁, hvK₁⟩ := hv1
    obtain ⟨j, hvj | ⟨K₂, hj₂, hvK₂⟩⟩ := hv2
    · exact (isAppendageNode_iff.mp (K₁.vertexSet_subset hvK₁))
        (isSimpleNode_of_mem_simpleInterval hvj)
    · have hneK : K₁ ≠ K₂ := fun heq ↦ by
        subst heq; rw [attachedStructuralIdx_eq_none_of_satisfies hsat₁] at hj₂; cases hj₂
      exact (AppendageComponent.pairwise_disjoint_vertexSet G ι o hneK).le_bot ⟨hvK₁, hvK₂⟩
  · exact fun K₁ K₂ hneK ↦
      AppendageComponent.pairwise_disjoint_vertexSet G ι o fun h ↦ hneK (Subtype.ext h)
  · intro j₁ j₂ hnej; rw [Set.disjoint_left]
    rintro v (hv₁ | hvK₁) (hv₂ | hvK₂)
    · exact (pairwise_disjoint_simpleInterval hne hdown hnej).le_bot ⟨hv₁, hv₂⟩
    · simp only [Set.mem_iUnion, Subtype.exists] at hvK₂; obtain ⟨K₂, _, hvK₂⟩ := hvK₂
      exact (isAppendageNode_iff.mp (K₂.vertexSet_subset hvK₂))
        (isSimpleNode_of_mem_simpleInterval hv₁)
    · simp only [Set.mem_iUnion, Subtype.exists] at hvK₁; obtain ⟨K₁, _, hvK₁⟩ := hvK₁
      exact (isAppendageNode_iff.mp (K₁.vertexSet_subset hvK₁))
        (isSimpleNode_of_mem_simpleInterval hv₂)
    · simp only [Set.mem_iUnion, Subtype.exists] at hvK₁ hvK₂
      obtain ⟨K₁, hj₁, hvK₁⟩ := hvK₁; obtain ⟨K₂, hj₂, hvK₂⟩ := hvK₂
      have hneK : K₁ ≠ K₂ := fun heq ↦ hnej (Option.some.inj (hj₁.symm.trans (heq ▸ hj₂)))
      exact (AppendageComponent.pairwise_disjoint_vertexSet G ι o hneK).le_bot ⟨hvK₁, hvK₂⟩

/-- The input node `ι` belongs to `structuralVertexSet G ι o` whenever `ι ≠ o` and
`IsDownstream G ι o`. -/
theorem input_mem_structuralVertexSet {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    ι ∈ structuralVertexSet G ι o :=
  .inl (isSuperSimpleNode_input hne hdown).1

/-- The output node `o` belongs to `structuralVertexSet G ι o` whenever `ι ≠ o` and
`IsDownstream G ι o`. -/
theorem output_mem_structuralVertexSet {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    o ∈ structuralVertexSet G ι o :=
  .inl (isSuperSimpleNode_output hne hdown).1

/-- **Structural subnetwork path invariance**: `P : List (structuralVertexSet G ι o)` is an
`ιo`-simple path in `structuralSubnetwork G ι o` iff `P.map Subtype.val` is an `ιo`-simple path in
`G`. -/
theorem isIOPath_structuralSubnetwork_iff {G : Digraph V} {ι o : V}
    (hι : ι ∈ structuralVertexSet G ι o) (ho : o ∈ structuralVertexSet G ι o)
    {P : List (structuralVertexSet G ι o)} :
    IsIOPath (structuralSubnetwork G ι o) ⟨ι, hι⟩ ⟨o, ho⟩ P ↔
      IsIOPath G ι o (P.map Subtype.val) := by
  refine ⟨fun hP ↦ ⟨hP.1.map_subtypeVal, by have := hP.2; rwa [List.length_map]⟩, ?_⟩
  rintro ⟨hP_m, hlen_m⟩
  have hmem : ∀ w ∈ P.map Subtype.val, w ∈ structuralVertexSet G ι o := by
    intro w hw; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw; exact u.property
  have hlift := isDirectedPathFromTo_pmap_induce hP_m hmem hι ho
  rw [pmap_subtype_map_val P hmem] at hlift
  exact ⟨hlift, by rwa [List.length_map] at hlen_m⟩

/-- **Structural subnetwork node invariance**: `G` and `structuralSubnetwork G ι o` have the exact
same simple and super-simple nodes. -/
theorem isSimpleNode_and_isSuperSimpleNode_structuralSubnetwork_iff {G : Digraph V} {ι o : V}
    (hι : ι ∈ structuralVertexSet G ι o) (ho : o ∈ structuralVertexSet G ι o)
    (v : structuralVertexSet G ι o) :
    (IsSimpleNode (structuralSubnetwork G ι o) ⟨ι, hι⟩ ⟨o, ho⟩ v ↔ IsSimpleNode G ι o v.val) ∧
    (IsSuperSimpleNode (structuralSubnetwork G ι o) ⟨ι, hι⟩ ⟨o, ho⟩ v ↔
      IsSuperSimpleNode G ι o v.val) := by
  have lift : ∀ P : List V, IsIOPath G ι o P →
      ∃ Q : List (structuralVertexSet G ι o), Q.map Subtype.val = P ∧
        IsIOPath (structuralSubnetwork G ι o) ⟨ι, hι⟩ ⟨o, ho⟩ Q := fun P hP ↦ by
    have hmem : ∀ w ∈ P, w ∈ structuralVertexSet G ι o := fun w hw ↦
      .inl (isSimpleNode_iff.mpr ⟨P, hP, hw⟩)
    have hQ := map_val_pmap_subtype P hmem
    have hP' : IsIOPath G ι o ((List.pmap Subtype.mk P hmem).map Subtype.val) := by rwa [hQ]
    exact ⟨List.pmap Subtype.mk P hmem, hQ, (isIOPath_structuralSubnetwork_iff hι ho).mpr hP'⟩
  have hsimp : IsSimpleNode (structuralSubnetwork G ι o) ⟨ι, hι⟩ ⟨o, ho⟩ v ↔
      IsSimpleNode G ι o v.val := by
    refine ⟨fun ⟨Q, hQ, hvQ⟩ ↦ ⟨Q.map Subtype.val,
      (isIOPath_structuralSubnetwork_iff hι ho).mp hQ, List.mem_map.mpr ⟨v, hvQ, rfl⟩⟩, ?_⟩
    rintro ⟨P, hP, hvP⟩
    obtain ⟨Q, hQ_map, hQ_io⟩ := lift P hP
    obtain ⟨w, hwQ, hweq⟩ := List.mem_map.mp (hQ_map ▸ hvP)
    exact ⟨Q, hQ_io, Subtype.ext hweq ▸ hwQ⟩
  refine ⟨hsimp, ⟨fun ⟨hs, hall⟩ ↦ ⟨hsimp.mp hs, fun P hP ↦ ?_⟩,
      fun ⟨hs, hall⟩ ↦ ⟨hsimp.mpr hs, fun Q hQ ↦ ?_⟩⟩⟩
  · obtain ⟨Q, hQ_map, hQ_io⟩ := lift P hP
    exact hQ_map ▸ List.mem_map.mpr ⟨v, hall Q hQ_io, rfl⟩
  · obtain ⟨w, hwQ, hweq⟩ := List.mem_map.mp
      (hall (Q.map Subtype.val) ((isIOPath_structuralSubnetwork_iff hι ho).mp hQ))
    exact Subtype.ext hweq ▸ hwQ

end CycleSeparationAndAttachment

section Witnesses

private lemma isAppendageNode_of_unique_in_out {V : Type*} {G : Digraph V} {ι o z w : V}
    (hzι : z ≠ ι) (hzo : z ≠ o)
    (hin : ∀ u, G.Adj u z → u = w) (hout : ∀ v, G.Adj z v → v = w) :
    IsAppendageNode G ι o z := by
  rw [isAppendageNode_iff, isSimpleNode_iff]; rintro ⟨P, hP, hzP⟩
  obtain ⟨L, R, hEq⟩ := List.mem_iff_append.mp hzP
  have hL_ne : L ≠ [] := fun hnil ↦ hzι (Option.some.inj
    ((by rw [hEq, hnil]; rfl : P.head? = some z).symm.trans hP.1.2.1))
  have hR_ne : R ≠ [] := fun hnil ↦ hzo (Option.some.inj
    ((by rw [hEq, hnil]; simp : P.getLast? = some z).symm.trans hP.1.2.2))
  have hch := hP.1.1.isChain; have hnd := hP.1.1.nodup; rw [hEq] at hch hnd
  have hwL : w ∈ L := (hin _ ((List.isChain_append.mp hch).2.2 _
    (List.getLast?_eq_some_getLast hL_ne) z rfl)) ▸ List.getLast_mem hL_ne
  have hwR : w ∈ z :: R := by
    rcases R with _ | ⟨v, t⟩
    · exact absurd rfl hR_ne
    · obtain rfl : v = w := hout v (List.isChain_cons_cons.mp (List.isChain_append.mp hch).2.1).1
      simp
  exact (List.nodup_append.mp hnd).2.2 w hwL w hwR rfl

private lemma forall_mem_of_isChain_closed {V : Type*} {D : Digraph V} {U C : Set V}
    (hcl : ∀ u ∈ U, ∀ v, D.Adj u v → v ∉ C → v ∈ U)
    {P : List V} (hch : P.IsChain D.Adj) (havoid : ∀ v ∈ P, v ∉ C)
    {u₀ : V} (hhd : P.head? = some u₀) (hu₀ : u₀ ∈ U) : ∀ v ∈ P, v ∈ U := by
  induction P generalizing u₀ with
  | nil => intro _ hv; simp at hv
  | cons x t ih =>
    obtain rfl : x = u₀ := Option.some.inj hhd
    intro v hv; rcases List.mem_cons.mp hv with rfl | hvt
    · exact hu₀
    · cases t with
      | nil => simp at hvt
      | cons y rest =>
        rw [List.isChain_cons_cons] at hch
        exact ih hch.2 (fun z hz ↦ havoid z (.tail _ hz)) rfl
          (hcl x hu₀ y hch.1 (havoid y (by simp))) v hvt

private lemma reflTransGen_induce_eq_of_isolated {V : Type*} {D : Digraph V} {S : Set V}
    {s₀ : V} (hout : ∀ b, D.Adj s₀ b → b ∉ S) {x z : S} (hx : x.val = s₀)
    (hrt : ReflTransGen (D.induce S).Adj x z) : z.val = s₀ := by
  induction hrt with
  | refl => exact hx
  | @tail _ b _ hadj ih => exact absurd b.property (hout b.val (ih ▸ Digraph.induce_adj.mp hadj))

/-- Canonical core SISO network `0 → 4`, `0 → 1 → 4`, `1 ↔ 2`, `0 ↔ 3` (`ι = 0`, `o = 4`)
exhibiting simultaneously a non-empty simple interval `1 ∈ L_0`, a no-cycle appendage component
`{3}`, and a cycle-forming appendage component `{2}` attached to interval `0`. -/
def cycleAttachmentWitnessDigraph : Digraph (Fin 5) :=
  Digraph.ofArcSet {(0, 4), (0, 1), (1, 4), (1, 2), (2, 1), (0, 3), (3, 0)}

/-- Joint non-vacuity witness on `cycleAttachmentWitnessDigraph`: `(G, 0, 4)` is core SISO with
`superSimpleOrderCount = 1`, `1 ∈ simpleInterval j₀`, a no-cycle appendage component `K_nc = {3}`
(`attachedStructuralIdx = none`), and a cycle-forming appendage component `K_cyc = {2}`
(`¬ SatisfiesNoCycleCondition`, `attachedStructuralIdx = some j₀`, and
`2 ∈ superSimpleStructuralVertexSet j₀`). -/
theorem cycleAttachment_witness :
    IsCoreSISO cycleAttachmentWitnessDigraph 0 4 ∧
      superSimpleOrderCount cycleAttachmentWitnessDigraph 0 4 = 1 ∧
      ∃ j₀ : Fin (superSimpleOrderCount cycleAttachmentWitnessDigraph 0 4),
        j₀.val = 0 ∧
        (1 : Fin 5) ∈ simpleInterval cycleAttachmentWitnessDigraph 0 4 j₀ ∧
        ∃ K_nc K_cyc : AppendageComponent cycleAttachmentWitnessDigraph 0 4,
          K_nc.vertexSet = {(3 : Fin 5)} ∧
          SatisfiesNoCycleCondition cycleAttachmentWitnessDigraph 0 4 K_nc ∧
          attachedStructuralIdx cycleAttachmentWitnessDigraph 0 4 K_nc = none ∧
          K_cyc.vertexSet = {(2 : Fin 5)} ∧
          ¬ SatisfiesNoCycleCondition cycleAttachmentWitnessDigraph 0 4 K_cyc ∧
          attachedStructuralIdx cycleAttachmentWitnessDigraph 0 4 K_cyc = some j₀ ∧
          (2 : Fin 5) ∈ superSimpleStructuralVertexSet cycleAttachmentWitnessDigraph 0 4 j₀ := by
  let G := cycleAttachmentWitnessDigraph
  have hadj : ∀ u v : Fin 5, G.Adj u v ↔
      (u, v) ∈ ({(0, 4), (0, 1), (1, 4), (1, 2), (2, 1), (0, 3), (3, 0)} : Set (Fin 5 × Fin 5)) :=
    fun _ _ ↦ .rfl
  have h04 : IsDownstream G 0 4 := isDownstream_of_adj (by rw [hadj]; decide)
  have h01 : IsDownstream G 0 1 := isDownstream_of_adj (by rw [hadj]; decide)
  have h14 : IsDownstream G 1 4 := isDownstream_of_adj (by rw [hadj]; decide)
  have hcore : IsCoreSISO G 0 4 := fun v ↦ by
    fin_cases v
    · exact ⟨isDownstream_refl _ _, h04⟩
    · exact ⟨h01, h14⟩
    · exact ⟨h01.trans (isDownstream_of_adj (by rw [hadj]; decide)),
        (isDownstream_of_adj (by rw [hadj]; decide)).trans h14⟩
    · exact ⟨isDownstream_of_adj (by rw [hadj]; decide),
        (isDownstream_of_adj (by rw [hadj]; decide)).trans h04⟩
    · exact ⟨h04, isUpstream_refl _ _⟩
  have hne : (0 : Fin 5) ≠ 4 := by decide
  have hP₀ : IsIOPath G 0 4 [0, 4] :=
    ⟨⟨⟨by simp, by decide,
      by simp only [List.isChain_cons_cons, List.isChain_singleton, hadj]; decide⟩, rfl, rfl⟩,
      by simp⟩
  have hP₁ : IsIOPath G 0 4 [0, 1, 4] :=
    ⟨⟨⟨by simp, by decide,
      by simp only [List.isChain_cons_cons, List.isChain_singleton, hadj]; decide⟩, rfl, rfl⟩,
      by simp⟩
  have h2_app : IsAppendageNode G 0 4 2 :=
    isAppendageNode_of_unique_in_out (w := 1) (by decide) (by decide)
      (fun u hu ↦ by rw [hadj] at hu; fin_cases u <;> revert hu <;> decide)
      (fun v hv ↦ by rw [hadj] at hv; fin_cases v <;> revert hv <;> decide)
  have h3_app : IsAppendageNode G 0 4 3 :=
    isAppendageNode_of_unique_in_out (w := 0) (by decide) (by decide)
      (fun u hu ↦ by rw [hadj] at hu; fin_cases u <;> revert hu <;> decide)
      (fun v hv ↦ by rw [hadj] at hv; fin_cases v <;> revert hv <;> decide)
  have h1_not_ss : ¬ IsSuperSimpleNode G 0 4 1 := fun h ↦
    (by decide : (1 : Fin 5) ∉ ([0, 4] : List (Fin 5))) (h.2 [0, 4] hP₀)
  have h2_not_ss : ¬ IsSuperSimpleNode G 0 4 2 := fun h ↦ (isAppendageNode_iff.mp h2_app) h.1
  have h3_not_ss : ¬ IsSuperSimpleNode G 0 4 3 := fun h ↦ (isAppendageNode_iff.mp h3_app) h.1
  have hss_iff : ∀ v : Fin 5, IsSuperSimpleNode G 0 4 v ↔ v = 0 ∨ v = 4 := fun v ↦ by
    fin_cases v
    · exact iff_of_true (isSuperSimpleNode_input hne h04) (by decide)
    · exact iff_of_false h1_not_ss (by decide)
    · exact iff_of_false h2_not_ss (by decide)
    · exact iff_of_false h3_not_ss (by decide)
    · exact iff_of_true (isSuperSimpleNode_output hne h04) (by decide)
  have hq : superSimpleOrderCount G 0 4 = 1 := by
    classical
    rw [superSimpleOrderCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hflt : (Finset.univ.filter (IsSuperSimpleNode G 0 4)) = {0, 4} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hss_iff v]
      fin_cases v <;> decide
    rw [hflt]; decide
  let j₀ : Fin (superSimpleOrderCount G 0 4) := ⟨0, by rw [hq]; decide⟩
  have hseq0 : superSimpleSeq G 0 4 j₀.castSucc = 0 :=
    (rfl : j₀.castSucc = 0) ▸ superSimpleSeq_zero hne h04
  have hseq1 : superSimpleSeq G 0 4 j₀.succ = 4 :=
    (Fin.ext (by simp [j₀, hq]) : j₀.succ = ⟨superSimpleOrderCount G 0 4, Nat.lt_succ_self _⟩) ▸
      superSimpleSeq_last hne h04
  have h1_int : (1 : Fin 5) ∈ simpleInterval G 0 4 j₀ :=
    ⟨⟨[0, 1, 4], hP₁, by simp⟩, h1_not_ss, [0, 1, 4], hP₁, [], [], [], [],
      by rw [hseq0, hseq1]; rfl⟩
  have h3_app_mem : (3 : Fin 5) ∈ appendageVertexSet G 0 4 := h3_app
  have h2_app_mem : (2 : Fin 5) ∈ appendageVertexSet G 0 4 := h2_app
  let K_nc : AppendageComponent G 0 4 := (appendageSubnetwork G 0 4).toSCC ⟨3, h3_app_mem⟩
  let K_cyc : AppendageComponent G 0 4 := (appendageSubnetwork G 0 4).toSCC ⟨2, h2_app_mem⟩
  have h3_car : (⟨3, h3_app_mem⟩ : appendageVertexSet G 0 4) ∈ K_nc.carrier := rfl
  have h2_car : (⟨2, h2_app_mem⟩ : appendageVertexSet G 0 4) ∈ K_cyc.carrier := rfl
  have h3_out_app : ∀ b : Fin 5, G.Adj 3 b → b ∉ appendageVertexSet G 0 4 := fun b hb hmem ↦ by
    have hb0 : b = 0 := by rw [hadj] at hb; fin_cases b <;> revert hb <;> decide
    subst hb0; exact (isAppendageNode_iff.mp hmem) (isSuperSimpleNode_input hne h04).1
  have hK_nc_set : K_nc.vertexSet = {(3 : Fin 5)} := by
    ext v; simp only [Set.mem_singleton_iff]
    refine ⟨fun ⟨hv_app, hv_car⟩ ↦ reflTransGen_induce_eq_of_isolated h3_out_app rfl
      (Digraph.SCC.reflTransGen_of_mem_carrier h3_car hv_car), fun h ↦ h ▸ ⟨h3_app_mem, rfl⟩⟩
  have hK_cyc_set : K_cyc.vertexSet = {(2 : Fin 5)} := by
    ext v; simp only [Set.mem_singleton_iff]
    refine ⟨fun ⟨hv_app, hv_car⟩ ↦ ?_, fun h ↦ h ▸ ⟨h2_app_mem, rfl⟩⟩
    fin_cases v
    · exact absurd (isSuperSimpleNode_input hne h04).1 (isAppendageNode_iff.mp hv_app)
    · exact absurd ⟨[0, 1, 4], hP₁, by simp⟩ (isAppendageNode_iff.mp hv_app)
    · rfl
    · exact absurd (reflTransGen_induce_eq_of_isolated h3_out_app rfl
        (Digraph.SCC.reflTransGen_of_mem_carrier hv_car h2_car)) (by dsimp only; decide)
    · exact absurd (isSuperSimpleNode_output hne h04).1 (isAppendageNode_iff.mp hv_app)
  have hsat_nc : SatisfiesNoCycleCondition G 0 4 K_nc := by
    by_contra hnot
    obtain ⟨C, hC, ⟨x, hxC, hxK⟩, ⟨y, hyC, hyK⟩⟩ :=
      (not_satisfiesNoCycleCondition_iff hne h04 K_nc).mp hnot
    rw [hK_nc_set, Set.mem_singleton_iff] at hxK hyK
    have h3_out_ss : ∀ b : Fin 5, G.Adj 3 b → b ∉ {w : Fin 5 | ¬ IsSuperSimpleNode G 0 4 w} :=
      fun b hb hmem ↦ by
        have hb0 : b = 0 := by rw [hadj] at hb; fin_cases b <;> revert hb <;> decide
        subst hb0; exact hmem (isSuperSimpleNode_input hne h04)
    exact hyK (reflTransGen_induce_eq_of_isolated h3_out_ss hxK
      (reflTransGen_cycle_of_mem hC hxC hyC))
  let u₁ : {w : Fin 5 // ¬ IsSuperSimpleNode G 0 4 w} := ⟨1, h1_not_ss⟩
  let u₂ : {w : Fin 5 // ¬ IsSuperSimpleNode G 0 4 w} := ⟨2, h2_not_ss⟩
  have hC_cyc : (G.induce {w : Fin 5 | ¬ IsSuperSimpleNode G 0 4 w}).IsDirectedCycle [u₁, u₂] :=
    ⟨by simp, by simp [u₁, u₂],
      by simp only [List.isChain_cons_cons, List.isChain_singleton, Digraph.induce_adj, u₁, u₂,
        hadj]; decide,
      by simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons,
        Digraph.induce_adj, u₁, u₂, hadj]; decide⟩
  have hnot_cyc : ¬ SatisfiesNoCycleCondition G 0 4 K_cyc :=
    (not_satisfiesNoCycleCondition_iff hne h04 K_cyc).mpr
      ⟨[u₁, u₂], hC_cyc, ⟨u₂, by simp, by simp [hK_cyc_set, u₂]⟩,
        ⟨u₁, by simp, by simp [hK_cyc_set, u₁]⟩⟩
  have hatt_cyc : attachedStructuralIdx G 0 4 K_cyc = some j₀ :=
    (attachedStructuralIdx_eq_some_iff hne h04 K_cyc j₀).mpr
      ⟨hnot_cyc, [u₁, u₂], hC_cyc, ⟨u₂, by simp, by simp [hK_cyc_set, u₂]⟩, ⟨u₁, by simp, h1_int⟩⟩
  exact ⟨hcore, hq, j₀, rfl, h1_int, K_nc, K_cyc, hK_nc_set, hsat_nc,
    attachedStructuralIdx_eq_none_of_satisfies hsat_nc, hK_cyc_set, hnot_cyc, hatt_cyc,
    .inr (.inr (.inr ⟨K_cyc, hatt_cyc, by simp [hK_cyc_set]⟩))⟩

/-- Canonical 5-node core SISO network `0 → 1 → 2 → 3 → 4`, `0 → 2`, `2 → 4`, `3 → 1` (`ι = 0`,
`o = 4`) demonstrating sharpness of unidirectional walk separation in `G \ Σ`. -/
def walkSeparationWitnessDigraph : Digraph (Fin 5) :=
  Digraph.ofArcSet {(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (2, 4), (3, 1)}

/-- **Sharpness witness for `le_of_reflTransGen_not_superSimple`**: in the 5-node core SISO network
`walkSeparationWitnessDigraph`, `superSimpleOrderCount = 2` (`Σ = {0, 2, 4}`), `1 ∈ L_0`, `3 ∈ L_1`,
and `G \ Σ` contains a directed walk from `3 ∈ L_1` to `1 ∈ L_0` (`0 < 1`) while admitting no
directed walk from `1 ∈ L_0` to `3 ∈ L_1`. -/
theorem walkSeparationCounterexample_witness :
    IsCoreSISO walkSeparationWitnessDigraph 0 4 ∧
      superSimpleOrderCount walkSeparationWitnessDigraph 0 4 = 2 ∧
      ∃ (j₀ j₁ : Fin (superSimpleOrderCount walkSeparationWitnessDigraph 0 4))
        (h1 : ¬ IsSuperSimpleNode walkSeparationWitnessDigraph 0 4 1)
        (h3 : ¬ IsSuperSimpleNode walkSeparationWitnessDigraph 0 4 3),
        j₀.val = 0 ∧ j₁.val = 1 ∧ j₀ < j₁ ∧
        (1 : Fin 5) ∈ simpleInterval walkSeparationWitnessDigraph 0 4 j₀ ∧
        (3 : Fin 5) ∈ simpleInterval walkSeparationWitnessDigraph 0 4 j₁ ∧
        ReflTransGen
          (walkSeparationWitnessDigraph.induce
            {x : Fin 5 | ¬ IsSuperSimpleNode walkSeparationWitnessDigraph 0 4 x}).Adj
          ⟨3, h3⟩ ⟨1, h1⟩ ∧
        ¬ ReflTransGen
          (walkSeparationWitnessDigraph.induce
            {x : Fin 5 | ¬ IsSuperSimpleNode walkSeparationWitnessDigraph 0 4 x}).Adj
          ⟨1, h1⟩ ⟨3, h3⟩ := by
  let G := walkSeparationWitnessDigraph
  have hadj : ∀ u v : Fin 5, G.Adj u v ↔
      (u, v) ∈ ({(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (2, 4), (3, 1)} : Set (Fin 5 × Fin 5)) :=
    fun _ _ ↦ .rfl
  have h01 : IsDownstream G 0 1 := isDownstream_of_adj (by rw [hadj]; decide)
  have h12 : IsDownstream G 1 2 := isDownstream_of_adj (by rw [hadj]; decide)
  have h23 : IsDownstream G 2 3 := isDownstream_of_adj (by rw [hadj]; decide)
  have h34 : IsDownstream G 3 4 := isDownstream_of_adj (by rw [hadj]; decide)
  have h02 := h01.trans h12; have h24 := h23.trans h34; have hdown := h02.trans h24
  have hcore : IsCoreSISO G 0 4 := fun v ↦ by
    fin_cases v
    · exact ⟨isDownstream_refl _ _, hdown⟩
    · exact ⟨h01, h12.trans h24⟩
    · exact ⟨h02, h24⟩
    · exact ⟨h02.trans h23, h34⟩
    · exact ⟨hdown, isUpstream_refl _ _⟩
  have hne : (0 : Fin 5) ≠ 4 := by decide
  have hP₀ : IsIOPath G 0 4 [0, 2, 4] := ⟨⟨⟨by simp, by decide,
    by simp only [List.isChain_cons_cons, List.isChain_singleton, hadj]; decide⟩, rfl, rfl⟩,
    by simp⟩
  have hP₁ : IsIOPath G 0 4 [0, 1, 2, 4] := ⟨⟨⟨by simp, by decide,
    by simp only [List.isChain_cons_cons, List.isChain_singleton, hadj]; decide⟩, rfl, rfl⟩,
    by simp⟩
  have hP₂ : IsIOPath G 0 4 [0, 2, 3, 4] := ⟨⟨⟨by simp, by decide,
    by simp only [List.isChain_cons_cons, List.isChain_singleton, hadj]; decide⟩, rfl, rfl⟩,
    by simp⟩
  have h1_not_ss : ¬ IsSuperSimpleNode G 0 4 1 := fun h ↦
    (by decide : (1 : Fin 5) ∉ ([0, 2, 4] : List (Fin 5))) (h.2 [0, 2, 4] hP₀)
  have h3_not_ss : ¬ IsSuperSimpleNode G 0 4 3 := fun h ↦
    (by decide : (3 : Fin 5) ∉ ([0, 2, 4] : List (Fin 5))) (h.2 [0, 2, 4] hP₀)
  have h2_ss : IsSuperSimpleNode G 0 4 2 := by
    refine ⟨⟨[0, 2, 4], hP₀, by simp⟩, fun P hP ↦ ?_⟩; by_contra h2P
    have hall := forall_mem_of_isChain_closed (U := {(0 : Fin 5), 1}) (C := {(2 : Fin 5)})
      (fun u hu v hadj_uv hv ↦ by
        rw [hadj] at hadj_uv; fin_cases u <;> fin_cases v <;> revert hu hadj_uv hv <;> decide)
      hP.1.1.isChain (fun v hv hv2 ↦ h2P ((Set.mem_singleton_iff.mp hv2) ▸ hv))
      hP.1.2.1 (by simp) 4 (List.mem_of_getLast? hP.1.2.2)
    revert hall; decide
  have hss_iff : ∀ v : Fin 5, IsSuperSimpleNode G 0 4 v ↔ v = 0 ∨ v = 2 ∨ v = 4 := fun v ↦ by
    fin_cases v
    · exact iff_of_true (isSuperSimpleNode_input hne hdown) (by decide)
    · exact iff_of_false h1_not_ss (by decide)
    · exact iff_of_true h2_ss (by decide)
    · exact iff_of_false h3_not_ss (by decide)
    · exact iff_of_true (isSuperSimpleNode_output hne hdown) (by decide)
  have hq : superSimpleOrderCount G 0 4 = 2 := by
    classical
    rw [superSimpleOrderCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hflt : (Finset.univ.filter (IsSuperSimpleNode G 0 4)) = {0, 2, 4} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hss_iff v]
      fin_cases v <;> decide
    rw [hflt]; decide
  let j₀ : Fin (superSimpleOrderCount G 0 4) := ⟨0, by rw [hq]; decide⟩
  let j₁ : Fin (superSimpleOrderCount G 0 4) := ⟨1, by rw [hq]; decide⟩
  have hseq0 : superSimpleSeq G 0 4 0 = 0 := superSimpleSeq_zero hne hdown
  have hseq2 : superSimpleSeq G 0 4 ⟨2, by rw [hq]; decide⟩ = 4 :=
    (Fin.ext (by simp [hq]) : (⟨2, by rw [hq]; decide⟩ : Fin (superSimpleOrderCount G 0 4 + 1)) =
      ⟨superSimpleOrderCount G 0 4, Nat.lt_succ_self _⟩) ▸ superSimpleSeq_last hne hdown
  have hseq1 : superSimpleSeq G 0 4 ⟨1, by rw [hq]; decide⟩ = 2 := by
    obtain ⟨⟨_ | _ | _ | m, hm⟩, hk⟩ := (mem_range_superSimpleSeq_iff hne hdown).mpr h2_ss
    · have h0 : (⟨0, hm⟩ : Fin (superSimpleOrderCount G 0 4 + 1)) = 0 := Fin.ext rfl
      rw [h0, hseq0] at hk; exact absurd hk (by decide)
    · exact hk
    · exact absurd (hseq2.symm.trans hk) (by decide)
    · exact absurd (lt_of_lt_of_eq hm (congrArg (· + 1) hq)) (by omega)
  have h1_int : (1 : Fin 5) ∈ simpleInterval G 0 4 j₀ :=
    ⟨⟨[0, 1, 2, 4], hP₁, by simp⟩, h1_not_ss, [0, 1, 2, 4], hP₁, [], [], [], [4], by
      have hc : j₀.castSucc = 0 := rfl
      have hs : j₀.succ = ⟨1, by rw [hq]; decide⟩ := Fin.ext rfl
      rw [hc, hs, hseq0, hseq1]; rfl⟩
  have h3_int : (3 : Fin 5) ∈ simpleInterval G 0 4 j₁ :=
    ⟨⟨[0, 2, 3, 4], hP₂, by simp⟩, h3_not_ss, [0, 2, 3, 4], hP₂, [0], [], [], [], by
      have hc : j₁.castSucc = ⟨1, by rw [hq]; decide⟩ := Fin.ext rfl
      have hs : j₁.succ = ⟨2, by rw [hq]; decide⟩ := Fin.ext rfl
      rw [hc, hs, hseq1, hseq2]; rfl⟩
  have hreach_31 : ReflTransGen
      (G.induce {x : Fin 5 | ¬ IsSuperSimpleNode G 0 4 x}).Adj ⟨3, h3_not_ss⟩ ⟨1, h1_not_ss⟩ :=
    .single (Digraph.induce_adj.mpr (by dsimp only; rw [hadj]; decide))
  have hnot_13 : ¬ ReflTransGen
      (G.induce {x : Fin 5 | ¬ IsSuperSimpleNode G 0 4 x}).Adj ⟨1, h1_not_ss⟩ ⟨3, h3_not_ss⟩ :=
    fun h13 ↦ by
      have hle : (1 : ℕ) ≤ 0 := le_of_reflTransGen_not_superSimple hne hdown h3_int h1_int h13
      omega
  exact ⟨hcore, hq, j₀, j₁, h1_not_ss, h3_not_ss, rfl, rfl, Fin.mk_lt_mk.mpr (by decide),
    h1_int, h3_int, hreach_31, hnot_13⟩

end Witnesses

end Dynamics
