module

public import PaperLib.Dynamics.Homeostasis.BlockIrreducibility
public import PaperLib.Dynamics.Homeostasis.CycleSeparation

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Network.Menger.SetToSet

/-!
# Block-Triangular Factorization and Irreducibility of Homeostasis Matrices

This module proves the Wang–Huang–Antoneli–Golubitsky (WHAG) block-triangular determinant
factorization and multivariate polynomial irreducibility theorem for single-input single-output
(SISO) homeostasis matrices over directed graphs (`Digraph V`), partitioning rows `{v // v ≠ ι}` and
columns `{v // v ≠ o}` into no-cycle appendage blocks and super-simple structural interval blocks.

## Main declarations

- `Dynamics.HomeostasisBlockIdx`, `Dynamics.appendageBlockMatrix`,
  `Dynamics.superSimpleStructuralInput`, `Dynamics.superSimpleStructuralOutput`,
  `Dynamics.structuralBlockMatrix`, `Dynamics.homeostasisRowBlockIdx`,
  `Dynamics.homeostasisColBlockIdx`
- `Dynamics.isAcyclic_blockDependencyDigraph_homeostasis`,
  `Dynamics.det_sisoHomeostasisMatrix_eq_pm_prod_blocks`,
  `Dynamics.det_formalHomeostasisMatrix_eq_pm_prod_blocks`
- `Dynamics.isStronglyConnected_induce_appendageComponent`,
  `Dynamics.isFullyIndecomposable_appendageBlock`, `Dynamics.irreducible_det_formalAppendageBlock`,
  `Dynamics.irreducible_det_formalAppendageBlock_over`,
  `Dynamics.no_internal_superSimple_structuralSubnetwork`,
  `Dynamics.isFullyIndecomposable_structuralBlock`,
  `Dynamics.irreducible_det_formalStructuralBlock`,
  `Dynamics.irreducible_det_formalStructuralBlock_over`,
  `Dynamics.whag_irreducible_factorization_formalHomeostasisMatrix`,
  `Dynamics.whagFourNodeDigraph`, `Dynamics.whagFourNode_witness`

## References

* Xinni Lin, Fernando Antoneli, Yangyang Wang, *Automated Classification of Homeostasis
  Structure in Input-Output Networks*, arXiv:2603.08882 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function Matrix Relation

namespace Dynamics

section Preliminaries
variable {V : Type*}
private lemma map_val_pmap_subtype {α : Type*} {P : α → Prop} :
    ∀ (L : List α) (h : ∀ x ∈ L, P x), (List.pmap Subtype.mk L h).map Subtype.val = L
  | [], _ => rfl
  | _ :: t, h => congrArg (_ :: ·) (map_val_pmap_subtype t fun x hx ↦ h x (.tail _ hx))
private lemma isDirectedPath_singleton (D : Digraph V) (v : V) : D.IsDirectedPath [v] :=
  ⟨List.cons_ne_nil v [], List.nodup_singleton v, List.isChain_singleton v⟩
private lemma isIOPath_of_isDirectedPathFromTo_ne {D : Digraph V} {ι o : V} (hne : ι ≠ o)
    {P : List V} (hP : D.IsDirectedPathFromTo P ι o) : IsIOPath D ι o P := by
  refine ⟨hP, ?_⟩; rcases P with _ | ⟨x, _ | ⟨y, _⟩⟩
  · exact absurd rfl hP.1.ne_nil
  · exact absurd ((Option.some.inj hP.2.1).symm.trans (Option.some.inj hP.2.2)) hne
  · simp
private lemma subpath_of_append {D : Digraph V} {P L Q R : List V} {a b : V} (hnd : P.Nodup)
    (hch : P.IsChain D.Adj) (hEq : P = L ++ Q ++ R) (hne : Q ≠ [])
    (hhd : Q.head? = some a) (hlt : Q.getLast? = some b) : D.IsDirectedPathFromTo Q a b :=
  ⟨⟨hne, (List.nodup_append.mp (List.nodup_append.mp (hEq ▸ hnd)).1).2.1,
    (List.isChain_append.mp (List.isChain_append.mp (hEq ▸ hch)).1).2.1⟩, hhd, hlt⟩
private lemma directedPathFromTo_append_edge {D : Digraph V} {P₁ P₂ : List V} {a b c d : V}
    (h₁ : D.IsDirectedPathFromTo P₁ a b) (h₂ : D.IsDirectedPathFromTo P₂ c d)
    (hadj : D.Adj b c) (hdisj : ∀ x ∈ P₁, ∀ y ∈ P₂, x ≠ y) :
    D.IsDirectedPathFromTo (P₁ ++ P₂) a d :=
  ⟨⟨List.append_ne_nil_of_left_ne_nil h₁.1.ne_nil _,
    List.nodup_append.mpr ⟨h₁.1.nodup, h₂.1.nodup, hdisj⟩,
    List.isChain_append.mpr ⟨h₁.1.isChain, h₂.1.isChain, fun u hu v hv ↦ by
      rw [Option.some.inj (hu.symm.trans h₁.2.2), Option.some.inj (hv.symm.trans h₂.2.1)]
      exact hadj⟩⟩, (List.head?_append_of_ne_nil P₁ h₁.1.ne_nil).trans h₁.2.1,
    (List.getLast?_append_of_ne_nil P₁ h₂.1.ne_nil).trans h₂.2.2⟩
private lemma isDirectedPathFromTo_pmap_induce {D : Digraph V} {S : Set V} {P : List V} {a b : V}
    (hP : D.IsDirectedPathFromTo P a b) (hS : ∀ v ∈ P, v ∈ S) (ha : a ∈ S) (hb : b ∈ S) :
    (D.induce S).IsDirectedPathFromTo (List.pmap Subtype.mk P hS) ⟨a, ha⟩ ⟨b, hb⟩ := by
  set P_sub : List S := List.pmap Subtype.mk P hS
  have hmap : P_sub.map Subtype.val = P := map_val_pmap_subtype P hS
  have hne : P_sub ≠ [] := fun h ↦ hP.1.ne_nil (by rw [← hmap, h]; rfl)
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
  have hch : P_sub.IsChain (D.induce S).Adj := by
    have hv : (P_sub.map Subtype.val).IsChain D.Adj := hmap ▸ hP.1.isChain
    rw [List.isChain_map] at hv; exact hv.imp fun _ _ h ↦ Digraph.induce_adj.mpr h
  exact ⟨⟨hne, (hmap ▸ hP.1.nodup).of_map _, hch⟩, hhd, hlt⟩
private lemma reflTransGen_of_chain {D : Digraph V} {L : List V} (hch : L.IsChain D.Adj)
    {a b : V} (ha : L.head? = some a) (hb : L.getLast? = some b) : ReflTransGen D.Adj a b := by
  induction L generalizing a with
  | nil => simp at ha
  | cons x t ih =>
    obtain rfl : x = a := Option.some.inj ha; rcases t with _ | ⟨y, rest⟩
    · exact Option.some.inj hb ▸ .refl
    · exact .head (List.isChain_cons_cons.mp hch).1
        (ih (List.isChain_cons_cons.mp hch).2 rfl (by simpa [List.getLast?_cons_cons] using hb))
private lemma reflTransGen_induce_of_chain {D : Digraph V} {S : Set V} {L : List V}
    (hch : L.IsChain D.Adj) (hmem : ∀ x ∈ L, x ∈ S) {a b : V} (ha : L.head? = some a)
    (hb : L.getLast? = some b) : ReflTransGen (D.induce S).Adj ⟨a, hmem a (List.mem_of_head? ha)⟩
      ⟨b, hmem b (List.mem_of_getLast? hb)⟩ := by
  induction L generalizing a with
  | nil => simp at ha
  | cons x t ih =>
    obtain rfl : x = a := Option.some.inj ha; rcases t with _ | ⟨y, rest⟩
    · obtain rfl : x = b := Option.some.inj hb; exact .refl
    · exact .head (Digraph.induce_adj.mpr (List.isChain_cons_cons.mp hch).1)
        (ih (List.isChain_cons_cons.mp hch).2 (fun z hz ↦ hmem z (List.mem_cons_of_mem x hz)) rfl
          (by simpa [List.getLast?_cons_cons] using hb))
private lemma exists_directedPathFromTo_of_chain_induce {D : Digraph V} {S : Set V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (h : ReflTransGen (D.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ P : List V, D.IsDirectedPathFromTo P a b ∧ ∀ x ∈ P, x ∈ S := by
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr h
  obtain ⟨q, hq, -⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset p
  have hP : (D.induce S).IsDirectedPathFromTo q.vertices ⟨a, ha⟩ ⟨b, hb⟩ :=
    ⟨⟨@Quiver.Path.vertices_ne_nil S ⟨(D.induce S).AdjHom⟩ ⟨a, ha⟩ ⟨b, hb⟩ q,
      (TauCeti.ArrowWalk.isPath_def q).mp hq, Digraph.isChain_vertices q⟩,
      @Quiver.Path.vertices_head? S ⟨(D.induce S).AdjHom⟩ ⟨a, ha⟩ ⟨b, hb⟩ q, q.vertices_getLast?⟩
  exact ⟨q.vertices.map Subtype.val, hP.map_subtypeVal, fun _ hx ↦
    let ⟨y, _, hy⟩ := List.mem_map.mp hx; hy ▸ y.property⟩
private lemma reflTransGen_cycle_of_mem {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) : ReflTransGen D.Adj u v := by
  obtain ⟨Lu, _, hEqu⟩ := List.mem_iff_append.mp hu
  obtain ⟨Lv, Rv, hEqv⟩ := List.mem_iff_append.mp hv
  have hEqv' : C = (Lv ++ [v]) ++ Rv := by simp [hEqv]
  exact ((reflTransGen_of_chain (List.isChain_append.mp (hEqu ▸ hC.isChain)).2.1 rfl
    (by rw [← List.getLast?_eq_some_getLast hC.ne_nil, hEqu]
        exact (List.getLast?_append_of_ne_nil Lu (List.cons_ne_nil _ _)).symm)).trans
    (.single hC.adj_getLast_head)).trans
    (reflTransGen_of_chain (List.isChain_append.mp (hEqv' ▸ hC.isChain)).1
      (by rw [← List.head?_eq_some_head hC.ne_nil, hEqv']
          exact (List.head?_append_of_ne_nil (Lv ++ [v]) (by simp)).symm) (by simp))
private lemma exists_isDirectedCycle_of_mutually_reachable_set {W : Type*} {D : Digraph W}
    {S : Set W} (hSC : (D.induce S).IsStronglyConnected) {a b : W} (ha : a ∈ S) (hb : b ∉ S)
    (hab : ReflTransGen D.Adj a b) (hba : ReflTransGen D.Adj b a) :
    ∃ C : List W, D.IsDirectedCycle C ∧ (∃ x ∈ C, x ∈ S) ∧ (∃ y ∈ C, y ∉ S) := by
  classical
  have hexit : ∀ {z : W}, ReflTransGen D.Adj a z → (hz : z ∉ S) →
      ∃ xo ∈ S, ∃ (y₁ : W) (hy₁ : y₁ ∉ S),
      D.Adj xo y₁ ∧ ReflTransGen (D.induce Sᶜ).Adj ⟨y₁, hy₁⟩ ⟨z, hz⟩ := by
    intro z haz hz; induction haz with
    | refl => exact absurd ha hz
    | @tail u w _ huw ih =>
      exact if hu : u ∈ S then ⟨u, hu, w, hz, huw, .refl⟩
      else let ⟨xo, hxo, y₁, hy₁, hadj, hw⟩ := ih hu
        ⟨xo, hxo, y₁, hy₁, hadj, hw.tail (Digraph.induce_adj.mpr huw)⟩
  have henter : ∀ {z : W}, ReflTransGen D.Adj z a → (hz : z ∉ S) → ∃ (y₂ : W) (hy₂ : y₂ ∉ S),
      ∃ xi ∈ S, ReflTransGen (D.induce Sᶜ).Adj ⟨z, hz⟩ ⟨y₂, hy₂⟩ ∧ D.Adj y₂ xi := by
    intro z hza hz; induction hza using ReflTransGen.head_induction_on with
    | refl => exact absurd ha hz
    | @head u w huw _ ih =>
      exact if hw : w ∈ S then ⟨u, hz, w, hw, .refl, huw⟩
      else let ⟨y₂, hy₂, xi, hxi, hw, hadj⟩ := ih hw
        ⟨y₂, hy₂, xi, hxi, .head (Digraph.induce_adj.mpr huw) hw, hadj⟩
  obtain ⟨x_out, hx_out, y₁, hy₁, hadj_out, hw1⟩ := hexit hab hb
  obtain ⟨y₂, hy₂, x_in, hx_in, hw2, hadj_in⟩ := henter hba hb
  obtain ⟨Q_out, hQ_out, hQ_out_mem⟩ :=
    exists_directedPathFromTo_of_chain_induce hy₁ hy₂ (hw1.trans hw2)
  obtain ⟨Q_in, hQ_in, hQ_in_mem⟩ :=
    exists_directedPathFromTo_of_chain_induce hx_in hx_out (hSC ⟨x_in, hx_in⟩ ⟨x_out, hx_out⟩)
  have hP := directedPathFromTo_append_edge hQ_out hQ_in hadj_in fun z hz1 _ hz2 heq ↦
    hQ_out_mem z hz1 (heq ▸ hQ_in_mem _ hz2)
  have hclose : D.Adj ((Q_out ++ Q_in).getLast hP.1.ne_nil) ((Q_out ++ Q_in).head hP.1.ne_nil) := by
    rw [Option.some.inj ((List.getLast?_eq_some_getLast hP.1.ne_nil).symm.trans hP.2.2),
      Option.some.inj ((List.head?_eq_some_head hP.1.ne_nil).symm.trans hP.2.1)]
    exact hadj_out
  exact ⟨Q_out ++ Q_in, ⟨hP.1.ne_nil, hP.1.nodup, hP.1.isChain, hclose⟩,
    ⟨x_in, List.mem_append_right _ (List.mem_of_head? hQ_in.2.1), hx_in⟩,
    ⟨y₁, List.mem_append_left _ (List.mem_of_head? hQ_out.2.1), hy₁⟩⟩
end Preliminaries

/-! ### Section 1: Block Index, Subnetwork Block Matrices, and Row/Column Block Maps -/

section BlockDefinitions
/-- Canonical block index type for the WHAG homeostasis matrix factorization of `(G, ι, o)`. -/
abbrev HomeostasisBlockIdx {V : Type*} (G : Digraph V) (ι o : V) : Type _ :=
  {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K} ⊕
    Fin (superSimpleOrderCount G ι o)
/-- Definitional unfolding of `Dynamics.HomeostasisBlockIdx`. -/
lemma homeostasisBlockIdx_def {V : Type*} (G : Digraph V) (ι o : V) :
    HomeostasisBlockIdx G ι o =
      ({K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K} ⊕
        Fin (superSimpleOrderCount G ι o)) := rfl
/-- Principal Jacobian block submatrix `J_K` on `K.vertexSet`. -/
@[expose] def appendageBlockMatrix {V R : Type*} (J : Matrix V V R) (G : Digraph V) (ι o : V)
    (K : AppendageComponent G ι o) : Matrix K.vertexSet K.vertexSet R :=
  J.submatrix Subtype.val Subtype.val
/-- Definitional unfolding of `Dynamics.appendageBlockMatrix`. -/
lemma appendageBlockMatrix_def {V R : Type*} (J : Matrix V V R) (G : Digraph V) (ι o : V)
    (K : AppendageComponent G ι o) :
    appendageBlockMatrix J G ι o K = J.submatrix Subtype.val Subtype.val := rfl
/-- Entry formula for `Dynamics.appendageBlockMatrix`. -/
@[simp, grind =] theorem appendageBlockMatrix_apply {V R : Type*} (J : Matrix V V R)
    (G : Digraph V) (ι o : V) (K : AppendageComponent G ι o) (u v : K.vertexSet) :
    appendageBlockMatrix J G ι o K u v = J u.val v.val := rfl
/-- Canonical input super-simple node `ρ_j` in `superSimpleStructuralVertexSet G ι o j`. -/
@[expose] noncomputable def superSimpleStructuralInput {V : Type*} (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) : superSimpleStructuralVertexSet G ι o j :=
  ⟨superSimpleSeq G ι o j.castSucc, .inl rfl⟩
/-- Definitional unfolding of `Dynamics.superSimpleStructuralInput`. -/
lemma superSimpleStructuralInput_def {V : Type*} (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) :
    superSimpleStructuralInput G ι o j = ⟨superSimpleSeq G ι o j.castSucc, .inl rfl⟩ := rfl
/-- Coercion of `Dynamics.superSimpleStructuralInput` to `V`. -/
@[simp, grind =] theorem coe_superSimpleStructuralInput {V : Type*} (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) :
    (superSimpleStructuralInput G ι o j : V) = superSimpleSeq G ι o j.castSucc := rfl
/-- Canonical output super-simple node `ρ_{j+1}` in `superSimpleStructuralVertexSet G ι o j`. -/
@[expose] noncomputable def superSimpleStructuralOutput {V : Type*} (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) : superSimpleStructuralVertexSet G ι o j :=
  ⟨superSimpleSeq G ι o j.succ, .inr (.inl rfl)⟩
/-- Definitional unfolding of `Dynamics.superSimpleStructuralOutput`. -/
lemma superSimpleStructuralOutput_def {V : Type*} (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) :
    superSimpleStructuralOutput G ι o j = ⟨superSimpleSeq G ι o j.succ, .inr (.inl rfl)⟩ := rfl
/-- Coercion of `Dynamics.superSimpleStructuralOutput` to `V`. -/
@[simp, grind =] theorem coe_superSimpleStructuralOutput {V : Type*} (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) :
    (superSimpleStructuralOutput G ι o j : V) = superSimpleSeq G ι o j.succ := rfl
/-- The `j`-th structural homeostasis block matrix of `J` on `L'(ρ_j, ρ_{j+1})`. -/
@[expose] noncomputable def structuralBlockMatrix {V R : Type*} [DecidableEq V]
    (G : Digraph V) (J : Matrix V V R) (ι o : V) (j : Fin (superSimpleOrderCount G ι o)) :
    Matrix {w : superSimpleStructuralVertexSet G ι o j // w ≠ superSimpleStructuralInput G ι o j}
      {w : superSimpleStructuralVertexSet G ι o j // w ≠ superSimpleStructuralInput G ι o j} R :=
  sisoHomeostasisMatrix (J.submatrix Subtype.val Subtype.val)
    (superSimpleStructuralInput G ι o j) (superSimpleStructuralOutput G ι o j)
/-- Definitional unfolding of `Dynamics.structuralBlockMatrix`. -/
lemma structuralBlockMatrix_def {V R : Type*} [DecidableEq V]
    (G : Digraph V) (J : Matrix V V R) (ι o : V) (j : Fin (superSimpleOrderCount G ι o)) :
    structuralBlockMatrix G J ι o j = sisoHomeostasisMatrix (J.submatrix Subtype.val Subtype.val)
      (superSimpleStructuralInput G ι o j) (superSimpleStructuralOutput G ι o j) := rfl
end BlockDefinitions

/-! ### Section 2: Acyclicity of Block Dependency Digraph and Determinant Factorization -/
section BlockPartitionAndDeterminant
variable {V : Type*} [Finite V]
private lemma exists_unique_simpleInterval_of_simple {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) {x : V} (hsimp : IsSimpleNode G ι o x)
    (hnss : ¬ IsSuperSimpleNode G ι o x) : ∃ j, x ∈ simpleInterval G ι o j :=
  Set.mem_iUnion.mp ((iUnion_simpleInterval_eq hne hdown).symm ▸
    show x ∈ {w : V | IsSimpleNode G ι o w ∧ ¬ IsSuperSimpleNode G ι o w} from ⟨hsimp, hnss⟩)
omit [Finite V] in
private lemma rowCol_eq_inl_of_mem {G : Digraph V} {ι o : V} {v : V}
    {K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}}
    (hvK : v ∈ K.val.vertexSet) :
    ∃ (hv_nsimp : ¬ IsSimpleNode G ι o v) (_ : ¬ IsSuperSimpleNode G ι o v)
      (_ : (appendageSubnetwork G ι o).toSCC ⟨v, isAppendageNode_iff.mpr hv_nsimp⟩ = K.val),
      SatisfiesNoCycleCondition G ι o
        ((appendageSubnetwork G ι o).toSCC ⟨v, isAppendageNode_iff.mpr hv_nsimp⟩) :=
  let h1 := isAppendageNode_iff.mp (K.val.vertexSet_subset hvK)
  let h3 := (AppendageComponent.mem_vertexSet_iff.mp hvK).2
  ⟨h1, fun h ↦ h1 h.1, h3, h3 ▸ K.property⟩

private noncomputable def commonNonSuperSimpleBlockIdx {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) (v : V) (hnss : ¬ IsSuperSimpleNode G ι o v) :
    HomeostasisBlockIdx G ι o := by
  classical
  exact if hsimp : IsSimpleNode G ι o v then
    Sum.inr (exists_unique_simpleInterval_of_simple hne hdown hsimp hnss).choose
  else if hsat : SatisfiesNoCycleCondition G ι o
      ((appendageSubnetwork G ι o).toSCC ⟨v, isAppendageNode_iff.mpr hsimp⟩) then
    Sum.inl ⟨(appendageSubnetwork G ι o).toSCC ⟨v, isAppendageNode_iff.mpr hsimp⟩, hsat⟩
  else Sum.inr (exists_attachedStructuralIdx_eq_some hne hdown hsat).choose

private lemma commonNonSuperSimple_eq_inl_iff {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) {v : V} (hnss : ¬ IsSuperSimpleNode G ι o v)
    (K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}) :
    commonNonSuperSimpleBlockIdx hne hdown v hnss = Sum.inl K ↔ v ∈ K.val.vertexSet := by
  classical
  refine ⟨fun h ↦ ?_, fun hvK ↦ ?_⟩
  · rw [commonNonSuperSimpleBlockIdx] at h; by_cases hsimp : IsSimpleNode G ι o v
    · rw [dite_eq_left_of_eq_true (eq_true hsimp)] at h; cases h
    · rw [dite_eq_right_of_eq_false (eq_false hsimp)] at h
      by_cases hsat : SatisfiesNoCycleCondition G ι o
          ((appendageSubnetwork G ι o).toSCC ⟨v, isAppendageNode_iff.mpr hsimp⟩)
      · rw [dite_eq_left_of_eq_true (eq_true hsat)] at h; obtain ⟨rfl⟩ := Sum.inl.inj h
        exact AppendageComponent.mem_vertexSet_iff.mpr ⟨isAppendageNode_iff.mpr hsimp, rfl⟩
      · rw [dite_eq_right_of_eq_false (eq_false hsat)] at h; cases h
  · obtain ⟨h1, _, hKeq, hsat⟩ := rowCol_eq_inl_of_mem hvK
    rw [commonNonSuperSimpleBlockIdx, dite_eq_right_of_eq_false (eq_false h1),
      dite_eq_left_of_eq_true (eq_true hsat)]
    exact congrArg Sum.inl (Subtype.ext hKeq)

private lemma commonNonSuperSimple_eq_inr_mp {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) {v : V} (hnss : ¬ IsSuperSimpleNode G ι o v)
    {j : Fin (superSimpleOrderCount G ι o)}
    (h : commonNonSuperSimpleBlockIdx hne hdown v hnss = Sum.inr j) :
    v ∈ superSimpleStructuralVertexSet G ι o j ∧ ∀ k, v ≠ superSimpleSeq G ι o k := by
  classical
  have hne_seq : ∀ k, v ≠ superSimpleSeq G ι o k := fun k heq ↦
    hnss (heq ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨k, rfl⟩)
  rw [commonNonSuperSimpleBlockIdx] at h; by_cases hsimp : IsSimpleNode G ι o v
  · rw [dite_eq_left_of_eq_true (eq_true hsimp)] at h
    exact ⟨.inr (.inr (.inl (Sum.inr.inj h ▸
      (exists_unique_simpleInterval_of_simple hne hdown hsimp hnss).choose_spec))), hne_seq⟩
  · rw [dite_eq_right_of_eq_false (eq_false hsimp)] at h
    by_cases hsat : SatisfiesNoCycleCondition G ι o
        ((appendageSubnetwork G ι o).toSCC ⟨v, isAppendageNode_iff.mpr hsimp⟩)
    · rw [dite_eq_left_of_eq_true (eq_true hsat)] at h; cases h
    · rw [dite_eq_right_of_eq_false (eq_false hsat)] at h
      exact ⟨.inr (.inr (.inr ⟨_, Sum.inr.inj h ▸
        (exists_attachedStructuralIdx_eq_some hne hdown hsat).choose_spec,
        AppendageComponent.mem_vertexSet_iff.mpr ⟨isAppendageNode_iff.mpr hsimp, rfl⟩⟩)), hne_seq⟩

private lemma common_inr_of_simple_or_attached {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) {v : V} {j : Fin (superSimpleOrderCount G ι o)}
    (hv : v ∈ simpleInterval G ι o j ∨
      ∃ K : AppendageComponent G ι o, attachedStructuralIdx G ι o K = some j ∧ v ∈ K.vertexSet) :
    ∃ hnss : ¬ IsSuperSimpleNode G ι o v,
      commonNonSuperSimpleBlockIdx hne hdown v hnss = Sum.inr j := by
  classical
  rcases hv with hv_int | ⟨K, hKj, hvK⟩
  · have h1 := isSimpleNode_of_mem_simpleInterval hv_int
    have h2 := not_isSuperSimpleNode_of_mem_simpleInterval hv_int
    have hj : (exists_unique_simpleInterval_of_simple hne hdown h1 h2).choose = j :=
      by_contra fun hne_j ↦ (pairwise_disjoint_simpleInterval hne hdown hne_j).le_bot
        ⟨(exists_unique_simpleInterval_of_simple hne hdown h1 h2).choose_spec, hv_int⟩
    exact ⟨h2, by rw [commonNonSuperSimpleBlockIdx, dite_eq_left_of_eq_true (eq_true h1), hj]⟩
  · have h1 := isAppendageNode_iff.mp (K.vertexSet_subset hvK)
    have hKeq := (AppendageComponent.mem_vertexSet_iff.mp hvK).2
    have h3 : ¬ SatisfiesNoCycleCondition G ι o
        ((appendageSubnetwork G ι o).toSCC ⟨v, isAppendageNode_iff.mpr h1⟩) :=
      hKeq ▸ fun hsat ↦ by rw [attachedStructuralIdx_eq_none_of_satisfies hsat] at hKj; cases hKj
    have hj : (exists_attachedStructuralIdx_eq_some hne hdown h3).choose = j := Option.some.inj
      ((exists_attachedStructuralIdx_eq_some hne hdown h3).choose_spec.symm.trans
        ((congrArg (attachedStructuralIdx G ι o) hKeq).trans hKj))
    exact ⟨fun h ↦ h1 h.1, by
      rw [commonNonSuperSimpleBlockIdx, dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_right_of_eq_false (eq_false h3), hj]⟩

/-- Row block assignment on `{v : V // v ≠ ι}` for `(G, ι, o)`. -/
noncomputable def homeostasisRowBlockIdx (G : Digraph V) (ι o : V) (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) (r : {v : V // v ≠ ι}) : HomeostasisBlockIdx G ι o := by
  classical
  exact if hss : IsSuperSimpleNode G ι o r.val then
    if hk0 : ((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose = 0 then
      absurd (((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose_spec.symm.trans
        ((congrArg (superSimpleSeq G ι o) hk0).trans (superSimpleSeq_zero hne hdown))) r.property
    else Sum.inr ⟨(((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose).val - 1, by
      have hkpos : 0 < (((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose).val :=
        Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      have hklt := (((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose).isLt; omega⟩
  else commonNonSuperSimpleBlockIdx hne hdown r.val hss

/-- Column block assignment on `{v : V // v ≠ o}` for `(G, ι, o)`. -/
noncomputable def homeostasisColBlockIdx (G : Digraph V) (ι o : V) (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) (c : {v : V // v ≠ o}) : HomeostasisBlockIdx G ι o := by
  classical
  exact if hss : IsSuperSimpleNode G ι o c.val then
    if hk : ((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose =
        ⟨superSimpleOrderCount G ι o, Nat.lt_succ_self _⟩ then
      absurd (((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose_spec.symm.trans
        ((congrArg (superSimpleSeq G ι o) hk).trans (superSimpleSeq_last hne hdown))) c.property
    else Sum.inr ⟨(((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose).val,
      Nat.lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose).isLt)
        fun h ↦ hk (Fin.ext h)⟩
  else commonNonSuperSimpleBlockIdx hne hdown c.val hss

omit [Finite V] in
private lemma not_superSimple_of_mem_structural_ne {G : Digraph V} {ι o : V}
    {j : Fin (superSimpleOrderCount G ι o)} {x : V}
    (hx : x ∈ superSimpleStructuralVertexSet G ι o j)
    (h1 : x ≠ superSimpleSeq G ι o j.castSucc) (h2 : x ≠ superSimpleSeq G ι o j.succ) :
    ¬ IsSuperSimpleNode G ι o x
  | hss => hx.elim (fun h ↦ h1 h) fun h ↦ h.elim (fun h ↦ h2 h) fun h ↦ h.elim
      (fun hi ↦ not_isSuperSimpleNode_of_mem_simpleInterval hi hss)
      fun ⟨K, _, hxK⟩ ↦ isAppendageNode_iff.mp (K.vertexSet_subset hxK) hss.1

/-- `homeostasisRowBlockIdx G ι o hne hdown r = Sum.inl K` iff `r.1 ∈ K.1.vertexSet`. -/
theorem homeostasisRowBlockIdx_eq_inl_iff {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) (r : {v : V // v ≠ ι})
    (K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}) :
    homeostasisRowBlockIdx G ι o hne hdown r = Sum.inl K ↔ r.val ∈ K.val.vertexSet := by
  classical
  refine ⟨fun hr ↦ ?_, fun hrK ↦ ?_⟩
  · rw [homeostasisRowBlockIdx] at hr; by_cases hss : IsSuperSimpleNode G ι o r.val
    · rw [dite_eq_left_of_eq_true (eq_true hss)] at hr
      by_cases hk0 : ((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose = 0
      · exact (r.property (((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose_spec.symm.trans
          ((congrArg (superSimpleSeq G ι o) hk0).trans (superSimpleSeq_zero hne hdown)))).elim
      · rw [dite_eq_right_of_eq_false (eq_false hk0)] at hr; cases hr
    · rw [dite_eq_right_of_eq_false (eq_false hss)] at hr
      exact (commonNonSuperSimple_eq_inl_iff hne hdown hss K).mp hr
  · have h2 := (rowCol_eq_inl_of_mem hrK).2.1
    rw [homeostasisRowBlockIdx, dite_eq_right_of_eq_false (eq_false h2)]
    exact (commonNonSuperSimple_eq_inl_iff hne hdown h2 K).mpr hrK

/-- `homeostasisColBlockIdx G ι o hne hdown c = Sum.inl K` iff `c.1 ∈ K.1.vertexSet`. -/
theorem homeostasisColBlockIdx_eq_inl_iff {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) (c : {v : V // v ≠ o})
    (K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}) :
    homeostasisColBlockIdx G ι o hne hdown c = Sum.inl K ↔ c.val ∈ K.val.vertexSet := by
  classical
  refine ⟨fun hc ↦ ?_, fun hcK ↦ ?_⟩
  · rw [homeostasisColBlockIdx] at hc; by_cases hss : IsSuperSimpleNode G ι o c.val
    · rw [dite_eq_left_of_eq_true (eq_true hss)] at hc
      by_cases hk : ((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose =
          ⟨superSimpleOrderCount G ι o, Nat.lt_succ_self _⟩
      · exact (c.property (((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose_spec.symm.trans
          ((congrArg (superSimpleSeq G ι o) hk).trans (superSimpleSeq_last hne hdown)))).elim
      · rw [dite_eq_right_of_eq_false (eq_false hk)] at hc; cases hc
    · rw [dite_eq_right_of_eq_false (eq_false hss)] at hc
      exact (commonNonSuperSimple_eq_inl_iff hne hdown hss K).mp hc
  · have h2 := (rowCol_eq_inl_of_mem hcK).2.1
    rw [homeostasisColBlockIdx, dite_eq_right_of_eq_false (eq_false h2)]
    exact (commonNonSuperSimple_eq_inl_iff hne hdown h2 K).mpr hcK

/-- `homeostasisRowBlockIdx G ι o hne hdown r = Sum.inr j` iff
`r.1 ∈ superSimpleStructuralVertexSet G ι o j` and `r.1 ≠ superSimpleSeq G ι o j.castSucc`. -/
theorem homeostasisRowBlockIdx_eq_inr_iff {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) (r : {v : V // v ≠ ι})
    (j : Fin (superSimpleOrderCount G ι o)) :
    homeostasisRowBlockIdx G ι o hne hdown r = Sum.inr j ↔
      r.val ∈ superSimpleStructuralVertexSet G ι o j ∧ r.val ≠ superSimpleSeq G ι o j.castSucc := by
  classical
  refine ⟨fun hr ↦ ?_, fun ⟨hr_mem, hr_ne⟩ ↦ ?_⟩
  · rw [homeostasisRowBlockIdx] at hr; by_cases hss : IsSuperSimpleNode G ι o r.val
    · rw [dite_eq_left_of_eq_true (eq_true hss)] at hr
      by_cases hk0 : ((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose = 0
      · exact (r.property (((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose_spec.symm.trans
          ((congrArg (superSimpleSeq G ι o) hk0).trans (superSimpleSeq_zero hne hdown)))).elim
      · rw [dite_eq_right_of_eq_false (eq_false hk0)] at hr
        set k := ((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose
        have hkeq := ((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose_spec
        have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        have hj_succ : j.succ = k := Fin.ext (by
          have : j.val = k.val - 1 := (congrArg Fin.val (Sum.inr.inj hr)).symm; simp [this]; omega)
        refine ⟨.inr (.inl (hkeq.symm.trans (congrArg (superSimpleSeq G ι o) hj_succ.symm))),
          fun heq ↦ ?_⟩
        have hval := congrArg Fin.val
          (hj_succ.trans (superSimpleSeq_injective hne hdown (hkeq.trans heq)))
        simp at hval
    · rw [dite_eq_right_of_eq_false (eq_false hss)] at hr
      have h := commonNonSuperSimple_eq_inr_mp hne hdown hss hr; exact ⟨h.1, h.2 j.castSucc⟩
  · rcases hr_mem with heq_cast | heq_succ | hr_rest
    · exact absurd heq_cast hr_ne
    · have hr_ss : IsSuperSimpleNode G ι o r.val :=
        heq_succ ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩
      have hk_eq := superSimpleSeq_injective hne hdown
        (((mem_range_superSimpleSeq_iff hne hdown).mpr hr_ss).choose_spec.trans heq_succ)
      have hk0 : ((mem_range_superSimpleSeq_iff hne hdown).mpr hr_ss).choose ≠ 0 :=
        fun h0 ↦ Fin.succ_ne_zero j (hk_eq.symm.trans h0)
      rw [homeostasisRowBlockIdx, dite_eq_left_of_eq_true (eq_true hr_ss),
        dite_eq_right_of_eq_false (eq_false hk0)]; congr 1; apply Fin.ext; simp [hk_eq]
    · obtain ⟨h2, hc⟩ := common_inr_of_simple_or_attached hne hdown hr_rest
      rw [homeostasisRowBlockIdx, dite_eq_right_of_eq_false (eq_false h2), hc]

/-- `homeostasisColBlockIdx G ι o hne hdown c = Sum.inr j` iff
`c.1 ∈ superSimpleStructuralVertexSet G ι o j` and `c.1 ≠ superSimpleSeq G ι o j.succ`. -/
theorem homeostasisColBlockIdx_eq_inr_iff {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) (c : {v : V // v ≠ o})
    (j : Fin (superSimpleOrderCount G ι o)) :
    homeostasisColBlockIdx G ι o hne hdown c = Sum.inr j ↔
      c.val ∈ superSimpleStructuralVertexSet G ι o j ∧ c.val ≠ superSimpleSeq G ι o j.succ := by
  classical
  refine ⟨fun hc ↦ ?_, fun ⟨hc_mem, hc_ne⟩ ↦ ?_⟩
  · rw [homeostasisColBlockIdx] at hc; by_cases hss : IsSuperSimpleNode G ι o c.val
    · rw [dite_eq_left_of_eq_true (eq_true hss)] at hc
      by_cases hk : ((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose =
          ⟨superSimpleOrderCount G ι o, Nat.lt_succ_self _⟩
      · exact (c.property (((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose_spec.symm.trans
          ((congrArg (superSimpleSeq G ι o) hk).trans (superSimpleSeq_last hne hdown)))).elim
      · rw [dite_eq_right_of_eq_false (eq_false hk)] at hc
        set k := ((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose
        have hkeq := ((mem_range_superSimpleSeq_iff hne hdown).mpr hss).choose_spec
        have hj_cast : j.castSucc = k := Fin.ext (congrArg Fin.val (Sum.inr.inj hc)).symm
        refine ⟨.inl (hkeq.symm.trans (congrArg (superSimpleSeq G ι o) hj_cast.symm)), fun heq ↦ ?_⟩
        have hval := congrArg Fin.val
          (hj_cast.trans (superSimpleSeq_injective hne hdown (hkeq.trans heq)))
        simp at hval
    · rw [dite_eq_right_of_eq_false (eq_false hss)] at hc
      have h := commonNonSuperSimple_eq_inr_mp hne hdown hss hc; exact ⟨h.1, h.2 j.succ⟩
  · rcases hc_mem with heq_cast | heq_succ | hc_rest
    · have hc_ss : IsSuperSimpleNode G ι o c.val :=
        heq_cast ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.castSucc, rfl⟩
      have hk_eq := superSimpleSeq_injective hne hdown
        (((mem_range_superSimpleSeq_iff hne hdown).mpr hc_ss).choose_spec.trans heq_cast)
      have hk : ((mem_range_superSimpleSeq_iff hne hdown).mpr hc_ss).choose ≠
          ⟨superSimpleOrderCount G ι o, Nat.lt_succ_self _⟩ := fun hlast ↦ by
        have hval := congrArg Fin.val (hk_eq.symm.trans hlast)
        simp only [Fin.val_castSucc] at hval; omega
      rw [homeostasisColBlockIdx, dite_eq_left_of_eq_true (eq_true hc_ss),
        dite_eq_right_of_eq_false (eq_false hk)]; congr 1; apply Fin.ext; simp [hk_eq]
    · exact absurd heq_succ hc_ne
    · obtain ⟨h2, hc⟩ := common_inr_of_simple_or_attached hne hdown hc_rest
      rw [homeostasisColBlockIdx, dite_eq_right_of_eq_false (eq_false h2), hc]

/-- Every induced appendage component subgraph `G.induce K.vertexSet` is strongly connected. -/
theorem isStronglyConnected_induce_appendageComponent {W : Type*} {G : Digraph W} {ι o : W}
    (K : AppendageComponent G ι o) : (G.induce K.vertexSet).IsStronglyConnected := fun u v ↦ by
  obtain ⟨hu_app, hu_car⟩ := AppendageComponent.mem_vertexSet_iff.mp u.property
  obtain ⟨hv_app, hv_car⟩ := AppendageComponent.mem_vertexSet_iff.mp v.property
  have hmap : ∀ {x y : K.carrier},
      ReflTransGen ((appendageSubnetwork G ι o).induce K.carrier).Adj x y →
      ReflTransGen (G.induce K.vertexSet).Adj
        ⟨x.val.val, AppendageComponent.mem_vertexSet_iff.mpr ⟨x.val.property, x.property⟩⟩
        ⟨y.val.val, AppendageComponent.mem_vertexSet_iff.mpr ⟨y.val.property, y.property⟩⟩ := by
    intro x y hxy; induction hxy with
    | refl => exact .refl
    | @tail b c _ hadj ih =>
      have h1 : (G.induce (appendageVertexSet G ι o)).Adj b.val c.val := Digraph.induce_adj.mp hadj
      exact ih.tail (Digraph.induce_adj.mpr
        ((@Digraph.induce_adj W G (appendageVertexSet G ι o) b.val c.val).mp h1))
  exact hmap (Digraph.isStronglyConnected_induce_scc K
    ⟨⟨u.val, hu_app⟩, hu_car⟩ ⟨⟨v.val, hv_app⟩, hv_car⟩)

private lemma reflTransGen_induce_mono_set {W : Type*} {D : Digraph W} {S T : Set W} (hsub : S ⊆ T)
    {u v : S} (h : ReflTransGen (D.induce S).Adj u v) :
    ReflTransGen (D.induce T).Adj ⟨u.val, hsub u.property⟩ ⟨v.val, hsub v.property⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih =>
    have hD : D.Adj _ _ := Digraph.induce_adj.mp hadj; exact ih.tail (Digraph.induce_adj.mpr hD)

private lemma mem_structural_of_cycle_attached {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) {j : Fin (superSimpleOrderCount G ι o)}
    {C : List {x : V // ¬ IsSuperSimpleNode G ι o x}}
    (hC : (G.induce {x : V | ¬ IsSuperSimpleNode G ι o x}).IsDirectedCycle C)
    {v₀ : {x : V // ¬ IsSuperSimpleNode G ι o x}} (hv₀C : v₀ ∈ C)
    (hv₀j : v₀.val ∈ simpleInterval G ι o j) :
    ∀ z ∈ C, z.val ∈ superSimpleStructuralVertexSet G ι o j ∧
      z.val ≠ superSimpleSeq G ι o j.castSucc ∧ z.val ≠ superSimpleSeq G ι o j.succ := by
  intro z hzC
  refine ⟨?_,
    fun h ↦ z.property (h ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.castSucc, rfl⟩),
    fun h ↦ z.property (h ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩)⟩
  by_cases hz_simp : IsSimpleNode G ι o z.val
  · obtain ⟨k, hk⟩ := exists_unique_simpleInterval_of_simple hne hdown hz_simp z.property
    exact .inr (.inr (.inl ((eq_of_cycle_not_superSimple hne hdown hC hzC hv₀C hk hv₀j) ▸ hk)))
  · let K' : AppendageComponent G ι o :=
      (appendageSubnetwork G ι o).toSCC ⟨z.val, isAppendageNode_iff.mpr hz_simp⟩
    have hzK' : z.val ∈ K'.vertexSet := ⟨isAppendageNode_iff.mpr hz_simp, rfl⟩
    have hv₀_not_K' : v₀.val ∉ K'.vertexSet := fun hvK' ↦
      (isAppendageNode_iff.mp (K'.vertexSet_subset hvK')) (isSimpleNode_of_mem_simpleInterval hv₀j)
    exact .inr (.inr (.inr ⟨K', (attachedStructuralIdx_eq_some_iff hne hdown K' j).mpr
      ⟨(not_satisfiesNoCycleCondition_iff hne hdown K').mpr
        ⟨C, hC, ⟨z, hzC, hzK'⟩, ⟨v₀, hv₀C, hv₀_not_K'⟩⟩,
        C, hC, ⟨z, hzC, hzK'⟩, ⟨v₀, hv₀C, hv₀j⟩⟩, hzK'⟩))

omit [Finite V] in
private lemma reflTransGen_induce_of_cycle_sub {G : Digraph V} {P S_sub : Set V} {C : List P}
    (hC : (G.induce P).IsDirectedCycle C) (hS : ∀ z ∈ C, z.val ∈ S_sub) {a b : P}
    (ha : a ∈ C) (hb : b ∈ C) :
    ReflTransGen (G.induce S_sub).Adj ⟨a.val, hS a ha⟩ ⟨b.val, hS b hb⟩ := by
  have hS' : ∀ v ∈ C.map Subtype.val, v ∈ S_sub := fun _ hv ↦
    let ⟨z, hzC, hzv⟩ := List.mem_map.mp hv; hzv ▸ hS z hzC
  set C_S : List S_sub := List.pmap Subtype.mk (C.map Subtype.val) hS'
  have hmap : C_S.map Subtype.val = C.map Subtype.val := map_val_pmap_subtype _ hS'
  have hne : C_S ≠ [] := fun h ↦ hC.ne_nil (List.eq_nil_of_length_eq_zero (by
    have := congrArg List.length hmap; rw [h] at this; simpa using this.symm))
  have hch : C_S.IsChain (G.induce S_sub).Adj := by
    have hv : (C_S.map Subtype.val).IsChain G.Adj := hmap ▸ hC.map_subtypeVal.isChain
    rw [List.isChain_map] at hv; exact hv.imp fun _ _ h ↦ Digraph.induce_adj.mpr h
  have hclose : (G.induce S_sub).Adj (C_S.getLast hne) (C_S.head hne) := by
    rw [Digraph.induce_adj]
    have hl := congrArg List.getLast? hmap; have hh := congrArg List.head? hmap
    rw [List.getLast?_map, List.getLast?_eq_some_getLast hne,
      List.getLast?_eq_some_getLast hC.map_subtypeVal.ne_nil] at hl
    rw [List.head?_map, List.head?_eq_some_head hne,
      List.head?_eq_some_head hC.map_subtypeVal.ne_nil] at hh
    rw [Option.some.inj hl, Option.some.inj hh]; exact hC.map_subtypeVal.adj_getLast_head
  exact reflTransGen_cycle_of_mem ⟨hne, (hmap ▸ hC.map_subtypeVal.nodup).of_map _, hch, hclose⟩
    (List.mem_pmap.mpr ⟨a.val, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩)
    (List.mem_pmap.mpr ⟨b.val, List.mem_map.mpr ⟨b, hb, rfl⟩, rfl⟩)

private lemma path_castSucc_to_simple {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) {j : Fin (superSimpleOrderCount G ι o)} {u : V}
    (hu : u ∈ simpleInterval G ι o j) :
    ∃ P : List V, G.IsDirectedPathFromTo P (superSimpleSeq G ι o j.castSucc) u ∧
      ∀ w ∈ P, w ∈ superSimpleStructuralVertexSet G ι o j ∧ w ≠ superSimpleSeq G ι o j.succ := by
  let ρ₁ := superSimpleSeq G ι o j.castSucc; let ρ₂ := superSimpleSeq G ι o j.succ
  have ⟨_, _, P, hP, L, M₁, M₂, R, hEq⟩ := hu; let Q := (ρ₁ :: M₁) ++ [u]
  have hEq' : P = L ++ Q ++ (M₂ ++ ρ₂ :: R) := by rw [hEq]; simp [Q, List.append_assoc, ρ₁, ρ₂]
  refine ⟨Q, subpath_of_append hP.1.1.nodup hP.1.1.isChain hEq' (by simp [Q]) rfl
    (List.getLast?_append_of_ne_nil (ρ₁ :: M₁) (List.cons_ne_nil u [])), fun w hw ↦ ?_⟩
  have hw_ne : w ≠ ρ₂ := fun h ↦ (List.nodup_append.mp (hEq' ▸ hP.1.1.nodup)).2.2
    ρ₂ (List.mem_append_right _ (h ▸ hw)) ρ₂ (by simp [ρ₂]) rfl
  refine ⟨(List.mem_append.mp hw).elim (fun hwL ↦ (List.mem_cons.mp hwL).elim (· ▸ .inl rfl)
    fun hwM₁ ↦ .inr (.inr (.inl (mem_simpleInterval_of_isIOPath_between hne hdown j hP
      (L := L) (M := M₁ ++ u :: M₂) (R := R) (by rw [hEq]; simp [List.append_assoc])
      (List.mem_append_left _ hwM₁)))))
    fun hwu ↦ (List.mem_singleton.mp hwu) ▸ .inr (.inr (.inl hu)), hw_ne⟩

private lemma path_simple_to_succ {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) {j : Fin (superSimpleOrderCount G ι o)} {v : V}
    (hv : v ∈ simpleInterval G ι o j) :
    ∃ P : List V, G.IsDirectedPathFromTo P v (superSimpleSeq G ι o j.succ) ∧
      ∀ w ∈ P,
        w ∈ superSimpleStructuralVertexSet G ι o j ∧ w ≠ superSimpleSeq G ι o j.castSucc := by
  let ρ₁ := superSimpleSeq G ι o j.castSucc; let ρ₂ := superSimpleSeq G ι o j.succ
  have ⟨_, _, P, hP, L, M₁, M₂, R, hEq⟩ := hv; let Q := (v :: M₂) ++ [ρ₂]
  have hEq' : P = (L ++ ρ₁ :: M₁) ++ Q ++ R := by rw [hEq]; simp [Q, List.append_assoc, ρ₁, ρ₂]
  refine ⟨Q, subpath_of_append hP.1.1.nodup hP.1.1.isChain hEq' (by simp [Q]) rfl
    (List.getLast?_append_of_ne_nil (v :: M₂) (List.cons_ne_nil ρ₂ [])), fun w hw ↦ ?_⟩
  have hw_ne : w ≠ ρ₁ := fun h ↦ (List.nodup_append.mp (List.nodup_append.mp
    (hEq' ▸ hP.1.1.nodup)).1).2.2 ρ₁ (by simp [ρ₁]) ρ₁ (h ▸ hw) rfl
  refine ⟨(List.mem_append.mp hw).elim (fun hwL ↦ (List.mem_cons.mp hwL).elim
    (· ▸ .inr (.inr (.inl hv))) fun hwM₂ ↦ .inr (.inr (.inl (mem_simpleInterval_of_isIOPath_between
      hne hdown j hP (L := L) (M := M₁ ++ v :: M₂) (R := R) (by rw [hEq]; simp [List.append_assoc])
      (List.mem_append_right _ (List.mem_cons_of_mem _ hwM₂))))))
    fun hw_ρ₂ ↦ (List.mem_singleton.mp hw_ρ₂) ▸ .inr (.inl rfl), hw_ne⟩

private lemma exists_path_from_castSucc_to_col_structural {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) {j : Fin (superSimpleOrderCount G ι o)}
    {u : V} (hu_mem : u ∈ superSimpleStructuralVertexSet G ι o j)
    (hu_ne : u ≠ superSimpleSeq G ι o j.succ) :
    ∃ P : List V, G.IsDirectedPathFromTo P (superSimpleSeq G ι o j.castSucc) u ∧
      ∀ w ∈ P, w ∈ superSimpleStructuralVertexSet G ι o j ∧ w ≠ superSimpleSeq G ι o j.succ := by
  let ρ₁ := superSimpleSeq G ι o j.castSucc; let ρ₂ := superSimpleSeq G ι o j.succ
  rcases hu_mem with rfl | rfl | hu_int | ⟨K, hKj, huK⟩
  · exact ⟨[ρ₁], ⟨isDirectedPath_singleton G ρ₁, rfl, rfl⟩,
      fun w hw ↦ (List.mem_singleton.mp hw) ▸ ⟨.inl rfl, hu_ne⟩⟩
  · exact absurd rfl hu_ne
  · exact path_castSucc_to_simple hne hdown hu_int
  · obtain ⟨_, C, hC, ⟨b₀, hb₀C, hb₀K⟩, ⟨v₀, hv₀C, hv₀j⟩⟩ :=
      (attachedStructuralIdx_eq_some_iff hne hdown K j).mp hKj
    have hC_st := mem_structural_of_cycle_attached hne hdown hC hv₀C hv₀j
    obtain ⟨Q₀, hQ₀, hQ₀_mem⟩ := path_castSucc_to_simple hne hdown hv₀j
    let S_sub : Set V := {w : V | w ∈ superSimpleStructuralVertexSet G ι o j ∧ w ≠ ρ₂}
    have hK_sub_S : K.vertexSet ⊆ S_sub := fun z hz ↦
      ⟨.inr (.inr (.inr ⟨K, hKj, hz⟩)), fun h ↦ (isAppendageNode_iff.mp (K.vertexSet_subset hz))
        (h ▸ ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩).1)⟩
    exact exists_directedPathFromTo_of_chain_induce
      (hQ₀_mem ρ₁ (List.mem_of_head? hQ₀.2.1)) (hK_sub_S huK)
      (((reflTransGen_induce_of_chain hQ₀.1.isChain hQ₀_mem hQ₀.2.1 hQ₀.2.2).trans
        (reflTransGen_induce_of_cycle_sub (S_sub := S_sub) hC
          (fun z hz ↦ ⟨(hC_st z hz).1, (hC_st z hz).2.2⟩) hv₀C hb₀C)).trans
        (reflTransGen_induce_mono_set hK_sub_S
          (isStronglyConnected_induce_appendageComponent K ⟨b₀.val, hb₀K⟩ ⟨u, huK⟩)))

private lemma exists_path_from_row_structural_to_succ {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) {j : Fin (superSimpleOrderCount G ι o)}
    {v : V} (hv_mem : v ∈ superSimpleStructuralVertexSet G ι o j)
    (hv_ne : v ≠ superSimpleSeq G ι o j.castSucc) :
    ∃ P : List V, G.IsDirectedPathFromTo P v (superSimpleSeq G ι o j.succ) ∧
      ∀ w ∈ P,
        w ∈ superSimpleStructuralVertexSet G ι o j ∧ w ≠ superSimpleSeq G ι o j.castSucc := by
  let ρ₁ := superSimpleSeq G ι o j.castSucc; let ρ₂ := superSimpleSeq G ι o j.succ
  rcases hv_mem with rfl | rfl | hv_int | ⟨K, hKj, hvK⟩
  · exact absurd rfl hv_ne
  · exact ⟨[ρ₂], ⟨isDirectedPath_singleton G ρ₂, rfl, rfl⟩,
      fun w hw ↦ (List.mem_singleton.mp hw) ▸ ⟨.inr (.inl rfl), hv_ne⟩⟩
  · exact path_simple_to_succ hne hdown hv_int
  · obtain ⟨_, C, hC, ⟨b₀, hb₀C, hb₀K⟩, ⟨v₀, hv₀C, hv₀j⟩⟩ :=
      (attachedStructuralIdx_eq_some_iff hne hdown K j).mp hKj
    have hC_st := mem_structural_of_cycle_attached hne hdown hC hv₀C hv₀j
    obtain ⟨Q₀, hQ₀, hQ₀_mem⟩ := path_simple_to_succ hne hdown hv₀j
    let S_sub : Set V := {w : V | w ∈ superSimpleStructuralVertexSet G ι o j ∧ w ≠ ρ₁}
    have hK_sub_S : K.vertexSet ⊆ S_sub := fun z hz ↦
      ⟨.inr (.inr (.inr ⟨K, hKj, hz⟩)), fun h ↦ (isAppendageNode_iff.mp (K.vertexSet_subset hz))
        (h ▸ ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.castSucc, rfl⟩).1)⟩
    exact exists_directedPathFromTo_of_chain_induce (hK_sub_S hvK)
      (hQ₀_mem ρ₂ (List.mem_of_getLast? hQ₀.2.2))
      (((reflTransGen_induce_mono_set hK_sub_S
        (isStronglyConnected_induce_appendageComponent K ⟨v, hvK⟩ ⟨b₀.val, hb₀K⟩)).trans
        (reflTransGen_induce_of_cycle_sub (S_sub := S_sub) hC
          (fun z hz ↦ ⟨(hC_st z hz).1, (hC_st z hz).2.1⟩) hb₀C hv₀C)).trans
        (reflTransGen_induce_of_chain hQ₀.1.isChain hQ₀_mem hQ₀.2.1 hQ₀.2.2))

private lemma ne_succ_of_mem_structural_gt {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) {j₁ j₂ : Fin (superSimpleOrderCount G ι o)} (hlt : j₂ < j₁)
    {x : V} (hx : x ∈ superSimpleStructuralVertexSet G ι o j₁)
    (hx_ne : x ≠ superSimpleSeq G ι o j₁.castSucc) :
    x ≠ superSimpleSeq G ι o j₂.succ := fun heq ↦
  not_superSimple_of_mem_structural_ne hx hx_ne
    (fun h2 ↦ hlt.ne (Fin.succ_inj.mp (superSimpleSeq_injective hne hdown (heq.symm.trans h2))))
    (heq ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j₂.succ, rfl⟩)

private lemma not_lt_of_walk_avoiding_succ {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) {j₁ j₂ : Fin (superSimpleOrderCount G ι o)} (hlt : j₂ < j₁)
    {u v : V} (hu_mem : u ∈ superSimpleStructuralVertexSet G ι o j₂)
    (hu_ne : u ≠ superSimpleSeq G ι o j₂.succ)
    (hv_mem : v ∈ superSimpleStructuralVertexSet G ι o j₁)
    (hv_ne : v ≠ superSimpleSeq G ι o j₁.castSucc)
    (huv : ReflTransGen (G.induce {x : V | x ≠ superSimpleSeq G ι o j₂.succ}).Adj
      ⟨u, hu_ne⟩ ⟨v, ne_succ_of_mem_structural_gt hne hdown hlt hv_mem hv_ne⟩) : False := by
  let ρ := superSimpleSeq G ι o j₂.succ
  have hρ_ss : IsSuperSimpleNode G ι o ρ :=
    (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j₂.succ, rfl⟩
  obtain ⟨P₀, hP₀⟩ := exists_isIOPath_of_isDownstream hne hdown
  obtain ⟨L_a, M_a, R_a, hEq_a⟩ :=
    isIOPath_superSimpleSeq_precedes hne hdown hP₀ (Fin.castSucc_lt_succ (i := j₂))
  obtain ⟨L_b, M_b, R_b, hEq_b⟩ :=
    isIOPath_superSimpleSeq_precedes hne hdown hP₀ (Fin.succ_lt_succ_iff.mpr hlt)
  let A_pre := L_a ++ [superSimpleSeq G ι o j₂.castSucc]
  have hEq_a' : P₀ = A_pre ++ (M_a ++ ρ :: R_a) := by rw [hEq_a]; simp [A_pre, List.append_assoc, ρ]
  have hA_avoid : ∀ x ∈ A_pre, x ≠ ρ := fun x hx hxr ↦
    (List.nodup_append.mp (hEq_a' ▸ hP₀.1.1.nodup)).2.2 ρ (hxr ▸ hx) ρ (by simp [ρ]) rfl
  have hA_hd : A_pre.head? = some ι := by
    rw [← hP₀.1.2.1, hEq_a']; exact (List.head?_append_of_ne_nil A_pre (by simp [A_pre])).symm
  let B_suf := superSimpleSeq G ι o j₁.succ :: R_b
  have hB_avoid : ∀ x ∈ B_suf, x ≠ ρ := fun x hx hxr ↦
    (List.nodup_append.mp (hEq_b ▸ hP₀.1.1.nodup)).2.2 ρ (by simp [ρ]) ρ (hxr ▸ hx) rfl
  have hB_lt : B_suf.getLast? = some o := by
    rw [← hP₀.1.2.2, hEq_b]; exact (List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)).symm
  obtain ⟨P_u, hP_u, hP_u_mem⟩ := exists_path_from_castSucc_to_col_structural hne hdown hu_mem hu_ne
  obtain ⟨P_v, hP_v, hP_v_mem⟩ := exists_path_from_row_structural_to_succ hne hdown hv_mem hv_ne
  have h1 := reflTransGen_induce_of_chain (S := {x : V | x ≠ ρ})
    (List.isChain_append.mp (hEq_a' ▸ hP₀.1.1.isChain)).1 hA_avoid hA_hd
    (List.getLast?_append_of_ne_nil L_a (List.cons_ne_nil _ []))
  have h2 := reflTransGen_induce_of_chain (S := {x : V | x ≠ ρ})
    hP_u.1.isChain (fun x hx ↦ (hP_u_mem x hx).2) hP_u.2.1 hP_u.2.2
  have h4 := reflTransGen_induce_of_chain (S := {x : V | x ≠ ρ}) hP_v.1.isChain
    (fun x hx ↦ ne_succ_of_mem_structural_gt hne hdown hlt (hP_v_mem x hx).1 (hP_v_mem x hx).2)
    hP_v.2.1 hP_v.2.2
  have h5 := reflTransGen_induce_of_chain (S := {x : V | x ≠ ρ})
    (List.isChain_append.mp (hEq_b ▸ hP₀.1.1.isChain)).2.1 hB_avoid rfl hB_lt
  obtain ⟨P', hP'⟩ := exists_isIOPath_of_isDownstream
    (fun h : (⟨ι, hA_avoid ι (List.mem_of_head? hA_hd)⟩ : {x : V // x ≠ ρ}) =
        ⟨o, hB_avoid o (List.mem_of_getLast? hB_lt)⟩ ↦ hne (congrArg Subtype.val h))
    ((((h1.trans h2).trans huv).trans h4).trans h5)
  obtain ⟨x, _, hxρ⟩ := List.mem_map.mp ((isSuperSimpleNode_iff.mp hρ_ss).2 _
    ⟨hP'.1.map_subtypeVal, by have := hP'.2; rwa [List.length_map]⟩); exact x.property hxρ

private lemma idxOf_lt_idxOf_of_append {α : Type*} [DecidableEq α] {P L M R : List α}
    (hnd : P.Nodup) {u v : α} (hEq : P = L ++ u :: M ++ v :: R) : P.idxOf u < P.idxOf v := by
  subst hEq
  have hi : (L ++ u :: M ++ v :: R).idxOf u = L.length := by
    simpa using hnd.idxOf_getElem L.length (by simp)
  have hj : (L ++ u :: M ++ v :: R).idxOf v = (L ++ u :: M).length := by
    simpa using hnd.idxOf_getElem (L ++ u :: M).length (by simp)
  rw [hi, hj]; simp only [List.length_append, List.length_cons]; omega

private lemma disjoint_noCycle_structural {G : Digraph V} {ι o : V} (hne : ι ≠ o)
    (hdown : IsDownstream G ι o) {j : Fin (superSimpleOrderCount G ι o)}
    {K : AppendageComponent G ι o} (hsat : SatisfiesNoCycleCondition G ι o K)
    {x : V} (hxK : x ∈ K.vertexSet) : x ∉ superSimpleStructuralVertexSet G ι o j := by
  have hx_nsimp : ¬ IsSimpleNode G ι o x := isAppendageNode_iff.mp (K.vertexSet_subset hxK)
  rintro (rfl | rfl | hx_int | ⟨K', hK'j, hxK'⟩)
  · exact hx_nsimp ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.castSucc, rfl⟩).1
  · exact hx_nsimp ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩).1
  · exact hx_nsimp (isSimpleNode_of_mem_simpleInterval hx_int)
  · have hKeq : K = K' := by_contra fun hneK ↦
      (AppendageComponent.pairwise_disjoint_vertexSet G ι o hneK).le_bot ⟨hxK, hxK'⟩
    subst hKeq; rw [attachedStructuralIdx_eq_none_of_satisfies hsat] at hK'j; cases hK'j

private lemma not_satisfiesNoCycle_of_walk_through_noCycle {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) {j : Fin (superSimpleOrderCount G ι o)}
    {u v w₁ w₂ : V} (hu_mem : u ∈ superSimpleStructuralVertexSet G ι o j)
    (hu_ne : u ≠ superSimpleSeq G ι o j.succ)
    (hv_mem : v ∈ superSimpleStructuralVertexSet G ι o j)
    (hv_ne : v ≠ superSimpleSeq G ι o j.castSucc)
    {K₁ : AppendageComponent G ι o} (hsat₁ : SatisfiesNoCycleCondition G ι o K₁)
    (hw₂K₁ : w₂ ∈ K₁.vertexSet)
    (hw₁_nc : w₁ ∈ ⋃ K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K},
      K.val.vertexSet)
    (hadj_in : G.Adj u w₁)
    (hwalk_nc : ReflTransGen
      (G.induce (⋃ K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K},
        K.val.vertexSet)).Adj ⟨w₁, hw₁_nc⟩ ⟨w₂, Set.mem_iUnion.mpr ⟨⟨K₁, hsat₁⟩, hw₂K₁⟩⟩)
    (hadj_out : G.Adj w₂ v) : False := by
  classical
  let U_nc : Set V :=
    ⋃ K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}, K.val.vertexSet
  have hU_disj : ∀ x ∈ U_nc, x ∉ superSimpleStructuralVertexSet G ι o j := fun x hx ↦
    let ⟨⟨_, hsat⟩, hxK⟩ := Set.mem_iUnion.mp hx; disjoint_noCycle_structural hne hdown hsat hxK
  have hU_app : ∀ x ∈ U_nc, IsAppendageNode G ι o x := fun x hx ↦
    let ⟨⟨K, _⟩, hxK⟩ := Set.mem_iUnion.mp hx; K.vertexSet_subset hxK
  obtain ⟨M_nc, hM_nc, hM_nc_mem⟩ := exists_directedPathFromTo_of_chain_induce hw₁_nc
    (Set.mem_iUnion.mpr ⟨⟨K₁, hsat₁⟩, hw₂K₁⟩) hwalk_nc
  obtain ⟨P_in, hP_in, hP_in_mem⟩ :=
    exists_path_from_castSucc_to_col_structural hne hdown hu_mem hu_ne
  obtain ⟨P_out, hP_out, hP_out_mem⟩ :=
    exists_path_from_row_structural_to_succ hne hdown hv_mem hv_ne
  let ρ₁ := superSimpleSeq G ι o j.castSucc; let ρ₂ := superSimpleSeq G ι o j.succ
  by_cases hinter : ∃ z ∈ P_in, z ∈ P_out
  · obtain ⟨z, hz_in, hz_out⟩ := hinter; let V_nss : Set V := {x : V | ¬ IsSuperSimpleNode G ι o x}
    have hz_ne1 : z ≠ ρ₁ := (hP_out_mem z hz_out).2; have hz_ne2 : z ≠ ρ₂ := (hP_in_mem z hz_in).2
    obtain ⟨A_in, B_in, hEq_in⟩ := List.mem_iff_append.mp hz_in
    have hB_in_nss : ∀ x ∈ z :: B_in, x ∈ V_nss := fun x hx ↦ by
      have hx_in : x ∈ P_in := hEq_in ▸ List.mem_append_right _ hx
      refine not_superSimple_of_mem_structural_ne (hP_in_mem x hx_in).1
        (fun hx1 ↦ ?_) (hP_in_mem x hx_in).2
      subst hx1; rcases List.mem_cons.mp hx with hzx | hxB
      · exact hz_ne1 hzx.symm
      · have hA_ne : A_in ≠ [] := fun hnil ↦ hz_ne1 (Option.some.inj
          ((by rw [hEq_in, hnil]; rfl : P_in.head? = some z).symm.trans hP_in.2.1))
        exact (List.nodup_append.mp (hEq_in ▸ hP_in.1.nodup)).2.2 ρ₁
          (List.mem_of_head? (by rw [← hP_in.2.1, hEq_in]
                                 exact (List.head?_append_of_ne_nil A_in hA_ne).symm))
          ρ₁ (List.mem_cons_of_mem z hxB) rfl
    obtain ⟨A_out, B_out, hEq_out⟩ := List.mem_iff_append.mp hz_out
    have hEq_out' : P_out = (A_out ++ [z]) ++ B_out := by rw [hEq_out]; simp [List.append_assoc]
    have hA_out_nss : ∀ x ∈ A_out ++ [z], x ∈ V_nss := fun x hx ↦ by
      have hx_out : x ∈ P_out := hEq_out' ▸ List.mem_append_left _ hx
      refine not_superSimple_of_mem_structural_ne (hP_out_mem x hx_out).1 (hP_out_mem x hx_out).2
        fun hx2 ↦ ?_
      subst hx2; rcases List.mem_append.mp hx with hxA | hxz
      · exact (List.nodup_append.mp (hEq_out ▸ hP_out.1.nodup)).2.2 ρ₂ hxA ρ₂ (List.mem_of_getLast?
          (by rw [← hP_out.2.2, hEq_out]
              exact (List.getLast?_append_of_ne_nil A_out (List.cons_ne_nil _ _)).symm)) rfl
      · exact hz_ne2 (List.mem_singleton.mp hxz).symm
    have hzu := reflTransGen_induce_of_chain
      (List.isChain_append.mp (hEq_in ▸ hP_in.1.isChain)).2.1 hB_in_nss rfl
      (by rw [← hP_in.2.2, hEq_in]
          exact (List.getLast?_append_of_ne_nil A_in (List.cons_ne_nil _ _)).symm)
    have hvz := reflTransGen_induce_of_chain
      (List.isChain_append.mp (hEq_out' ▸ hP_out.1.isChain)).1 hA_out_nss
      (by rw [← hP_out.2.1, hEq_out']
          exact (List.head?_append_of_ne_nil (A_out ++ [z]) (by simp)).symm)
      (List.getLast?_append_of_ne_nil A_out (List.cons_ne_nil z []))
    have hw₁₂ := reflTransGen_induce_of_chain (S := V_nss) hM_nc.1.isChain
      (fun x hx hss ↦ isAppendageNode_iff.mp (hU_app x (hM_nc_mem x hx)) hss.1) hM_nc.2.1 hM_nc.2.2
    let D_nss := G.induce V_nss; let S_K : Set V_nss := {x : V_nss | x.val ∈ K₁.vertexSet}
    have hSC_K : (D_nss.induce S_K).IsStronglyConnected := fun x y ↦ by
      have hsub : ∀ p : K₁.vertexSet, p.val ∈ V_nss := fun p hss ↦
        isAppendageNode_iff.mp (K₁.vertexSet_subset p.property) hss.1
      have hmap : ∀ {p q : K₁.vertexSet}, ReflTransGen (G.induce K₁.vertexSet).Adj p q →
          ReflTransGen (D_nss.induce S_K).Adj
            ⟨⟨p.val, hsub p⟩, p.property⟩ ⟨⟨q.val, hsub q⟩, q.property⟩ := by
        intro p q hpq; induction hpq with
        | refl => exact .refl
        | tail _ hadj ih =>
          exact ih.tail (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr
            ((Digraph.induce_adj (S := K₁.vertexSet)).mp hadj)))
      exact hmap (isStronglyConnected_induce_appendageComponent K₁
        ⟨x.val.val, x.property⟩ ⟨y.val.val, y.property⟩)
    obtain ⟨C, hC, hxC, hyC⟩ := exists_isDirectedCycle_of_mutually_reachable_set hSC_K hw₂K₁
      (fun hzK₁ ↦ disjoint_noCycle_structural hne hdown hsat₁ hzK₁ (hP_in_mem z hz_in).1 :
        (⟨z, hB_in_nss z List.mem_cons_self⟩ : V_nss) ∉ S_K)
      (ReflTransGen.head (Digraph.induce_adj.mpr hadj_out) hvz)
      ((hzu.tail (Digraph.induce_adj.mpr hadj_in)).trans hw₁₂)
    exact (not_satisfiesNoCycleCondition_iff hne hdown K₁).mpr ⟨C, hC, hxC, hyC⟩ hsat₁
  · push Not at hinter; obtain ⟨P₀, hP₀⟩ := exists_isIOPath_of_isDownstream hne hdown
    obtain ⟨L_pre, M_mid, R_suf, hEq₀⟩ :=
      isIOPath_superSimpleSeq_precedes hne hdown hP₀ (Fin.castSucc_lt_succ (i := j))
    have hPM := directedPathFromTo_append_edge hP_in hM_nc hadj_in fun x hx1 _ hx2 heq ↦
      hU_disj _ (hM_nc_mem _ hx2) (heq ▸ (hP_in_mem x hx1).1)
    have hS := directedPathFromTo_append_edge hPM hP_out hadj_out fun x hx1 _ hx2 heq ↦ by
      subst heq; exact (List.mem_append.mp hx1).elim (fun h ↦ hinter x h hx2)
        fun h ↦ hU_disj x (hM_nc_mem x h) (hP_out_mem x hx2).1
    let S_mid := (P_in ++ M_nc) ++ P_out
    have hnd₀ := hP₀.1.1.nodup; have hch₀ := hP₀.1.1.isChain
    have hEq₀_split : P₀ = L_pre ++ (ρ₁ :: M_mid ++ ρ₂ :: R_suf) := by
      rw [hEq₀]; simp [List.append_assoc, ρ₁, ρ₂]
    have hS_int : ∀ {y : V}, IsSimpleNode G ι o y → y ∈ S_mid →
        y = ρ₁ ∨ y = ρ₂ ∨ y ∈ simpleInterval G ι o j := fun {y} hy_simp hyS ↦ by
      have hsub : y ∈ superSimpleStructuralVertexSet G ι o j ∨ y ∈ U_nc :=
        (List.mem_append.mp hyS).elim
          (fun h ↦ (List.mem_append.mp h).elim (fun h1 ↦ .inl (hP_in_mem y h1).1)
            fun h2 ↦ .inr (hM_nc_mem y h2))
          fun h ↦ .inl (hP_out_mem y h).1
      exact hsub.elim
        (fun h ↦ h.elim .inl fun h ↦ h.elim (.inr ∘ .inl) fun h ↦ h.elim (.inr ∘ .inr)
          fun ⟨K, _, hyK⟩ ↦ absurd hy_simp (isAppendageNode_iff.mp (K.vertexSet_subset hyK)))
        fun hy_nc ↦ absurd hy_simp (isAppendageNode_iff.mp (hU_app y hy_nc))
    have hL_disj : ∀ y ∈ L_pre, y ∉ S_mid := fun y hyL hyS ↦ by
      have hyP₀ : y ∈ P₀ := by rw [hEq₀]; simp [hyL]
      rcases hS_int (isSimpleNode_iff.mpr ⟨P₀, hP₀, hyP₀⟩) hyS with rfl | rfl | hy_int
      · exact (List.nodup_append.mp (hEq₀_split ▸ hnd₀)).2.2 ρ₁ hyL ρ₁ (by simp) rfl
      · exact (List.nodup_append.mp (hEq₀_split ▸ hnd₀)).2.2 ρ₂ hyL ρ₂ (by simp) rfl
      · obtain ⟨L', M₁', M₂', R', hEq'⟩ :=
          isIOPath_between_of_mem_simpleInterval hne hdown hy_int hP₀ hyP₀
        obtain ⟨X, Y, rfl⟩ := List.mem_iff_append.mp hyL
        have h1 := idxOf_lt_idxOf_of_append hnd₀ (L := L') (u := ρ₁) (M := M₁') (v := y)
          (R := M₂' ++ ρ₂ :: R') (by rw [hEq']; simp [List.append_assoc, ρ₁, ρ₂])
        have h2 := idxOf_lt_idxOf_of_append hnd₀ (L := X) (u := y) (M := Y) (v := ρ₁)
          (R := M_mid ++ ρ₂ :: R_suf) (by rw [hEq₀]; simp [List.append_assoc, ρ₁, ρ₂])
        omega
    have hR_disj : ∀ y ∈ R_suf, y ∉ S_mid := fun y hyR hyS ↦ by
      have hyP₀ : y ∈ P₀ := by rw [hEq₀]; simp [hyR]
      rcases hS_int (isSimpleNode_iff.mpr ⟨P₀, hP₀, hyP₀⟩) hyS with rfl | rfl | hy_int
      · exact (List.nodup_append.mp (hEq₀ ▸ hnd₀)).2.2
          ρ₁ (by simp [ρ₁]) ρ₁ (List.mem_cons_of_mem ρ₂ hyR) rfl
      · exact (List.nodup_cons.mp (List.nodup_append.mp (hEq₀ ▸ hnd₀)).2.1).1 hyR
      · obtain ⟨L', M₁', M₂', R', hEq'⟩ :=
          isIOPath_between_of_mem_simpleInterval hne hdown hy_int hP₀ hyP₀
        obtain ⟨X, Y, rfl⟩ := List.mem_iff_append.mp hyR
        have h1 := idxOf_lt_idxOf_of_append hnd₀ (L := L' ++ ρ₁ :: M₁') (u := y) (M := M₂')
          (v := ρ₂) (R := R') (by rw [hEq']; simp [List.append_assoc, ρ₁, ρ₂])
        have h2 := idxOf_lt_idxOf_of_append hnd₀ (L := L_pre ++ ρ₁ :: M_mid) (u := ρ₂) (M := X)
          (v := y) (R := Y) (by rw [hEq₀]; simp [List.append_assoc, ρ₁, ρ₂])
        omega
    let P_new := (L_pre ++ S_mid) ++ R_suf
    have hLS_nd : (L_pre ++ S_mid).Nodup := List.nodup_append.mpr
      ⟨(List.nodup_append.mp (hEq₀_split ▸ hnd₀)).1, hS.1.nodup, fun x hxL _ hyS heq ↦
        hL_disj x hxL (heq ▸ hyS)⟩
    have hP_new_nd : P_new.Nodup := List.nodup_append.mpr
      ⟨hLS_nd, (List.nodup_cons.mp (List.nodup_append.mp (hEq₀ ▸ hnd₀)).2.1).2,
        fun x hxLS _ hxR heq ↦ (List.mem_append.mp hxLS).elim
          (fun hxL ↦ (List.nodup_append.mp (hEq₀_split ▸ hnd₀)).2.2 x hxL x (by simp [heq, hxR])
            rfl)
          fun hxS ↦ hR_disj x (heq ▸ hxR) hxS⟩
    have hLS_ch : (L_pre ++ S_mid).IsChain G.Adj := List.isChain_append.mpr
      ⟨(List.isChain_append.mp (hEq₀_split ▸ hch₀)).1, hS.1.isChain, fun a ha b hb ↦ by
        rw [Option.some.inj (hb.symm.trans hS.2.1)]
        exact (List.isChain_append.mp (hEq₀_split ▸ hch₀)).2.2 a ha ρ₁ rfl⟩
    have hLS_ne : L_pre ++ S_mid ≠ [] := List.append_ne_nil_of_right_ne_nil _ hS.1.ne_nil
    have hLS_lt : (L_pre ++ S_mid).getLast? = some ρ₂ :=
      (List.getLast?_append_of_ne_nil L_pre hS.1.ne_nil).trans hS.2.2
    have hP_new_ch : P_new.IsChain G.Adj := List.isChain_append.mpr
      ⟨hLS_ch, (List.isChain_cons.mp (List.isChain_append.mp (hEq₀ ▸ hch₀)).2.1).2,
        fun a ha b hb ↦ by
          rw [Option.some.inj (ha.symm.trans hLS_lt)]
          exact (List.isChain_cons.mp (List.isChain_append.mp (hEq₀ ▸ hch₀)).2.1).1 b hb⟩
    have hP_new_hd : P_new.head? = some ι := by
      rw [List.head?_append_of_ne_nil _ hLS_ne, ← hP₀.1.2.1, hEq₀_split]
      cases L_pre with | nil => exact hS.2.1 | cons _ _ => rfl
    have hP_new_lt : P_new.getLast? = some o := by
      rcases R_suf with _ | ⟨r₀, rs⟩
      · have h0lt : P₀.getLast? = some ρ₂ := by
          rw [hEq₀]; exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
        simpa [P_new, Option.some.inj (h0lt.symm.trans hP₀.1.2.2)] using hLS_lt
      · have hEqR : P₀ = (L_pre ++ ρ₁ :: M_mid ++ [ρ₂]) ++ (r₀ :: rs) := by
          rw [hEq₀]; simp [List.append_assoc, ρ₁, ρ₂]
        exact (List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)).trans
          ((by rw [hEqR]; exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _) :
              P₀.getLast? = (r₀ :: rs).getLast?).symm.trans hP₀.1.2.2)
    have hP_new_io := isIOPath_of_isDirectedPathFromTo_ne hne
      ⟨⟨List.append_ne_nil_of_left_ne_nil hLS_ne _, hP_new_nd, hP_new_ch⟩, hP_new_hd, hP_new_lt⟩
    exact isAppendageNode_iff.mp (K₁.vertexSet_subset hw₂K₁) (isSimpleNode_iff.mpr ⟨P_new,
      hP_new_io, List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getLast? hM_nc.2.2))))⟩)

/-- **Acyclicity of the homeostasis block-dependency digraph** for compatible matrices `J`. -/
theorem isAcyclic_blockDependencyDigraph_homeostasis {R : Type*} [Zero R] {G : Digraph V}
    {J : Matrix V V R} {ι o : V} (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    (hComp : IsMatrixCompatible G J) :
    (blockDependencyDigraph (sisoHomeostasisRect J ι o)
      (homeostasisRowBlockIdx G ι o hne hdown)
      (homeostasisColBlockIdx G ι o hne hdown)).IsAcyclic := by
  let rowBlk := homeostasisRowBlockIdx G ι o hne hdown
  let colBlk := homeostasisColBlockIdx G ι o hne hdown
  let D_blk := blockDependencyDigraph (sisoHomeostasisRect J ι o) rowBlk colBlk
  let A_type := {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}
  let B_type := Fin (superSimpleOrderCount G ι o)
  let InlAdj : A_type → A_type → Prop := fun A B ↦ D_blk.Adj (.inl A) (.inl B)
  let U_nc : Set V := ⋃ K : A_type, K.val.vertexSet
  have hinl_edge : ∀ {A B : A_type}, InlAdj A B →
      ∃ r c : V, r ∈ A.val.vertexSet ∧ c ∈ B.val.vertexSet ∧ G.Adj c r ∧ A ≠ B :=
    fun {A B} ⟨hne_blk, r, c, hr, hc, hJ⟩ ↦ by
      have hAB : A ≠ B := fun h ↦ hne_blk (congrArg Sum.inl h)
      have hrK : r.val ∈ A.val.vertexSet := (homeostasisRowBlockIdx_eq_inl_iff hne hdown r A).mp hr
      have hcK : c.val ∈ B.val.vertexSet := (homeostasisColBlockIdx_eq_inl_iff hne hdown c B).mp hc
      have hcr_ne : c.val ≠ r.val := fun heq ↦ hAB (Subtype.ext (by_contra fun hneK ↦
        (AppendageComponent.pairwise_disjoint_vertexSet G ι o (Ne.symm hneK)).le_bot
          ⟨hcK, heq ▸ hrK⟩))
      exact ⟨r.val, c.val, hrK, hcK, by_contra fun hnadj ↦ hJ (hComp r.val c.val hcr_ne hnadj), hAB⟩
  have hL1 : ∀ {A B : A_type}, InlAdj A B → B.val < A.val := fun {A B} h ↦ by
    obtain ⟨r, c, hrK, hcK, hadj, hAB⟩ := hinl_edge h
    have hle : B.val ≤ A.val := by
      rw [← (AppendageComponent.mem_vertexSet_iff.mp hcK).2,
        ← (AppendageComponent.mem_vertexSet_iff.mp hrK).2]
      exact Digraph.toSCC_le_of_adj (Digraph.induce_adj.mpr hadj)
    exact lt_of_le_of_ne hle fun heq ↦ hAB (Subtype.ext heq.symm)
  have hL1_trans : ∀ {A B : A_type}, TransGen InlAdj A B → B.val < A.val := fun htr ↦ by
    induction htr with | single h => exact hL1 h | tail _ h ih => exact lt_trans (hL1 h) ih
  have hU_walk : ∀ {A B : A_type}, ReflTransGen InlAdj A B →
      ∀ {w₁ w₂ : V} (hw₁ : w₁ ∈ B.val.vertexSet) (hw₂ : w₂ ∈ A.val.vertexSet),
        ReflTransGen (G.induce U_nc).Adj ⟨w₁, Set.mem_iUnion.mpr ⟨B, hw₁⟩⟩
          ⟨w₂, Set.mem_iUnion.mpr ⟨A, hw₂⟩⟩ := by
    have hin_K : ∀ (C : A_type) {x y : V} (hx : x ∈ C.val.vertexSet) (hy : y ∈ C.val.vertexSet),
        ReflTransGen (G.induce U_nc).Adj ⟨x, Set.mem_iUnion.mpr ⟨C, hx⟩⟩
          ⟨y, Set.mem_iUnion.mpr ⟨C, hy⟩⟩ := fun C {x y} hx hy ↦
      reflTransGen_induce_mono_set (D := G) (T := U_nc) (fun _ hz ↦ Set.mem_iUnion.mpr ⟨C, hz⟩)
        (isStronglyConnected_induce_appendageComponent C.val ⟨x, hx⟩ ⟨y, hy⟩)
    intro A B hwalk; induction hwalk with
    | refl => exact fun hw₁ hw₂ ↦ hin_K A hw₁ hw₂
    | tail _ hCD ih =>
      obtain ⟨r, c, hrC, hcD, hadj, -⟩ := hinl_edge hCD
      exact fun hw₁ hw₂ ↦ ((hin_K _ hw₁ hcD).tail (Digraph.induce_adj.mpr hadj)).trans (ih hrC hw₂)
  have hL2 : ∀ {j₁ j₂ : B_type}, D_blk.Adj (.inr j₁) (.inr j₂) → j₁ < j₂ :=
    fun {j₁ j₂} ⟨hne_blk, r, c, hr, hc, hJ⟩ ↦ by
      have hj_ne : j₁ ≠ j₂ := fun h ↦ hne_blk (congrArg Sum.inr h)
      obtain ⟨hr_mem, hr_ne⟩ := (homeostasisRowBlockIdx_eq_inr_iff hne hdown r j₁).mp hr
      obtain ⟨hc_mem, hc_ne⟩ := (homeostasisColBlockIdx_eq_inr_iff hne hdown c j₂).mp hc
      by_cases hcr : c.val = r.val
      · by_cases hss : IsSuperSimpleNode G ι o r.val
        · have hr_eq : r.val = superSimpleSeq G ι o j₁.succ := by_contra fun h2 ↦
            not_superSimple_of_mem_structural_ne hr_mem hr_ne h2 hss
          have hc_eq : c.val = superSimpleSeq G ι o j₂.castSucc := by_contra fun h1 ↦
            not_superSimple_of_mem_structural_ne hc_mem h1 hc_ne (hcr ▸ hss)
          have hval := congrArg Fin.val
            (superSimpleSeq_injective hne hdown (hr_eq.symm.trans (hcr.symm.trans hc_eq)))
          exact Fin.lt_def.mpr (by simp at hval; omega)
        · have hmem_u : ∀ (j : B_type), r.val ∈ superSimpleStructuralVertexSet G ι o j →
              r.val ≠ superSimpleSeq G ι o j.castSucc → r.val ≠ superSimpleSeq G ι o j.succ →
              r.val ∈ simpleInterval G ι o j ∪
                ⋃ K : {K : AppendageComponent G ι o // attachedStructuralIdx G ι o K = some j},
                  K.val.vertexSet := fun j hm h1 h2 ↦
            hm.elim (fun h ↦ absurd h h1) fun h ↦ h.elim (fun h ↦ absurd h h2) fun h ↦
              h.elim .inl fun ⟨K, hKj, hrK⟩ ↦ .inr (Set.mem_iUnion.mpr ⟨⟨K, hKj⟩, hrK⟩)
          have hne_s : ∀ k, r.val ≠ superSimpleSeq G ι o k := fun k heq ↦
            hss (heq ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨k, rfl⟩)
          exact False.elim (((union_appendage_structural_compl_superSimple hne hdown).2.2.2
            hj_ne).le_bot ⟨hmem_u j₁ hr_mem hr_ne (hne_s _),
              hmem_u j₂ (hcr ▸ hc_mem) (hne_s _) (hcr ▸ hc_ne)⟩)
      · have hadj : G.Adj c.val r.val := by_contra fun hnadj ↦ hJ (hComp r.val c.val hcr hnadj)
        by_contra hnot_lt
        exact not_lt_of_walk_avoiding_succ hne hdown
          (lt_of_le_of_ne (le_of_not_gt hnot_lt) hj_ne.symm) hc_mem hc_ne hr_mem hr_ne
          (.single (Digraph.induce_adj.mpr hadj))
  have hL3 : ∀ {j₁ j₂ : B_type} {A B : A_type}, D_blk.Adj (.inr j₁) (.inl A) →
      ReflTransGen InlAdj A B → D_blk.Adj (.inl B) (.inr j₂) → j₁ < j₂ := by
    intro j₁ j₂ A B ⟨_, r₁, c₁, hr₁, hc₁, hJ₁⟩ hAB ⟨_, r₂, c₂, hr₂, hc₂, hJ₂⟩
    obtain ⟨hv_mem, hv_ne⟩ := (homeostasisRowBlockIdx_eq_inr_iff hne hdown r₁ j₁).mp hr₁
    have hw₂A := (homeostasisColBlockIdx_eq_inl_iff hne hdown c₁ A).mp hc₁
    have hw₁B := (homeostasisRowBlockIdx_eq_inl_iff hne hdown r₂ B).mp hr₂
    obtain ⟨hu_mem, hu_ne⟩ := (homeostasisColBlockIdx_eq_inr_iff hne hdown c₂ j₂).mp hc₂
    have hadj_out : G.Adj c₁.val r₁.val := by_contra fun hnadj ↦ hJ₁ (hComp r₁.val c₁.val
      (fun heq ↦ disjoint_noCycle_structural hne hdown A.property hw₂A (heq ▸ hv_mem)) hnadj)
    have hadj_in : G.Adj c₂.val r₂.val := by_contra fun hnadj ↦ hJ₂ (hComp r₂.val c₂.val
      (fun heq ↦ disjoint_noCycle_structural hne hdown B.property hw₁B (heq.symm ▸ hu_mem)) hnadj)
    have hw_nc := hU_walk hAB hw₁B hw₂A
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (not_satisfiesNoCycle_of_walk_through_noCycle hne hdown hu_mem hu_ne
        hv_mem hv_ne A.property hw₂A (Set.mem_iUnion.mpr ⟨B, hw₁B⟩) hadj_in hw_nc hadj_out)
    · let ρ := superSimpleSeq G ι o j₂.succ
      have hU_avoid : U_nc ⊆ {x : V | x ≠ ρ} := fun x hx hxr ↦
        let ⟨⟨K, _⟩, hxK⟩ := Set.mem_iUnion.mp hx
        isAppendageNode_iff.mp (K.vertexSet_subset hxK)
          (hxr ▸ ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j₂.succ, rfl⟩).1)
      have hv_avoid := ne_succ_of_mem_structural_gt hne hdown hgt hv_mem hv_ne
      have hw_avoid := reflTransGen_induce_mono_set (D := G) (T := {x : V | x ≠ ρ}) hU_avoid hw_nc
      exact False.elim (not_lt_of_walk_avoiding_succ hne hdown hgt hu_mem hu_ne hv_mem hv_ne
        ((ReflTransGen.head (show (G.induce {x : V | x ≠ ρ}).Adj ⟨c₂.val, hu_ne⟩
            ⟨r₂.val, hU_avoid (Set.mem_iUnion.mpr ⟨B, hw₁B⟩)⟩ from Digraph.induce_adj.mpr hadj_in)
          hw_avoid).tail (show (G.induce {x : V | x ≠ ρ}).Adj
            ⟨c₁.val, hU_avoid (Set.mem_iUnion.mpr ⟨A, hw₂A⟩)⟩ ⟨r₁.val, hv_avoid⟩ from
            Digraph.induce_adj.mpr hadj_out)))
  let WalkInv : HomeostasisBlockIdx G ι o → HomeostasisBlockIdx G ι o → Prop
    | .inl A, .inl B => TransGen InlAdj A B ∨ ∃ (A' B' : A_type) (j₁ j₂ : B_type),
        ReflTransGen InlAdj A A' ∧ D_blk.Adj (.inl A') (.inr j₁) ∧ j₁ ≤ j₂ ∧
        D_blk.Adj (.inr j₂) (.inl B') ∧ ReflTransGen InlAdj B' B
    | .inl A, .inr j => ∃ (A' : A_type) (j₁ : B_type),
        ReflTransGen InlAdj A A' ∧ D_blk.Adj (.inl A') (.inr j₁) ∧ j₁ ≤ j
    | .inr j₁, .inr j₂ => j₁ < j₂
    | .inr j, .inl B => ∃ (j₂ : B_type) (B' : A_type),
        j ≤ j₂ ∧ D_blk.Adj (.inr j₂) (.inl B') ∧ ReflTransGen InlAdj B' B
  have hinv : ∀ {x y : HomeostasisBlockIdx G ι o}, TransGen D_blk.Adj x y → WalkInv x y := by
    intro x y htr; induction htr with
    | @single y hadj =>
      rcases x with A | j₁ <;> rcases y with B | j₂
      · exact .inl (.single hadj)
      · exact ⟨A, j₂, .refl, hadj, le_rfl⟩
      · exact ⟨j₁, B, le_rfl, hadj, .refl⟩
      · exact hL2 hadj
    | @tail y z _ hadj ih =>
      rcases x with A | j₁ <;> rcases y with B | j₂ <;> rcases z with C | j₃
      · exact ih.elim (fun h ↦ .inl (h.tail hadj)) fun ⟨A', B', k₁, k₂, hAA', h1, hk, h2, hB'B⟩ ↦
          .inr ⟨A', B', k₁, k₂, hAA', h1, hk, h2, hB'B.tail hadj⟩
      · exact ih.elim (fun h ↦ ⟨B, j₃, h.to_reflTransGen, hadj, le_rfl⟩)
          fun ⟨A', B', k₁, k₂, hAA', h1, hk, h2, hB'B⟩ ↦
            ⟨A', k₁, hAA', h1, hk.trans (hL3 h2 hB'B hadj).le⟩
      · obtain ⟨A', k₁, hAA', h1, hk⟩ := ih; exact .inr ⟨A', C, k₁, j₂, hAA', h1, hk, hadj, .refl⟩
      · obtain ⟨A', k₁, hAA', h1, hk⟩ := ih; exact ⟨A', k₁, hAA', h1, hk.trans (hL2 hadj).le⟩
      · obtain ⟨k₂, B', hk, h2, hB'B⟩ := ih; exact ⟨k₂, B', hk, h2, hB'B.tail hadj⟩
      · obtain ⟨k₂, B', hk, h2, hB'B⟩ := ih; exact lt_of_le_of_lt hk (hL3 h2 hB'B hadj)
      · exact ⟨j₂, C, ih.le, hadj, .refl⟩
      · exact lt_trans ih (hL2 hadj)
  rw [Digraph.isAcyclic_iff]; intro x hxx; rcases x with A | j
  · exact (hinv hxx).elim (fun hAA ↦ lt_irrefl A.val (hL1_trans hAA))
      fun ⟨A', B', j₁, j₂, hAA', h1, hj, h2, hB'A⟩ ↦ not_lt_of_ge hj (hL3 h2 (hB'A.trans hAA') h1)
  · exact lt_irrefl j (hinv hxx)

/-- **WHAG block-triangular determinant factorization** of `(sisoHomeostasisMatrix J ι o).det` into
no-cycle appendage blocks and super-simple structural interval blocks up to a sign `ε ∈ {1, -1}`. -/
theorem det_sisoHomeostasisMatrix_eq_pm_prod_blocks {W R : Type*} [CommRing R]
    [Fintype W] [DecidableEq W] (G : Digraph W) (J : Matrix W W R) (ι o : W)
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) (hComp : IsMatrixCompatible G J)
    [Fintype {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}]
    [∀ K : AppendageComponent G ι o, Fintype K.vertexSet]
    [∀ j : Fin (superSimpleOrderCount G ι o), Fintype (superSimpleStructuralVertexSet G ι o j)] :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (sisoHomeostasisMatrix J ι o).det =
        ε *
          (∏ K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K},
            (appendageBlockMatrix J G ι o K.val).det) *
          (∏ j : Fin (superSimpleOrderCount G ι o),
            (structuralBlockMatrix G J ι o j).det) := by
  classical
  let rowBlk := homeostasisRowBlockIdx G ι o hne hdown
  let colBlk := homeostasisColBlockIdx G ι o hne hdown
  let RIdx := {v : W // v ≠ ι}; let CIdx := {v : W // v ≠ o}
  let A_type := {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}
  let B_type := Fin (superSimpleOrderCount G ι o)
  have hι_ss := isSuperSimpleNode_input hne hdown; have ho_ss := isSuperSimpleNode_output hne hdown
  let rowInlEquiv : ∀ K : A_type, K.val.vertexSet ≃ {r : RIdx // rowBlk r = .inl K} := fun K ↦
    { toFun x := ⟨⟨x.val, fun hx ↦ isAppendageNode_iff.mp (K.val.vertexSet_subset x.property)
          ((congrArg (IsSimpleNode G ι o) hx).mpr hι_ss.1)⟩,
        (homeostasisRowBlockIdx_eq_inl_iff hne hdown _ K).mpr x.property⟩
      invFun r := ⟨r.val.val, (homeostasisRowBlockIdx_eq_inl_iff hne hdown r.val K).mp r.property⟩
      left_inv _ := Subtype.ext rfl, right_inv _ := Subtype.ext (Subtype.ext rfl) }
  let colInlEquiv : ∀ K : A_type, K.val.vertexSet ≃ {c : CIdx // colBlk c = .inl K} := fun K ↦
    { toFun x := ⟨⟨x.val, fun hx ↦ isAppendageNode_iff.mp (K.val.vertexSet_subset x.property)
          ((congrArg (IsSimpleNode G ι o) hx).mpr ho_ss.1)⟩,
        (homeostasisColBlockIdx_eq_inl_iff hne hdown _ K).mpr x.property⟩
      invFun c := ⟨c.val.val, (homeostasisColBlockIdx_eq_inl_iff hne hdown c.val K).mp c.property⟩
      left_inv _ := Subtype.ext rfl, right_inv _ := Subtype.ext (Subtype.ext rfl) }
  have hS_ne_ι : ∀ (j : B_type)
      (w : {w : superSimpleStructuralVertexSet G ι o j // w ≠ superSimpleStructuralInput G ι o j}),
      w.val.val ≠ ι := fun j w hw ↦
    not_superSimple_of_mem_structural_ne w.val.property (Subtype.val_injective.ne w.property)
      (fun hs ↦ Fin.succ_ne_zero j (superSimpleSeq_injective hne hdown
        (hs.symm.trans (hw.trans (superSimpleSeq_zero hne hdown).symm))))
      ((congrArg (IsSuperSimpleNode G ι o) hw).mpr hι_ss)
  have hS_ne_o : ∀ (j : B_type)
      (w : {w : superSimpleStructuralVertexSet G ι o j // w ≠ superSimpleStructuralOutput G ι o j}),
      w.val.val ≠ o := fun j w hw ↦
    not_superSimple_of_mem_structural_ne w.val.property (fun hc ↦ by
      have hval := congrArg Fin.val (superSimpleSeq_injective hne hdown
        (hc.symm.trans (hw.trans (superSimpleSeq_last hne hdown).symm)))
      simp only [Fin.val_castSucc] at hval; omega)
      (Subtype.val_injective.ne w.property) ((congrArg (IsSuperSimpleNode G ι o) hw).mpr ho_ss)
  let rowInrEquiv : ∀ j : B_type,
      {w : superSimpleStructuralVertexSet G ι o j // w ≠ superSimpleStructuralInput G ι o j} ≃
        {r : RIdx // rowBlk r = .inr j} := fun j ↦
    { toFun w := ⟨⟨w.val.val, hS_ne_ι j w⟩,
        (homeostasisRowBlockIdx_eq_inr_iff hne hdown _ j).mpr
          ⟨w.val.property, Subtype.val_injective.ne w.property⟩⟩
      invFun r := let hm := (homeostasisRowBlockIdx_eq_inr_iff hne hdown r.val j).mp r.property
        ⟨⟨r.val.val, hm.1⟩, fun h ↦ hm.2 (congrArg Subtype.val h)⟩
      left_inv _ := Subtype.ext (Subtype.ext rfl), right_inv _ := Subtype.ext (Subtype.ext rfl) }
  let colInrEquiv : ∀ j : B_type,
      {w : superSimpleStructuralVertexSet G ι o j // w ≠ superSimpleStructuralOutput G ι o j} ≃
        {c : CIdx // colBlk c = .inr j} := fun j ↦
    { toFun w := ⟨⟨w.val.val, hS_ne_o j w⟩,
        (homeostasisColBlockIdx_eq_inr_iff hne hdown _ j).mpr
          ⟨w.val.property, Subtype.val_injective.ne w.property⟩⟩
      invFun c := let hm := (homeostasisColBlockIdx_eq_inr_iff hne hdown c.val j).mp c.property
        ⟨⟨c.val.val, hm.1⟩, fun h ↦ hm.2 (congrArg Subtype.val h)⟩
      left_inv _ := Subtype.ext (Subtype.ext rfl), right_inv _ := Subtype.ext (Subtype.ext rfl) }
  let eBlk : ∀ b : HomeostasisBlockIdx G ι o,
      {r : RIdx // rowBlk r = b} ≃ {c : CIdx // colBlk c = b}
    | .inl K => (rowInlEquiv K).symm.trans (colInlEquiv K)
    | .inr j => ((rowInrEquiv j).symm.trans (sisoColEquiv (superSimpleStructuralInput G ι o j)
        (superSimpleStructuralOutput G ι o j)).symm).trans (colInrEquiv j)
  have hprod := det_submatrix_eq_prod_blocks_of_isAcyclic (sisoHomeostasisRect J ι o)
    rowBlk colBlk eBlk (isAcyclic_blockDependencyDigraph_homeostasis hne hdown hComp)
  rw [Fintype.prod_sum_type,
    show (∏ K : A_type, ((sisoHomeostasisRect J ι o).submatrix
        (Subtype.val : {r : RIdx // rowBlk r = .inl K} → RIdx) (Subtype.val ∘ eBlk (.inl K))).det) =
        ∏ K : A_type, (appendageBlockMatrix J G ι o K.val).det from
      Finset.prod_congr rfl fun K _ ↦ by
        rw [← Matrix.det_submatrix_equiv_self (rowInlEquiv K)]; congr 1,
    show (∏ j : B_type, ((sisoHomeostasisRect J ι o).submatrix
        (Subtype.val : {r : RIdx // rowBlk r = .inr j} → RIdx) (Subtype.val ∘ eBlk (.inr j))).det) =
        ∏ j : B_type, (structuralBlockMatrix G J ι o j).det from
      Finset.prod_congr rfl fun j _ ↦ by
        rw [← Matrix.det_submatrix_equiv_self (rowInrEquiv j)]; congr 1] at hprod
  let eAll := blockEquiv rowBlk colBlk eBlk
  have hsign := det_sisoHomeostasisRect_eq_sign_mul J ι o eAll
  let u : ℤˣ := Equiv.Perm.sign (eAll.trans (sisoColEquiv ι o))
  have hu_or : (u : ℤ) = 1 ∨ (u : ℤ) = -1 :=
    (Int.units_eq_one_or u).imp (congrArg Units.val) (congrArg Units.val)
  have hu2 : ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by rcases hu_or with h | h <;> simp [h]
  refine ⟨(u : ℤ), hu_or, ?_⟩; calc
    (sisoHomeostasisMatrix J ι o).det
      = (((u : ℤ) : R) * ((u : ℤ) : R)) * (sisoHomeostasisMatrix J ι o).det := by rw [hu2, one_mul]
    _ = ((u : ℤ) : R) * ((sisoHomeostasisRect J ι o).submatrix id eAll).det := by
          rw [hsign, mul_assoc]
    _ = (u : ℤ) * (∏ K : A_type, (appendageBlockMatrix J G ι o K.val).det) *
          (∏ j : B_type, (structuralBlockMatrix G J ι o j).det) := by rw [hprod, mul_assoc]

/-- Specialization of `Dynamics.det_sisoHomeostasisMatrix_eq_pm_prod_blocks` to `formalJacobian G`.
-/
theorem det_formalHomeostasisMatrix_eq_pm_prod_blocks {W : Type*}
    [Fintype W] [DecidableEq W] (G : Digraph W) (ι o : W)
    (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    [Fintype {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}]
    [∀ K : AppendageComponent G ι o, Fintype K.vertexSet]
    [∀ j : Fin (superSimpleOrderCount G ι o), Fintype (superSimpleStructuralVertexSet G ι o j)] :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (sisoHomeostasisMatrix (formalJacobian G) ι o).det =
        ε *
          (∏ K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K},
            (appendageBlockMatrix (formalJacobian G) G ι o K.val).det) *
          (∏ j : Fin (superSimpleOrderCount G ι o),
            (structuralBlockMatrix G (formalJacobian G) ι o j).det) :=
  det_sisoHomeostasisMatrix_eq_pm_prod_blocks G (formalJacobian G) ι o hne hdown
    (isMatrixCompatible_formalJacobian G)

end BlockPartitionAndDeterminant

/-! ### Section 3: Full Indecomposability and Multivariate Polynomial Irreducibility of Blocks -/

section BlockIrreducibilityAndWHAG

/-- The support pattern of every appendage component block on a finite network is fully
indecomposable. -/
theorem isFullyIndecomposable_appendageBlock {V : Type*} [Finite V] {G : Digraph V} {ι o : V}
    (K : AppendageComponent G ι o) :
    IsFullyIndecomposable (fun u v : K.vertexSet ↦ u.val = v.val ∨ G.Adj v.val u.val) := by
  have : Nonempty K.vertexSet := K.vertexSet_nonempty.to_subtype
  exact (isFullyIndecomposable_of_stronglyConnected
    (isStronglyConnected_induce_appendageComponent K)).mono fun _ _ h ↦
    h.imp (congrArg Subtype.val) Digraph.induce_adj.mp

/-- Over any integral domain `R`, the determinant of every appendage block of `formalJacobian G` is
irreducible in `MvPolynomial (FormalEntryVar G) R`. -/
theorem irreducible_det_formalAppendageBlock_over (R : Type*) [CommRing R] [IsDomain R]
    {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (ι o : V)
    (K : AppendageComponent G ι o) [Fintype K.vertexSet] :
    Irreducible
      ((appendageBlockMatrix
        ((formalJacobian G).map (MvPolynomial.map (Int.castRingHom R))) G ι o K).det) :=
  irreducible_det_submatrix_formalJacobian_map R G Subtype.val_injective Subtype.val_injective
    (isFullyIndecomposable_appendageBlock K)

/-- The determinant of every appendage block of `formalJacobian G` is irreducible in
`MvPolynomial (FormalEntryVar G) ℤ`. -/
theorem irreducible_det_formalAppendageBlock {V : Type*} [DecidableEq V]
    (G : Digraph V) (ι o : V) (K : AppendageComponent G ι o) [Fintype K.vertexSet] :
    Irreducible (appendageBlockMatrix (formalJacobian G) G ι o K).det := by
  have : Nonempty K.vertexSet := K.vertexSet_nonempty.to_subtype
  exact irreducible_det_formalJacobian_induce_of_stronglyConnected G
    (isStronglyConnected_induce_appendageComponent K)

private lemma lift_isIOPath_to_structuralSubnetwork {V : Type*} [Finite V]
    {G : Digraph V} {ι o : V} (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    (j : Fin (superSimpleOrderCount G ι o)) {P : List V} (hP : IsIOPath G ι o P) :
    ∃ Q : List (superSimpleStructuralVertexSet G ι o j),
      IsIOPath (superSimpleStructuralSubnetwork G ι o j)
        (superSimpleStructuralInput G ι o j) (superSimpleStructuralOutput G ι o j) Q ∧
        ∀ z ∈ Q, z.val ∈ P := by
  let ρ₁ := superSimpleStructuralInput G ι o j; let ρ₂ := superSimpleStructuralOutput G ι o j
  have hρ : ρ₁ ≠ ρ₂ := fun h ↦
    ne_of_lt Fin.castSucc_lt_succ (superSimpleSeq_injective hne hdown (congrArg Subtype.val h))
  obtain ⟨L, M, R, hEq⟩ :=
    isIOPath_superSimpleSeq_precedes hne hdown hP (Fin.castSucc_lt_succ (i := j))
  let Q₀ := (ρ₁.val :: M) ++ [ρ₂.val]
  have hEq' : P = L ++ Q₀ ++ R := by rw [hEq]; simp [Q₀, List.append_assoc, ρ₁, ρ₂]
  have hQ_path := subpath_of_append hP.1.1.nodup hP.1.1.isChain hEq' (by simp [Q₀]) rfl
    (List.getLast?_append_of_ne_nil (ρ₁.val :: M) (List.cons_ne_nil ρ₂.val []))
  have hEq_std : P = L ++ superSimpleSeq G ι o j.castSucc ::
      (M ++ superSimpleSeq G ι o j.succ :: R) := by rw [hEq]; simp [List.append_assoc]
  have hQ_mem : ∀ w ∈ Q₀, w ∈ superSimpleStructuralVertexSet G ι o j := fun w hw ↦
    (List.mem_append.mp hw).elim
      (fun hwL ↦ (List.mem_cons.mp hwL).elim (· ▸ ρ₁.property) fun hwM ↦ .inr (.inr (.inl
        (mem_simpleInterval_of_isIOPath_between hne hdown j hP hEq_std hwM))))
      fun hw2 ↦ (List.mem_singleton.mp hw2) ▸ ρ₂.property
  refine ⟨List.pmap Subtype.mk Q₀ hQ_mem, isIOPath_of_isDirectedPathFromTo_ne hρ
    (isDirectedPathFromTo_pmap_induce hQ_path hQ_mem ρ₁.property ρ₂.property), fun z hz ↦ ?_⟩
  rw [hEq']; exact List.mem_append_left _ (List.mem_append_right _
    ((map_val_pmap_subtype Q₀ hQ_mem) ▸ List.mem_map.mpr ⟨z, hz, rfl⟩))

/-- **Absence of internal super-simple nodes in structural subnetworks**: the only super-simple
nodes of `superSimpleStructuralSubnetwork G ι o j` are its input and output nodes. -/
theorem no_internal_superSimple_structuralSubnetwork {V : Type*} [Finite V]
    {G : Digraph V} {ι o : V} (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    (j : Fin (superSimpleOrderCount G ι o)) (z : superSimpleStructuralVertexSet G ι o j)
    (hz : IsSuperSimpleNode (superSimpleStructuralSubnetwork G ι o j)
      (superSimpleStructuralInput G ι o j) (superSimpleStructuralOutput G ι o j) z) :
    z = superSimpleStructuralInput G ι o j ∨ z = superSimpleStructuralOutput G ι o j := by
  have hall_P : ∀ P : List V, IsIOPath G ι o P → z.val ∈ P := fun P hP ↦
    let ⟨Q, hQ, hsub⟩ := lift_isIOPath_to_structuralSubnetwork hne hdown j hP; hsub z (hz.2 Q hQ)
  obtain ⟨P₀, hP₀⟩ := exists_isIOPath_of_isDownstream hne hdown
  by_contra hnot; push Not at hnot
  exact not_superSimple_of_mem_structural_ne z.property (Subtype.val_injective.ne hnot.1)
    (Subtype.val_injective.ne hnot.2) ⟨isSimpleNode_iff.mpr ⟨P₀, hP₀, hall_P P₀ hP₀⟩, hall_P⟩

/-- The support pattern of the `j`-th structural homeostasis block is fully indecomposable. -/
theorem isFullyIndecomposable_structuralBlock {V : Type*} [Finite V] [DecidableEq V]
    {G : Digraph V} {ι o : V} (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    (j : Fin (superSimpleOrderCount G ι o)) :
    IsFullyIndecomposable
      (fun r c : {w : superSimpleStructuralVertexSet G ι o j //
          w ≠ superSimpleStructuralInput G ι o j} ↦
        r.val.val = (Equiv.swap (superSimpleStructuralInput G ι o j)
            (superSimpleStructuralOutput G ι o j) c.val).val ∨
          G.Adj (Equiv.swap (superSimpleStructuralInput G ι o j)
            (superSimpleStructuralOutput G ι o j) c.val).val r.val.val) := by
  let S_j := superSimpleStructuralVertexSet G ι o j
  let D_j := superSimpleStructuralSubnetwork G ι o j
  let ρ₁ := superSimpleStructuralInput G ι o j; let ρ₂ := superSimpleStructuralOutput G ι o j
  have hρ : ρ₁ ≠ ρ₂ := fun h ↦
    ne_of_lt Fin.castSucc_lt_succ (superSimpleSeq_injective hne hdown (congrArg Subtype.val h))
  have hToOut : ∀ w : S_j, (hw : w ≠ ρ₁) →
      IsDownstream (D_j.induce {x : S_j | x ≠ ρ₁}) ⟨w, hw⟩ ⟨ρ₂, hρ.symm⟩ := fun w hw ↦
    let ⟨P, hP, hm⟩ := exists_path_from_row_structural_to_succ hne hdown w.property
      (Subtype.val_injective.ne hw)
    isDownstream_induce_ne_of_isDirectedPathFromTo
      (isDirectedPathFromTo_pmap_induce hP (fun x hx ↦ (hm x hx).1) w.property ρ₂.property)
      fun u hu heq ↦
        (hm u.val ((map_val_pmap_subtype P fun x hx ↦ (hm x hx).1) ▸
          List.mem_map.mpr ⟨u, hu, rfl⟩)).2 (congrArg Subtype.val heq)
  have hFromIn : ∀ w : S_j, (hw : w ≠ ρ₂) →
      IsDownstream (D_j.induce {x : S_j | x ≠ ρ₂}) ⟨ρ₁, hρ⟩ ⟨w, hw⟩ := fun w hw ↦
    let ⟨P, hP, hm⟩ := exists_path_from_castSucc_to_col_structural hne hdown w.property
      (Subtype.val_injective.ne hw)
    isDownstream_induce_ne_of_isDirectedPathFromTo
      (isDirectedPathFromTo_pmap_induce hP (fun x hx ↦ (hm x hx).1) ρ₁.property w.property)
      fun u hu heq ↦
        (hm u.val ((map_val_pmap_subtype P fun x hx ↦ (hm x hx).1) ▸
          List.mem_map.mpr ⟨u, hu, rfl⟩)).2 (congrArg Subtype.val heq)
  obtain ⟨P₀, hP₀⟩ := exists_isIOPath_of_isDownstream hne hdown
  obtain ⟨Q, hQ, -⟩ := lift_isIOPath_to_structuralSubnetwork hne hdown j hP₀
  exact (isFullyIndecomposable_siso_of_no_internal_superSimple hρ
    (reflTransGen_of_chain hQ.1.1.isChain hQ.1.2.1 hQ.1.2.2) hToOut hFromIn
    (no_internal_superSimple_structuralSubnetwork hne hdown j)).mono fun _ _ h ↦
    h.imp (congrArg Subtype.val) Digraph.induce_adj.mp

/-- Over any integral domain `R`, the determinant of the `j`-th structural block of
`formalJacobian G` is irreducible in `MvPolynomial (FormalEntryVar G) R`. -/
theorem irreducible_det_formalStructuralBlock_over (R : Type*) [CommRing R] [IsDomain R]
    {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) (j : Fin (superSimpleOrderCount G ι o))
    [Fintype (superSimpleStructuralVertexSet G ι o j)] :
    Irreducible
      ((structuralBlockMatrix G
        ((formalJacobian G).map (MvPolynomial.map (Int.castRingHom R))) ι o j).det) :=
  irreducible_det_submatrix_formalJacobian_map R G
    (Subtype.val_injective.comp Subtype.val_injective)
    (Subtype.val_injective.comp ((Equiv.swap (superSimpleStructuralInput G ι o j)
      (superSimpleStructuralOutput G ι o j)).injective.comp Subtype.val_injective))
    (isFullyIndecomposable_structuralBlock hne hdown j)

/-- The determinant of the `j`-th structural block of `formalJacobian G` is irreducible in
`MvPolynomial (FormalEntryVar G) ℤ`. -/
theorem irreducible_det_formalStructuralBlock {V : Type*} [Finite V] [DecidableEq V]
    (G : Digraph V) {ι o : V} (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    (j : Fin (superSimpleOrderCount G ι o)) [Fintype (superSimpleStructuralVertexSet G ι o j)] :
    Irreducible (structuralBlockMatrix G (formalJacobian G) ι o j).det :=
  irreducible_det_submatrix_formalJacobian G (Subtype.val_injective.comp Subtype.val_injective)
    (Subtype.val_injective.comp ((Equiv.swap (superSimpleStructuralInput G ι o j)
      (superSimpleStructuralOutput G ι o j)).injective.comp Subtype.val_injective))
    (isFullyIndecomposable_structuralBlock hne hdown j)

/-- **WHAG irreducible factorization of the formal SISO homeostasis determinant** on any finite core
SISO network `(G, ι, o)` with `ι ≠ o`. -/
theorem whag_irreducible_factorization_formalHomeostasisMatrix {V : Type*}
    [Fintype V] [DecidableEq V] {G : Digraph V} {ι o : V}
    (hCore : IsCoreSISO G ι o) (hne : ι ≠ o)
    [Fintype {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}]
    [∀ K : AppendageComponent G ι o, Fintype K.vertexSet]
    [∀ j : Fin (superSimpleOrderCount G ι o), Fintype (superSimpleStructuralVertexSet G ι o j)] :
    (∀ K : AppendageComponent G ι o, K.vertexSet ⊆ coreVertexSet G ι o ∧ K.vertexSet.Nonempty) ∧
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (sisoHomeostasisMatrix (formalJacobian G) ι o).det =
        ε *
          (∏ K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K},
            (appendageBlockMatrix (formalJacobian G) G ι o K.val).det) *
          (∏ j : Fin (superSimpleOrderCount G ι o),
            (structuralBlockMatrix G (formalJacobian G) ι o j).det)) ∧
    (∀ K : AppendageComponent G ι o,
      Irreducible (appendageBlockMatrix (formalJacobian G) G ι o K).det) ∧
    (∀ j : Fin (superSimpleOrderCount G ι o),
      Irreducible (structuralBlockMatrix G (formalJacobian G) ι o j).det) :=
  ⟨fun K ↦ ⟨fun v _ ↦ hCore v, K.vertexSet_nonempty⟩,
    det_formalHomeostasisMatrix_eq_pm_prod_blocks G ι o hne (hCore o).1,
    fun K ↦ irreducible_det_formalAppendageBlock G ι o K,
    fun j ↦ irreducible_det_formalStructuralBlock G hne (hCore o).1 j⟩

end BlockIrreducibilityAndWHAG

/-! ### Section 4: Canonical 4-Node WHAG Witness -/

section Witnesses

private lemma isAppendageNode_of_unique_in_out {V : Type*} {G : Digraph V} {ι o z w : V}
    (hzι : z ≠ ι) (hzo : z ≠ o) (hin : ∀ u, G.Adj u z → u = w) (hout : ∀ v, G.Adj z v → v = w) :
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
  rcases R with _ | ⟨v, t⟩
  · exact absurd rfl hR_ne
  · obtain rfl : v = w := hout v (List.isChain_cons_cons.mp (List.isChain_append.mp hch).2.1).1
    exact (List.nodup_append.mp hnd).2.2 v hwL v (by simp) rfl

/-- Canonical 4-node core SISO digraph `0 → 1 → 3`, `1 ↔ 2` (`ι = 0`, `o = 3`) with super-simple
backbone `Σ = {0, 1, 3}` (`superSimpleOrderCount = 2`, two structural homeostasis blocks) and a
unique appendage component `{2}` satisfying `SatisfiesNoCycleCondition` (one appendage block). -/
def whagFourNodeDigraph : Digraph (Fin 4) := Digraph.ofArcSet {(0, 1), (1, 3), (1, 2), (2, 1)}

/-- Joint non-vacuity witness on `whagFourNodeDigraph`: `(G, 0, 3)` is a core SISO network with
`superSimpleOrderCount = 2` (two irreducible structural blocks) and a unique appendage component
`K = {2}` satisfying `SatisfiesNoCycleCondition` (one irreducible appendage block), jointly
inhabiting `whag_irreducible_factorization_formalHomeostasisMatrix` with three irreducible factors.
-/
theorem whagFourNode_witness :
    IsCoreSISO whagFourNodeDigraph 0 3 ∧
      superSimpleOrderCount whagFourNodeDigraph 0 3 = 2 ∧
      (∃! K : AppendageComponent whagFourNodeDigraph 0 3,
        SatisfiesNoCycleCondition whagFourNodeDigraph 0 3 K) ∧
      (∃ K : AppendageComponent whagFourNodeDigraph 0 3,
        K.vertexSet = {(2 : Fin 4)} ∧ SatisfiesNoCycleCondition whagFourNodeDigraph 0 3 K) ∧
      ∃ (_ : Fintype {K : AppendageComponent whagFourNodeDigraph 0 3 //
          SatisfiesNoCycleCondition whagFourNodeDigraph 0 3 K})
        (_ : ∀ K : AppendageComponent whagFourNodeDigraph 0 3, Fintype K.vertexSet)
        (_ : ∀ j : Fin (superSimpleOrderCount whagFourNodeDigraph 0 3),
          Fintype (superSimpleStructuralVertexSet whagFourNodeDigraph 0 3 j)),
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          (sisoHomeostasisMatrix (formalJacobian whagFourNodeDigraph) 0 3).det =
            ε *
              (∏ K : {K : AppendageComponent whagFourNodeDigraph 0 3 //
                SatisfiesNoCycleCondition whagFourNodeDigraph 0 3 K},
                (appendageBlockMatrix (formalJacobian whagFourNodeDigraph)
                  whagFourNodeDigraph 0 3 K.val).det) *
              (∏ j : Fin (superSimpleOrderCount whagFourNodeDigraph 0 3),
                (structuralBlockMatrix whagFourNodeDigraph
                  (formalJacobian whagFourNodeDigraph) 0 3 j).det) ∧
          (∀ K : AppendageComponent whagFourNodeDigraph 0 3,
            Irreducible (appendageBlockMatrix (formalJacobian whagFourNodeDigraph)
              whagFourNodeDigraph 0 3 K).det) ∧
          (∀ j : Fin (superSimpleOrderCount whagFourNodeDigraph 0 3),
            Irreducible (structuralBlockMatrix whagFourNodeDigraph
              (formalJacobian whagFourNodeDigraph) 0 3 j).det) := by
  let G := whagFourNodeDigraph
  have hadj : ∀ u v : Fin 4, G.Adj u v ↔
      (u, v) ∈ ({(0, 1), (1, 3), (1, 2), (2, 1)} : Set (Fin 4 × Fin 4)) := fun _ _ ↦ .rfl
  have h01 : IsDownstream G 0 1 := isDownstream_of_adj (by rw [hadj]; decide)
  have h13 : IsDownstream G 1 3 := isDownstream_of_adj (by rw [hadj]; decide)
  have h03 : IsDownstream G 0 3 := h01.trans h13
  have hcore : IsCoreSISO G 0 3 := fun v ↦ by
    fin_cases v
    · exact ⟨isDownstream_refl _ _, h03⟩
    · exact ⟨h01, h13⟩
    · exact ⟨h01.trans (isDownstream_of_adj (by rw [hadj]; decide)),
        (isDownstream_of_adj (by rw [hadj]; decide)).trans h13⟩
    · exact ⟨h03, isUpstream_refl _ _⟩
  have hne : (0 : Fin 4) ≠ 3 := by decide
  have hP₀ : IsIOPath G 0 3 [0, 1, 3] := ⟨⟨⟨by simp, by decide, by
    simp only [List.isChain_cons_cons, List.isChain_singleton, hadj]; decide⟩, rfl, rfl⟩, by simp⟩
  have h2_app : IsAppendageNode G 0 3 2 :=
    isAppendageNode_of_unique_in_out (w := 1) (by decide) (by decide)
      (fun u hu ↦ by rw [hadj] at hu; fin_cases u <;> revert hu <;> decide)
      (fun v hv ↦ by rw [hadj] at hv; fin_cases v <;> revert hv <;> decide)
  have h1_ss : IsSuperSimpleNode G 0 3 1 := ⟨⟨[0, 1, 3], hP₀, by simp⟩, fun P hP ↦ by
    by_contra h1P; rcases hp : P with _ | ⟨x, _ | ⟨y, _⟩⟩
    · exact absurd hp hP.1.1.ne_nil
    · have hh := hP.1.2.1; have hl := hP.1.2.2; rw [hp] at hh hl
      exact hne ((Option.some.inj hh).symm.trans (Option.some.inj hl))
    · have hh := hP.1.2.1; have hch := hP.1.1.isChain; rw [hp] at hh hch
      obtain rfl : x = 0 := Option.some.inj hh
      have h0y := (List.isChain_cons_cons.mp hch).1
      have hy1 : y = 1 := by rw [hadj] at h0y; fin_cases y <;> revert h0y <;> decide
      exact h1P (by rw [hp, hy1]; simp)⟩
  have hss_iff : ∀ v : Fin 4, IsSuperSimpleNode G 0 3 v ↔ v = 0 ∨ v = 1 ∨ v = 3 := fun v ↦ by
    fin_cases v
    · exact iff_of_true (isSuperSimpleNode_input hne h03) (by decide)
    · exact iff_of_true h1_ss (by decide)
    · exact iff_of_false (fun h ↦ (isAppendageNode_iff.mp h2_app) h.1) (by decide)
    · exact iff_of_true (isSuperSimpleNode_output hne h03) (by decide)
  have hq : superSimpleOrderCount G 0 3 = 2 := by
    classical rw [superSimpleOrderCount_def, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype ({0, 1, 3} : Finset (Fin 4)) fun v ↦ by
        rw [hss_iff v]; fin_cases v <;> decide]
    decide
  have happ_eq : ∀ v : Fin 4, v ∈ appendageVertexSet G 0 3 → v = 2 := fun v hv ↦ by
    fin_cases v
    · exact absurd (isSuperSimpleNode_input hne h03).1 (isAppendageNode_iff.mp hv)
    · exact absurd h1_ss.1 (isAppendageNode_iff.mp hv)
    · rfl
    · exact absurd (isSuperSimpleNode_output hne h03).1 (isAppendageNode_iff.mp hv)
  let K₀ : AppendageComponent G 0 3 := (appendageSubnetwork G 0 3).toSCC ⟨2, h2_app⟩
  have hK_all : ∀ K : AppendageComponent G 0 3, K = K₀ := fun K ↦
    let ⟨⟨v, hv⟩, hcar⟩ := K.carrier_nonempty
    hcar.symm.trans (congrArg _ (Subtype.ext (happ_eq v hv)))
  have hK₀_set : K₀.vertexSet = {(2 : Fin 4)} := Set.ext fun v ↦
    ⟨fun ⟨hv, _⟩ ↦ Set.mem_singleton_iff.mpr (happ_eq v hv),
      fun h ↦ Set.mem_singleton_iff.mp h ▸ ⟨h2_app, rfl⟩⟩
  have hsat₀ : SatisfiesNoCycleCondition G 0 3 K₀ := by_contra fun hnot ↦ by
    obtain ⟨_, _, _, ⟨⟨yv, hy_nss⟩, _, hyK⟩⟩ :=
      (not_satisfiesNoCycleCondition_iff hne h03 K₀).mp hnot
    have hy2 : yv = 2 := by
      rw [hss_iff] at hy_nss
      fin_cases yv
      · exact absurd (.inl rfl) hy_nss
      · exact absurd (.inr (.inl rfl)) hy_nss
      · rfl
      · exact absurd (.inr (.inr rfl)) hy_nss
    exact hyK (hK₀_set ▸ Set.mem_singleton_iff.mpr hy2)
  let instSat : Fintype {K : AppendageComponent G 0 3 // SatisfiesNoCycleCondition G 0 3 K} :=
    Fintype.ofFinite _
  let instK : ∀ K : AppendageComponent G 0 3, Fintype K.vertexSet := fun _ ↦ Fintype.ofFinite _
  let instS : ∀ j : Fin (superSimpleOrderCount G 0 3),
      Fintype (superSimpleStructuralVertexSet G 0 3 j) := fun _ ↦ Fintype.ofFinite _
  obtain ⟨_, ⟨ε, hε, hdet⟩, hirr_app, hirr_st⟩ :=
    @whag_irreducible_factorization_formalHomeostasisMatrix
      (Fin 4) _ _ G 0 3 hcore hne instSat instK instS
  exact ⟨hcore, hq, ⟨K₀, hsat₀, fun K _ ↦ hK_all K⟩, ⟨K₀, hK₀_set, hsat₀⟩, instSat, instK, instS,
    ε, hε, hdet, hirr_app, hirr_st⟩
end Witnesses
end Dynamics
