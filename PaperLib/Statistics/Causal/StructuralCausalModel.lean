module

public import PaperLib.Statistics.Causal.DSeparation
public import PaperLib.Statistics.Causal.PotentialOutcome

import Mathlib.Probability.Independence.Kernel.IndepFun

/-!
# Structural Causal Models, Interventions, and Counterfactual Exogeneity

This module formalizes Pearl's Structural Causal Models (SCMs) $\langle U, V, \mathcal{F}, P
\rangle$ on arbitrary and finite directed graphs `D : Digraph V` over arbitrary universe levels:

- `ProbabilityTheory.CausalMechanism`: canonical structural causal model carrier over an
  arbitrary digraph `D : Digraph V`, endogenous value spaces `α : V → Type*`, and exogenous
  noise spaces `𝒰 : V → Type*`, together with an optional well-foundedness/acyclicity evaluation
  layer (`CausalMechanism.IsSolution`, `CausalMechanism.eval`, `wellFounded_adj_of_isAcyclic`,
  `isAcyclic_of_wellFounded_adj`), surgical `do`-interventions (`CausalMechanism.intervene`),
  consistency and non-descendant invariance theorems, and an optional measurability layer
  (`CausalMechanism.IsMeasurable`).
- `ProbabilityTheory.StructuralSCM`: acyclic-digraph SCM bundle (`graph`, `acyclic`, `mech`),
  factored onto `CausalMechanism`, with `eval`, `intervene`, `doVertex`, `potentialResponse`,
  `doVertexResponse`, Pearl's consistency theorem (`potentialResponse_eq_eval_of_eq`,
  `doVertexResponse_eq_eval_of_eq`), and compatibility with `ProbabilityTheory.realizedOutcome`.
- `ProbabilityTheory.StructuralSCM.indepFun_ancestral_potentialResponse` and
  `ProbabilityTheory.StructuralSCM.indepFun_source_doVertexResponse`: exogeneity of
  counterfactual responses with respect to ancestral sets and source interventions under mutual
  exogenous independence (`iIndepFun`).
- `ProbabilityTheory.StructuralSCM.exists_nontrivial_colliderSCM`: non-degenerate three-vertex
  collider SCM witness on `Digraph.colliderDigraphFinThree` with independent `Bool` noise.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ProbabilityTheory.CausalMechanism`, `ProbabilityTheory.CausalMechanism.IsSolution`,
  `ProbabilityTheory.CausalMechanism.eval`, `ProbabilityTheory.CausalMechanism.intervene`,
  `ProbabilityTheory.CausalMechanism.IsMeasurable`
- `ProbabilityTheory.StructuralSCM`, `ProbabilityTheory.StructuralSCM.toCausalMechanism`,
  `ProbabilityTheory.StructuralSCM.eval`
- `ProbabilityTheory.StructuralSCM.intervene`, `ProbabilityTheory.StructuralSCM.doVertex`
- `ProbabilityTheory.StructuralSCM.potentialResponse`,
  `ProbabilityTheory.StructuralSCM.doVertexResponse`
- `ProbabilityTheory.StructuralSCM.potentialResponse_eq_eval_of_eq`,
  `ProbabilityTheory.StructuralSCM.eval_eq_realizedOutcome`
- `ProbabilityTheory.StructuralSCM.indepFun_ancestral_potentialResponse`,
  `ProbabilityTheory.StructuralSCM.indepFun_source_doVertexResponse`
- `ProbabilityTheory.StructuralSCM.exists_nontrivial_colliderSCM`

## References

* Numair Sani, Atalanti A. Mastakouri, *Tightening Bounds on Probabilities of Causation By
  Merging Datasets*, arXiv:2310.08406 (2023) (source licensed under CC BY 4.0).
-/

open MeasureTheory Relation
open scoped ENNReal

namespace ProbabilityTheory

public section

/-! ### 1. Canonical digraph-based causal mechanisms, evaluation, and interventions -/

/-- A canonical **causal mechanism** (base structural causal model) on a directed graph
`D : Digraph V` with endogenous value spaces `α : V → Type*` and exogenous noise spaces
`𝒰 : V → Type*`, assigning to each vertex `v : V` a structural equation
`mech v : (∀ w : D.inNeighborSet v, α w.1) → 𝒰 v → α v`. -/
@[ext]
structure CausalMechanism {V : Type*} (D : Digraph V) (α : V → Type*) (𝒰 : V → Type*) where
  /-- Structural equation $f_v(\mathrm{pa}_v, u_v)$ determining each endogenous variable. -/
  mech : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → 𝒰 v → α v

section WellFoundedDigraph

/-- On a finite vertex type, directed acyclicity of `D` implies well-foundedness of `D.Adj`. -/
theorem wellFounded_adj_of_isAcyclic {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    WellFounded D.Adj := by
  have hirr : Std.Irrefl (TransGen D.Adj) := ⟨hD.not_transGen_self⟩
  have htr : IsTrans V (TransGen D.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  exact Subrelation.wf TransGen.single (Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj))

/-- Any digraph whose adjacency relation is well-founded is directed acyclic. -/
theorem isAcyclic_of_wellFounded_adj {V : Type*} {D : Digraph V} (hwf : WellFounded D.Adj) :
    D.IsAcyclic :=
  Digraph.isAcyclic_iff.mpr fun v hv ↦ (WellFounded.irrefl hwf.transGen).irrefl v hv

/-- Deleting incoming edges preserves well-foundedness of the adjacency relation. -/
theorem wellFounded_deleteInEdges {V : Type*} {D : Digraph V} (hwf : WellFounded D.Adj)
    (S : Set V) :
    WellFounded (D.deleteInEdges S).Adj :=
  Subrelation.wf (fun h ↦ h.2) hwf

end WellFoundedDigraph

namespace CausalMechanism

section Solutions

variable {V : Type*} {D : Digraph V} {α : V → Type*} {𝒰 : V → Type*}

/-- A configuration `x : ∀ v, α v` is a structural solution of `M` for exogenous noise realization
`u : ∀ v, 𝒰 v` if `x v = M.mech v (fun w ↦ x w.1) (u v)` holds at every vertex `v : V`. -/
@[expose] def IsSolution (M : CausalMechanism D α 𝒰) (u : ∀ v, 𝒰 v) (x : ∀ v, α v) : Prop :=
  ∀ v : V, x v = M.mech v (fun w ↦ x w.val) (u v)

/-- Definitional equation for `CausalMechanism.IsSolution`. -/
lemma isSolution_def (M : CausalMechanism D α 𝒰) (u : ∀ v, 𝒰 v) (x : ∀ v, α v) :
    M.IsSolution u x = ∀ v : V, x v = M.mech v (fun w ↦ x w.val) (u v) := by rfl

/-- Pointwise characterization of `CausalMechanism.IsSolution`. -/
theorem isSolution_iff {M : CausalMechanism D α 𝒰} {u : ∀ v, 𝒰 v} {x : ∀ v, α v} :
    M.IsSolution u x ↔ ∀ v : V, x v = M.mech v (fun w ↦ x w.val) (u v) := by
  rw [isSolution_def]

/-- Structural equation satisfied at vertex `v` by a solution `x` of `M` at noise `u`. -/
theorem IsSolution.apply {M : CausalMechanism D α 𝒰} {u : ∀ v, 𝒰 v} {x : ∀ v, α v}
    (hx : M.IsSolution u x) (v : V) :
    x v = M.mech v (fun w ↦ x w.val) (u v) :=
  hx v

/-- On a digraph with well-founded adjacency, any two solutions of `M` for the same exogenous
noise realization `u` are equal. -/
theorem IsSolution.eq_of_isSolution (hwf : WellFounded D.Adj) {M : CausalMechanism D α 𝒰}
    {u : ∀ v, 𝒰 v} {x₁ x₂ : ∀ v, α v} (h₁ : M.IsSolution u x₁) (h₂ : M.IsSolution u x₂) :
    x₁ = x₂ := by
  funext v
  refine hwf.induction (C := fun w ↦ x₁ w = x₂ w) v fun w ih ↦ ?_
  rw [h₁.apply w, h₂.apply w]
  congr 1
  funext p
  exact ih p.val p.property

/-- Unique endogenous evaluation $\mathbf{V}(u)$ of `M` at exogenous input `u`, solved by
well-founded recursion along `hwf : WellFounded D.Adj`. -/
@[expose] def eval (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj)
    (u : ∀ v, 𝒰 v) : ∀ v, α v :=
  hwf.fix fun v ih ↦ M.mech v (fun w ↦ ih w.val w.property) (u v)

/-- Unfolding equation for `CausalMechanism.eval`. -/
theorem eval_def (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj) (u : ∀ v, 𝒰 v) :
    M.eval hwf u = hwf.fix fun v ih ↦ M.mech v (fun w ↦ ih w.val w.property) (u v) := by rfl

/-- Recursive structural equation satisfied by `M.eval hwf u v`. -/
theorem eval_eq (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj)
    (u : ∀ v, 𝒰 v) (v : V) :
    M.eval hwf u v = M.mech v (fun w ↦ M.eval hwf u w.val) (u v) :=
  WellFounded.fix_eq hwf (fun w ih ↦ M.mech w (fun p ↦ ih p.val p.property) (u w)) v

/-- `M.eval hwf u` solves the structural equations of `M` at exogenous noise `u`. -/
theorem isSolution_eval (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj) (u : ∀ v, 𝒰 v) :
    M.IsSolution u (M.eval hwf u) :=
  M.eval_eq hwf u

/-- Any structural solution `x` of `M` along `hwf` equals `M.eval hwf u`. -/
theorem eq_eval_of_isSolution {M : CausalMechanism D α 𝒰} (hwf : WellFounded D.Adj)
    {u : ∀ v, 𝒰 v} {x : ∀ v, α v} (hx : M.IsSolution u x) :
    x = M.eval hwf u :=
  hx.eq_of_isSolution hwf (M.isSolution_eval hwf u)

/-- A configuration `x` is a structural solution of `M` at `u` iff `x = M.eval hwf u`. -/
theorem isSolution_iff_eq_eval {M : CausalMechanism D α 𝒰} (hwf : WellFounded D.Adj)
    {u : ∀ v, 𝒰 v} {x : ∀ v, α v} :
    M.IsSolution u x ↔ x = M.eval hwf u :=
  ⟨eq_eval_of_isSolution hwf, fun h ↦ h ▸ M.isSolution_eval hwf u⟩

/-- At a source vertex `v`, `M.eval hwf u v` depends solely on `u v`. -/
theorem eval_source (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj) (u : ∀ v, 𝒰 v)
    {v : V} (hv : D.IsSource v) :
    M.eval hwf u v = M.mech v (fun w ↦ False.elim (hv w.val w.property)) (u v) := by
  rw [eval_eq]
  congr 1
  funext w
  exact False.elim (hv w.val w.property)

/-- Ancestral locality on any `D`-ancestral set `N`: if `u₁` and `u₂` agree on `N`, then
`M.eval hwf u₁` and `M.eval hwf u₂` agree at every vertex of `N`. -/
theorem eval_eq_of_isAncestralSet (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj)
    {N : Set V} (hN : D.IsAncestralSet N) {u₁ u₂ : ∀ v, 𝒰 v} (hu : ∀ v ∈ N, u₁ v = u₂ v)
    {v : V} (hv : v ∈ N) :
    M.eval hwf u₁ v = M.eval hwf u₂ v := by
  refine hwf.induction (C := fun w ↦ w ∈ N → M.eval hwf u₁ w = M.eval hwf u₂ w) v ?_ hv
  intro w ih hwN
  rw [eval_eq, eval_eq, hu w hwN]
  congr 1
  funext p
  exact ih p.val p.property (hN p.property hwN)

/-- Ancestral locality: `M.eval hwf u v` depends only on `u` restricted to `D.ancestorSet {v}`. -/
theorem eval_eq_of_eqOn_ancestorSet (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj)
    {u u' : ∀ v, 𝒰 v} {v : V} (h : ∀ w ∈ D.ancestorSet {v}, u w = u' w) :
    M.eval hwf u v = M.eval hwf u' v :=
  M.eval_eq_of_isAncestralSet hwf (D.isAncestralSet_ancestorSet {v}) h
    (D.subset_ancestorSet {v} rfl)

end Solutions

section Intervention

variable {V : Type*} {D : Digraph V} {α : V → Type*} {𝒰 : V → Type*}

/-- Surgical intervention submodel $\mathcal{M}_{S := \mathrm{val}}$ on `D.deleteInEdges S`,
replacing mechanisms on `S` by constant values `val` and retaining `M.mech` outside `S`. -/
@[expose] noncomputable def intervene (M : CausalMechanism D α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.val) : CausalMechanism (D.deleteInEdges S) α 𝒰 where
  mech v p u_v := by
    classical
    exact dite (v ∈ S) (fun h ↦ val ⟨v, h⟩)
      fun h ↦ M.mech v (fun w ↦ p ⟨w.val, h, w.property⟩) u_v

/-- At an intervened vertex `v ∈ S`, `(M.intervene S val).mech v` is constant with value
`val ⟨v, hv⟩`. -/
@[simp, grind =]
theorem intervene_mech_of_mem (M : CausalMechanism D α 𝒰) {S : Set V}
    (val : ∀ v : S, α v.val) {v : V} (hv : v ∈ S)
    (p : ∀ w : (D.deleteInEdges S).inNeighborSet v, α w.val) (u_v : 𝒰 v) :
    (M.intervene S val).mech v p u_v = val ⟨v, hv⟩ := by
  classical
  dsimp only [intervene]
  split_ifs
  rfl

/-- At an un-intervened vertex `v ∉ S`, `(M.intervene S val).mech v` delegates to `M.mech v`. -/
@[simp, grind =]
theorem intervene_mech_of_notMem (M : CausalMechanism D α 𝒰) {S : Set V}
    (val : ∀ v : S, α v.val) {v : V} (hv : v ∉ S)
    (p : ∀ w : (D.deleteInEdges S).inNeighborSet v, α w.val) (u_v : 𝒰 v) :
    (M.intervene S val).mech v p u_v = M.mech v (fun w ↦ p ⟨w.val, hv, w.property⟩) u_v := by
  classical
  dsimp only [intervene]
  split_ifs
  rfl

/-- At an intervened vertex `v ∈ S`, `(M.intervene S val).eval` evaluates to `val ⟨v, hv⟩`. -/
@[simp, grind =]
theorem eval_intervene_of_mem (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj)
    {S : Set V} (val : ∀ v : S, α v.val) (u : ∀ v, 𝒰 v) {v : V} (hv : v ∈ S) :
    (M.intervene S val).eval (wellFounded_deleteInEdges hwf S) u v = val ⟨v, hv⟩ := by
  rw [eval_eq, intervene_mech_of_mem M val hv]

/-- At an un-intervened vertex `v ∉ S`, `(M.intervene S val).eval` satisfies the original
structural equation `M.mech v` evaluated on the intervened parent states. -/
theorem eval_intervene_of_notMem (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj)
    {S : Set V} (val : ∀ v : S, α v.val) (u : ∀ v, 𝒰 v) {v : V} (hv : v ∉ S) :
    (M.intervene S val).eval (wellFounded_deleteInEdges hwf S) u v =
      M.mech v (fun w ↦ (M.intervene S val).eval (wellFounded_deleteInEdges hwf S) u w.val)
        (u v) := by
  rw [eval_eq, intervene_mech_of_notMem M val hv]

/-- Intervening on the empty vertex set `∅` leaves evaluation unchanged. -/
@[simp]
theorem eval_intervene_empty (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj)
    (val : ∀ v : (∅ : Set V), α v.val) (u : ∀ v, 𝒰 v) :
    (M.intervene ∅ val).eval (wellFounded_deleteInEdges hwf ∅) u = M.eval hwf u := by
  symm
  refine (M.intervene ∅ val).eq_eval_of_isSolution (wellFounded_deleteInEdges hwf ∅) fun v ↦ ?_
  rw [intervene_mech_of_notMem M val (Set.notMem_empty v), ← eval_eq]

/-- **Consistency (Pearl's Axiom 1)** for `CausalMechanism`: if `M.eval hwf u` agrees with
`val` on `S`, then intervening on `S := val` leaves every variable unchanged. -/
theorem eval_intervene_eq_eval_of_eq (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj)
    (S : Set V) (val : ∀ v : S, α v.val) (u : ∀ v, 𝒰 v)
    (h : ∀ v : S, M.eval hwf u v.val = val v) :
    (M.intervene S val).eval (wellFounded_deleteInEdges hwf S) u = M.eval hwf u := by
  symm
  refine (M.intervene S val).eq_eval_of_isSolution (wellFounded_deleteInEdges hwf S) fun v ↦ ?_
  by_cases hv : v ∈ S
  · rw [intervene_mech_of_mem M val hv, h ⟨v, hv⟩]
  · rw [intervene_mech_of_notMem M val hv, ← eval_eq]

/-- Observational consistency: intervening on `S` with the realized observational values
`fun s : S ↦ M.eval hwf u s.1` reproduces `M.eval hwf u`. -/
theorem eval_intervene_self (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj)
    (S : Set V) (u : ∀ v, 𝒰 v) :
    (M.intervene S (fun s ↦ M.eval hwf u s.val)).eval (wellFounded_deleteInEdges hwf S) u =
      M.eval hwf u :=
  M.eval_intervene_eq_eval_of_eq hwf S _ u fun _ ↦ rfl

/-- Non-descendant invariance via ancestral hulls: intervening on `S` leaves every variable `v`
whose ancestral hull `D.ancestorSet {v}` is disjoint from `S` invariant. -/
theorem eval_intervene_eq_eval_of_disjoint_ancestorSet (M : CausalMechanism D α 𝒰)
    (hwf : WellFounded D.Adj) (S : Set V) (val : ∀ v : S, α v.val) (u : ∀ v, 𝒰 v) {v : V}
    (hdisj : Disjoint S (D.ancestorSet {v})) :
    (M.intervene S val).eval (wellFounded_deleteInEdges hwf S) u v = M.eval hwf u v := by
  refine hwf.induction (C := fun w ↦ Disjoint S (D.ancestorSet {w}) →
    (M.intervene S val).eval (wellFounded_deleteInEdges hwf S) u w = M.eval hwf u w) v ?_ hdisj
  intro w ih hwdisj
  have hw : w ∉ S := Set.disjoint_right.mp hwdisj (D.subset_ancestorSet {w} rfl)
  rw [eval_intervene_of_notMem M hwf val u hw, M.eval_eq hwf u w]
  congr 1
  funext p
  refine ih p.val p.property (hwdisj.mono_right fun z hz ↦ ?_)
  rcases D.mem_ancestorSet_iff.mp hz with ⟨t, ht, hzt⟩
  rw [Set.mem_singleton_iff] at ht
  subst ht
  exact D.mem_ancestorSet_iff.mpr ⟨w, rfl, hzt.tail p.property⟩

/-- General incremental non-descendant invariance relative to `D.deleteInEdges R`: if `R ⊆ T`,
`z'` agrees with `z` on `R`, and `v ∉ (D.deleteInEdges R).descendantSet (T \ R)`, then the
intervened evaluation under `(T, z')` equals that under `(R, z)` at `v`. -/
theorem eval_intervene_subset_eq_of_notMem_descendantSet (M : CausalMechanism D α 𝒰)
    (hwf : WellFounded D.Adj) {R T : Set V} (hRT : R ⊆ T) (z : ∀ r : R, α r.val)
    (z' : ∀ t : T, α t.val) (hz : ∀ r : R, z' ⟨r.val, hRT r.property⟩ = z r) (u : ∀ v, 𝒰 v) {v : V}
    (hv : v ∉ (D.deleteInEdges R).descendantSet (T \ R)) :
    (M.intervene T z').eval (wellFounded_deleteInEdges hwf T) u v =
      (M.intervene R z).eval (wellFounded_deleteInEdges hwf R) u v := by
  refine hwf.induction (C := fun w ↦ w ∉ (D.deleteInEdges R).descendantSet (T \ R) →
    (M.intervene T z').eval (wellFounded_deleteInEdges hwf T) u w =
      (M.intervene R z).eval (wellFounded_deleteInEdges hwf R) u w) v ?_ hv
  intro w ih hw
  have hwTR : w ∉ T \ R := fun h ↦ hw ((D.deleteInEdges R).subset_descendantSet (T \ R) h)
  by_cases hwR : w ∈ R
  · rw [eval_intervene_of_mem M hwf z' u (hRT hwR),
      eval_intervene_of_mem M hwf z u hwR, hz ⟨w, hwR⟩]
  · have hwT : w ∉ T := fun h ↦ hwTR ⟨h, hwR⟩
    rw [eval_intervene_of_notMem M hwf z' u hwT,
      eval_intervene_of_notMem M hwf z u hwR]
    congr 1
    funext p
    exact ih p.val p.property fun ⟨s, hs, hsp⟩ ↦ hw ⟨s, hs, hsp.tail ⟨hwR, p.property⟩⟩

/-- Incremental consistency: extending an intervention `(R, z)` at `r ∉ R` by the realized value
`((M.intervene R z).eval _ u r)` leaves the intervened solution unchanged everywhere. -/
theorem eval_intervene_insert_self_eq (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj)
    {R : Set V} {r : V} (hr : r ∉ R) (z : ∀ s : R, α s.val)
    (z' : ∀ s : (insert r R : Set V), α s.val) (u : ∀ v, 𝒰 v)
    (hz'_r : z' ⟨r, Set.mem_insert r R⟩ =
      (M.intervene R z).eval (wellFounded_deleteInEdges hwf R) u r)
    (hz'_R : ∀ s : R, z' ⟨s.val, Set.mem_insert_of_mem r s.property⟩ = z s) :
    (M.intervene (insert r R) z').eval (wellFounded_deleteInEdges hwf (insert r R)) u =
      (M.intervene R z).eval (wellFounded_deleteInEdges hwf R) u := by
  symm
  refine (M.intervene (insert r R) z').eq_eval_of_isSolution
    (wellFounded_deleteInEdges hwf (insert r R)) fun v ↦ ?_
  by_cases hvr : v = r
  · subst hvr
    rw [intervene_mech_of_mem _ _ (Set.mem_insert v R), hz'_r]
  · by_cases hvR : v ∈ R
    · rw [intervene_mech_of_mem _ _ (Set.mem_insert_of_mem r hvR),
        hz'_R ⟨v, hvR⟩, eval_intervene_of_mem M hwf z u hvR]
    · have hv_ins : v ∉ insert r R := by simp [hvr, hvR]
      rw [intervene_mech_of_notMem _ _ hv_ins, eval_intervene_of_notMem M hwf z u hvR]

/-- Sequential intervention composition: intervening on `R` with `z` and then on `T` with `w`
produces the same evaluation as intervening on `R ∪ T` with any assignment `zw` agreeing with
`w` on `T` and with `z` on `R \ T`. -/
theorem eval_intervene_intervene_eq (M : CausalMechanism D α 𝒰) (hwf : WellFounded D.Adj)
    {R T : Set V} (z : ∀ r : R, α r.val) (w : ∀ t : T, α t.val)
    (zw : ∀ s : (R ∪ T : Set V), α s.val)
    (hT : ∀ t : T, zw ⟨t.val, Set.mem_union_right R t.property⟩ = w t)
    (hR : ∀ r : R, r.val ∉ T → zw ⟨r.val, Set.mem_union_left T r.property⟩ = z r) (u : ∀ v, 𝒰 v) :
    ((M.intervene R z).intervene T w).eval
        (wellFounded_deleteInEdges (wellFounded_deleteInEdges hwf R) T) u =
      (M.intervene (R ∪ T) zw).eval (wellFounded_deleteInEdges hwf (R ∪ T)) u := by
  symm
  refine ((M.intervene R z).intervene T w).eq_eval_of_isSolution
    (wellFounded_deleteInEdges (wellFounded_deleteInEdges hwf R) T) fun v ↦ ?_
  by_cases hvT : v ∈ T
  · rw [intervene_mech_of_mem _ _ hvT,
      eval_intervene_of_mem M hwf zw u (Set.mem_union_right R hvT), hT ⟨v, hvT⟩]
  · rw [intervene_mech_of_notMem _ _ hvT]
    by_cases hvR : v ∈ R
    · rw [intervene_mech_of_mem _ _ hvR,
        eval_intervene_of_mem M hwf zw u (Set.mem_union_left T hvR), hR ⟨v, hvR⟩ hvT]
    · have hvRT : v ∉ R ∪ T := by simp [hvR, hvT]
      rw [intervene_mech_of_notMem _ _ hvR, eval_intervene_of_notMem M hwf zw u hvRT]

end Intervention

/-! ### 2. Optional measurability layer on `CausalMechanism` -/

section Measurable

variable {V : Type*} {D : Digraph V} {α : V → Type*} {𝒰 : V → Type*}
  [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSpace (𝒰 v)]

/-- Optional measurability predicate on a `CausalMechanism`: every uncurried structural
equation `Function.uncurry (M.mech v)` is jointly measurable. -/
@[expose] def IsMeasurable (M : CausalMechanism D α 𝒰) : Prop :=
  ∀ v : V, Measurable (Function.uncurry (M.mech v))

/-- Definitional equation for `CausalMechanism.IsMeasurable`. -/
lemma isMeasurable_def (M : CausalMechanism D α 𝒰) :
    M.IsMeasurable = ∀ v : V, Measurable (Function.uncurry (M.mech v)) := by rfl

/-- Characterization of `CausalMechanism.IsMeasurable`. -/
theorem isMeasurable_iff {M : CausalMechanism D α 𝒰} :
    M.IsMeasurable ↔ ∀ v : V, Measurable (Function.uncurry (M.mech v)) := by
  rw [isMeasurable_def]

/-- Composing `M.mech v` with measurable parent and noise maps yields a measurable map. -/
theorem IsMeasurable.measurable_mech_comp {M : CausalMechanism D α 𝒰} (hM : M.IsMeasurable)
    (v : V) {Ω : Type*} [MeasurableSpace Ω]
    {pa : Ω → ∀ w : D.inNeighborSet v, α w.val} {ε : Ω → 𝒰 v}
    (hpa : Measurable pa) (hε : Measurable ε) :
    Measurable (fun ω ↦ M.mech v (pa ω) (ε ω)) :=
  (hM v).comp (hpa.prodMk hε)

/-- Surgical interventions preserve `CausalMechanism.IsMeasurable`. -/
theorem IsMeasurable.intervene {M : CausalMechanism D α 𝒰} (hM : M.IsMeasurable)
    (S : Set V) (val : ∀ v : S, α v.val) :
    (M.intervene S val).IsMeasurable := by
  intro v
  classical
  dsimp only [CausalMechanism.intervene]
  split_ifs with hv
  · exact measurable_const
  · refine (hM v).comp (Measurable.prodMk ?_ measurable_snd)
    refine measurable_pi_iff.mpr fun w ↦ ?_
    exact (measurable_pi_apply (⟨w.val, ⟨hv, w.property⟩⟩ :
        (D.deleteInEdges S).inNeighborSet v)).comp
      measurable_fst

/-- The solution map `M.eval hwf : (∀ v, 𝒰 v) → (∀ v, α v)` of a measurable causal mechanism
is measurable with respect to the product $\sigma$-algebras. -/
theorem IsMeasurable.measurable_eval {M : CausalMechanism D α 𝒰} (hM : M.IsMeasurable)
    (hwf : WellFounded D.Adj) :
    Measurable (M.eval hwf) := by
  rw [measurable_pi_iff]
  intro v
  refine hwf.induction (C := fun w ↦ Measurable (fun u ↦ M.eval hwf u w)) v fun w ih ↦ ?_
  have h_eq : (fun u ↦ M.eval hwf u w) =
      fun u ↦ M.mech w (fun p ↦ M.eval hwf u p.val) (u w) :=
    funext fun u ↦ M.eval_eq hwf u w
  rw [h_eq]
  exact hM.measurable_mech_comp w (measurable_pi_iff.mpr fun p ↦ ih p.val p.property)
    (measurable_pi_apply w)

/-- Composing `M.eval hwf` with coordinatewise measurable exogenous noise variables
`U v : Ω → 𝒰 v` produces a measurable joint state vector `Ω → ∀ v, α v`. -/
theorem IsMeasurable.measurable_eval_comp {M : CausalMechanism D α 𝒰} (hM : M.IsMeasurable)
    (hwf : WellFounded D.Adj) {Ω : Type*} [MeasurableSpace Ω] {U : ∀ v, Ω → 𝒰 v}
    (hU : ∀ v, Measurable (U v)) :
    Measurable (fun ω ↦ M.eval hwf (fun v ↦ U v ω)) :=
  (hM.measurable_eval hwf).comp (measurable_pi_iff.mpr hU)

/-- Joint measurability of intervened evaluation `(val, u) ↦ (M.intervene S val).eval _ u` on
`(∀ s : S, α s.1) × (∀ v, 𝒰 v)`. -/
theorem IsMeasurable.measurable_eval_intervene {M : CausalMechanism D α 𝒰}
    (hM : M.IsMeasurable) (hwf : WellFounded D.Adj) (S : Set V) :
    Measurable (fun p : (∀ s : S, α s.val) × (∀ v, 𝒰 v) ↦
      (M.intervene S p.1).eval (wellFounded_deleteInEdges hwf S) p.2) := by
  rw [measurable_pi_iff]
  intro v
  refine hwf.induction
    (C := fun w ↦ Measurable (fun p : (∀ s : S, α s.val) × (∀ v, 𝒰 v) ↦
      (M.intervene S p.1).eval (wellFounded_deleteInEdges hwf S) p.2 w)) v fun w ih ↦ ?_
  by_cases hw : w ∈ S
  · have h_eq : (fun p : (∀ s : S, α s.val) × (∀ v, 𝒰 v) ↦
        (M.intervene S p.1).eval (wellFounded_deleteInEdges hwf S) p.2 w) =
        fun p ↦ p.1 ⟨w, hw⟩ :=
      funext fun p ↦ M.eval_intervene_of_mem hwf p.1 p.2 hw
    rw [h_eq]
    exact (measurable_pi_apply (⟨w, hw⟩ : S)).comp measurable_fst
  · have h_eq : (fun p : (∀ s : S, α s.val) × (∀ v, 𝒰 v) ↦
        (M.intervene S p.1).eval (wellFounded_deleteInEdges hwf S) p.2 w) =
        fun p ↦ M.mech w
          (fun u ↦ (M.intervene S p.1).eval (wellFounded_deleteInEdges hwf S) p.2 u.val)
          (p.2 w) :=
      funext fun p ↦ M.eval_intervene_of_notMem hwf p.1 p.2 hw
    rw [h_eq]
    exact hM.measurable_mech_comp w (measurable_pi_iff.mpr fun u ↦ ih u.val u.property)
      ((measurable_pi_apply w).comp measurable_snd)

end Measurable

end CausalMechanism

/-! ### 3. Bundled acyclic `StructuralSCM` compatibility layer -/

/-- A Structural Causal Model (SCM) $\langle \mathbf{U}, \mathbf{V}, \mathcal{F}, \mathbb{P}
\rangle$ specified by its endogenous causal digraph `graph`, directed acyclicity `acyclic`, and
structural mechanisms `mech` assigning each node `v : V` a value in `α v` from its parents and
exogenous noise `𝒰 v`. -/
structure StructuralSCM {V : Type*} (α : V → Type*) (𝒰 : V → Type*) where
  /-- The causal directed graph on the endogenous vertex set `V`. -/
  graph : Digraph V
  /-- Acyclicity of the causal graph `graph`. -/
  acyclic : graph.IsAcyclic
  /-- Structural equations $f_v(\mathrm{pa}_v, u_v)$ determining each endogenous variable. -/
  mech : ∀ v : V, (∀ w : graph.inNeighborSet v, α w.val) → 𝒰 v → α v

namespace StructuralSCM

section Core

variable {V : Type*} {α : V → Type*} {𝒰 : V → Type*}

/-- Canonical view of a `StructuralSCM` as a `CausalMechanism` over `M.graph`. -/
@[expose] def toCausalMechanism (M : StructuralSCM α 𝒰) : CausalMechanism M.graph α 𝒰 :=
  ⟨M.mech⟩

/-- Unique endogenous evaluation $\mathbf{V}(u)$ satisfying `M.mech` for exogenous input `u`. -/
noncomputable def eval [Finite V] (M : StructuralSCM α 𝒰) (u : ∀ v, 𝒰 v) : ∀ v, α v :=
  M.toCausalMechanism.eval (wellFounded_adj_of_isAcyclic M.acyclic) u

/-- Recursive structural equation satisfied by `M.eval u v`. -/
theorem eval_eq [Finite V] (M : StructuralSCM α 𝒰) (u : ∀ v, 𝒰 v) (v : V) :
    M.eval u v = M.mech v (fun w ↦ M.eval u w.val) (u v) :=
  M.toCausalMechanism.eval_eq (wellFounded_adj_of_isAcyclic M.acyclic) u v

/-- At a source vertex `v`, `M.eval u v` depends solely on `u v`. -/
theorem eval_source [Finite V] (M : StructuralSCM α 𝒰) (u : ∀ v, 𝒰 v) {v : V}
    (hv : M.graph.IsSource v) :
    M.eval u v = M.mech v (fun w ↦ False.elim (hv w.val w.property)) (u v) :=
  M.toCausalMechanism.eval_source (wellFounded_adj_of_isAcyclic M.acyclic) u hv

/-- Ancestral locality: `M.eval u v` depends only on `u` restricted to `M.graph.ancestorSet {v}`.
-/
theorem eval_eq_of_eqOn_ancestorSet [Finite V] (M : StructuralSCM α 𝒰) {u u' : ∀ v, 𝒰 v}
    {v : V} (h : ∀ w ∈ M.graph.ancestorSet {v}, u w = u' w) :
    M.eval u v = M.eval u' v :=
  M.toCausalMechanism.eval_eq_of_eqOn_ancestorSet (wellFounded_adj_of_isAcyclic M.acyclic) h

/-- Surgical submodel $\mathcal{M}_{S := \mathrm{val}}$ replacing mechanisms on `S` by constants
and deleting all incoming edges to `S`. -/
@[expose] noncomputable def intervene (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.val) : StructuralSCM α 𝒰 where
  graph := M.graph.deleteInEdges S
  acyclic := M.acyclic.deleteInEdges S
  mech := (M.toCausalMechanism.intervene S val).mech

/-- The causal graph of `M.intervene S val` is `M.graph.deleteInEdges S`. -/
@[simp, grind =] theorem intervene_graph (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.val) :
    (M.intervene S val).graph = M.graph.deleteInEdges S := rfl

/-- Single-variable surgical submodel $\mathcal{M}_{x := a}$ for `do(x = a)`. -/
@[expose] noncomputable def doVertex (M : StructuralSCM α 𝒰) (x : V) (a : α x) :
    StructuralSCM α 𝒰 :=
  M.intervene {x} (fun w ↦ Eq.ndrec a w.property.symm)

/-- The causal graph of `M.doVertex x a` is `M.graph.deleteInEdges {x}`. -/
@[simp, grind =] theorem doVertex_graph (M : StructuralSCM α 𝒰) (x : V) (a : α x) :
    (M.doVertex x a).graph = M.graph.deleteInEdges {x} := rfl

/-- Potential response $\mathbf{V}_{S := \mathrm{val}}(u)$ evaluated in `M.intervene S val`. -/
@[expose] noncomputable def potentialResponse [Finite V] (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.val) (u : ∀ v, 𝒰 v) : ∀ v, α v :=
  (M.intervene S val).eval u

/-- Definitional equation for `StructuralSCM.potentialResponse`. -/
theorem potentialResponse_def [Finite V] (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.val) :
    M.potentialResponse S val = fun u ↦ (M.intervene S val).eval u := rfl

/-- Pointwise evaluation of `StructuralSCM.potentialResponse`. -/
@[grind =] theorem potentialResponse_apply [Finite V] (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.val) (u : ∀ v, 𝒰 v) (v : V) :
    M.potentialResponse S val u v = (M.intervene S val).eval u v := rfl

/-- Single-variable potential response $V_{x := a}(u)$ evaluated in `M.doVertex x a`. -/
@[expose] noncomputable def doVertexResponse [Finite V] (M : StructuralSCM α 𝒰) (x : V) (a : α x)
    (u : ∀ v, 𝒰 v) : ∀ v, α v :=
  (M.doVertex x a).eval u

/-- Definitional equation for `StructuralSCM.doVertexResponse`. -/
theorem doVertexResponse_def [Finite V] (M : StructuralSCM α 𝒰) (x : V) (a : α x) :
    M.doVertexResponse x a = fun u ↦ (M.doVertex x a).eval u := rfl

/-- Pointwise evaluation of `StructuralSCM.doVertexResponse`. -/
@[grind =] theorem doVertexResponse_apply [Finite V] (M : StructuralSCM α 𝒰) (x : V)
    (a : α x) (u : ∀ v, 𝒰 v) (v : V) :
    M.doVertexResponse x a u v = (M.doVertex x a).eval u v := rfl

/-- Bridge expressing `M.doVertexResponse` as a singleton `M.potentialResponse`. -/
theorem doVertexResponse_eq_potentialResponse [Finite V] (M : StructuralSCM α 𝒰) (x : V)
    (a : α x) (u : ∀ v, 𝒰 v) (v : V) :
    M.doVertexResponse x a u v =
      M.potentialResponse {x} (fun w ↦ Eq.ndrec a w.property.symm) u v := rfl

/-- Effectiveness of set interventions: intervened variables attain their assigned values. -/
@[simp] theorem potentialResponse_mem [Finite V] (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.val) (u : ∀ v, 𝒰 v) {v : V} (hv : v ∈ S) :
    M.potentialResponse S val u v = val ⟨v, hv⟩ :=
  M.toCausalMechanism.eval_intervene_of_mem
    (wellFounded_adj_of_isAcyclic M.acyclic) val u hv

/-- Effectiveness of single-variable interventions: `M.doVertexResponse x a u x = a`. -/
@[simp] theorem doVertexResponse_self [Finite V] (M : StructuralSCM α 𝒰) (x : V) (a : α x)
    (u : ∀ v, 𝒰 v) :
    M.doVertexResponse x a u x = a := by
  rw [doVertexResponse_eq_potentialResponse,
    potentialResponse_mem M {x} _ u (Set.mem_singleton x)]

/-- **Consistency (Pearl's Axiom 1, Composition)** for subset interventions: if `M.eval u`
already agrees with `val` on `S`, then intervening on `S := val` leaves every variable unchanged.
-/
theorem potentialResponse_eq_eval_of_eq [Finite V] (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.val) (u : ∀ v, 𝒰 v) (h : ∀ v : S, M.eval u v.val = val v) (v : V) :
    M.potentialResponse S val u v = M.eval u v :=
  congrFun (M.toCausalMechanism.eval_intervene_eq_eval_of_eq
    (wellFounded_adj_of_isAcyclic M.acyclic) S val u h) v

/-- **Consistency** for single-variable interventions: if `M.eval u x = a`, then
`M.doVertexResponse x a u v = M.eval u v` for every `v : V`. -/
theorem doVertexResponse_eq_eval_of_eq [Finite V] (M : StructuralSCM α 𝒰) (x : V) (a : α x)
    (u : ∀ v, 𝒰 v) (h : M.eval u x = a) (v : V) :
    M.doVertexResponse x a u v = M.eval u v := by
  refine M.potentialResponse_eq_eval_of_eq {x} (fun w ↦ Eq.ndrec a w.property.symm) u ?_ v
  rintro ⟨w, hw⟩
  rw [Set.mem_singleton_iff] at hw
  subst hw
  exact h

/-- Compatibility of Pearl's SCM intervention semantics with Neyman–Rubin `realizedOutcome` for
binary treatments encoded by `e : α x ≃ Bool`. -/
theorem eval_eq_realizedOutcome [Finite V] (M : StructuralSCM α 𝒰) (x : V) (e : α x ≃ Bool)
    (u : ∀ v, 𝒰 v) (v : V) :
    M.eval u v = realizedOutcome (fun u' ↦ e (M.eval u' x))
      (fun b u' ↦ M.doVertexResponse x (e.symm b) u' v) u := by
  rw [realizedOutcome_apply, e.symm_apply_apply]
  exact (M.doVertexResponse_eq_eval_of_eq x (M.eval u x) u rfl v).symm

/-- Non-descendant invariance: intervening on `S` leaves every variable `v` whose ancestral hull is
disjoint from `S` invariant. -/
theorem potentialResponse_eq_eval_of_disjoint_ancestorSet [Finite V] (M : StructuralSCM α 𝒰)
    (S : Set V) (val : ∀ v : S, α v.val) (u : ∀ v, 𝒰 v) {v : V}
    (hdisj : Disjoint S (M.graph.ancestorSet {v})) :
    M.potentialResponse S val u v = M.eval u v :=
  M.toCausalMechanism.eval_intervene_eq_eval_of_disjoint_ancestorSet
    (wellFounded_adj_of_isAcyclic M.acyclic) S val u hdisj

/-- Non-descendant invariance for single-variable interventions. -/
theorem doVertexResponse_eq_eval_of_notMem_ancestorSet [Finite V] (M : StructuralSCM α 𝒰)
    (x : V) (a : α x) (u : ∀ v, 𝒰 v) {v : V} (hx : x ∉ M.graph.ancestorSet {v}) :
    M.doVertexResponse x a u v = M.eval u v :=
  M.potentialResponse_eq_eval_of_disjoint_ancestorSet {x} (fun w ↦ Eq.ndrec a w.property.symm) u
    (Set.disjoint_singleton_left.mpr hx)

end Core

section Stochastic

private lemma potentialResponse_eq_of_eqOn_compl {V : Type*} {α : V → Type*} {𝒰 : V → Type*}
    [Finite V] (M : StructuralSCM α 𝒰) (S : Set V) (val : ∀ v : S, α v.val)
    {u u' : ∀ v, 𝒰 v} (h : ∀ w : (Sᶜ : Set V), u w.val = u' w.val) (v : V) :
    M.potentialResponse S val u v = M.potentialResponse S val u' v := by
  induction v using (wellFounded_adj_of_isAcyclic (M.intervene S val).acyclic).induction with
  | h v ih =>
    by_cases hv : v ∈ S
    · rw [potentialResponse_mem M S val u hv, potentialResponse_mem M S val u' hv]
    · rw [potentialResponse_apply, eval_eq]
      dsimp only [StructuralSCM.intervene]
      rw [CausalMechanism.intervene_mech_of_notMem M.toCausalMechanism val hv,
        potentialResponse_apply, eval_eq]
      dsimp only [StructuralSCM.intervene]
      rw [CausalMechanism.intervene_mech_of_notMem M.toCausalMechanism val hv, h ⟨v, hv⟩]
      congr 1
      funext w
      exact ih w.val ⟨hv, w.property⟩

private noncomputable def patchExogenous {V : Type*} {𝒰 : V → Type*} (S : Set V)
    (u₀ : ∀ v, 𝒰 v) (uCompl : ∀ w : (Sᶜ : Set V), 𝒰 w.val) (v : V) : 𝒰 v := by
  classical
  exact dite (v ∈ S) (fun _ ↦ u₀ v) (fun hv ↦ uCompl ⟨v, hv⟩)

private lemma patchExogenous_eqOn_compl {V : Type*} {𝒰 : V → Type*} (S : Set V)
    (u₀ u : ∀ v, 𝒰 v) (w : (Sᶜ : Set V)) :
    patchExogenous S u₀ (fun z : (Sᶜ : Set V) ↦ u z.val) w.val = u w.val := by
  classical
  dsimp only [patchExogenous]
  split_ifs with h
  · exact (w.property h).elim
  · rfl

private noncomputable def extendAncestral {V : Type*} {𝒰 : V → Type*} (A : Set V)
    (u₀ : ∀ v, 𝒰 v) (uA : ∀ w : A, 𝒰 w.val) (v : V) : 𝒰 v := by
  classical
  exact dite (v ∈ A) (fun hv ↦ uA ⟨v, hv⟩) (fun _ ↦ u₀ v)

private lemma extendAncestral_eqOn {V : Type*} {𝒰 : V → Type*} (A : Set V)
    (u₀ u : ∀ v, 𝒰 v) (w : A) :
    extendAncestral A u₀ (fun z : A ↦ u z.val) w.val = u w.val := by
  classical
  dsimp only [extendAncestral]
  split_ifs with h
  · rfl
  · exact (h w.property).elim

private lemma isAncestralSet_singleton_of_isSource {V : Type*} {D : Digraph V} {x : V}
    (hx : D.IsSource x) : D.IsAncestralSet {x} := by
  intro u v huv hv
  rw [Set.mem_singleton_iff] at hv
  subst hv
  exact False.elim (hx u huv)

/-- **Causal exogeneity of counterfactuals relative to an ancestral intervention set**: if
`A : Set V` is `M.graph`-ancestral, exogenous random variables `U : ∀ v, Ω → 𝒰 v` are mutually
independent (`iIndepFun U P`), and structural mechanisms are measurable, then the realized
ancestral block `ω ↦ (M.eval (fun v ↦ U v ω) a.1)_{a ∈ A}` is jointly independent of the family
of intervened potential responses `ω ↦ (M.potentialResponse A (vals i) (fun v ↦ U v ω))_i`. -/
theorem indepFun_ancestral_potentialResponse {V Ω ι : Type*} [Finite V]
    {α : V → Type*} {𝒰 : V → Type*} [MeasurableSpace Ω] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSpace (𝒰 v)] (M : StructuralSCM α 𝒰) (A : Set V)
    (hA : M.graph.IsAncestralSet A) (vals : ι → ∀ a : A, α a.val)
    (P : Measure Ω) (U : ∀ v, Ω → 𝒰 v) (hU_meas : ∀ v, Measurable (U v))
    (hU_indep : iIndepFun U P)
    (hmech_meas : ∀ v : V, Measurable
      (fun p : (∀ w : M.graph.inNeighborSet v, α w.val) × 𝒰 v ↦ M.mech v p.1 p.2))
    (u₀ : ∀ v, 𝒰 v) :
    let _ : MeasurableSpace (∀ a : A, α a.val) := MeasurableSpace.pi
    let _ : MeasurableSpace (ι → ∀ v, α v) := MeasurableSpace.pi
    IndepFun (fun ω (a : A) ↦ M.eval (fun v ↦ U v ω) a.val)
      (fun ω i v ↦ M.potentialResponse A (vals i) (fun w ↦ U w ω) v) P := by
  have hindep := hU_indep.indepFun_set A Aᶜ disjoint_compl_right hU_meas
  have hM_meas : M.toCausalMechanism.IsMeasurable := hmech_meas
  let φ : (∀ a : A, 𝒰 a.val) → (∀ a : A, α a.val) :=
    fun uA a ↦ M.eval (extendAncestral A u₀ uA) a.val
  let ψ : (∀ w : (Aᶜ : Set V), 𝒰 w.val) → (ι → ∀ v, α v) :=
    fun uC i v ↦ M.potentialResponse A (vals i) (patchExogenous A u₀ uC) v
  have hφ_meas : Measurable φ := by
    refine measurable_pi_iff.mpr fun a ↦ ?_
    have hex_meas : ∀ v, Measurable (fun uA : ∀ w : A, 𝒰 w.val ↦ extendAncestral A u₀ uA v) := by
      intro v
      classical
      by_cases hv : v ∈ A
      · have heq : (fun uA : ∀ w : A, 𝒰 w.val ↦ extendAncestral A u₀ uA v) =
            fun uA ↦ uA ⟨v, hv⟩ := by
          funext uA
          dsimp only [extendAncestral]
          split_ifs
          rfl
        rw [heq]
        exact measurable_pi_apply (⟨v, hv⟩ : A)
      · have heq : (fun uA : ∀ w : A, 𝒰 w.val ↦ extendAncestral A u₀ uA v) = fun _ ↦ u₀ v := by
          funext uA
          dsimp only [extendAncestral]
          split_ifs
          rfl
        rw [heq]
        exact measurable_const
    exact (measurable_pi_apply a.val).comp
      (hM_meas.measurable_eval_comp (wellFounded_adj_of_isAcyclic M.acyclic) hex_meas)
  have hψ_meas : Measurable ψ := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun v ↦ ?_
    have hpc_meas : ∀ w, Measurable (fun uC : ∀ z : (Aᶜ : Set V), 𝒰 z.val ↦
        patchExogenous A u₀ uC w) := by
      intro w
      classical
      by_cases hw : w ∈ A
      · have heq : (fun uC : ∀ z : (Aᶜ : Set V), 𝒰 z.val ↦ patchExogenous A u₀ uC w) =
            fun _ ↦ u₀ w := by
          funext uC
          dsimp only [patchExogenous]
          split_ifs
          rfl
        rw [heq]
        exact measurable_const
      · have heq : (fun uC : ∀ z : (Aᶜ : Set V), 𝒰 z.val ↦ patchExogenous A u₀ uC w) =
            fun uC ↦ uC ⟨w, hw⟩ := by
          funext uC
          dsimp only [patchExogenous]
          split_ifs
          rfl
        rw [heq]
        exact measurable_pi_apply (⟨w, hw⟩ : (Aᶜ : Set V))
    exact (measurable_pi_apply v).comp
      ((hM_meas.intervene A (vals i)).measurable_eval_comp
        (wellFounded_adj_of_isAcyclic (M.intervene A (vals i)).acyclic) hpc_meas)
  have hcomp := hindep.comp hφ_meas hψ_meas
  have heqL : (fun ω (a : A) ↦ M.eval (fun v ↦ U v ω) a.val) =
      φ ∘ fun ω (a : A) ↦ U a.val ω := by
    funext ω a
    refine (eval_eq_of_eqOn_ancestorSet (M := M) (v := a.val) fun w hw ↦ ?_)
    have hsub : ∀ z : A, extendAncestral A u₀ (fun z' : A ↦ U z'.val ω) z.val = U z.val ω :=
      extendAncestral_eqOn A u₀ (fun v ↦ U v ω)
    rcases M.graph.mem_ancestorSet_iff.mp hw with ⟨t, ht, hwt⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact (hsub ⟨w, hA.mem_of_reflTransGen hwt a.property⟩).symm
  have heqR : (fun ω i v ↦ M.potentialResponse A (vals i) (fun w ↦ U w ω) v) =
      ψ ∘ fun ω (z : (Aᶜ : Set V)) ↦ U z.val ω := by
    funext ω i v
    exact potentialResponse_eq_of_eqOn_compl M A (vals i) (fun z ↦
      (patchExogenous_eqOn_compl A u₀ (fun w ↦ U w ω) z).symm) v
  rw [heqL, heqR]
  exact hcomp

/-- **Source exogeneity** in an SCM: if `x : V` is a source in `M.graph` and exogenous variables
`U` are mutually independent (`iIndepFun U P`), then the realized treatment `M.eval U x` is
independent of any indexed tuple of intervened counterfactual responses `M.doVertexResponse x
(as i) U (vs i)`. -/
theorem indepFun_source_doVertexResponse {V Ω ι : Type*} [Finite V]
    {α : V → Type*} {𝒰 : V → Type*} [MeasurableSpace Ω] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSpace (𝒰 v)] (M : StructuralSCM α 𝒰) (x : V) (hx : M.graph.IsSource x)
    (as : ι → α x) (vs : ι → V) (P : Measure Ω) (U : ∀ v, Ω → 𝒰 v)
    (hU_meas : ∀ v, Measurable (U v)) (hU_indep : iIndepFun U P)
    (hmech_meas : ∀ v : V, Measurable
      (fun p : (∀ w : M.graph.inNeighborSet v, α w.val) × 𝒰 v ↦ M.mech v p.1 p.2))
    (u₀ : ∀ v, 𝒰 v) :
    let _ : MeasurableSpace (∀ i : ι, α (vs i)) := MeasurableSpace.pi
    IndepFun (fun ω ↦ M.eval (fun v ↦ U v ω) x)
      (fun ω i ↦ M.doVertexResponse x (as i) (fun w ↦ U w ω) (vs i)) P := by
  have hanc := M.indepFun_ancestral_potentialResponse {x}
    (isAncestralSet_singleton_of_isSource hx)
    (fun i (w : ({x} : Set V)) ↦ Eq.ndrec (as i) w.property.symm) P U hU_meas hU_indep hmech_meas u₀
  have hf_meas :
      Measurable (fun f : (∀ a : ({x} : Set V), α a.val) ↦ f ⟨x, Set.mem_singleton x⟩) :=
    measurable_pi_apply (⟨x, Set.mem_singleton x⟩ : ({x} : Set V))
  have hg_meas : Measurable (fun (g : ι → ∀ v, α v) (i : ι) ↦ g i (vs i)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (vs i)).comp (measurable_pi_apply i)
  exact hanc.comp hf_meas hg_meas

end Stochastic

section Witness

private def colliderSCM : StructuralSCM (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 3 ↦ Bool) where
  graph := Digraph.colliderDigraphFinThree
  acyclic := Digraph.isAcyclic_colliderDigraphFinThree
  mech v p u :=
    if h : v = 1 then
      xor (p ⟨0, (Digraph.mem_inNeighborSet_iff.trans
          (Digraph.colliderDigraphFinThree_adj 0 v)).mpr (Or.inl ⟨rfl, h⟩)⟩)
        (xor (p ⟨2, (Digraph.mem_inNeighborSet_iff.trans
          (Digraph.colliderDigraphFinThree_adj 2 v)).mpr (Or.inr ⟨rfl, h⟩)⟩) u)
    else u

private lemma colliderSCM_eval_zero (u : Fin 3 → Bool) :
    colliderSCM.eval u 0 = u 0 := by
  rw [StructuralSCM.eval_eq]; simp [colliderSCM]

private lemma colliderSCM_eval_two (u : Fin 3 → Bool) :
    colliderSCM.eval u 2 = u 2 := by
  rw [StructuralSCM.eval_eq]; simp [colliderSCM]

private lemma colliderSCM_doVertexResponse_one (b : Bool) (u : Fin 3 → Bool) :
    colliderSCM.doVertexResponse 0 b u 1 = xor b (xor (u 2) (u 1)) := by
  have h2 : colliderSCM.doVertexResponse 0 b u 2 = u 2 := by
    refine (StructuralSCM.doVertexResponse_eq_eval_of_notMem_ancestorSet colliderSCM 0 b u
      (v := 2) ?_).trans (colliderSCM_eval_two u)
    intro hmem
    rcases Digraph.colliderDigraphFinThree.mem_ancestorSet_iff.mp hmem with ⟨t, ht, h0t⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    cases h0t with
    | tail _ hadj => simp at hadj
  rw [StructuralSCM.doVertexResponse_apply, StructuralSCM.eval_eq]
  dsimp only [StructuralSCM.doVertex, StructuralSCM.intervene]
  rw [CausalMechanism.intervene_mech_of_notMem colliderSCM.toCausalMechanism _ (by simp)]
  change (if h : (1 : Fin 3) = 1 then
      xor (colliderSCM.doVertexResponse 0 b u 0)
        (xor (colliderSCM.doVertexResponse 0 b u 2) (u 1))
    else u 1) = _
  split_ifs with h1
  · rw [StructuralSCM.doVertexResponse_self, h2]
  · exact (h1 rfl).elim

/-- Non-degenerate three-vertex collider SCM witness on `Digraph.colliderDigraphFinThree`
(`0 → 1 ← 2`) with independent `Bool` noise: `0` and `2` are sources, consistency holds with
`realizedOutcome`, the potential outcome depends nontrivially on both `0` and `2`, and source
exogeneity yields `IndepFun X (fun ω b ↦ Z_b ω)`. -/
theorem exists_nontrivial_colliderSCM :
    ∃ (M : StructuralSCM (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 3 ↦ Bool))
      (P : Measure (Fin 3 → Bool)),
      IsProbabilityMeasure P ∧ M.graph = Digraph.colliderDigraphFinThree ∧
      M.graph.IsSource 0 ∧ M.graph.IsSource 2 ∧ ¬ M.graph.IsSource 1 ∧
      (∀ u, M.eval u 1 = realizedOutcome (fun u' ↦ M.eval u' 0)
        (fun b u' ↦ M.doVertexResponse 0 b u' 1) u) ∧
      (∃ u, M.doVertexResponse 0 false u 1 ≠ M.doVertexResponse 0 true u 1) ∧
      IndepFun (fun u ↦ M.eval u 0)
        (fun u (b : Bool) ↦ M.doVertexResponse 0 b u 1) P := by
  let μ0 : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
    (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have : IsProbabilityMeasure μ0 := ⟨by
    simp only [μ0, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let P : Measure (Fin 3 → Bool) := Measure.pi (fun _ ↦ μ0)
  have hU_indep : iIndepFun (fun i (u : Fin 3 → Bool) ↦ u i) P :=
    iIndepFun_pi (μ := fun _ ↦ μ0) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hind := colliderSCM.indepFun_source_doVertexResponse (0 : Fin 3)
    (fun u hu ↦ by simp [colliderSCM] at hu)
    (fun b : Bool ↦ b) (fun _ : Bool ↦ (1 : Fin 3)) P
    (fun i u ↦ u i) (fun i ↦ measurable_pi_apply i) hU_indep
    (fun v ↦ Measurable.of_discrete) (fun _ ↦ false)
  refine ⟨colliderSCM, P, inferInstance, rfl,
    fun u hu ↦ by simp [colliderSCM] at hu,
    fun u hu ↦ by simp [colliderSCM] at hu,
    fun h1 ↦ by simpa [colliderSCM] using h1 0,
    fun u ↦ colliderSCM.eval_eq_realizedOutcome 0 (Equiv.refl Bool) u 1,
    ⟨fun _ ↦ false, by
      rw [colliderSCM_doVertexResponse_one false, colliderSCM_doVertexResponse_one true]
      decide⟩,
    hind⟩

end Witness

end StructuralSCM

end

end ProbabilityTheory
