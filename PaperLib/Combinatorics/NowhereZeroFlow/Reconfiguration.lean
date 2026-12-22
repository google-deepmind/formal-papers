/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Eulerian
public import PaperLib.Combinatorics.NowhereZeroFlow.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Orientation.Hakimi
import TauCeti.Combinatorics.Graph.Orientation.Walk
import TauCeti.Combinatorics.Network.Decomposition

/-!
# Flow Reconfiguration Graphs, Eulerian Orientations, and Sign-Flow Decomposition

Reconfiguration theory for nowhere-zero group flows and integer $k$-flows on finite multigraphs
(`Graph α β`), including cycle-addition steps, multi-cycle steps, $T$-joinedness, flow
reconfiguration graphs $\mathcal{F}(G, A)$ and $\mathcal{F}(G, k)$, isomorphism invariance,
Eulerian orientations of even multigraphs, edge-disjoint directed-cycle decomposition of balanced
$\{-1, 0, 1\}$-flows, and concrete witnesses on banana multigraphs.

## Main declarations

* `Graph.Orientation.IsFlowStep`, `Graph.Orientation.IsTStep`, `Graph.Orientation.IsTJoined`,
  `Graph.Orientation.IsFlowMultiStep`, `Graph.Orientation.IsFlowMultiStep.isTJoined`: single and
  multi-cycle reconfiguration steps and $T$-joinedness.
* `Graph.Orientation.flowGraph`, `Graph.Orientation.flowGraphIso`,
  `Graph.Orientation.IsFlowConnected`, `Graph.IsFlowConnected`, `Graph.Orientation.IsIntKFlow`,
  `Graph.Orientation.intFlowGraph`, `Graph.Orientation.intFlowGraphIso`,
  `Graph.Orientation.IsKFlowConnected`, `Graph.IsKFlowConnected`: reconfiguration graphs
  $\mathcal{F}(G, A)$ and $\mathcal{F}(G, k)$ and orientation independence.
* `Graph.Iso.mapOrientation`, `Graph.Iso.mapDirectedCycle`, `Graph.Iso.isFlowConnected_iff`,
  `Graph.Iso.isKFlowConnected_iff`: multigraph isomorphism invariance.
* `Graph.Orientation.IsEulerian`, `Graph.Orientation.isEulerian_iff_indegree_eq_outdegree`,
  `Graph.IsEven.exists_eulerian_orientation`,
  `Graph.Orientation.exists_cycle_decomposition_of_isFlow_sign`: Eulerian orientations and
  edge-disjoint cycle decomposition of $\{-1, 0, 1\}$-flows.
* `Graph.isFlowConnected_banana_bool_fin_two_zmod_two`,
  `Graph.not_exists_isNowhereZeroFlow_banana_bool_fin_one_zmod_two`,
  `Graph.not_isFlowConnected_banana_bool_fin_six_zmod_three`,
  `Graph.not_isKFlowConnected_banana_bool_fin_six_three`: positive and negative banana witnesses.

## References

* Lorenzo Giambagli, Lucille Calmon, Riccardo Muolo, Timoteo Carletti, Ginestra Bianconi,
  *Diffusion-driven instability of topological signals coupled by the Dirac operator*,
  arXiv:2207.07787 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Set TauCeti
open scoped Graph

universe u v u' v' w

namespace Graph

/-! ### Flow Steps, Multi-Steps, `T`-Joinedness, and Flow Reconfiguration Graphs -/

section Reconfiguration

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'} {A : Type w}

namespace Orientation

section GroupFlows

variable [Finite E(G)] [AddCommGroup A]

/-- Single cycle-addition reconfiguration step: `f'` is obtained from `f` by adding `t • χ_Q` for
some directed cycle `Q` and nonzero `t : A`, with both `f` and `f'` nowhere-zero flows. -/
def IsFlowStep (o : G.Orientation) (t : A) (f f' : E(G) → A) : Prop :=
  o.IsNowhereZeroFlow f ∧ o.IsNowhereZeroFlow f' ∧ t ≠ 0 ∧
    ∃ Q : G.DirectedCycle, ∀ e, f' e = f e + Q.indicator o e • t

theorem isFlowStep_def (o : G.Orientation) (t : A) (f f' : E(G) → A) :
    o.IsFlowStep t f f' ↔
      o.IsNowhereZeroFlow f ∧ o.IsNowhereZeroFlow f' ∧ t ≠ 0 ∧
        ∃ Q : G.DirectedCycle, ∀ e, f' e = f e + Q.indicator o e • t := Iff.rfl

theorem IsFlowStep.symm {o : G.Orientation} {t : A} {f f' : E(G) → A} (h : o.IsFlowStep t f f') :
    o.IsFlowStep t f' f :=
  let ⟨hf, hf', ht, Q, hQ⟩ := h
  ⟨hf', hf, ht, Q.reverse, fun e ↦ by
    rw [hQ e, DirectedCycle.indicator_reverse, Pi.neg_apply, neg_zsmul, add_neg_cancel_right]⟩

theorem IsFlowStep.neg_val {o : G.Orientation} {t : A} {f f' : E(G) → A}
    (h : o.IsFlowStep t f f') : o.IsFlowStep (-t) f f' :=
  let ⟨hf, hf', ht, Q, hQ⟩ := h
  ⟨hf, hf', neg_ne_zero.mpr ht, Q.reverse, fun e ↦ by
    rw [hQ e, DirectedCycle.indicator_reverse, Pi.neg_apply, neg_zsmul, zsmul_neg, neg_neg]⟩

@[simp] theorem isFlowStep_transportFlow_iff (o₁ o₂ : G.Orientation) (t : A) (f f' : E(G) → A) :
    o₂.IsFlowStep t (o₁.transportFlow o₂ f) (o₁.transportFlow o₂ f') ↔ o₁.IsFlowStep t f f' := by
  simp only [isFlowStep_def, isNowhereZeroFlow_transportFlow_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun Q ↦ ⟨fun h e ↦ ?_, fun h e ↦ ?_⟩
  · have he := h e
    rw [← Q.indicator_transportFlow o₁ o₂, transportFlow_def, transportFlow_def,
      transportFlow_def] at he
    rcases o₁.relSign_eq_one_or_neg_one o₂ e with hs | hs
    · simpa [hs] using he
    · simpa [hs, add_comm] using congrArg Neg.neg he
  · rw [← Q.indicator_transportFlow o₁ o₂, transportFlow_def, transportFlow_def,
      transportFlow_def, h e, zsmul_add]
    rcases o₁.relSign_eq_one_or_neg_one o₂ e with hs | hs <;> simp [hs]

/-- Single reconfiguration step using a step value `t ∈ T`. -/
def IsTStep (o : G.Orientation) (T : Set A) (f f' : E(G) → A) : Prop :=
  ∃ t ∈ T, o.IsFlowStep t f f'

theorem isTStep_def (o : G.Orientation) (T : Set A) (f f' : E(G) → A) :
    o.IsTStep T f f' ↔ ∃ t ∈ T, o.IsFlowStep t f f' := Iff.rfl

theorem IsTStep.symm {o : G.Orientation} {T : Set A} {f f' : E(G) → A} (h : o.IsTStep T f f') :
    o.IsTStep T f' f := let ⟨t, ht, hs⟩ := h; ⟨t, ht, hs.symm⟩

@[simp] theorem isTStep_transportFlow_iff (o₁ o₂ : G.Orientation) (T : Set A) (f f' : E(G) → A) :
    o₂.IsTStep T (o₁.transportFlow o₂ f) (o₁.transportFlow o₂ f') ↔ o₁.IsTStep T f f' := by
  simp [isTStep_def]

/-- Reflexive-transitive closure of `IsTStep T`: `f` and `f'` are `T`-joined. -/
def IsTJoined (o : G.Orientation) (T : Set A) : (E(G) → A) → (E(G) → A) → Prop :=
  Relation.ReflTransGen (o.IsTStep T)

theorem isTJoined_def (o : G.Orientation) (T : Set A) (f f' : E(G) → A) :
    o.IsTJoined T f f' ↔ Relation.ReflTransGen (o.IsTStep T) f f' := Iff.rfl

theorem IsTJoined.refl (o : G.Orientation) (T : Set A) (f : E(G) → A) : o.IsTJoined T f f :=
  Relation.ReflTransGen.refl

theorem IsTJoined.trans {o : G.Orientation} {T : Set A} {f g h : E(G) → A}
    (h₁ : o.IsTJoined T f g) (h₂ : o.IsTJoined T g h) : o.IsTJoined T f h :=
  Relation.ReflTransGen.trans h₁ h₂

theorem IsTJoined.single {o : G.Orientation} {T : Set A} {f f' : E(G) → A} (h : o.IsTStep T f f') :
    o.IsTJoined T f f' := Relation.ReflTransGen.single h

theorem IsTJoined.symm {o : G.Orientation} {T : Set A} {f f' : E(G) → A}
    (h : o.IsTJoined T f f') : o.IsTJoined T f' f := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head hs.symm ih

theorem IsTJoined.of_subset {o : G.Orientation} {T₁ T₂ : Set A} (hT : T₁ ⊆ T₂) {f f' : E(G) → A}
    (h : o.IsTJoined T₁ f f') : o.IsTJoined T₂ f f' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => obtain ⟨t, ht, hs⟩ := hs; exact Relation.ReflTransGen.tail ih ⟨t, hT ht, hs⟩

private theorem isTJoined_transportFlow_mp (o₁ o₂ : G.Orientation) (T : Set A) {f f' : E(G) → A}
    (h : o₁.IsTJoined T f f') :
    o₂.IsTJoined T (o₁.transportFlow o₂ f) (o₁.transportFlow o₂ f') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    exact Relation.ReflTransGen.tail ih ((o₁.isTStep_transportFlow_iff o₂ T _ _).mpr hs)

@[simp] theorem isTJoined_transportFlow_iff (o₁ o₂ : G.Orientation) (T : Set A) (f f' : E(G) → A) :
    o₂.IsTJoined T (o₁.transportFlow o₂ f) (o₁.transportFlow o₂ f') ↔ o₁.IsTJoined T f f' :=
  ⟨fun h ↦ by simpa using isTJoined_transportFlow_mp o₂ o₁ T h, isTJoined_transportFlow_mp o₁ o₂ T⟩

/-- Simultaneous edge-disjoint multi-cycle step by a nonzero scalar `t : A`. -/
def IsFlowMultiStep (o : G.Orientation) (t : A) (f f' : E(G) → A) : Prop :=
  o.IsNowhereZeroFlow f ∧ o.IsNowhereZeroFlow f' ∧ t ≠ 0 ∧
    ∃ Qs : List G.DirectedCycle, Qs ≠ [] ∧
      Qs.Pairwise (fun Q₁ Q₂ ↦ Q₁.walk.edges.Disjoint Q₂.walk.edges) ∧
      ∀ e, f' e = f e + (Qs.map (fun Q ↦ Q.indicator o e)).sum • t

theorem isFlowMultiStep_def (o : G.Orientation) (t : A) (f f' : E(G) → A) :
    o.IsFlowMultiStep t f f' ↔
      o.IsNowhereZeroFlow f ∧ o.IsNowhereZeroFlow f' ∧ t ≠ 0 ∧
        ∃ Qs : List G.DirectedCycle, Qs ≠ [] ∧
          Qs.Pairwise (fun Q₁ Q₂ ↦ Q₁.walk.edges.Disjoint Q₂.walk.edges) ∧
          ∀ e, f' e = f e + (Qs.map (fun Q ↦ Q.indicator o e)).sum • t := Iff.rfl

private theorem isTJoined_of_pairwise_disjoint_cycles (o : G.Orientation) (T : Set A) {t : A}
    (htT : t ∈ T) (ht : t ≠ 0) :
    ∀ (Qs : List G.DirectedCycle) (f f' : E(G) → A),
      o.IsNowhereZeroFlow f → o.IsNowhereZeroFlow f' →
      Qs.Pairwise (fun Q₁ Q₂ ↦ Q₁.walk.edges.Disjoint Q₂.walk.edges) →
      (∀ e, f' e = f e + (Qs.map (fun Q ↦ Q.indicator o e)).sum • t) →
      o.IsTJoined T f f'
  | [], f, f', _, _, _, hEq => by
    rw [show f' = f from funext fun e ↦ by simpa using hEq e]; exact Relation.ReflTransGen.refl
  | Q :: rest, f, f', hf, hf', hdisj, hEq => by
    rw [List.pairwise_cons] at hdisj
    let g : E(G) → A := fun e ↦ f e + Q.indicator o e • t
    have hg_flow : o.IsFlow g := (o.isFlow_def g).mpr fun v ↦ by
      have hg_eq : g = f + (zmultiplesHom A t) ∘ Q.indicator o := funext fun e ↦ by simp [g]
      rw [hg_eq, o.boundary_add, (o.isFlow_def f).mp ((o.isNowhereZeroFlow_def f).mp hf).1 v,
        zero_add, ← o.map_boundary, (o.isFlow_def _).mp (Q.isFlow_indicator o) v, map_zero]
    have hg_nz : ∀ e : E(G), g e ≠ 0 := fun e ↦ by
      by_cases heQ : e.val ∈ Q.walk.edges
      · have hrest0 : (rest.map (fun Q' ↦ Q'.indicator o e)).sum = 0 :=
          List.sum_eq_zero fun x hx ↦ by
            obtain ⟨Q', hQ'mem, rfl⟩ := List.mem_map.mp hx
            exact Q'.indicator_eq_zero_of_notMem o (fun hmem ↦ hdisj.1 Q' hQ'mem heQ hmem)
        exact (show f' e = g e by simpa [g, hrest0] using hEq e) ▸
          ((o.isNowhereZeroFlow_def f').mp hf').2 e
      · simpa [g, Q.indicator_eq_zero_of_notMem o heQ] using ((o.isNowhereZeroFlow_def f).mp hf).2 e
    have hgnz : o.IsNowhereZeroFlow g := (o.isNowhereZeroFlow_def g).mpr ⟨hg_flow, hg_nz⟩
    exact Relation.ReflTransGen.head ⟨t, htT, hf, hgnz, ht, Q, fun _ ↦ rfl⟩
      (isTJoined_of_pairwise_disjoint_cycles o T htT ht rest g f' hgnz hf' hdisj.2
        fun e ↦ by rw [hEq e, List.map_cons, List.sum_cons, add_zsmul, ← add_assoc])

/-- Every multi-cycle step by `t ∈ T` decomposes into single cycle steps (`T`-joined). -/
theorem IsFlowMultiStep.isTJoined {o : G.Orientation} {T : Set A} {t : A} (htT : t ∈ T)
    {f f' : E(G) → A} (h : o.IsFlowMultiStep t f f') : o.IsTJoined T f f' :=
  let ⟨hf, hf', ht, Qs, _, hdisj, hEq⟩ := h
  isTJoined_of_pairwise_disjoint_cycles o T htT ht Qs f f' hf hf' hdisj hEq

end GroupFlows

section FlowGraphs

variable [Finite E(G)]

/-- The nowhere-zero `A`-flow reconfiguration graph $\mathcal{F}(G, A)$ with respect to `o`. -/
def flowGraph (o : G.Orientation) (A : Type w) [AddCommGroup A] :
    SimpleGraph {f : E(G) → A // o.IsNowhereZeroFlow f} where
  Adj f g := ∃ t : A, o.IsFlowStep t f.val g.val
  symm := ⟨fun _ _ ⟨t, h⟩ ↦ ⟨t, h.symm⟩⟩
  loopless := ⟨fun f ⟨t, _, _, ht, Q, hQ⟩ ↦ by
    have hne : Q.walk.edges ≠ [] := fun hnil ↦
      Q.isCycle.not_nil (Walk.length_eq_zero_iff.mp (by rw [← Q.walk.length_edges, hnil]; rfl))
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil Q.walk.edges hne
    have h0 : Q.indicator o ⟨e, Q.walk.edges_subset_edgeSet he⟩ • t = 0 := by
      simpa using (eq_sub_of_add_eq' (hQ ⟨e, Q.walk.edges_subset_edgeSet he⟩).symm)
    rcases Q.indicator_eq_one_or_neg_one o (e := ⟨e, Q.walk.edges_subset_edgeSet he⟩) he with h | h
    · rw [h, one_zsmul] at h0; exact ht h0
    · rw [h, neg_zsmul, one_zsmul, neg_eq_zero] at h0; exact ht h0⟩

@[simp] theorem flowGraph_adj_iff (o : G.Orientation) [AddCommGroup A]
    (f g : {f : E(G) → A // o.IsNowhereZeroFlow f}) :
    (o.flowGraph A).Adj f g ↔ ∃ t : A, o.IsFlowStep t f.val g.val := Iff.rfl

/-- Reachability in `o.flowGraph A` is equivalent to `Set.univ`-joinedness. -/
theorem flowGraph_reachable_iff_isTJoined (o : G.Orientation) [AddCommGroup A]
    (f g : {f : E(G) → A // o.IsNowhereZeroFlow f}) :
    (o.flowGraph A).Reachable f g ↔ o.IsTJoined Set.univ f.val g.val := by
  rw [SimpleGraph.reachable_eq_reflTransGen]
  refine ⟨fun h ↦ by induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih => obtain ⟨t, ht⟩ := hadj; exact .tail ih ⟨t, Set.mem_univ t, ht⟩,
    fun h ↦ ?_⟩
  suffices ∀ x y : E(G) → A, o.IsTJoined Set.univ x y →
      ∀ (hx : o.IsNowhereZeroFlow x) (hy : o.IsNowhereZeroFlow y),
        Relation.ReflTransGen (o.flowGraph A).Adj ⟨x, hx⟩ ⟨y, hy⟩ from
    this f.val g.val h f.property g.property
  intro x y hxy; induction hxy with
  | refl => intro _ _; exact .refl
  | tail _ hstep ih => intro hx _; obtain ⟨t, _, hst⟩ := hstep; exact .tail (ih hx hst.1) ⟨t, hst⟩

/-- Changing the reference orientation induces an isomorphism of flow reconfiguration graphs. -/
noncomputable def flowGraphIso (o₁ o₂ : G.Orientation) (A : Type w) [AddCommGroup A] :
    o₁.flowGraph A ≃g o₂.flowGraph A where
  toFun f :=
    ⟨o₁.transportFlow o₂ f.val, (o₁.isNowhereZeroFlow_transportFlow_iff o₂ f.val).mpr f.property⟩
  invFun g :=
    ⟨o₂.transportFlow o₁ g.val, (o₂.isNowhereZeroFlow_transportFlow_iff o₁ g.val).mpr g.property⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  map_rel_iff' := by intro _ _; simp [flowGraph_adj_iff]

@[simp] theorem coe_flowGraphIso_apply (o₁ o₂ : G.Orientation) (A : Type w) [AddCommGroup A]
    (f : {f : E(G) → A // o₁.IsNowhereZeroFlow f}) :
    (o₁.flowGraphIso o₂ A f).val = o₁.transportFlow o₂ f.val := by rfl

@[simp] theorem coe_flowGraphIso_symm_apply (o₁ o₂ : G.Orientation) (A : Type w) [AddCommGroup A]
    (g : {g : E(G) → A // o₂.IsNowhereZeroFlow g}) :
    ((o₁.flowGraphIso o₂ A).symm g).val = o₂.transportFlow o₁ g.val := by rfl

/-- Orientation-indexed flow-connectedness: `o.flowGraph A` is preconnected. -/
def IsFlowConnected (o : G.Orientation) (A : Type w) [AddCommGroup A] : Prop :=
  (o.flowGraph A).Preconnected

theorem isFlowConnected_def (o : G.Orientation) (A : Type w) [AddCommGroup A] :
    o.IsFlowConnected A ↔ (o.flowGraph A).Preconnected := Iff.rfl

theorem isFlowConnected_iff_of_orientation (o₁ o₂ : G.Orientation) (A : Type w) [AddCommGroup A] :
    o₁.IsFlowConnected A ↔ o₂.IsFlowConnected A := (o₁.flowGraphIso o₂ A).preconnected_iff

/-! ### Integer $k$-Flows and $\mathcal{F}(G, k)$ -/

/-- A nowhere-zero integer `k`-flow under `o`: a nowhere-zero `ℤ`-flow with `|f e| < k`. -/
def IsIntKFlow (o : G.Orientation) (k : ℕ) (f : E(G) → ℤ) : Prop :=
  o.IsNowhereZeroFlow f ∧ ∀ e : E(G), |f e| < k

theorem isIntKFlow_def (o : G.Orientation) (k : ℕ) (f : E(G) → ℤ) :
    o.IsIntKFlow k f ↔ o.IsNowhereZeroFlow f ∧ ∀ e : E(G), |f e| < k := Iff.rfl

@[simp] theorem isIntKFlow_transportFlow_iff (o₁ o₂ : G.Orientation) (k : ℕ) (f : E(G) → ℤ) :
    o₂.IsIntKFlow k (o₁.transportFlow o₂ f) ↔ o₁.IsIntKFlow k f := by
  simp only [isIntKFlow_def, isNowhereZeroFlow_transportFlow_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun e ↦ ?_
  rw [transportFlow_def, zsmul_eq_mul]
  rcases o₁.relSign_eq_one_or_neg_one o₂ e with h | h <;> simp [h]

/-- The nowhere-zero integer `k`-flow reconfiguration graph $\mathcal{F}(G, k)$. -/
def intFlowGraph (o : G.Orientation) (k : ℕ) :
    SimpleGraph {f : E(G) → ℤ // o.IsIntKFlow k f} where
  Adj f g := ∃ t : ℤ, o.IsFlowStep t f.val g.val
  symm := ⟨fun _ _ ⟨t, h⟩ ↦ ⟨t, h.symm⟩⟩
  loopless := ⟨fun f h ↦ (o.flowGraph ℤ).loopless.irrefl ⟨f.val, f.property.1⟩ h⟩

@[simp] theorem intFlowGraph_adj_iff (o : G.Orientation) (k : ℕ)
    (f g : {f : E(G) → ℤ // o.IsIntKFlow k f}) :
    (o.intFlowGraph k).Adj f g ↔ ∃ t : ℤ, o.IsFlowStep t f.val g.val := Iff.rfl

/-- Changing the reference orientation induces an isomorphism of integer `k`-flow graphs. -/
noncomputable def intFlowGraphIso (o₁ o₂ : G.Orientation) (k : ℕ) :
    o₁.intFlowGraph k ≃g o₂.intFlowGraph k :=
  { toFun := fun f ↦
      ⟨o₁.transportFlow o₂ f.val, (o₁.isIntKFlow_transportFlow_iff o₂ k f.val).mpr f.property⟩
    invFun := fun g ↦
      ⟨o₂.transportFlow o₁ g.val, (o₂.isIntKFlow_transportFlow_iff o₁ k g.val).mpr g.property⟩
    left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp)
    map_rel_iff' := by intro _ _; simp [intFlowGraph_adj_iff] }

@[simp] theorem coe_intFlowGraphIso_apply (o₁ o₂ : G.Orientation) (k : ℕ)
    (f : {f : E(G) → ℤ // o₁.IsIntKFlow k f}) :
    (o₁.intFlowGraphIso o₂ k f).val = o₁.transportFlow o₂ f.val := by rfl

@[simp] theorem coe_intFlowGraphIso_symm_apply (o₁ o₂ : G.Orientation) (k : ℕ)
    (g : {g : E(G) → ℤ // o₂.IsIntKFlow k g}) :
    ((o₁.intFlowGraphIso o₂ k).symm g).val = o₂.transportFlow o₁ g.val := by rfl

/-- Orientation-indexed `k`-flow-connectedness: `o.intFlowGraph k` is preconnected. -/
def IsKFlowConnected (o : G.Orientation) (k : ℕ) : Prop := (o.intFlowGraph k).Preconnected

theorem isKFlowConnected_def (o : G.Orientation) (k : ℕ) :
    o.IsKFlowConnected k ↔ (o.intFlowGraph k).Preconnected := Iff.rfl

theorem isKFlowConnected_iff_of_orientation (o₁ o₂ : G.Orientation) (k : ℕ) :
    o₁.IsKFlowConnected k ↔ o₂.IsKFlowConnected k := (o₁.intFlowGraphIso o₂ k).preconnected_iff

end FlowGraphs

end Orientation

/-- A finite-edge multigraph `G` is `A`-flow-connected if its nowhere-zero `A`-flow reconfiguration
graph is preconnected. -/
def IsFlowConnected (G : Graph α β) [Finite E(G)] (A : Type w) [AddCommGroup A] : Prop :=
  (Orientation.ofEdgeEnds G).IsFlowConnected A

theorem isFlowConnected_def (G : Graph α β) [Finite E(G)] (A : Type w) [AddCommGroup A] :
    G.IsFlowConnected A ↔ (Orientation.ofEdgeEnds G).IsFlowConnected A := Iff.rfl

theorem isFlowConnected_iff_of_orientation [Finite E(G)] (o : G.Orientation) (A : Type w)
    [AddCommGroup A] : G.IsFlowConnected A ↔ o.IsFlowConnected A :=
  Orientation.isFlowConnected_iff_of_orientation (Orientation.ofEdgeEnds G) o A

theorem isFlowConnected_of_subsingleton (G : Graph α β) [Finite E(G)] (A : Type w)
    [AddCommGroup A] [Subsingleton A] : G.IsFlowConnected A := fun f g ↦
  (show f = g from Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)) ▸ .refl f

/-- A finite-edge multigraph `G` is `k`-flow-connected if its nowhere-zero integer `k`-flow
reconfiguration graph is preconnected. -/
def IsKFlowConnected (G : Graph α β) [Finite E(G)] (k : ℕ) : Prop :=
  (Orientation.ofEdgeEnds G).IsKFlowConnected k

theorem isKFlowConnected_def (G : Graph α β) [Finite E(G)] (k : ℕ) :
    G.IsKFlowConnected k ↔ (Orientation.ofEdgeEnds G).IsKFlowConnected k := Iff.rfl

theorem isKFlowConnected_iff_of_orientation [Finite E(G)] (o : G.Orientation) (k : ℕ) :
    G.IsKFlowConnected k ↔ o.IsKFlowConnected k :=
  Orientation.isKFlowConnected_iff_of_orientation (Orientation.ofEdgeEnds G) o k

/-! ### Graph Isomorphism Invariance of Flow Reconfiguration Graphs -/

namespace Iso

/-- Push an orientation `o : G.Orientation` forward along a multigraph isomorphism `Φ : G.Iso H`. -/
def mapOrientation (Φ : G.Iso H) (o : G.Orientation) : H.Orientation where
  tail e := Φ.vertexEquiv (o.tail (Φ.edgeEquiv.symm e))
  head e := Φ.vertexEquiv (o.head (Φ.edgeEquiv.symm e))
  isLink e := by
    simpa using (Φ.map_isLink_iff (Φ.edgeEquiv.symm e) (o.tail (Φ.edgeEquiv.symm e))
      (o.head (Φ.edgeEquiv.symm e))).mpr (o.isLink (Φ.edgeEquiv.symm e))

@[simp] theorem mapOrientation_tail (Φ : G.Iso H) (o : G.Orientation) (e : E(G)) :
    (Φ.mapOrientation o).tail (Φ.edgeEquiv e) = Φ.vertexEquiv (o.tail e) := by simp [mapOrientation]

@[simp] theorem mapOrientation_head (Φ : G.Iso H) (o : G.Orientation) (e : E(G)) :
    (Φ.mapOrientation o).head (Φ.edgeEquiv e) = Φ.vertexEquiv (o.head e) := by simp [mapOrientation]

/-- Push a directed cycle forward along a multigraph isomorphism `Φ : G.Iso H`. -/
def mapDirectedCycle (Φ : G.Iso H) (Q : G.DirectedCycle) : H.DirectedCycle :=
  { base := (Φ.vertexEquiv ⟨Q.base, Q.base_mem⟩).val
    base_mem := (Φ.vertexEquiv ⟨Q.base, Q.base_mem⟩).property
    walk := Φ.mapWalk (x := ⟨Q.base, Q.base_mem⟩) (y := ⟨Q.base, Q.base_mem⟩) Q.walk
    isCycle := (Φ.isCycle_mapWalk (x := ⟨Q.base, Q.base_mem⟩) Q.walk).mpr Q.isCycle, rev := Q.rev }

private theorem walkIndicator_mapWalk_aux (Φ : G.Iso H) (o : G.Orientation) {x y : α}
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) (p : G.Walk x y) (e : E(G)) :
    (Φ.mapOrientation o).walkIndicator (Φ.mapWalk (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) p) (Φ.edgeEquiv e) =
      o.walkIndicator p e := by
  classical induction p with
  | nil => simp
  | @cons x y z f hf p ih =>
    rw [Φ.mapWalk_cons (x := ⟨x, hx⟩) (y := ⟨y, hf.right_mem⟩) (z := ⟨z, hy⟩) f hf p,
      Orientation.walkIndicator_cons, Orientation.walkIndicator_cons, ih hf.right_mem hy]
    congr 1
    have hfm : (Φ.edgeEquiv ⟨f, hf.edge_mem⟩).val ∈ E(H) :=
      (Φ.edgeEquiv ⟨f, hf.edge_mem⟩).property
    have hsub : (⟨(Φ.edgeEquiv ⟨f, hf.edge_mem⟩).val, hfm⟩ : E(H)) =
        Φ.edgeEquiv ⟨f, hf.edge_mem⟩ := Subtype.ext rfl
    have he_iff : Φ.edgeEquiv e = ⟨(Φ.edgeEquiv ⟨f, hf.edge_mem⟩).val, hfm⟩ ↔
        e = ⟨f, hf.edge_mem⟩ := by rw [hsub, Φ.edgeEquiv.injective.eq_iff]
    have ht_iff : ((Φ.mapOrientation o).tail ⟨(Φ.edgeEquiv ⟨f, hf.edge_mem⟩).val, hfm⟩).val =
        (Φ.vertexEquiv ⟨x, hx⟩).val ↔ (o.tail ⟨f, hf.edge_mem⟩).val = x := by
      rw [hsub, Φ.mapOrientation_tail, ← Subtype.ext_iff, Φ.vertexEquiv.injective.eq_iff,
        Subtype.ext_iff]
    simp only [he_iff, ht_iff]

theorem mapDirectedCycle_indicator (Φ : G.Iso H) (o : G.Orientation) (Q : G.DirectedCycle)
    (e : E(G)) :
    (Φ.mapDirectedCycle Q).indicator (Φ.mapOrientation o) (Φ.edgeEquiv e) = Q.indicator o e := by
  rw [DirectedCycle.indicator_def, DirectedCycle.indicator_def]
  exact congrArg _ (walkIndicator_mapWalk_aux Φ o Q.base_mem Q.base_mem Q.walk e)

private theorem boundary_comp_edgeEquiv_symm [Finite E(G)] [Finite E(H)] [AddCommGroup A]
    (Φ : G.Iso H) (o : G.Orientation) (f : E(G) → A) (v : V(G)) :
    (Φ.mapOrientation o).boundary (f ∘ Φ.edgeEquiv.symm) (Φ.vertexEquiv v) = o.boundary f v := by
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(H); classical
  rw [(Φ.mapOrientation o).boundary_eq_sum, o.boundary_eq_sum]; congr 1 <;>
  · refine (Finset.sum_bij (fun (e : E(G)) _ ↦ Φ.edgeEquiv e)
      (fun e he ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; simp [he])
      (fun _ _ _ _ h ↦ Φ.edgeEquiv.injective h)
      (fun e' he' ↦ ⟨Φ.edgeEquiv.symm e', by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        exact Φ.vertexEquiv.injective (by simpa [mapOrientation] using he'), by simp⟩)
      fun _ _ ↦ by simp).symm

private theorem isNowhereZeroFlow_comp_edgeEquiv_symm_iff [Finite E(G)] [Finite E(H)]
    [AddCommGroup A] (Φ : G.Iso H) (o : G.Orientation) (f : E(G) → A) :
    (Φ.mapOrientation o).IsNowhereZeroFlow (f ∘ Φ.edgeEquiv.symm) ↔ o.IsNowhereZeroFlow f := by
  rw [Orientation.isNowhereZeroFlow_def, Orientation.isNowhereZeroFlow_def,
    Orientation.isFlow_def, Orientation.isFlow_def]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun v ↦ ?_, fun e ↦ by simpa using h2 (Φ.edgeEquiv e)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun w ↦ ?_, fun e' ↦ h2 (Φ.edgeEquiv.symm e')⟩⟩
  · rw [← Φ.boundary_comp_edgeEquiv_symm o f v]; exact h1 _
  · rw [show w = Φ.vertexEquiv (Φ.vertexEquiv.symm w) by simp, Φ.boundary_comp_edgeEquiv_symm]
    exact h1 _

private theorem isFlowStep_comp_edgeEquiv_symm_iff [Finite E(G)] [Finite E(H)] [AddCommGroup A]
    (Φ : G.Iso H) (o : G.Orientation) (t : A) (f g : E(G) → A) :
    (Φ.mapOrientation o).IsFlowStep t (f ∘ Φ.edgeEquiv.symm) (g ∘ Φ.edgeEquiv.symm) ↔
      o.IsFlowStep t f g := by
  simp only [Orientation.isFlowStep_def, Φ.isNowhereZeroFlow_comp_edgeEquiv_symm_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨Q, hQ⟩; refine ⟨Φ.symm.mapDirectedCycle Q, fun e ↦ ?_⟩
    have hQe := hQ (Φ.edgeEquiv e); simp only [Function.comp_apply, Equiv.symm_apply_apply] at hQe
    rw [hQe]; congr 2
    have h1 := Φ.symm.mapDirectedCycle_indicator (Φ.mapOrientation o) Q (Φ.edgeEquiv e)
    have ho : Φ.symm.mapOrientation (Φ.mapOrientation o) = o := Orientation.ext fun e' ↦ by
      simp only [mapOrientation, Φ.symm_vertexEquiv_apply_vertexEquiv]
      congr 1; apply Φ.edgeEquiv.injective; rw [Equiv.apply_symm_apply]
      apply Φ.symm.edgeEquiv.injective
      rw [Equiv.apply_symm_apply, Φ.symm_edgeEquiv_apply_edgeEquiv]
    rw [ho] at h1; simpa using h1.symm
  · rintro ⟨Q, hQ⟩; refine ⟨Φ.mapDirectedCycle Q, fun e' ↦ ?_⟩
    simpa using (hQ (Φ.edgeEquiv.symm e')).trans
      (congrArg (fun x ↦ f (Φ.edgeEquiv.symm e') + x • t)
        (Φ.mapDirectedCycle_indicator o Q (Φ.edgeEquiv.symm e')).symm)

/-- Multigraph isomorphism invariance of `Graph.IsFlowConnected`. -/
theorem isFlowConnected_iff [Finite E(G)] [Finite E(H)] (Φ : G.Iso H) (A : Type w)
    [AddCommGroup A] : G.IsFlowConnected A ↔ H.IsFlowConnected A := by
  let oG := Orientation.ofEdgeEnds G; let oH := Φ.mapOrientation oG
  rw [G.isFlowConnected_iff_of_orientation oG A, H.isFlowConnected_iff_of_orientation oH A]
  exact SimpleGraph.Iso.preconnected_iff (G := oG.flowGraph A) (H := oH.flowGraph A)
    { toFun := fun f ↦ ⟨f.val ∘ Φ.edgeEquiv.symm,
        (Φ.isNowhereZeroFlow_comp_edgeEquiv_symm_iff oG f.val).mpr f.property⟩
      invFun := fun g ↦ ⟨g.val ∘ Φ.edgeEquiv,
        (Φ.isNowhereZeroFlow_comp_edgeEquiv_symm_iff oG (g.val ∘ Φ.edgeEquiv)).mp
          (by simpa [Function.comp_assoc] using g.property)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      map_rel_iff' := fun {f g} ↦
        exists_congr fun t ↦ Φ.isFlowStep_comp_edgeEquiv_symm_iff oG t f.val g.val }

/-- Multigraph isomorphism invariance of `Graph.IsKFlowConnected`. -/
theorem isKFlowConnected_iff [Finite E(G)] [Finite E(H)] (Φ : G.Iso H) (k : ℕ) :
    G.IsKFlowConnected k ↔ H.IsKFlowConnected k := by
  let oG := Orientation.ofEdgeEnds G; let oH := Φ.mapOrientation oG
  rw [G.isKFlowConnected_iff_of_orientation oG k, H.isKFlowConnected_iff_of_orientation oH k]
  have hk (f : E(G) → ℤ) : oH.IsIntKFlow k (f ∘ Φ.edgeEquiv.symm) ↔ oG.IsIntKFlow k f := by
    rw [Orientation.isIntKFlow_def, Orientation.isIntKFlow_def,
      Φ.isNowhereZeroFlow_comp_edgeEquiv_symm_iff oG f]
    exact and_congr_right fun _ ↦
      ⟨fun hb e ↦ by simpa using hb (Φ.edgeEquiv e), fun hb e' ↦ hb (Φ.edgeEquiv.symm e')⟩
  exact SimpleGraph.Iso.preconnected_iff (G := oG.intFlowGraph k) (H := oH.intFlowGraph k)
    { toFun := fun f ↦ ⟨f.val ∘ Φ.edgeEquiv.symm, (hk f.val).mpr f.property⟩
      invFun := fun g ↦ ⟨g.val ∘ Φ.edgeEquiv,
        (hk (g.val ∘ Φ.edgeEquiv)).mp (by simpa [Function.comp_assoc] using g.property)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      map_rel_iff' := fun {f g} ↦
        exists_congr fun t ↦ Φ.isFlowStep_comp_edgeEquiv_symm_iff oG t f.val g.val }

end Iso

end Reconfiguration

/-! ### Eulerian Orientations and Balanced Sign-Flow Cycle Decomposition -/

section EulerianAndDecomposition

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace Orientation

/-- An orientation `o` is Eulerian if the constant-`1` assignment is an integral flow. -/
def IsEulerian [Finite E(G)] (o : G.Orientation) : Prop := o.IsFlow (fun _ ↦ (1 : ℤ))

theorem isEulerian_def [Finite E(G)] (o : G.Orientation) :
    o.IsEulerian ↔ o.IsFlow (fun _ ↦ (1 : ℤ)) := Iff.rfl

/-- An orientation is Eulerian iff every actual vertex has equal indegree and outdegree. -/
theorem isEulerian_iff_indegree_eq_outdegree [Fintype E(G)] (o : G.Orientation) :
    o.IsEulerian ↔ ∀ v : V(G), o.indegree v = o.outdegree v := by
  classical
  simp only [isEulerian_def, isFlow_def, o.boundary_eq_sum, o.indegree_def, o.outdegree_def,
    Finset.sum_const, nsmul_eq_mul, mul_one, sub_eq_zero, Nat.cast_inj]

/-- Under an Eulerian orientation, every constant `A`-valued assignment is a flow. -/
theorem IsEulerian.isFlow_const [Finite E(G)] {A : Type w} [AddCommGroup A] {o : G.Orientation}
    (ho : o.IsEulerian) (a : A) : o.IsFlow (fun _ ↦ a) := by
  have hcomp : (fun _ : E(G) ↦ a) = (zmultiplesHom A a) ∘ (fun _ : E(G) ↦ (1 : ℤ)) :=
    funext fun _ ↦ by simp
  rw [hcomp]; exact ((o.isEulerian_def).mp ho).map (zmultiplesHom A a)

end Orientation

/-- **Existence of Eulerian Orientations**: every finite even multigraph admits an Eulerian
orientation. -/
theorem IsEven.exists_eulerian_orientation [Finite V(G)] [Finite E(G)] (hG : G.IsEven) :
    ∃ o : G.Orientation, o.IsEulerian := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G); classical
  let d : V(G) → ℕ := fun v ↦ G.degree v.val / 2
  have h2d (v : V(G)) : 2 * d v = G.degree v.val := by
    obtain ⟨k, hk⟩ := (G.isEven_iff_forall_even_degree.mp hG) v.val v.property
    simp only [d, hk]; omega
  have hsum_d : ∑ v : V(G), d v = Fintype.card E(G) := by
    have h2 : 2 * ∑ v : V(G), d v = 2 * Fintype.card E(G) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun v _ ↦ h2d v,
        G.sum_degree_eq_two_mul_card_edgeSet]
    omega
  have hint (S : Finset V(G)) : (G.internalEdges S).card ≤ ∑ v ∈ S, d v := by
    let Sα : Finset α := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSα_sub : (Sα : Set α) ⊆ V(G) := fun x hx ↦ by
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨v, _, rfl⟩; exact v.property
    have hS_sub : Sα.subtype (· ∈ V(G)) = S := by ext v; simp [Sα]
    have hdegS := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hSα_sub
    have hsumS : ∑ x ∈ Sα, G.degree x = 2 * ∑ v ∈ S, d v := by
      rw [Finset.sum_map, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ (h2d v).symm
    have hint_eq : (G.internalEdges S).card = E(G.induce (Sα : Set α)).ncard := by
      rw [← hS_sub, G.card_internalEdges_subtype_eq_ncard_induce Sα]
    omega
  obtain ⟨o, ho⟩ := (G.exists_orientation_indegree_eq_iff d).mpr ⟨hsum_d, hint⟩
  refine ⟨o, (o.isEulerian_iff_indegree_eq_outdegree).mpr fun v ↦ ?_⟩
  have := o.indegree_add_outdegree_eq_degree v; have := h2d v; have := ho v; omega

namespace Orientation

private theorem walkIndicator_forgetWalk (o : G.Orientation) {x y : V(G)}
    (p : ArrowWalk o.Hom x y) (e : E(G)) :
    o.walkIndicator (o.forgetWalk p) e = walkAssignment p (1 : ℤ) (o.arrow e) := by
  classical induction p with
  | nil => simp [walkAssignment_nil]
  | @cons y z p a ih =>
    rw [o.forgetWalk_cons, o.walkIndicator_append, ih, walkAssignment_cons, Pi.add_apply]
    congr 1; rcases a with ⟨e₀, ht₀, hh₀⟩
    have hstep : o.walkIndicator (⟨e₀, ht₀, hh₀⟩ : o.Hom y z).isLink.toWalk e =
        if e = e₀ then 1 else 0 := by
      rw [IsLink.toWalk_eq_cons, walkIndicator_cons, walkIndicator_nil, add_zero]
      by_cases he : e = e₀
      · subst he; simp [congrArg Subtype.val ht₀]
      · simp [he]
    rw [hstep]; by_cases he : e = e₀
    · subst he ht₀ hh₀
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        show (⟨e, rfl, rfl⟩ : o.Hom (o.tail e) (o.head e)) = o.arrow e from Hom.ext (by simp),
        Assignment.single_apply_self]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc he]
      have hne : (⟨o.tail e, o.head e, o.arrow e⟩ : o.TotalHom) ≠ ⟨y, z, ⟨e₀, ht₀, hh₀⟩⟩ :=
        fun h ↦ he (by have := congrArg (fun q : o.TotalHom ↦ q.2.2.edge) h; simpa using this)
      exact (Assignment.single_apply_of_ne (Q := o.Hom) (⟨e₀, ht₀, hh₀⟩ : o.Hom y z) (1 : ℤ)
        (e' := o.arrow e) hne).symm

private theorem list_sum_map_ite_eq {ι : Type*} [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    {e : ι} (he : e ∈ l) (c : ℤ) : (l.map fun x ↦ if e = x then c else 0).sum = c := by
  induction l with
  | nil => simp at he
  | cons a t ih =>
    rw [List.nodup_cons] at hl; rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp he with rfl | hmt
    · have ht0 : (t.map fun x ↦ if e = x then c else 0).sum = 0 :=
        List.sum_eq_zero fun y hy ↦ by
          obtain ⟨x, hxt, rfl⟩ := List.mem_map.mp hy
          simp [show e ≠ x from fun h' ↦ hl.1 (h' ▸ hxt)]
      simp [ht0]
    · simp [show e ≠ a from fun h' ↦ hl.1 (h' ▸ hmt), ih hl.2 hmt]

private theorem list_sum_map_mul {ι : Type*} (l : List ι) (c : ℤ) (f : ι → ℤ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, mul_add]

/-- **Balanced Sign-Flow Cycle Decomposition**: every integral flow `h : E(G) → ℤ` taking values
in `{-1, 0, 1}` decomposes as the sum of indicators of pairwise edge-disjoint directed cycles
(with each cycle traversing only edges where `h e ≠ 0`). -/
theorem exists_cycle_decomposition_of_isFlow_sign [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    {h : E(G) → ℤ} (hflow : o.IsFlow h) (hsign : ∀ e, h e = -1 ∨ h e = 0 ∨ h e = 1) :
    ∃ Qs : List G.DirectedCycle,
      Qs.Pairwise (fun Q₁ Q₂ ↦ Q₁.walk.edges.Disjoint Q₂.walk.edges) ∧
      (∀ e, h e = (Qs.map (fun Q ↦ Q.indicator o e)).sum) ∧
      (∀ Q ∈ Qs, ∀ e : E(G), e.val ∈ Q.walk.edges → Q.indicator o e = h e) := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G); classical
  let o' : G.Orientation :=
    { tail := fun e ↦ if h e < 0 then o.head e else o.tail e
      head := fun e ↦ if h e < 0 then o.tail e else o.head e
      isLink := fun e ↦ by split_ifs <;> [exact (o.isLink e).symm; exact o.isLink e] }
  let _ : ∀ x y, Fintype (o'.Hom x y) := fun x y ↦ Fintype.ofFinite (o'.Hom x y)
  have hrel (e : E(G)) (hnl : o.tail e ≠ o.head e) :
      o.relSign o' e = if h e < 0 then -1 else 1 := by
    rw [relSign_def]; dsimp only [o']; by_cases hlt : h e < 0 <;> simp [hlt, hnl]
  let h_nl : E(G) → ℤ := fun e ↦ if o.tail e = o.head e then 0 else o.transportFlow o' h e
  have hh_nl_val (e : E(G)) (hnl : o.tail e ≠ o.head e) : h_nl e = |h e| := by
    simp only [h_nl, hnl, ↓reduceIte, transportFlow_def, hrel e hnl, zsmul_eq_mul]
    rcases hsign e with h1 | h1 | h1 <;> rw [h1] <;> decide
  have hflow_nl : o'.IsFlow h_nl := (o'.isFlow_def h_nl).mpr fun v ↦ by
    have h0 : o'.boundary (o.transportFlow o' h) v = 0 := by
      rw [o.boundary_transportFlow, (o.isFlow_def h).mp hflow v]
    rw [o'.boundary_eq_sum] at h0 ⊢
    rw [← h0, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [h_nl]; by_cases hth : o.tail e = o.head e
    · simp [hth, show o'.tail e = o'.head e by simp [o', hth]]
    · simp [hth]
  let fR : Assignment o'.Hom ℤ := o'.toAssignment h_nl
  have hfR_nonneg : 0 ≤ fR := fun _ _ a ↦ by
    change 0 ≤ o'.toAssignment h_nl a; rw [o'.toAssignment_apply]
    by_cases hth : o.tail a.edge = o.head a.edge
    · simp [h_nl, hth]
    · rw [hh_nl_val _ hth]; exact abs_nonneg _
  have hfR_le_one : ∀ ⦃x y : V(G)⦄ (a : o'.Hom x y), fR a ≤ 1 := fun _ _ a ↦ by
    change o'.toAssignment h_nl a ≤ 1; rw [o'.toAssignment_apply]
    by_cases hth : o.tail a.edge = o.head a.edge
    · simp [h_nl, hth]
    · rw [hh_nl_val _ hth]; rcases hsign a.edge with h1 | h1 | h1 <;> rw [h1] <;> decide
  have hfR_circ : IsCirculation fR := (isCirculation_iff fR).mpr fun v ↦ by
    rw [← o'.boundary_eq_excessAt h_nl v, (o'.isFlow_def h_nl).mp hflow_nl v]
  obtain ⟨D, -, -, -⟩ := exists_pathCycleDecomposition (⊤ : AddSubgroup ℤ) hfR_nonneg
    (fun _ _ _ ↦ AddSubgroup.mem_top _)
  have hD_sum : D.cycleAssignment = fR := by
    have := D.pathAssignment_add_cycleAssignment
    rw [PathCycleDecomposition.pathAssignment_def, D.paths_eq_nil_iff.mpr hfR_circ] at this
    simpa using this
  have hweight_one : ∀ c ∈ D.cycles, c.weight = 1 := fun c hc ↦ by
    have hcyc := D.isCycle_walk c hc
    obtain ⟨⟨_, _, a⟩, ha⟩ := List.exists_mem_of_ne_nil c.walk.arrows hcyc.arrows_ne_nil
    have hle : c.assignment a ≤ 1 := (D.assignment_le_of_mem_cycles hc _ _ a).trans (hfR_le_one a)
    rw [WeightedClosedWalk.assignment_def,
      walkAssignment_eq_of_mem hcyc.nodup_arrows c.weight ha] at hle
    have := D.weight_pos_of_mem_cycles c hc; omega
  have hD_disj : D.cycles.Pairwise fun c₁ c₂ ↦ c₁.walk.arrows.Disjoint c₂.walk.arrows := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij ⟨_, _, a⟩ hai haj
    have hsum : D.cycleAssignment a =
        ∑ k : Fin D.cycles.length, D.cycles[(k : ℕ)].assignment a := by
      rw [Fin.sum_univ_fun_getElem D.cycles fun c ↦ c.assignment a,
        PathCycleDecomposition.cycleAssignment_def]
      simp only [Pi.list_sum_apply, List.map_map, Function.comp_def]
    have hpair : D.cycles[i].assignment a + D.cycles[j].assignment a ≤ D.cycleAssignment a := by
      rw [hsum, ← Finset.sum_pair
        (f := fun k : Fin D.cycles.length ↦ D.cycles[(k : ℕ)].assignment a)
        (show (⟨i, hi⟩ : Fin D.cycles.length) ≠ ⟨j, hj⟩ from fun h' ↦ by simp at h'; omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
        D.assignment_nonneg_of_mem_cycles (List.getElem_mem _) _ _ a
    rw [WeightedClosedWalk.assignment_def,
      walkAssignment_eq_of_mem (D.isCycle_walk _ (List.getElem_mem hi)).nodup_arrows _ hai,
      WeightedClosedWalk.assignment_def,
      walkAssignment_eq_of_mem (D.isCycle_walk _ (List.getElem_mem hj)).nodup_arrows _ haj,
      hweight_one _ (List.getElem_mem hi), hweight_one _ (List.getElem_mem hj), hD_sum] at hpair
    have := hfR_le_one a; omega
  let mkCycle (c : WeightedClosedWalk o'.Hom ℤ) (hc : c.walk.IsCycle) : G.DirectedCycle :=
    { base := c.base.val, base_mem := c.base.property, walk := o'.forgetWalk c.walk
      isCycle := (o'.isCycle_forgetWalk_iff c.walk).mpr hc, rev := false }
  let Qs_nl : List G.DirectedCycle :=
    D.cycles.attach.map fun x ↦ mkCycle x.val (D.isCycle_walk x.val x.property)
  let loopList : List E(G) :=
    (Finset.univ.filter fun e : E(G) ↦ o.tail e = o.head e ∧ h e ≠ 0).toList
  let Qs_loop : List G.DirectedCycle := loopList.attach.map fun x ↦
    DirectedCycle.ofIsLoopAt
      ((o.tail_eq_head_iff_isLoopAt x.val).mp
        (Finset.mem_filter.mp (Finset.mem_toList.mp x.property)).2.1)
      (decide (h x.val < 0))
  have hnl_no_loop : ∀ c (hc : c ∈ D.cycles) (e : E(G)),
      e.val ∈ (o'.forgetWalk c.walk).edges → o.tail e ≠ o.head e := fun c hc e he hth ↦ by
    rw [o'.edges_forgetWalk, List.mem_map] at he; obtain ⟨a, ha_mem, ha_eq⟩ := he
    have hpos : 0 < h_nl a.2.2.edge := by
      simpa [fR, o'.toAssignment_apply] using D.pos_of_mem_arrows_of_mem_cycles hc ha_mem
    rw [show a.2.2.edge = e from Subtype.ext ha_eq] at hpos; simp [h_nl, hth] at hpos
  have hnl_ind (c : WeightedClosedWalk o'.Hom ℤ) (hc : c ∈ D.cycles) (e : E(G)) :
      (mkCycle c (D.isCycle_walk c hc)).indicator o e =
        o.relSign o' e * c.assignment (o'.arrow e) := by
    have h1 := (mkCycle c (D.isCycle_walk c hc)).indicator_transportFlow o o'
    have h2 : (mkCycle c (D.isCycle_walk c hc)).indicator o' e = c.assignment (o'.arrow e) := by
      rw [DirectedCycle.indicator_def, WeightedClosedWalk.assignment_def, hweight_one c hc]
      simpa [mkCycle] using o'.walkIndicator_forgetWalk c.walk e
    have h3 : o.relSign o' e * (mkCycle c (D.isCycle_walk c hc)).indicator o e =
        (mkCycle c (D.isCycle_walk c hc)).indicator o' e := by
      simpa [transportFlow_def, zsmul_eq_mul] using congrFun h1 e
    rw [← h2, ← h3, ← mul_assoc, relSign_mul_self, one_mul]
  refine ⟨Qs_nl ++ Qs_loop, ?_, ?_, ?_⟩
  · rw [List.pairwise_append]; refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map, List.pairwise_iff_getElem]; intro i j hi hj hij e he₁ he₂
      have hi' : i < D.cycles.length := by simpa using hi
      have hj' : j < D.cycles.length := by simpa using hj
      have h1 : D.cycles.attach[i].val = D.cycles[i] := by simp
      have h2 : D.cycles.attach[j].val = D.cycles[j] := by simp
      change e ∈ (o'.forgetWalk D.cycles.attach[i].val.walk).edges at he₁
      change e ∈ (o'.forgetWalk D.cycles.attach[j].val.walk).edges at he₂
      rw [h1, o'.edges_forgetWalk, List.mem_map] at he₁
      rw [h2, o'.edges_forgetWalk, List.mem_map] at he₂
      obtain ⟨a₁, ha₁, rfl⟩ := he₁; obtain ⟨a₂, ha₂, heq⟩ := he₂
      exact (List.pairwise_iff_getElem.mp hD_disj) i j hi' hj' hij ha₁
        (o'.totalHom_edge_val_injective heq ▸ ha₂)
    · rw [List.pairwise_map, List.pairwise_iff_getElem]; intro i j hi hj hij e hm₁ hm₂
      have hi' : i < loopList.length := by simpa using hi
      have hj' : j < loopList.length := by simpa using hj
      simp only [DirectedCycle.ofIsLoopAt_edges, List.mem_singleton, List.getElem_attach] at hm₁ hm₂
      exact (List.pairwise_iff_getElem.mp (Finset.nodup_toList _)) i j hi' hj' hij
        (Subtype.ext (hm₁.symm.trans hm₂))
    · intro Q₁ hQ₁ Q₂ hQ₂ e he₁ he₂
      obtain ⟨⟨c₁, hc₁⟩, _, rfl⟩ := List.mem_map.mp hQ₁
      obtain ⟨⟨e₂, he₂m⟩, _, rfl⟩ := List.mem_map.mp hQ₂
      simp only [DirectedCycle.ofIsLoopAt_edges, List.mem_singleton] at he₂; subst he₂
      exact hnl_no_loop c₁ hc₁ e₂ he₁ (Finset.mem_filter.mp (Finset.mem_toList.mp he₂m)).2.1
  · intro e; rw [List.map_append, List.sum_append]
    by_cases hth : o.tail e = o.head e
    · have hnl0 : (Qs_nl.map fun Q ↦ Q.indicator o e).sum = 0 := List.sum_eq_zero fun x hx ↦ by
        obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx; obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hQ
        exact DirectedCycle.indicator_eq_zero_of_notMem _ o fun hm ↦ hnl_no_loop c hc e hm hth
      rw [hnl0, zero_add]
      by_cases h0 : h e = 0
      · rw [h0]; symm; exact List.sum_eq_zero fun x hx ↦ by
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx
          obtain ⟨⟨e', he'⟩, _, rfl⟩ := List.mem_map.mp hQ
          exact DirectedCycle.indicator_ofIsLoopAt_of_ne _ _ o fun heq ↦
            (Finset.mem_filter.mp (Finset.mem_toList.mp he')).2.2
              ((show e = e' from Subtype.ext heq) ▸ h0)
      · have he_in : e ∈ loopList :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hth, h0⟩)
        have hmap : Qs_loop.map (fun Q ↦ Q.indicator o e) =
            loopList.map fun e' ↦ if e = e' then (if h e < 0 then (-1 : ℤ) else 1) else 0 := by
          simp only [Qs_loop, List.map_map]
          rw [List.map_congr_left (g := fun x ↦
              if e = x.val then (if h e < 0 then (-1 : ℤ) else 1) else 0) fun ⟨e', _⟩ _ ↦ by
            by_cases heq : e = e'
            · subst heq; simpa using DirectedCycle.indicator_ofIsLoopAt_self
                ((o.tail_eq_head_iff_isLoopAt e).mp hth) (decide (h e < 0)) o
            · simp only [heq, ↓reduceIte, Function.comp_apply]
              exact DirectedCycle.indicator_ofIsLoopAt_of_ne _ _ o fun hv ↦ heq (Subtype.ext hv)]
          exact List.attach_map_val (l := loopList)
            (f := fun e' ↦ if e = e' then (if h e < 0 then (-1 : ℤ) else 1) else 0)
        rw [hmap, list_sum_map_ite_eq loopList (Finset.nodup_toList _) he_in]
        rcases hsign e with h1 | h1 | h1 <;> [simp [h1]; exact absurd h1 h0; simp [h1]]
    · have hloop0 : (Qs_loop.map fun Q ↦ Q.indicator o e).sum = 0 := List.sum_eq_zero fun x hx ↦ by
        obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx; obtain ⟨⟨e', he'⟩, _, rfl⟩ := List.mem_map.mp hQ
        exact DirectedCycle.indicator_ofIsLoopAt_of_ne _ _ o fun heq ↦
          hth (Subtype.ext heq ▸ (Finset.mem_filter.mp (Finset.mem_toList.mp he')).2.1)
      have hmap : Qs_nl.map (fun Q ↦ Q.indicator o e) =
          D.cycles.map fun c ↦ o.relSign o' e * c.assignment (o'.arrow e) := by
        simp only [Qs_nl, List.map_map]
        rw [List.map_congr_left (g := fun x ↦ o.relSign o' e * x.val.assignment (o'.arrow e))
          fun ⟨c, hc⟩ _ ↦ hnl_ind c hc e]
        exact List.attach_map_val (l := D.cycles)
          (f := fun c ↦ o.relSign o' e * c.assignment (o'.arrow e))
      have hcyc_sum : (D.cycles.map fun c ↦ c.assignment (o'.arrow e)).sum = h_nl e := by
        have := congrFun (congrFun (congrFun hD_sum (o'.tail e)) (o'.head e)) (o'.arrow e)
        simpa [PathCycleDecomposition.cycleAssignment_def, Pi.list_sum_apply, List.map_map,
          Function.comp_def, fR, o'.toAssignment_apply] using this
      rw [hloop0, add_zero, hmap, list_sum_map_mul, hcyc_sum, hh_nl_val e hth, hrel e hth]
      rcases hsign e with h1 | h1 | h1 <;> rw [h1] <;> decide
  · intro Q hQ e heQ
    rcases List.mem_append.mp hQ with hQnl | hQloop
    · obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hQnl
      have hth : o.tail e ≠ o.head e := hnl_no_loop c hc e heQ
      have ha_mem : (⟨o'.tail e, o'.head e, o'.arrow e⟩ : o'.TotalHom) ∈ c.walk.arrows := by
        have heQ' : e.val ∈ (o'.forgetWalk c.walk).edges := heQ
        rw [o'.edges_forgetWalk, List.mem_map] at heQ'; obtain ⟨a, ham, hae⟩ := heQ'
        have haeq : a = ⟨o'.tail e, o'.head e, o'.arrow e⟩ :=
          o'.totalHom_edge_val_injective (by simpa using hae)
        exact haeq ▸ ham
      have hpos : 0 < h_nl e := by
        simpa [fR, o'.toAssignment_apply] using D.pos_of_mem_arrows_of_mem_cycles hc ha_mem
      have hca : c.assignment (o'.arrow e) = 1 := by
        rw [WeightedClosedWalk.assignment_def,
          walkAssignment_eq_of_mem (D.isCycle_walk c hc).nodup_arrows _ ha_mem, hweight_one c hc]
      rw [hnl_ind c hc e, hca, mul_one, hrel e hth]
      rw [hh_nl_val e hth] at hpos; rcases hsign e with h1 | h1 | h1 <;> simp [h1] at hpos ⊢
    · obtain ⟨⟨e', he'⟩, _, rfl⟩ := List.mem_map.mp hQloop
      simp only [DirectedCycle.ofIsLoopAt_edges, List.mem_singleton] at heQ
      have he_eq : e = e' := Subtype.ext heQ; subst he_eq
      have hne0 : h e ≠ 0 := (Finset.mem_filter.mp (Finset.mem_toList.mp he')).2.2
      rw [DirectedCycle.indicator_ofIsLoopAt_self]
      rcases hsign e with h1 | h1 | h1 <;> [simp [h1]; exact absurd h1 hne0; simp [h1]]

end Orientation

end EulerianAndDecomposition

/-! ### Non-Vacuity Positive and Negative Witnesses -/

section Witnesses

private def bananaOrient (n : ℕ) :
    (Graph.banana false true (Set.univ : Set (Fin n))).Orientation :=
  ⟨fun _ ↦ ⟨false, by simp⟩, fun _ ↦ ⟨true, by simp⟩, fun _ ↦ by simp⟩

private theorem banana_boundary_eq (n : ℕ) {A : Type w} [AddCommGroup A]
    (f : E(Graph.banana false true (Set.univ : Set (Fin n))) → A)
    (v : V(Graph.banana false true (Set.univ : Set (Fin n)))) :
    (bananaOrient n).boundary f v = if v.val = true then ∑ i : Fin n, f ⟨i, Set.mem_univ _⟩
      else -(∑ i : Fin n, f ⟨i, Set.mem_univ _⟩) := by
  let _ : Fintype E(Graph.banana false true (Set.univ : Set (Fin n))) := Fintype.ofFinite _
  rw [(bananaOrient n).boundary_eq_sum]
  have hsum : (∑ e : E(Graph.banana false true (Set.univ : Set (Fin n))), f e) =
      ∑ i : Fin n, f ⟨i, Set.mem_univ _⟩ :=
    Finset.sum_bij (fun e _ ↦ e.val) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i _ ↦ ⟨⟨i, Set.mem_univ _⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  rcases (show v.val = false ∨ v.val = true by cases v.val <;> simp) with hv | hv <;>
    · have hv' : v = ⟨_, by simp⟩ := Subtype.ext hv; subst hv'
      simp [bananaOrient, hsum]

private theorem banana_isFlow_iff (n : ℕ) {A : Type w} [AddCommGroup A]
    (f : E(Graph.banana false true (Set.univ : Set (Fin n))) → A) :
    (bananaOrient n).IsFlow f ↔ ∑ i : Fin n, f ⟨i, Set.mem_univ _⟩ = 0 := by
  rw [Orientation.isFlow_def]
  exact ⟨fun hf ↦ by simpa using (banana_boundary_eq n f ⟨true, by simp⟩).symm.trans (hf _),
    fun h0 v ↦ by rw [banana_boundary_eq n, h0]; simp⟩

/-- Positive witness: the 2-edge banana multigraph on `Bool` is even, admits a nowhere-zero
`ZMod 2`-flow, and is `ZMod 2`-flow-connected. -/
theorem isFlowConnected_banana_bool_fin_two_zmod_two :
    let G := Graph.banana false true (Set.univ : Set (Fin 2))
    G.IsEven ∧ G.IsFlowConnected (ZMod 2) ∧
      ∃ (o : G.Orientation) (f : E(G) → ZMod 2), o.IsNowhereZeroFlow f := by
  dsimp only; set G := Graph.banana false true (Set.univ : Set (Fin 2))
  have hflow1 : (bananaOrient 2).IsNowhereZeroFlow (fun _ : E(G) ↦ (1 : ZMod 2)) :=
    ((bananaOrient 2).isNowhereZeroFlow_def _).mpr
      ⟨(banana_isFlow_iff 2 _).mpr (by decide), fun _ ↦ by change (1 : ZMod 2) ≠ 0; decide⟩
  refine ⟨?_, ?_, bananaOrient 2, fun _ ↦ 1, hflow1⟩
  · rw [G.isEven_iff_forall_even_degree]; intro x _; cases x
    · rw [degree_banana_left Bool.false_ne_true Set.finite_univ, Set.ncard_univ, Nat.card_fin]
      decide
    · rw [degree_banana_right Bool.false_ne_true Set.finite_univ, Set.ncard_univ, Nat.card_fin]
      decide
  · rw [G.isFlowConnected_iff_of_orientation (bananaOrient 2) (ZMod 2)]; intro f g
    have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have hfg : f = g := Subtype.ext (funext fun e ↦
      (hz2 _ ((((bananaOrient 2).isNowhereZeroFlow_def _).mp f.property).2 e)).trans
        (hz2 _ ((((bananaOrient 2).isNowhereZeroFlow_def _).mp g.property).2 e)).symm)
    exact hfg ▸ .refl f

/-- Negative witness 1: the 1-edge banana multigraph on `Bool` (a bridge) has no nowhere-zero
`ZMod 2`-flow. -/
theorem not_exists_isNowhereZeroFlow_banana_bool_fin_one_zmod_two :
    let G := Graph.banana false true (Set.univ : Set (Fin 1))
    ∀ (o : G.Orientation) (f : E(G) → ZMod 2), ¬ o.IsNowhereZeroFlow f := by
  dsimp only; intro o f hf
  have hfnz := (o.isNowhereZeroFlow_transportFlow_iff (bananaOrient 1) f).mpr hf
  have h0 := (banana_isFlow_iff 1 _).mp (((bananaOrient 1).isNowhereZeroFlow_def _).mp hfnz).1
  exact (((bananaOrient 1).isNowhereZeroFlow_def _).mp hfnz).2 ⟨0, Set.mem_univ _⟩
    (by simpa using h0)

private theorem bananaSix_const_one_isolated_zmod_three
    (g : E(Graph.banana false true (Set.univ : Set (Fin 6))) → ZMod 3) (t : ZMod 3) :
    ¬ (bananaOrient 6).IsFlowStep t (fun _ ↦ (1 : ZMod 3)) g := by
  rintro ⟨_, hg_nz, ht, Q, hQ⟩
  let o := bananaOrient 6
  have _ : (Graph.banana false true (Set.univ : Set (Fin 6))).Loopless :=
    ⟨fun _ _ hx ↦ Bool.false_ne_true (banana_isLoopAt.mp hx).2.2⟩
  obtain ⟨e₁, e₂, _, _, _, _, _, ho₁, ho₂, _, _⟩ :=
    Q.exists_ends_at_vertex o ⟨Q.base, Q.base_mem⟩ Q.walk.start_mem_support
  have hind_opp : (Q.indicator o e₁ = 1 ∧ Q.indicator o e₂ = -1) ∨
      (Q.indicator o e₁ = -1 ∧ Q.indicator o e₂ = 1) := by
    rcases (show Q.base = false ∨ Q.base = true by cases Q.base <;> simp) with hb | hb
    · have hv : (⟨Q.base, Q.base_mem⟩ : V(Graph.banana false true (Set.univ : Set (Fin 6)))) =
          ⟨false, by simp⟩ := Subtype.ext hb
      exact .inr ⟨(o.outwardVal_eq_of_tail _ hv.symm
          (by simp [o, bananaOrient, hv])).symm.trans ho₁,
        (o.outwardVal_eq_of_tail _ hv.symm
          (by simp [o, bananaOrient, hv])).symm.trans ho₂⟩
    · have hv : (⟨Q.base, Q.base_mem⟩ : V(Graph.banana false true (Set.univ : Set (Fin 6)))) =
          ⟨true, by simp⟩ := Subtype.ext hb
      have h1 := (o.outwardVal_eq_of_head (Q.indicator o) (e := e₁)
        (by simp [o, bananaOrient, hv]) hv.symm).symm.trans ho₁
      have h2 := (o.outwardVal_eq_of_head (Q.indicator o) (e := e₂)
        (by simp [o, bananaOrient, hv]) hv.symm).symm.trans ho₂
      exact .inl ⟨by omega, by omega⟩
  have hkill : ∀ a b, Q.indicator o a = 1 → Q.indicator o b = -1 → False := fun a b ha hb ↦ by
    have h1 := hQ a; have h2 := hQ b; rw [ha] at h1; rw [hb] at h2
    have hgnz2 := ((o.isNowhereZeroFlow_def g).mp hg_nz).2
    fin_cases t
    · exact ht rfl
    · exact hgnz2 b (by rw [h2]; change (1 : ZMod 3) + (-1 : ℤ) • (1 : ZMod 3) = 0; decide)
    · exact hgnz2 a (by rw [h1]; change (1 : ZMod 3) + (1 : ℤ) • (2 : ZMod 3) = 0; decide)
  rcases hind_opp with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
  · exact hkill e₁ e₂ hi1 hi2
  · exact hkill e₂ e₁ hi2 hi1

/-- Negative witness 2: the 6-edge banana multigraph on `Bool` is NOT `ZMod 3`-flow-connected. -/
theorem not_isFlowConnected_banana_bool_fin_six_zmod_three :
    ¬ (Graph.banana false true (Set.univ : Set (Fin 6))).IsFlowConnected (ZMod 3) := by
  set G := Graph.banana false true (Set.univ : Set (Fin 6)); let o := bananaOrient 6
  rw [G.isFlowConnected_iff_of_orientation o (ZMod 3)]
  let f₁ : E(G) → ZMod 3 := fun _ ↦ 1
  let f₂ : E(G) → ZMod 3 := fun e ↦ if e.val.val < 3 then 1 else 2
  have hf₁ : o.IsNowhereZeroFlow f₁ := (o.isNowhereZeroFlow_def f₁).mpr
    ⟨(banana_isFlow_iff 6 f₁).mpr (by decide), fun _ ↦ by change (1 : ZMod 3) ≠ 0; decide⟩
  have hf₂ : o.IsNowhereZeroFlow f₂ := (o.isNowhereZeroFlow_def f₂).mpr
    ⟨(banana_isFlow_iff 6 f₂).mpr (by decide), fun ⟨i, _⟩ ↦ by
      change (if i.val < 3 then (1 : ZMod 3) else 2) ≠ 0; fin_cases i <;> decide⟩
  intro hconn; obtain ⟨p⟩ := hconn ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
  have hne : (⟨f₁, hf₁⟩ : {f : E(G) → ZMod 3 // o.IsNowhereZeroFlow f}) ≠ ⟨f₂, hf₂⟩ := fun heq ↦
    absurd (congrFun (congrArg Subtype.val heq) ⟨3, Set.mem_univ _⟩)
      (by change (1 : ZMod 3) ≠ 2; decide)
  have hnot : ∀ {u v : {f : E(G) → ZMod 3 // o.IsNowhereZeroFlow f}},
      (o.flowGraph (ZMod 3)).Walk u v → u = ⟨f₁, hf₁⟩ → v = ⟨f₁, hf₁⟩ := fun w hu ↦ by
    cases w with
    | nil => exact hu
    | cons hadj _ =>
      obtain ⟨t, ht⟩ := hu ▸ hadj; exact absurd ht (bananaSix_const_one_isolated_zmod_three _ t)
  exact hne (hnot p rfl).symm

/-- Negative witness 3: the 6-edge banana multigraph on `Bool` is NOT `3`-flow-connected. -/
theorem not_isKFlowConnected_banana_bool_fin_six_three :
    ¬ (Graph.banana false true (Set.univ : Set (Fin 6))).IsKFlowConnected 3 := by
  set G := Graph.banana false true (Set.univ : Set (Fin 6))
  let o := bananaOrient 6
  rw [G.isKFlowConnected_iff_of_orientation o 3]
  let red : ℤ →+ ZMod 3 := Int.castAddHom (ZMod 3)
  let F₁ : E(G) → ℤ := fun e ↦ if e.val.val < 2 then 2 else -1
  let F₂ : E(G) → ℤ := fun e ↦ if e.val.val < 3 then 1 else -1
  have hF₁ : o.IsIntKFlow 3 F₁ := (o.isIntKFlow_def 3 F₁).mpr
    ⟨(o.isNowhereZeroFlow_def F₁).mpr ⟨(banana_isFlow_iff 6 F₁).mpr (by decide), fun ⟨i, _⟩ ↦ by
        change (if i.val < 2 then (2 : ℤ) else -1) ≠ 0; fin_cases i <;> decide⟩,
      fun ⟨i, _⟩ ↦ by
        change |(if i.val < 2 then (2 : ℤ) else -1)| < (3 : ℕ); fin_cases i <;> decide⟩
  have hF₂ : o.IsIntKFlow 3 F₂ := (o.isIntKFlow_def 3 F₂).mpr
    ⟨(o.isNowhereZeroFlow_def F₂).mpr ⟨(banana_isFlow_iff 6 F₂).mpr (by decide), fun ⟨i, _⟩ ↦ by
        change (if i.val < 3 then (1 : ℤ) else -1) ≠ 0; fin_cases i <;> decide⟩,
      fun ⟨i, _⟩ ↦ by
        change |(if i.val < 3 then (1 : ℤ) else -1)| < (3 : ℕ); fin_cases i <;> decide⟩
  have hred_nz : ∀ (F : E(G) → ℤ), o.IsIntKFlow 3 F → o.IsNowhereZeroFlow (red ∘ F) := fun F hF ↦ by
    obtain ⟨hFnz, hFbd⟩ := (o.isIntKFlow_def 3 F).mp hF
    obtain ⟨hFflow, hFne⟩ := (o.isNowhereZeroFlow_def F).mp hFnz
    refine (o.isNowhereZeroFlow_def _).mpr ⟨hFflow.map red, fun e ↦ ?_⟩
    have := hFne e; have ⟨_, _⟩ := abs_lt.mp (hFbd e)
    rcases (show F e = -2 ∨ F e = -1 ∨ F e = 1 ∨ F e = 2 by omega) with h | h | h | h <;>
      simp only [Function.comp_apply, red, h] <;> decide
  have hF₁_red : ∀ e : E(G), red (F₁ e) = (2 : ZMod 3) := fun ⟨i, _⟩ ↦ by
    change Int.castAddHom (ZMod 3) (if i.val < 2 then (2 : ℤ) else -1) = 2; fin_cases i <;> decide
  have hstep : ∀ u v : {f : E(G) → ℤ // o.IsIntKFlow 3 f},
      (o.intFlowGraph 3).Adj u v → (∀ e, red (u.val e) = 2) → ∀ e, red (v.val e) = 2 := by
    rintro u v ⟨t, _, _, _, Q, hQ⟩ hu; by_cases ht0 : red t = 0
    · intro e; have h1 := congrArg red (hQ e)
      simp only [map_add, map_zsmul, ht0, zsmul_zero, add_zero] at h1; rw [h1, hu e]
    · exfalso
      have hu_eq : -(red ∘ u.val) = (fun _ : E(G) ↦ (1 : ZMod 3)) := funext fun e ↦ by
        simp only [Pi.neg_apply, Function.comp_apply, hu e]; decide
      exact bananaSix_const_one_isolated_zmod_three _ (-red t)
        ((o.isFlowStep_def (-red t) (fun _ ↦ (1 : ZMod 3)) (-(red ∘ v.val))).mpr
          ⟨hu_eq ▸ (hred_nz u.val u.property).neg, (hred_nz v.val v.property).neg,
            neg_ne_zero.mpr ht0, Q, fun e ↦ by
              have h1 := congrArg (fun x ↦ -red x) (hQ e)
              have hue : -red (u.val e) = (1 : ZMod 3) := by rw [hu e]; decide
              simpa only [Pi.neg_apply, Function.comp_apply, map_add, map_zsmul, neg_add_rev,
                ← zsmul_neg, hue, add_comm] using h1⟩)
  intro hconn; obtain ⟨p⟩ := hconn ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
  have hwalk : ∀ {u v : {f : E(G) → ℤ // o.IsIntKFlow 3 f}},
      (o.intFlowGraph 3).Walk u v → (∀ e, red (u.val e) = 2) → ∀ e, red (v.val e) = 2 := fun w ↦ by
    induction w with | nil => exact id | cons h _ ih => exact fun hu ↦ ih (hstep _ _ h hu)
  exact absurd (hwalk p hF₁_red ⟨0, Set.mem_univ _⟩) (by change (1 : ZMod 3) ≠ 2; decide)

end Witnesses

end Graph
