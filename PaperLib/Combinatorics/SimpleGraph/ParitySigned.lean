module

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.SimpleGraph.FactorCritical
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

import Mathlib.Data.Finset.SymmDiff

/-!
# Parity Signed Graphs, Vertex Switching, and the *rna* Number

This module develops signed simple graphs `σ : G.EdgeLabeling ℤˣ` on canonical `SimpleGraph V`,
vertex and vertex-set switching, balance, parity labelings and parity signed graphs (Acharya–
Kureethara 2021; Kang–Kureethara–Maji–Zaslavsky 2024), equicuts, and the *rna* number $\sigma^-(G)$:

1. **Signed graphs, negative edges, switching, and balance**:
   - All-positive signature `SimpleGraph.allPositiveSignature`, negative edge finset
     `SimpleGraph.negEdgeFinset`, and negative edge count `SimpleGraph.negEdgeCount`.
   - Vertex switching `SimpleGraph.switchVertex` and vertex-set switching `SimpleGraph.switchSet`
     with involution, commutativity, complement invariance, symmetric-difference composition, and
     the identity `negEdgeFinset (switchSet (allPositiveSignature G) S) = G.edgeBoundaryFinset S`.
   - Switching equivalence `SimpleGraph.IsSwitchingEquiv` characterized via `switchSet`.
   - Walk sign `SimpleGraph.Walk.sign`, its characterization via the parity of negative darts along
     the walk, and balanced signed graphs `SimpleGraph.IsBalanced`, with invariance of closed-walk
     signs and balance under vertex and vertex-set switching.
2. **Parity signed graphs**:
   - Bijective parity signature `SimpleGraph.paritySignature` from `f : V ≃ Fin (Fintype.card V)`
     together with `SimpleGraph.oddParitySet` and `SimpleGraph.evenParitySet`, their cardinalities,
     and the switching representation `paritySignature f = switchSet (allPositiveSignature G)
     (evenParitySet f)`.
   - The parity-signature predicate `SimpleGraph.IsParitySignature`, proving that every parity
     signed graph is balanced, the equicut switching characterization (Kang–Kureethara–Maji–
     Zaslavsky), and the two-vertex parity-switch step `SimpleGraph.IsParitySwitchStep` generating
     all parity signatures from any given parity signature.
3. **Equicuts and the *rna* number $\sigma^-(G)$**:
   - Harary sets `SimpleGraph.IsHararySet` and their cardinality characterization.
   - The *rna* number `SimpleGraph.rnaNumber` with equicut and Harary-set infimum characterizations,
     minimizer existence, isomorphism invariance, spanning-subgraph monotonicity, the
     edge-connectivity lower bounds `G.edgeConnectivity ≤ G.rnaNumber` and
     `SimpleGraph.le_rnaNumber_of_edgeConnectivity_eq_nat`, the Mader bridge for
     connected vertex-transitive graphs (`G.edgeConnectivity = G.degree v₀` and
     `G.degree v₀ ≤ G.rnaNumber`), the complete-graph formula
     `(⊤ : SimpleGraph V).rnaNumber = (Fintype.card V / 2) * ((Fintype.card V + 1) / 2)`, and
     concrete `[Nontrivial]` witnesses.

## Main declarations

* **Signed graphs, switching, and balance**:
  `SimpleGraph.allPositiveSignature`, `SimpleGraph.negEdgeFinset`, `SimpleGraph.negEdgeCount`,
  `SimpleGraph.switchVertex`, `SimpleGraph.switchSet`,
  `SimpleGraph.negEdgeFinset_switchSet_allPositive`,
  `SimpleGraph.negEdgeCount_switchSet_allPositive`,
  `SimpleGraph.IsSwitchingEquiv`, `SimpleGraph.isSwitchingEquiv_iff_exists_switchSet`,
  `SimpleGraph.Walk.sign`, `SimpleGraph.Walk.sign_eq_one_iff_even_countP_neg`,
  `SimpleGraph.Walk.sign_eq_neg_one_iff_odd_countP_neg`, `SimpleGraph.IsBalanced`,
  `SimpleGraph.isBalanced_allPositive`,
  `SimpleGraph.isBalanced_switchVertex_iff`, `SimpleGraph.isBalanced_switchSet_iff`.
* **Parity signed graphs**:
  `SimpleGraph.paritySignature`, `SimpleGraph.oddParitySet`, `SimpleGraph.evenParitySet`,
  `SimpleGraph.card_evenParitySet`, `SimpleGraph.card_oddParitySet`,
  `SimpleGraph.compl_evenParitySet`, `SimpleGraph.paritySignature_eq_switchSet_evenParitySet`,
  `SimpleGraph.IsParitySignature`, `SimpleGraph.IsParitySignature.isBalanced`,
  `SimpleGraph.isParitySignature_iff_exists_switchSet`, `SimpleGraph.IsParitySwitchStep`,
  `SimpleGraph.isParitySignature_iff_reflTransGen_isParitySwitchStep`.
* **Equicuts and the *rna* number**:
  `SimpleGraph.IsHararySet`, `SimpleGraph.isHararySet_iff_card_eq_half_or_compl`,
  `SimpleGraph.rnaNumber`, `SimpleGraph.rnaNumber_eq_sInf_edgeBoundaryFinset`,
  `SimpleGraph.rnaNumber_eq_sInf_harary`, `SimpleGraph.rnaNumber_le_card_edgeBoundaryFinset`,
  `SimpleGraph.rnaNumber_le_card_edgeBoundaryFinset_of_isHararySet`,
  `SimpleGraph.le_rnaNumber_iff`, `SimpleGraph.exists_card_edgeBoundaryFinset_eq_rnaNumber`,
  `SimpleGraph.exists_isParitySignature_negEdgeCount_eq_rnaNumber`, `SimpleGraph.Iso.rnaNumber_eq`,
  `SimpleGraph.rnaNumber_mono`, `SimpleGraph.edgeConnectivity_le_rnaNumber`,
  `SimpleGraph.le_rnaNumber_of_isEdgeConnected`,
  `SimpleGraph.le_rnaNumber_of_edgeConnectivity_eq_nat`,
  `SimpleGraph.card_edgeBoundaryFinset_eq_directedCutCard`,
  `SimpleGraph.IsVertexTransitive.edgeConnectivity_eq_degree`,
  `SimpleGraph.IsVertexTransitive.degree_le_rnaNumber`, `SimpleGraph.rnaNumber_top`.
* **Concrete `[Nontrivial]` witnesses**:
  `SimpleGraph.rnaNumber_top_fin_four`, `SimpleGraph.rnaNumber_top_fin_five`,
  `SimpleGraph.not_isParitySignature_allPositive_top_fin_three`,
  `SimpleGraph.isParitySignature_switchVertex_allPositive_top_fin_three`.

## References

* Deepak Sehrawat, Anil Kumar, Sweta Ahlawat, *On the rna number of powers of cycles*,
  arXiv:2309.08514 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Signed Graphs, Negative Edges, Switching, and Balance -/

section SignedSwitching

variable {V : Type*}

/-- The all-positive signature on a simple graph `G`, assigning `+1` to every edge. -/
def allPositiveSignature (G : SimpleGraph V) : G.EdgeLabeling ℤˣ := fun _ ↦ 1

/-- Definitional expansion of `SimpleGraph.allPositiveSignature`. -/
theorem allPositiveSignature_def (G : SimpleGraph V) :
    allPositiveSignature G = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem allPositiveSignature_apply (G : SimpleGraph V) (e : G.edgeSet) :
    allPositiveSignature G e = 1 := rfl

@[simp, grind =]
theorem allPositiveSignature_get (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (allPositiveSignature G).get u v h = 1 := rfl

/-- The finset of negative edges of a signed graph `(G, σ)`, consisting of all edges `e` of `G`
with `σ e = -1`. -/
def negEdgeFinset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : Finset (Sym2 V) :=
  (G.edgeFinset.attach.filter fun e ↦ σ ⟨e.val, mem_edgeFinset.mp e.property⟩ = -1).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional expansion of `SimpleGraph.negEdgeFinset`. -/
theorem negEdgeFinset_def [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) :
    negEdgeFinset σ =
      (G.edgeFinset.attach.filter fun e ↦ σ ⟨e.val, mem_edgeFinset.mp e.property⟩ = -1).map
        ⟨Subtype.val, Subtype.val_injective⟩ := rfl

/-- Membership characterization for `SimpleGraph.negEdgeFinset`. -/
@[simp, grind =]
theorem mem_negEdgeFinset_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {e : Sym2 V} :
    e ∈ negEdgeFinset σ ↔ ∃ h : e ∈ G.edgeSet, σ ⟨e, h⟩ = -1 := by
  simp only [negEdgeFinset_def, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, mem_edgeFinset]
  exact ⟨fun ⟨a, ha, hσ, hae⟩ ↦ hae ▸ ⟨ha, hσ⟩, fun ⟨he, hσ⟩ ↦ ⟨e, he, hσ, rfl⟩⟩

/-- Displayed-pair membership in `SimpleGraph.negEdgeFinset`. -/
theorem sym2_mem_negEdgeFinset_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {u v : V} :
    s(u, v) ∈ negEdgeFinset σ ↔ ∃ h : G.Adj u v, σ.get u v h = -1 := by
  simp only [mem_negEdgeFinset_iff, mem_edgeSet, EdgeLabeling.get_eq]

/-- The number of negative edges in a finite signed graph `(G, σ)`. -/
def negEdgeCount [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : ℕ := (negEdgeFinset σ).card

/-- Definitional expansion of `SimpleGraph.negEdgeCount`. -/
theorem negEdgeCount_def [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : negEdgeCount σ = (negEdgeFinset σ).card := rfl

/-- Vertex switching of a signed graph `(G, σ)` at a vertex `v`: negates the sign of every edge
incident to `v` and leaves all other edge signs unchanged. -/
def switchVertex {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ) (v : V) :
    G.EdgeLabeling ℤˣ := fun e ↦ if v ∈ e.val then -σ e else σ e

/-- Definitional expansion of `SimpleGraph.switchVertex`. -/
theorem switchVertex_def {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ) (v : V) :
    switchVertex σ v = fun e ↦ if v ∈ e.val then -σ e else σ e := rfl

@[simp, grind =]
theorem switchVertex_apply {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ) (v : V)
    (e : G.edgeSet) : switchVertex σ v e = if v ∈ e.val then -σ e else σ e := rfl

/-- Evaluation of `SimpleGraph.switchVertex` on an adjacent pair `u ~ v`. -/
theorem switchVertex_get {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ) (w : V)
    {u v : V} (h : G.Adj u v) :
    (switchVertex σ w).get u v h = if w = u ∨ w = v then -σ.get u v h else σ.get u v h := by
  simp only [EdgeLabeling.get_eq, switchVertex_apply, Sym2.mem_iff]

/-- Vertex switching at `v` is an involution. -/
@[simp, grind =]
theorem switchVertex_switchVertex {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ)
    (v : V) : switchVertex (switchVertex σ v) v = σ := by
  funext e; simp only [switchVertex_apply]; split_ifs <;> simp

/-- Vertex switching at two vertices commutes. -/
theorem switchVertex_comm {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ) (u v : V) :
    switchVertex (switchVertex σ u) v = switchVertex (switchVertex σ v) u := by
  funext e; simp only [switchVertex_apply]; split_ifs <;> simp

/-- Vertex-set switching of a signed graph `(G, σ)` at a finite vertex subset `S`: negates the sign
of every edge crossing `S` and leaves all other edge signs unchanged. -/
noncomputable def switchSet {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (S : Finset V) :
    G.EdgeLabeling ℤˣ := by
  classical
  exact fun e ↦ if e.val.Crosses (S : Set V) then -σ e else σ e

/-- Definitional expansion of `SimpleGraph.switchSet`. -/
theorem switchSet_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (S : Finset V) :
    switchSet σ S = fun e ↦ by
      classical
      exact if e.val.Crosses (S : Set V) then -σ e else σ e := rfl

@[simp, grind =]
theorem switchSet_apply {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (S : Finset V)
    (e : G.edgeSet) [Decidable (e.val.Crosses (S : Set V))] :
    switchSet σ S e = if e.val.Crosses (S : Set V) then -σ e else σ e := by
  rw [switchSet_def]; dsimp only; split_ifs <;> rfl

/-- Evaluation of `SimpleGraph.switchSet` on an adjacent pair `u ~ v`. -/
theorem switchSet_get {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (S : Finset V)
    {u v : V} (h : G.Adj u v) [Decidable ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S))] :
    (switchSet σ S).get u v h =
      if (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) then -σ.get u v h else σ.get u v h := by
  classical
  rw [EdgeLabeling.get_eq, switchSet_apply]
  simp only [Sym2.crosses_mk_iff, Finset.mem_coe, EdgeLabeling.get_eq]

/-- Switching at the empty vertex set does not change the signature. -/
@[simp, grind =]
theorem switchSet_empty {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) : switchSet σ ∅ = σ := by
  classical
  refine EdgeLabeling.ext_get fun _ _ _ ↦ by simp [switchSet_get]

/-- Switching at a singleton `{v}` agrees with vertex switching `switchVertex σ v`. -/
@[simp, grind =]
theorem switchSet_singleton {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ) (v : V) :
    switchSet σ {v} = switchVertex σ v := by
  classical
  refine EdgeLabeling.ext_get fun x y h ↦ ?_
  rw [switchSet_get, switchVertex_get]
  have hne : x ≠ y := G.ne_of_adj h
  by_cases hvx : v = x <;> by_cases hvy : v = y
  · exact (hne (hvx.symm.trans hvy)).elim
  · subst hvx; simp [hne, Ne.symm hne]
  · subst hvy; simp [hne, Ne.symm hne]
  · simp [Ne.symm hvx, Ne.symm hvy, hvx, hvy]

/-- Inserting a fresh vertex `v ∉ S` into a switching set composes with `switchVertex · v`. -/
theorem switchSet_insert_of_notMem {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ)
    {S : Finset V} {v : V} (hv : v ∉ S) :
    switchSet σ (insert v S) = switchVertex (switchSet σ S) v := by
  classical
  refine EdgeLabeling.ext_get fun x y h ↦ ?_
  rw [switchVertex_get, switchSet_get, switchSet_get]
  have hne : x ≠ y := G.ne_of_adj h
  by_cases hvx : v = x
  · subst hvx
    have hvy : v ≠ y := hne
    by_cases hy : y ∈ S <;> simp [hv, hvy, Ne.symm hvy, hy]
  · by_cases hvy : v = y
    · subst hvy
      by_cases hx : x ∈ S <;> simp [hv, hvx, Ne.symm hvx, hx]
    · by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
        simp [hvx, hvy, Ne.symm hvx, Ne.symm hvy, hx, hy]

/-- Erasing a vertex `v ∈ S` from a switching set composes with `switchVertex · v`. -/
theorem switchSet_erase_of_mem {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ)
    {S : Finset V} {v : V} (hv : v ∈ S) :
    switchSet σ (S.erase v) = switchVertex (switchSet σ S) v := by
  have hins : insert v (S.erase v) = S := Finset.insert_erase hv
  have hstep := switchSet_insert_of_notMem σ (Finset.notMem_erase v S)
  rw [hins] at hstep
  rw [hstep, switchVertex_switchVertex]

/-- Switching at the complement `Sᶜ` yields the same signature as switching at `S`. -/
@[simp, grind =]
theorem switchSet_compl [Fintype V] [DecidableEq V] {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    (S : Finset V) : switchSet σ Sᶜ = switchSet σ S := by
  classical
  funext e; rw [switchSet_apply, switchSet_apply]
  simp only [Finset.coe_compl, Sym2.crosses_compl]

/-- Successive vertex-set switchings compose via symmetric difference. -/
theorem switchSet_switchSet [DecidableEq V] {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    (S T : Finset V) : switchSet (switchSet σ S) T = switchSet σ (symmDiff S T) := by
  classical
  refine EdgeLabeling.ext_get fun x y _ ↦ ?_
  rw [switchSet_get, switchSet_get, switchSet_get]
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;>
    by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T <;>
    simp [Finset.mem_symmDiff, hxS, hyS, hxT, hyT]

/-- Switching the all-positive signature at `S` makes precisely the edge boundary of `S` negative.
-/
@[simp, grind =]
theorem negEdgeFinset_switchSet_allPositive [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Finset V) :
    negEdgeFinset (switchSet (allPositiveSignature G) S) = G.edgeBoundaryFinset S := by
  classical
  ext e; rw [mem_negEdgeFinset_iff, mem_edgeBoundaryFinset_iff]
  refine ⟨fun ⟨he, hneg⟩ ↦ ?_, fun ⟨he, hcross⟩ ↦ ⟨he, ?_⟩⟩
  · rw [switchSet_apply, allPositiveSignature_apply] at hneg
    by_cases hcr : e.Crosses (S : Set V)
    · exact ⟨he, hcr⟩
    · simp [hcr] at hneg
  · rw [switchSet_apply, allPositiveSignature_apply, ite_eq_left_iff]
    exact fun h ↦ (h hcross).elim

/-- Switching the all-positive signature at `S` produces `|(G.edgeBoundaryFinset S)|` negative
edges. -/
@[simp, grind =]
theorem negEdgeCount_switchSet_allPositive [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Finset V) :
    negEdgeCount (switchSet (allPositiveSignature G) S) = (G.edgeBoundaryFinset S).card := by
  rw [negEdgeCount_def, negEdgeFinset_switchSet_allPositive]

/-- Two signatures `σ` and `σ'` on `G` are *switching equivalent* if `σ'` is obtained from `σ` by
a finite sequence of single-vertex switchings. -/
def IsSwitchingEquiv {G : SimpleGraph V} [DecidableEq V] (σ σ' : G.EdgeLabeling ℤˣ) : Prop :=
  Relation.ReflTransGen (fun τ₁ τ₂ ↦ ∃ v : V, switchVertex τ₁ v = τ₂) σ σ'

/-- Definitional expansion of `SimpleGraph.IsSwitchingEquiv`. -/
theorem isSwitchingEquiv_def {G : SimpleGraph V} [DecidableEq V] (σ σ' : G.EdgeLabeling ℤˣ) :
    IsSwitchingEquiv σ σ' ↔
      Relation.ReflTransGen (fun τ₁ τ₂ ↦ ∃ v : V, switchVertex τ₁ v = τ₂) σ σ' := Iff.rfl

/-- Switching equivalence is characterized by switching at a single finite vertex subset `S`. -/
theorem isSwitchingEquiv_iff_exists_switchSet {G : SimpleGraph V} [DecidableEq V]
    {σ σ' : G.EdgeLabeling ℤˣ} :
    IsSwitchingEquiv σ σ' ↔ ∃ S : Finset V, switchSet σ S = σ' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨∅, switchSet_empty σ⟩
    | @tail _ _ _ hstep ih =>
      obtain ⟨S, rfl⟩ := ih; obtain ⟨v, rfl⟩ := hstep
      by_cases hv : v ∈ S
      · exact ⟨S.erase v, switchSet_erase_of_mem σ hv⟩
      · exact ⟨insert v S, switchSet_insert_of_notMem σ hv⟩
  · rintro ⟨S, rfl⟩
    induction S using Finset.induction_on with
    | empty => rw [switchSet_empty]; exact Relation.ReflTransGen.refl
    | @insert v S hv ih =>
      rw [switchSet_insert_of_notMem σ hv]; exact Relation.ReflTransGen.tail ih ⟨v, rfl⟩

/-- Switching equivalence is reflexive. -/
theorem isSwitchingEquiv_refl {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ) :
    IsSwitchingEquiv σ σ := Relation.ReflTransGen.refl

/-- Switching equivalence is symmetric. -/
theorem IsSwitchingEquiv.symm {G : SimpleGraph V} [DecidableEq V] {σ σ' : G.EdgeLabeling ℤˣ}
    (h : IsSwitchingEquiv σ σ') : IsSwitchingEquiv σ' σ := by
  obtain ⟨S, rfl⟩ := isSwitchingEquiv_iff_exists_switchSet.mp h
  exact isSwitchingEquiv_iff_exists_switchSet.mpr
    ⟨S, by rw [switchSet_switchSet, symmDiff_self, Finset.bot_eq_empty, switchSet_empty]⟩

/-- Switching equivalence is transitive. -/
theorem IsSwitchingEquiv.trans {G : SimpleGraph V} [DecidableEq V] {σ₁ σ₂ σ₃ : G.EdgeLabeling ℤˣ}
    (h₁₂ : IsSwitchingEquiv σ₁ σ₂) (h₂₃ : IsSwitchingEquiv σ₂ σ₃) :
    IsSwitchingEquiv σ₁ σ₃ := Relation.ReflTransGen.trans h₁₂ h₂₃

/-! ### 2. Walk Signs and Balanced Signed Graphs -/

/-- The sign of a walk `w` in a signed graph `(G, σ)`, defined as the product of edge signs along
`w`. -/
def Walk.sign {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) : ∀ {u v : V}, G.Walk u v → ℤˣ
  | _, _, .nil => 1
  | u, _, .cons h w => σ.get u _ h * w.sign σ

@[simp, grind =]
theorem Walk.sign_nil {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (u : V) :
    (Walk.nil : G.Walk u u).sign σ = 1 := rfl

@[simp, grind =]
theorem Walk.sign_cons {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) {u v w : V} (h : G.Adj u v)
    (p : G.Walk v w) : (Walk.cons h p).sign σ = σ.get u v h * p.sign σ := rfl

@[simp, grind =]
theorem Walk.sign_append {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : (p.append q).sign σ = p.sign σ * q.sign σ := by
  induction p with | nil => simp | cons _ _ ih => simp [ih, mul_assoc]

@[simp, grind =]
theorem Walk.sign_reverse {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) {u v : V}
    (p : G.Walk u v) : p.reverse.sign σ = p.sign σ := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [Walk.reverse_cons, Walk.sign_append, ih, Walk.sign_cons, Walk.sign_cons, Walk.sign_nil,
      mul_one, EdgeLabeling.get_comm, mul_comm]

/-- The sign of a walk `p` in `(G, σ)` is `+1` if and only if `p` traverses an even number of
negative darts (oriented edges with sign `-1`). -/
theorem Walk.sign_eq_one_iff_even_countP_neg {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    {u v : V} (p : G.Walk u v) :
    p.sign σ = 1 ↔ Even (p.darts.countP fun d ↦ decide (σ.get d.fst d.snd d.adj = -1)) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [Walk.sign_cons, Walk.darts_cons, List.countP_cons]
    rcases Int.units_eq_one_or (σ.get a b hab) with hσ | hσ
    · simp [hσ, ih]
    · have hsign : σ.get a b hab * q.sign σ = 1 ↔ ¬ q.sign σ = 1 := by
        rw [hσ]
        rcases Int.units_eq_one_or (q.sign σ) with hq | hq <;> simp [hq]
      have hcnt : (if decide (σ.get a b hab = -1) then 1 else 0) = 1 := by simp [hσ]
      rw [hsign, hcnt, Nat.even_add_one]
      exact not_congr ih

/-- The sign of a walk `p` in `(G, σ)` is `-1` if and only if `p` traverses an odd number of
negative darts (oriented edges with sign `-1`). -/
theorem Walk.sign_eq_neg_one_iff_odd_countP_neg {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    {u v : V} (p : G.Walk u v) :
    p.sign σ = -1 ↔ Odd (p.darts.countP fun d ↦ decide (σ.get d.fst d.snd d.adj = -1)) := by
  have hne : p.sign σ = -1 ↔ ¬ p.sign σ = 1 := by
    rcases Int.units_eq_one_or (p.sign σ) with h | h <;> simp [h]
  rw [hne, Walk.sign_eq_one_iff_even_countP_neg, Nat.not_even_iff_odd]

private lemma walk_sign_switchVertex_aux {G : SimpleGraph V} [DecidableEq V]
    (σ : G.EdgeLabeling ℤˣ) (x : V) {u v : V} (p : G.Walk u v) :
    p.sign (switchVertex σ x) =
      (if x = u then (-1 : ℤˣ) else 1) * (if x = v then (-1 : ℤˣ) else 1) * p.sign σ := by
  induction p with
  | @nil w =>
    by_cases hxw : x = w <;> simp [hxw]
  | @cons a b c hab q ih =>
    rw [Walk.sign_cons, Walk.sign_cons, ih, switchVertex_get]
    have hne : a ≠ b := G.ne_of_adj hab
    have h1 : (if x = a ∨ x = b then -σ.get a b hab else σ.get a b hab) =
        (if x = a then (-1 : ℤˣ) else 1) * (if x = b then (-1 : ℤˣ) else 1) * σ.get a b hab := by
      by_cases hxa : x = a
      · subst hxa; simp [hne]
      · by_cases hxb : x = b
        · subst hxb; simp [Ne.symm hne]
        · simp [hxa, hxb]
    have h2 : (if x = b then (-1 : ℤˣ) else 1) * (if x = b then (-1 : ℤˣ) else 1) = 1 := by
      by_cases hxb : x = b <;> simp [hxb]
    rw [h1]
    calc
      ((if x = a then (-1 : ℤˣ) else 1) * (if x = b then (-1 : ℤˣ) else 1) * σ.get a b hab) *
          (((if x = b then (-1 : ℤˣ) else 1) * (if x = c then (-1 : ℤˣ) else 1)) * q.sign σ)
        = (if x = a then (-1 : ℤˣ) else 1) *
            ((if x = b then (-1 : ℤˣ) else 1) * (if x = b then (-1 : ℤˣ) else 1)) *
            (if x = c then (-1 : ℤˣ) else 1) * (σ.get a b hab * q.sign σ) := by
          ac_rfl
      _ = (if x = a then (-1 : ℤˣ) else 1) * (if x = c then (-1 : ℤˣ) else 1) *
            (σ.get a b hab * q.sign σ) := by
          rw [h2, mul_one]

/-- Vertex switching preserves the sign of every closed walk. -/
@[simp, grind =]
theorem Walk.sign_switchVertex {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ)
    (v : V) {u : V} (w : G.Walk u u) :
    w.sign (switchVertex σ v) = w.sign σ := by
  rw [walk_sign_switchVertex_aux]
  by_cases hvu : v = u <;> simp [hvu]

/-- Vertex-set switching preserves the sign of every closed walk. -/
@[simp, grind =]
theorem Walk.sign_switchSet {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    (S : Finset V) {u : V} (w : G.Walk u u) :
    w.sign (switchSet σ S) = w.sign σ := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [switchSet_empty]
  | @insert v S hv ih =>
    rw [switchSet_insert_of_notMem σ hv, Walk.sign_switchVertex, ih]

/-- A signed graph `(G, σ)` is *balanced* if every cycle of `G` has sign `+1`. -/
def IsBalanced {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) : Prop :=
  ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.sign σ = 1

/-- Definitional expansion of `SimpleGraph.IsBalanced`. -/
theorem isBalanced_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    IsBalanced σ ↔ ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.sign σ = 1 := Iff.rfl

/-- Every walk in the all-positive signed graph has sign `+1`. -/
theorem Walk.sign_allPositive {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.sign (allPositiveSignature G) = 1 := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

/-- The all-positive signed graph `(G, +)` is balanced. -/
theorem isBalanced_allPositive (G : SimpleGraph V) : IsBalanced (allPositiveSignature G) :=
  fun _ c _ ↦ c.sign_allPositive

/-- Vertex switching preserves and reflects balance. -/
theorem isBalanced_switchVertex_iff {G : SimpleGraph V} [DecidableEq V]
    (σ : G.EdgeLabeling ℤˣ) (v : V) : IsBalanced (switchVertex σ v) ↔ IsBalanced σ := by
  simp only [isBalanced_def, Walk.sign_switchVertex]

/-- Vertex-set switching preserves and reflects balance. -/
theorem isBalanced_switchSet_iff {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (S : Finset V) :
    IsBalanced (switchSet σ S) ↔ IsBalanced σ := by
  simp only [isBalanced_def, Walk.sign_switchSet]

end SignedSwitching

/-! ### 3. Parity Labelings and Parity Signed Graphs -/

section ParitySigned

variable {V : Type*}

/-- The parity signature on `G` induced by a bijective vertex labeling `f : V ≃ Fin |V|`:
assigns `+1` to an edge `u ~ v` when `(f u).val` and `(f v).val` have the same parity
(equivalently, `f u + 1` and `f v + 1` in `{1, ..., |V|}` have the same parity), and `-1`
otherwise. -/
def paritySignature [Fintype V] {G : SimpleGraph V} (f : V ≃ Fin (Fintype.card V)) :
    G.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk (fun u v _ ↦ if (f u).val % 2 = (f v).val % 2 then 1 else -1)
    (fun u v _ ↦ by by_cases h : (f u).val % 2 = (f v).val % 2 <;> simp [h, eq_comm])

/-- Definitional expansion of `SimpleGraph.paritySignature`. -/
theorem paritySignature_def [Fintype V] {G : SimpleGraph V} (f : V ≃ Fin (Fintype.card V)) :
    paritySignature (G := G) f =
      EdgeLabeling.mk (fun u v _ ↦ if (f u).val % 2 = (f v).val % 2 then 1 else -1)
        (fun u v _ ↦ by by_cases h : (f u).val % 2 = (f v).val % 2 <;> simp [h, eq_comm]) := rfl

/-- Evaluation of `SimpleGraph.paritySignature` on an adjacent pair `u ~ v`. -/
@[simp, grind =]
theorem paritySignature_get [Fintype V] {G : SimpleGraph V} (f : V ≃ Fin (Fintype.card V))
    {u v : V} (h : G.Adj u v) :
    (paritySignature (G := G) f).get u v h =
      if (f u).val % 2 = (f v).val % 2 then 1 else -1 := rfl

/-- The odd-labeled vertex set of `f : V ≃ Fin |V|` under 1-based labels `i ↦ i + 1`,
consisting of vertices `v` with `(f v).val % 2 = 0` (i.e. `Odd ((f v).val + 1)`). -/
def oddParitySet [Fintype V] (f : V ≃ Fin (Fintype.card V)) : Finset V :=
  Finset.univ.filter fun v ↦ (f v).val % 2 = 0

/-- Definitional expansion of `SimpleGraph.oddParitySet`. -/
theorem oddParitySet_def [Fintype V] (f : V ≃ Fin (Fintype.card V)) :
    oddParitySet f = Finset.univ.filter fun v ↦ (f v).val % 2 = 0 := rfl

@[simp, grind =]
theorem mem_oddParitySet_iff [Fintype V] (f : V ≃ Fin (Fintype.card V)) (v : V) :
    v ∈ oddParitySet f ↔ (f v).val % 2 = 0 := by simp [oddParitySet_def]

/-- The even-labeled vertex set of `f : V ≃ Fin |V|` under 1-based labels `i ↦ i + 1`,
consisting of vertices `v` with `(f v).val % 2 = 1` (i.e. `Even ((f v).val + 1)`). -/
def evenParitySet [Fintype V] (f : V ≃ Fin (Fintype.card V)) : Finset V :=
  Finset.univ.filter fun v ↦ (f v).val % 2 = 1

/-- Definitional expansion of `SimpleGraph.evenParitySet`. -/
theorem evenParitySet_def [Fintype V] (f : V ≃ Fin (Fintype.card V)) :
    evenParitySet f = Finset.univ.filter fun v ↦ (f v).val % 2 = 1 := rfl

@[simp, grind =]
theorem mem_evenParitySet_iff [Fintype V] (f : V ≃ Fin (Fintype.card V)) (v : V) :
    v ∈ evenParitySet f ↔ (f v).val % 2 = 1 := by simp [evenParitySet_def]

private lemma card_fin_filter_mod_two_eq_one (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ i.val % 2 = 1).card = n / 2 := by
  rw [← Fintype.card_fin (n / 2), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (i : Fin n) hi ↦ (⟨i.val / 2, by
      have hi' : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n / 2)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a ha b hb heq
    have ha' : a.val % 2 = 1 := (Finset.mem_filter.mp ha).2
    have hb' : b.val % 2 = 1 := (Finset.mem_filter.mp hb).2
    have hval : a.val / 2 = b.val / 2 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨2 * j.val + 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- The complement of `evenParitySet f` is `oddParitySet f`. -/
@[simp, grind =]
theorem compl_evenParitySet [Fintype V] [DecidableEq V] (f : V ≃ Fin (Fintype.card V)) :
    (evenParitySet f)ᶜ = oddParitySet f := by
  ext v; simp only [Finset.mem_compl, mem_evenParitySet_iff, mem_oddParitySet_iff]; omega

/-- The cardinality of `evenParitySet f` is `⌊|V| / 2⌋`. -/
theorem card_evenParitySet [Fintype V] (f : V ≃ Fin (Fintype.card V)) :
    (evenParitySet f).card = Fintype.card V / 2 := by
  rw [← card_fin_filter_mod_two_eq_one (Fintype.card V)]
  refine Finset.card_bij (fun v _ ↦ f v) (fun v hv ↦ by simp [(mem_evenParitySet_iff f v).mp hv])
    (fun _ _ _ _ h ↦ f.injective h) fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨f.symm i, by simp [hi], f.apply_symm_apply i⟩

/-- The cardinality of `oddParitySet f` is `⌈|V| / 2⌉ = (|V| + 1) / 2`. -/
theorem card_oddParitySet [Fintype V] (f : V ≃ Fin (Fintype.card V)) :
    (oddParitySet f).card = (Fintype.card V + 1) / 2 := by
  classical
  have hsum : (evenParitySet f).card + (evenParitySet f)ᶜ.card = Fintype.card V :=
    Finset.card_add_card_compl (evenParitySet f)
  rw [compl_evenParitySet, card_evenParitySet] at hsum; omega

/-- The parity signature `paritySignature f` is obtained by switching the all-positive signature
at `evenParitySet f`. -/
theorem paritySignature_eq_switchSet_evenParitySet [Fintype V] {G : SimpleGraph V}
    (f : V ≃ Fin (Fintype.card V)) :
    paritySignature (G := G) f = switchSet (allPositiveSignature G) (evenParitySet f) := by
  classical
  refine EdgeLabeling.ext_get fun u v h ↦ ?_
  rw [paritySignature_get, switchSet_get, allPositiveSignature_get]
  simp only [mem_evenParitySet_iff]
  rcases Nat.mod_two_eq_zero_or_one (f u).val with hu | hu <;>
    rcases Nat.mod_two_eq_zero_or_one (f v).val with hv | hv <;> simp [hu, hv]

/-- A signature `σ` on a finite simple graph `G` is a *parity signature* if `σ = paritySignature f`
for some bijective vertex labeling `f : V ≃ Fin |V|`. -/
def IsParitySignature [Fintype V] {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) : Prop :=
  ∃ f : V ≃ Fin (Fintype.card V), paritySignature (G := G) f = σ

/-- Definitional expansion of `SimpleGraph.IsParitySignature`. -/
theorem isParitySignature_def [Fintype V] {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    IsParitySignature σ ↔ ∃ f : V ≃ Fin (Fintype.card V), paritySignature (G := G) f = σ := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsParitySignature`. -/
@[simp, grind =]
theorem isParitySignature_iff [Fintype V] {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    IsParitySignature σ ↔ ∃ f : V ≃ Fin (Fintype.card V), paritySignature (G := G) f = σ := Iff.rfl

/-- Every parity signed graph is balanced. -/
theorem IsParitySignature.isBalanced [Fintype V] {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (hσ : IsParitySignature σ) : IsBalanced σ := by
  classical
  obtain ⟨f, rfl⟩ := hσ
  rw [paritySignature_eq_switchSet_evenParitySet, isBalanced_switchSet_iff]
  exact isBalanced_allPositive G

private lemma exists_equiv_evenParitySet_eq [Fintype V] {S : Finset V}
    (hS : S.card = Fintype.card V / 2) :
    ∃ f : V ≃ Fin (Fintype.card V), evenParitySet f = S := by
  classical
  let E : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ i.val % 2 = 1
  have hE : E.card = Fintype.card V / 2 := card_fin_filter_mod_two_eq_one (Fintype.card V)
  have hcardE : Fintype.card S = Fintype.card E := by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hS.trans hE.symm
  have hcardC :
      Fintype.card (Sᶜ : Finset V) = Fintype.card (Eᶜ : Finset (Fin (Fintype.card V))) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl,
      Fintype.card_fin, hS, hE]
  obtain ⟨e₁⟩ := Fintype.card_eq.mp hcardE
  obtain ⟨e₂⟩ := Fintype.card_eq.mp hcardC
  let f : V ≃ Fin (Fintype.card V) :=
    { toFun := fun v ↦
        if hv : v ∈ S then (e₁ ⟨v, hv⟩).val else (e₂ ⟨v, Finset.mem_compl.mpr hv⟩).val
      invFun := fun i ↦
        if hi : i ∈ E then (e₁.symm ⟨i, hi⟩).val else (e₂.symm ⟨i, Finset.mem_compl.mpr hi⟩).val
      left_inv := fun v ↦ by
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceDIte]
          have hmem : (e₁ ⟨v, hv⟩).val ∈ E := (e₁ ⟨v, hv⟩).property
          simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [hv, ↓reduceDIte]
          have hnot : (e₂ ⟨v, Finset.mem_compl.mpr hv⟩).val ∉ E :=
            Finset.mem_compl.mp (e₂ ⟨v, Finset.mem_compl.mpr hv⟩).property
          simp only [hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun i ↦ by
        by_cases hi : i ∈ E
        · simp only [hi, ↓reduceDIte]
          have hmem : (e₁.symm ⟨i, hi⟩).val ∈ S := (e₁.symm ⟨i, hi⟩).property
          simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [hi, ↓reduceDIte]
          have hnot : (e₂.symm ⟨i, Finset.mem_compl.mpr hi⟩).val ∉ S :=
            Finset.mem_compl.mp (e₂.symm ⟨i, Finset.mem_compl.mpr hi⟩).property
          simp only [hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨f, ?_⟩
  ext v
  rw [mem_evenParitySet_iff]
  by_cases hv : v ∈ S
  · have hfmem : f v ∈ E := by
      simp only [f, Equiv.coe_fn_mk, hv, ↓reduceDIte]; exact (e₁ ⟨v, hv⟩).property
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hfmem
    exact iff_of_true hfmem hv
  · have hfnot : f v ∉ E := by
      simp only [f, Equiv.coe_fn_mk, hv, ↓reduceDIte]
      exact Finset.mem_compl.mp (e₂ ⟨v, Finset.mem_compl.mpr hv⟩).property
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hfnot
    exact iff_of_false hfnot hv

/-- **Equicut switching characterization of parity signed graphs** (Kang–Kureethara–Maji–Zaslavsky):
a signature `σ` on a finite simple graph `G` is a parity signature if and only if it is obtained by
switching `(G, +)` at a vertex subset `S` of size `⌊|V| / 2⌋`. -/
theorem isParitySignature_iff_exists_switchSet [Fintype V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} :
    IsParitySignature σ ↔
      ∃ S : Finset V, S.card = Fintype.card V / 2 ∧ switchSet (allPositiveSignature G) S = σ := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨evenParitySet f, card_evenParitySet f,
      (paritySignature_eq_switchSet_evenParitySet f).symm⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨f, hf⟩ := exists_equiv_evenParitySet_eq hS
    exact ⟨f, by rw [paritySignature_eq_switchSet_evenParitySet, hf]⟩

/-- A single *parity-switch step* transforms a parity signature `σ = paritySignature f` by switching
at one odd-labeled vertex `u ∈ oddParitySet f` and one even-labeled vertex `v ∈ evenParitySet f`.
-/
def IsParitySwitchStep [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (σ σ' : G.EdgeLabeling ℤˣ) : Prop :=
  ∃ (f : V ≃ Fin (Fintype.card V)) (u v : V),
    paritySignature (G := G) f = σ ∧
    u ∈ oddParitySet f ∧ v ∈ evenParitySet f ∧
    switchVertex (switchVertex σ u) v = σ'

/-- Definitional expansion of `SimpleGraph.IsParitySwitchStep`. -/
theorem isParitySwitchStep_def [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (σ σ' : G.EdgeLabeling ℤˣ) :
    IsParitySwitchStep σ σ' ↔
      ∃ (f : V ≃ Fin (Fintype.card V)) (u v : V),
        paritySignature (G := G) f = σ ∧
        u ∈ oddParitySet f ∧ v ∈ evenParitySet f ∧
        switchVertex (switchVertex σ u) v = σ' := Iff.rfl

private lemma isParitySignature_of_isParitySwitchStep [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ σ' : G.EdgeLabeling ℤˣ} (hstep : IsParitySwitchStep σ σ') :
    IsParitySignature σ' := by
  obtain ⟨f, u, v, rfl, hu, hv, rfl⟩ := hstep
  have hu_not : u ∉ evenParitySet f := by
    rw [← compl_evenParitySet, Finset.mem_compl] at hu
    exact hu
  let S' : Finset V := insert u ((evenParitySet f).erase v)
  have hu_not_er : u ∉ (evenParitySet f).erase v := fun h ↦ hu_not (Finset.mem_of_mem_erase h)
  have hS'_card : S'.card = Fintype.card V / 2 := by
    rw [Finset.card_insert_of_notMem hu_not_er, Finset.card_erase_of_mem hv, card_evenParitySet]
    have hpos : 0 < (evenParitySet f).card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [card_evenParitySet] at hpos
    omega
  refine isParitySignature_iff_exists_switchSet.mpr ⟨S', hS'_card, ?_⟩
  rw [paritySignature_eq_switchSet_evenParitySet]
  calc
    switchSet (allPositiveSignature G) S'
      = switchVertex (switchSet (allPositiveSignature G) ((evenParitySet f).erase v)) u :=
        switchSet_insert_of_notMem _ hu_not_er
    _ = switchVertex (switchVertex (switchSet (allPositiveSignature G) (evenParitySet f)) v) u := by
        rw [switchSet_erase_of_mem _ hv]
    _ = switchVertex (switchVertex (switchSet (allPositiveSignature G) (evenParitySet f)) u) v :=
        switchVertex_comm _ v u

private lemma reflTransGen_isParitySwitchStep_switchSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} :
    ∀ k : ℕ, ∀ S T : Finset V,
      S.card = Fintype.card V / 2 → T.card = Fintype.card V / 2 → (S \ T).card = k →
      Relation.ReflTransGen (IsParitySwitchStep (G := G))
        (switchSet (allPositiveSignature G) S) (switchSet (allPositiveSignature G) T)
  | 0, S, T, hS, hT, hk => by
    have hST : S = T := by
      have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
      exact Finset.eq_of_subset_of_card_le hsub (hT.trans hS.symm).le
    subst hST
    exact Relation.ReflTransGen.refl
  | k + 1, S, T, hS, hT, hk => by
    have hST_ne : (S \ T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hST_ne
    obtain ⟨hvS, hvT⟩ := Finset.mem_sdiff.mp hv
    have hTS_card : (T \ S).card = k + 1 := by
      have h1 : (S ∩ T).card + (S \ T).card = S.card := Finset.card_inter_add_card_sdiff S T
      have h2 : (T ∩ S).card + (T \ S).card = T.card := Finset.card_inter_add_card_sdiff T S
      rw [Finset.inter_comm] at h2
      omega
    have hTS_ne : (T \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hTS_ne
    obtain ⟨huT, huS⟩ := Finset.mem_sdiff.mp hu
    let S' : Finset V := insert u (S.erase v)
    have hu_not_er : u ∉ S.erase v := fun h ↦ huS (Finset.mem_of_mem_erase h)
    have hS'_card : S'.card = Fintype.card V / 2 := by
      rw [Finset.card_insert_of_notMem hu_not_er, Finset.card_erase_of_mem hvS, hS]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
      omega
    have hstep : IsParitySwitchStep (G := G)
        (switchSet (allPositiveSignature G) S) (switchSet (allPositiveSignature G) S') := by
      obtain ⟨f, hf⟩ := exists_equiv_evenParitySet_eq hS
      refine ⟨f, u, v, ?_, ?_, hf.symm ▸ hvS, ?_⟩
      · rw [paritySignature_eq_switchSet_evenParitySet, hf]
      · rw [← compl_evenParitySet, hf, Finset.mem_compl]
        exact huS
      · rw [switchVertex_comm, ← switchSet_erase_of_mem _ hvS,
          ← switchSet_insert_of_notMem _ hu_not_er]
    have hdiff_eq : S' \ T = (S \ T).erase v := by
      ext x
      simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxv, hxS⟩, hxT⟩
        · exact (hxT huT).elim
        · exact ⟨hxv, hxS, hxT⟩
      · rintro ⟨hxv, hxS, hxT⟩
        exact ⟨Or.inr ⟨hxv, hxS⟩, hxT⟩
    have hdiff_card : (S' \ T).card = k := by
      rw [hdiff_eq, Finset.card_erase_of_mem hv, hk]
      rfl
    exact Relation.ReflTransGen.head hstep
      (reflTransGen_isParitySwitchStep_switchSet k S' T hS'_card hT hdiff_card)

/-- **Two-vertex parity switching generates all parity signatures**
(Kang–Kureethara–Maji–Zaslavsky): starting from any parity signature `σ` on `G`, a signature `σ'`
is a parity signature if and only if it can be reached from `σ` by a finite sequence of
parity-switch steps. -/
theorem isParitySignature_iff_reflTransGen_isParitySwitchStep [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ σ' : G.EdgeLabeling ℤˣ} (hσ : IsParitySignature σ) :
    IsParitySignature σ' ↔ Relation.ReflTransGen IsParitySwitchStep σ σ' := by
  constructor
  · intro hσ'
    obtain ⟨S, hS, rfl⟩ := isParitySignature_iff_exists_switchSet.mp hσ
    obtain ⟨T, hT, rfl⟩ := isParitySignature_iff_exists_switchSet.mp hσ'
    exact reflTransGen_isParitySwitchStep_switchSet (S \ T).card S T hS hT rfl
  · intro hpath
    induction hpath with
    | refl => exact hσ
    | tail _ hstep _ => exact isParitySignature_of_isParitySwitchStep hstep

end ParitySigned

/-! ### 4. Equicuts, Harary Sets, and the *rna* Number $\sigma^-(G)$ -/

section RnaNumber

variable {V W : Type*}

/-- A vertex subset `S` of a finite type `V` is a *Harary set* (equicut side) if
`||S| - |Sᶜ|| ≤ 1`. -/
def IsHararySet [Fintype V] [DecidableEq V] (S : Finset V) : Prop :=
  Int.natAbs ((S.card : ℤ) - (Sᶜ.card : ℤ)) ≤ 1

/-- Definitional expansion of `SimpleGraph.IsHararySet`. -/
theorem isHararySet_def [Fintype V] [DecidableEq V] (S : Finset V) :
    IsHararySet S ↔ Int.natAbs ((S.card : ℤ) - (Sᶜ.card : ℤ)) ≤ 1 := Iff.rfl

/-- A subset `S` is a Harary set if and only if either `|S| = ⌊|V| / 2⌋` or `|Sᶜ| = ⌊|V| / 2⌋`. -/
theorem isHararySet_iff_card_eq_half_or_compl [Fintype V] [DecidableEq V] (S : Finset V) :
    IsHararySet S ↔ S.card = Fintype.card V / 2 ∨ Sᶜ.card = Fintype.card V / 2 := by
  have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  rw [isHararySet_def]
  omega

/-- The *rna* number $\sigma^-(G)$ of a finite simple graph `G`: the minimum number of negative
edges over all parity signatures of `G`. -/
noncomputable def rnaNumber [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {k : ℕ | ∃ σ : G.EdgeLabeling ℤˣ, IsParitySignature σ ∧ negEdgeCount σ = k}

/-- Definitional expansion of `SimpleGraph.rnaNumber`. -/
theorem rnaNumber_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.rnaNumber =
      sInf {k : ℕ | ∃ σ : G.EdgeLabeling ℤˣ, IsParitySignature σ ∧ negEdgeCount σ = k} := rfl

private lemma rnaNumber_set_eq_edgeBoundarySet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    {k : ℕ | ∃ σ : G.EdgeLabeling ℤˣ, IsParitySignature σ ∧ negEdgeCount σ = k} =
      {k : ℕ | ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
        (G.edgeBoundaryFinset S).card = k} := by
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨S, hS, rfl⟩ := isParitySignature_iff_exists_switchSet.mp hσ
    exact ⟨S, hS, (negEdgeCount_switchSet_allPositive S).symm⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨switchSet (allPositiveSignature G) S,
      isParitySignature_iff_exists_switchSet.mpr ⟨S, hS, rfl⟩,
      negEdgeCount_switchSet_allPositive S⟩

private lemma rnaNumber_edgeBoundarySet_nonempty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    {k : ℕ | ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      (G.edgeBoundaryFinset S).card = k}.Nonempty := by
  have hle : Fintype.card V / 2 ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; exact Nat.div_le_self _ _
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hle
  exact ⟨(G.edgeBoundaryFinset S).card, S, hS, rfl⟩

/-- **Equicut characterization of $\sigma^-(G)$**: `G.rnaNumber` is the minimum edge-boundary size
over all vertex subsets of cardinality `⌊|V| / 2⌋`. -/
theorem rnaNumber_eq_sInf_edgeBoundaryFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.rnaNumber =
      sInf {k : ℕ | ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
        (G.edgeBoundaryFinset S).card = k} := by
  rw [rnaNumber_def, rnaNumber_set_eq_edgeBoundarySet]

/-- **Harary-set characterization of $\sigma^-(G)$**: `G.rnaNumber` is the minimum edge-boundary
size over all Harary sets `S`. -/
theorem rnaNumber_eq_sInf_harary [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.rnaNumber =
      sInf {k : ℕ | ∃ S : Finset V, IsHararySet S ∧ (G.edgeBoundaryFinset S).card = k} := by
  rw [rnaNumber_eq_sInf_edgeBoundaryFinset]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, (isHararySet_iff_card_eq_half_or_compl S).mpr (Or.inl hS), rfl⟩
  · rintro ⟨S, hS, rfl⟩
    rcases (isHararySet_iff_card_eq_half_or_compl S).mp hS with h | h
    · exact ⟨S, h, rfl⟩
    · exact ⟨Sᶜ, h, by rw [edgeBoundaryFinset_compl]⟩

/-- Every subset `S` of cardinality `⌊|V| / 2⌋` gives an upper bound on `G.rnaNumber`. -/
theorem rnaNumber_le_card_edgeBoundaryFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hS : S.card = Fintype.card V / 2) :
    G.rnaNumber ≤ (G.edgeBoundaryFinset S).card := by
  rw [rnaNumber_eq_sInf_edgeBoundaryFinset]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- Every Harary set `S` gives an upper bound on `G.rnaNumber`. -/
theorem rnaNumber_le_card_edgeBoundaryFinset_of_isHararySet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : IsHararySet S) :
    G.rnaNumber ≤ (G.edgeBoundaryFinset S).card := by
  rw [rnaNumber_eq_sInf_harary]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- Lower-bound characterization of `G.rnaNumber`: `r ≤ G.rnaNumber` if and only if every subset of
size `⌊|V| / 2⌋` has edge boundary at least `r`. -/
theorem le_rnaNumber_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} :
    r ≤ G.rnaNumber ↔ ∀ S : Finset V, S.card = Fintype.card V / 2 →
      r ≤ (G.edgeBoundaryFinset S).card := by
  rw [rnaNumber_eq_sInf_edgeBoundaryFinset]
  constructor
  · intro hr S hS
    exact hr.trans (Nat.sInf_le ⟨S, hS, rfl⟩)
  · intro h
    refine le_csInf (rnaNumber_edgeBoundarySet_nonempty G) ?_
    rintro k ⟨S, hS, rfl⟩
    exact h S hS

/-- There exists a vertex subset `S` of cardinality `⌊|V| / 2⌋` attaining `G.rnaNumber`. -/
theorem exists_card_edgeBoundaryFinset_eq_rnaNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      (G.edgeBoundaryFinset S).card = G.rnaNumber := by
  rw [rnaNumber_eq_sInf_edgeBoundaryFinset]
  exact Nat.sInf_mem (rnaNumber_edgeBoundarySet_nonempty G)

/-- There exists a parity signature of `G` with exactly `G.rnaNumber` negative edges. -/
theorem exists_isParitySignature_negEdgeCount_eq_rnaNumber [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ σ : G.EdgeLabeling ℤˣ, IsParitySignature σ ∧ negEdgeCount σ = G.rnaNumber := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_card_edgeBoundaryFinset_eq_rnaNumber G
  exact ⟨switchSet (allPositiveSignature G) S,
    isParitySignature_iff_exists_switchSet.mpr ⟨S, hS, rfl⟩,
    (negEdgeCount_switchSet_allPositive S).trans hcard⟩

/-- Bridge between `SimpleGraph.edgeBoundaryFinset` and `SimpleGraph.directedCutCard`. -/
theorem card_edgeBoundaryFinset_eq_directedCutCard [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.edgeBoundaryFinset S).card = directedCutCard G S := by
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, directedCutCard_eq_sum_sdiff]

/-- Graph isomorphisms preserve the *rna* number. -/
theorem Iso.rnaNumber_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) : G.rnaNumber = H.rnaNumber := by
  classical
  have hcardVW : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  have hmap_card : ∀ S : Finset V,
      (H.edgeBoundaryFinset (S.map φ.toEquiv.toEmbedding)).card =
        (G.edgeBoundaryFinset S).card := fun S ↦ by
    rw [card_edgeBoundaryFinset_eq_directedCutCard, card_edgeBoundaryFinset_eq_directedCutCard,
      directedCutCard_map_iso]
  refine le_antisymm ?_ ?_
  · rw [le_rnaNumber_iff]
    intro T hT
    let S : Finset V := T.map φ.symm.toEquiv.toEmbedding
    have hS : S.card = Fintype.card V / 2 := by
      rw [Finset.card_map, hT, hcardVW]
    have hmapS : S.map φ.toEquiv.toEmbedding = T := by
      ext w
      simp only [S, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ by simpa [← h] using ht,
        fun hw ↦ ⟨φ.symm w, ⟨w, hw, rfl⟩, φ.apply_symm_apply w⟩⟩
    have hle := rnaNumber_le_card_edgeBoundaryFinset G hS
    rwa [← hmap_card S, hmapS] at hle
  · rw [le_rnaNumber_iff]
    intro S hS
    have hmapS : (S.map φ.toEquiv.toEmbedding).card = Fintype.card W / 2 := by
      rw [Finset.card_map, hS, hcardVW]
    have hle := rnaNumber_le_card_edgeBoundaryFinset H hmapS
    rwa [hmap_card S] at hle

/-- **Spanning-subgraph monotonicity**: if `H ≤ G`, then `H.rnaNumber ≤ G.rnaNumber`. -/
@[gcongr]
theorem rnaNumber_mono [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : H ≤ G) :
    H.rnaNumber ≤ G.rnaNumber := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_card_edgeBoundaryFinset_eq_rnaNumber G
  have hsub : H.edgeBoundaryFinset S ⊆ G.edgeBoundaryFinset S := fun e he ↦ by
    rw [mem_edgeBoundaryFinset_iff] at he ⊢
    exact ⟨edgeSet_mono h he.1, he.2⟩
  exact (rnaNumber_le_card_edgeBoundaryFinset H hS).trans
    ((Finset.card_le_card hsub).trans hcard.le)

/-- **Edge-connectivity lower bound** (natural form): if a finite graph `G` on at least two
vertices is `k`-edge-connected, then `k ≤ G.rnaNumber`. -/
theorem le_rnaNumber_of_isEdgeConnected [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (h : G.IsEdgeConnected k) :
    k ≤ G.rnaNumber := by
  classical
  rw [le_rnaNumber_iff]
  intro S hS
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
  exact h.le_card_edgeBoundaryFinset hS_ne hSc_ne

/-- **Edge-connectivity lower bound** (`ℕ∞` form): on a finite nontrivial vertex type,
`G.edgeConnectivity ≤ G.rnaNumber`. -/
theorem edgeConnectivity_le_rnaNumber [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeConnectivity ≤ (G.rnaNumber : ℕ∞) := by
  have hne : G.edgeConnectivity ≠ ⊤ :=
    G.edgeConnectivity_eq_top_iff.not.mpr (not_subsingleton V)
  lift G.edgeConnectivity to ℕ using hne with k hk
  have hconn : G.IsEdgeConnected k :=
    isEdgeConnected_iff_le_edgeConnectivity.mpr (by rw [hk])
  exact_mod_cast le_rnaNumber_of_isEdgeConnected hconn

/-- **Edge-connectivity lower bound** (finite natural value): if a finite graph `G` has finite edge
connectivity `G.edgeConnectivity = lam` (`lam : ℕ`), then `lam ≤ G.rnaNumber`. -/
theorem le_rnaNumber_of_edgeConnectivity_eq_nat [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℕ}
    (hlam : G.edgeConnectivity = lam) :
    lam ≤ G.rnaNumber := by
  have hne : G.edgeConnectivity ≠ ⊤ := hlam ▸ ENat.natCast_ne_top lam
  have : Nontrivial V :=
    not_subsingleton_iff_nontrivial.mp (G.edgeConnectivity_eq_top_iff.not.mp hne)
  have hle : (lam : ℕ∞) ≤ (G.rnaNumber : ℕ∞) := hlam ▸ edgeConnectivity_le_rnaNumber G
  exact_mod_cast hle

/-- **Mader's theorem in `edgeConnectivity` form**: every finite connected vertex-transitive
graph on at least two vertices has edge connectivity equal to its common vertex degree. -/
theorem IsVertexTransitive.edgeConnectivity_eq_degree [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (v₀ : V) : G.edgeConnectivity = G.degree v₀ := by
  classical
  refine le_antisymm (G.edgeConnectivity_le_degree v₀) ?_
  rw [← isEdgeConnected_iff_le_edgeConnectivity, isEdgeConnected_iff_forall_card_edgeBoundaryFinset]
  intro S hS hSc
  rw [card_edgeBoundaryFinset_eq_directedCutCard]
  exact hvt.degree_le_directedCutCard hconn v₀ hS hSc

/-- For every finite connected vertex-transitive graph on at least two vertices, the *rna* number
is at least the common vertex degree `G.degree v₀`. -/
theorem IsVertexTransitive.degree_le_rnaNumber [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (v₀ : V) : G.degree v₀ ≤ G.rnaNumber := by
  have hle : (G.degree v₀ : ℕ∞) ≤ (G.rnaNumber : ℕ∞) := by
    rw [← hvt.edgeConnectivity_eq_degree hconn v₀]
    exact edgeConnectivity_le_rnaNumber G
  exact_mod_cast hle

/-- **Complete graph evaluation** (Acharya–Kureethara): for the complete graph `⊤` on a finite
vertex type `V`, `rnaNumber ⊤ = ⌊|V| / 2⌋ * ⌈|V| / 2⌉`. -/
theorem rnaNumber_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).rnaNumber = (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) := by
  have hcut : ∀ S : Finset V,
      ((⊤ : SimpleGraph V).edgeBoundaryFinset S).card = S.card * Sᶜ.card := fun S ↦ by
    rw [card_edgeBoundaryFinset_eq_directedCutCard, directedCutCard_def]
    have hfilt : ((S ×ˢ Sᶜ).filter fun p : V × V ↦ (⊤ : SimpleGraph V).Adj p.1 p.2) = S ×ˢ Sᶜ := by
      refine Finset.filter_true_of_mem fun ⟨u, v⟩ hp ↦ ?_
      simp only [Finset.mem_product, Finset.mem_compl] at hp
      exact fun (huv : u = v) ↦ hp.2 (huv ▸ hp.1)
    rw [hfilt, Finset.card_product]
  have heq : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      ((⊤ : SimpleGraph V).edgeBoundaryFinset S).card =
        (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) := fun S hS ↦ by
    rw [hcut S, hS, Finset.card_compl, hS]
    congr 1
    omega
  obtain ⟨S₀, hS₀, hcard₀⟩ := exists_card_edgeBoundaryFinset_eq_rnaNumber (⊤ : SimpleGraph V)
  rw [← hcard₀, heq S₀ hS₀]

end RnaNumber

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete evaluation: the *rna* number of `K_4` is `4`. -/
theorem rnaNumber_top_fin_four : (⊤ : SimpleGraph (Fin 4)).rnaNumber = 4 := by
  rw [rnaNumber_top]; simp

/-- Concrete evaluation: the *rna* number of `K_5` is `6`. -/
theorem rnaNumber_top_fin_five : (⊤ : SimpleGraph (Fin 5)).rnaNumber = 6 := by
  rw [rnaNumber_top]; simp

/-- Negative `[Nontrivial]` witness: the all-positive signature on `K_3` is not a parity signature,
because any vertex subset `S ⊆ Fin 3` of size `⌊3 / 2⌋ = 1` has `2` crossing edges in `K_3`. -/
theorem not_isParitySignature_allPositive_top_fin_three :
    ¬ IsParitySignature (allPositiveSignature (⊤ : SimpleGraph (Fin 3))) := by
  intro h
  obtain ⟨S, hS, hswitch⟩ := isParitySignature_iff_exists_switchSet.mp h
  have h0 : negEdgeCount (allPositiveSignature (⊤ : SimpleGraph (Fin 3))) = 0 := by
    rw [negEdgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨_, hneg⟩ := mem_negEdgeFinset_iff.mp he
    simp at hneg
  have hcnt : ((⊤ : SimpleGraph (Fin 3)).edgeBoundaryFinset S).card = 0 := by
    rw [← negEdgeCount_switchSet_allPositive S, hswitch, h0]
  have hS1 : S.card = 1 := by simpa using hS
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS1
  have hdeg : ((⊤ : SimpleGraph (Fin 3)).edgeBoundaryFinset {v}).card = 2 := by
    rw [card_edgeBoundaryFinset_eq_directedCutCard, directedCutCard_singleton,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (⊤ : SimpleGraph (Fin 3)).neighborFinset v = Finset.univ.erase v := by
      ext x
      simp [ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  omega

/-- Positive `[Nontrivial]` witness: switching the all-positive signature on `K_3` at vertex `0`
yields a parity signature. -/
theorem isParitySignature_switchVertex_allPositive_top_fin_three :
    IsParitySignature (switchVertex (allPositiveSignature (⊤ : SimpleGraph (Fin 3))) 0) := by
  refine isParitySignature_iff_exists_switchSet.mpr ⟨{0}, by simp, ?_⟩
  rw [switchSet_singleton]

end Witnesses

end SimpleGraph
