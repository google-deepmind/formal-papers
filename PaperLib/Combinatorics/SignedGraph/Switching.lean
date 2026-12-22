/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.Basic

/-!
# Switching Equivalence, Walk Signs, Harary's Balance Theorem, and Digon Graphs

This module equips `Graph.Sign` with its multiplicative `CommGroup` (`ℤ/2ℤ`) and `InvolutiveNeg`
structure, defines `SignedGraph.allPos`, `SignedGraph.allNeg`, `SignedGraph.neg`,
`SignedGraph.IsSignedSubgraph`, `SignedGraph.Hom`, and `SignedGraph.Iso`, develops vertex-subset
switching (`SignedGraph.switch`, `SignedGraph.SwitchingEquiv`), walk signs (`SignedGraph.walkSign`),
and balance (`SignedGraph.IsBalancedCircle`, `SignedGraph.IsBalanced`), proves **Harary's balance
theorem** on arbitrary multigraphs without finiteness assumptions, and constructs the signed digon
graph (`SignedGraph.digonGraph`).

## Main declarations

* `Graph.Sign.mul`, `Graph.Sign.instCommGroup`, `Graph.Sign.instInvolutiveNeg`,
  `Graph.Sign.one_eq_pos`, `Graph.Sign.inv_eq_self`, `Graph.Sign.mul_self_eq_pos`,
  `Graph.Sign.neg_pos`, `Graph.Sign.neg_neg`, `Graph.Sign.neg_eq_neg_mul`, `Graph.Sign.mul_neg`,
  `Graph.Sign.neg_mul`: algebraic `ℤ/2ℤ` and sign-flip API on `Graph.Sign`.
* `SignedGraph.allPos`, `SignedGraph.allNeg`, `SignedGraph.neg`, `SignedGraph.IsSignedSubgraph`,
  `SignedGraph.Hom`, `SignedGraph.Iso`: signed constructions, subgraphs, and morphisms.
* `SignedGraph.switch`, `Graph.edgeCut_singleton_eq_incidenceSet`,
  `SignedGraph.sign_switch_singleton_of_loopless`, `SignedGraph.SwitchingEquiv`: switching and
  switching equivalence.
* `SignedGraph.walkSign`, `SignedGraph.IsBalancedCircle`, `SignedGraph.IsBalanced`,
  `SignedGraph.isBalanced_switch_iff`, `SignedGraph.isBalanced_iff_switchingEquiv_allPos`,
  `SignedGraph.isBalanced_iff_exists_bipartition`, `SignedGraph.IsBalanced.isClusterable`: walk
  signs, balance, and Harary's theorem.
* `SignedGraph.digonGraph`, `SignedGraph.homDigonGraph`, `SignedGraph.digonGraphSwitchIso`,
  `SignedGraph.digonGraphIsoOfGraphIso`: signed digon graph and invariance results.
* `SignedGraph.isBalanced_balancedTriangle`, `SignedGraph.not_isBalanced_weaklyNegTriangle`,
  `SignedGraph.allNegTriangle`, `SignedGraph.not_isBalanced_allNegTriangle`,
  `SignedGraph.isClusterable_allNegTriangle`: concrete witnesses on `K₃`.

## Source correspondence

None (reusable infrastructure extending `PaperLib.Combinatorics.SignedGraph.Basic`).

## References

* Ebode Atangana Pie Desire, *Circular chromatic number of Cartesian product of signed graphs*,
  arXiv:2404.06360 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Graph Sym2

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace Graph

namespace Sign

/-! ### Algebraic Structure on `Graph.Sign` -/

/-- Multiplication of edge signs: `.pos` is the identity and `.neg * .neg = .pos`. -/
def mul : Sign → Sign → Sign
  | .pos, s => s | .neg, .pos => .neg | .neg, .neg => .pos

/-- The multiplicative identity `.pos` on `Graph.Sign`. -/
instance instOne : One Sign := ⟨.pos⟩

/-- Multiplication on `Graph.Sign` given by `Graph.Sign.mul`. -/
instance instMul : Mul Sign := ⟨mul⟩

/-- Inversion on `Graph.Sign` (every sign is self-inverse). -/
instance instInv : Inv Sign := ⟨id⟩

/-- The multiplicative commutative group `ℤ/2ℤ` on `Graph.Sign` with identity `.pos`. -/
instance instCommGroup : CommGroup Sign where
  div := mul; npow := npowRec; zpow := zpowRec
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  div_eq_mul_inv a b := by cases a <;> cases b <;> rfl

/-- Involutive sign negation on `Graph.Sign`, swapping `.pos` and `.neg`. -/
instance instInvolutiveNeg : InvolutiveNeg Sign where
  neg | .pos => .neg | .neg => .pos
  neg_neg s := by cases s <;> rfl

/-- Definitional unfolding of multiplication on `Graph.Sign`. -/
theorem mul_def (s t : Sign) : s * t = mul s t := rfl

/-- The multiplicative identity of `Graph.Sign` is `.pos`. -/
@[simp] theorem one_eq_pos : (1 : Sign) = .pos := rfl

/-- Every element of `Graph.Sign` is its own multiplicative inverse. -/
@[simp] theorem inv_eq_self (s : Sign) : s⁻¹ = s := rfl

/-- Squaring any sign yields `.pos`. -/
@[simp] theorem mul_self_eq_pos (s : Sign) : s * s = .pos := by cases s <;> rfl

/-- Multiplying on the left by `.pos` is the identity. -/
@[simp] theorem pos_mul (s : Sign) : .pos * s = s := rfl

/-- Multiplying on the right by `.pos` is the identity. -/
@[simp] theorem mul_pos (s : Sign) : s * .pos = s := by cases s <;> rfl

/-- Negating `.pos` yields `.neg`. -/
@[simp] theorem neg_pos : -Sign.pos = .neg := rfl

/-- Negating `.neg` yields `.pos`. -/
@[simp] theorem neg_neg : -Sign.neg = .pos := rfl

/-- Negating a sign equals multiplying on the left by `.neg`. -/
theorem neg_eq_neg_mul (s : Sign) : -s = .neg * s := by cases s <;> rfl

/-- Multiplication on `Graph.Sign` commutes with right negation. -/
theorem mul_neg (s t : Sign) : s * (-t) = -(s * t) := by cases s <;> cases t <;> rfl

/-- Multiplication on `Graph.Sign` commutes with left negation. -/
theorem neg_mul (s t : Sign) : (-s) * t = -(s * t) := by cases s <;> cases t <;> rfl

/-- Negating both factors of a product leaves the product unchanged. -/
theorem neg_mul_neg (s t : Sign) : (-s) * (-t) = s * t := by cases s <;> cases t <;> rfl

/-- A product of two signs is `.pos` iff the signs are equal. -/
theorem mul_eq_pos_iff {s t : Sign} : s * t = .pos ↔ s = t := by cases s <;> cases t <;> simp

/-- A product of two signs is `.neg` iff the signs are distinct. -/
theorem mul_eq_neg_iff {s t : Sign} : s * t = .neg ↔ s ≠ t := by cases s <;> cases t <;> simp

end Sign

/-- On a loopless multigraph, the edge cut of `{v}` equals the incidence set of `v`. -/
theorem edgeCut_singleton_eq_incidenceSet {α : Type u} {β : Type v} {G : Graph α β} [G.Loopless]
    (v : α) : G.edgeCut {v} = G.incidenceSet v := by
  ext e; simp only [mem_edgeCut_iff, mem_singleton_iff, mem_incidenceSet, Inc]
  exact ⟨fun ⟨_, y, hxy, hxv, _⟩ ↦ ⟨y, hxv ▸ hxy⟩,
    fun ⟨y, hvy⟩ ↦ ⟨v, y, hvy, rfl, fun h ↦ G.not_isLoopAt e v (h ▸ hvy)⟩⟩

end Graph

namespace SignedGraph

/-! ### Signed Constructions, Subgraphs, and Morphisms -/

section Constructions

variable {α : Type u} {β : Type v} (G : Graph α β) (Sg Sg₁ Sg₂ Sg₃ : SignedGraph α β)

/-- The all-positive signed multigraph on `G`. -/
def allPos : SignedGraph α β := ⟨G, fun _ ↦ .pos⟩

/-- Definitional unfolding of `SignedGraph.allPos`. -/
theorem allPos_def : allPos G = ⟨G, fun _ ↦ .pos⟩ := rfl

/-- The underlying multigraph of `allPos G` is `G`. -/
@[simp] theorem graph_allPos : (allPos G).graph = G := rfl

/-- Every edge label of `allPos G` has sign `.pos`. -/
@[simp] theorem sign_allPos (e : β) : (allPos G).sign e = .pos := rfl

/-- The positive edge set of `allPos G` is `E(G)`. -/
@[simp] theorem posEdgeSet_allPos : (allPos G).posEdgeSet = E(G) := by ext; simp

/-- The negative edge set of `allPos G` is empty. -/
@[simp] theorem negEdgeSet_allPos : (allPos G).negEdgeSet = ∅ := by ext; simp

/-- The positive subgraph of `allPos G` is `G`. -/
@[simp] theorem posGraph_allPos : (allPos G).posGraph = G := by ext <;> simp

/-- The all-negative signed multigraph on `G`. -/
def allNeg : SignedGraph α β := ⟨G, fun _ ↦ .neg⟩

/-- Definitional unfolding of `SignedGraph.allNeg`. -/
theorem allNeg_def : allNeg G = ⟨G, fun _ ↦ .neg⟩ := rfl

/-- The underlying multigraph of `allNeg G` is `G`. -/
@[simp] theorem graph_allNeg : (allNeg G).graph = G := rfl

/-- Every edge label of `allNeg G` has sign `.neg`. -/
@[simp] theorem sign_allNeg (e : β) : (allNeg G).sign e = .neg := rfl

/-- The positive edge set of `allNeg G` is empty. -/
@[simp] theorem posEdgeSet_allNeg : (allNeg G).posEdgeSet = ∅ := by ext; simp

/-- The negative edge set of `allNeg G` is `E(G)`. -/
@[simp] theorem negEdgeSet_allNeg : (allNeg G).negEdgeSet = E(G) := by ext; simp

/-- Negation of a signed multigraph, retaining `Sg.graph` and flipping every edge sign. -/
def neg : SignedGraph α β := ⟨Sg.graph, fun e ↦ -Sg.sign e⟩

/-- Definitional unfolding of `SignedGraph.neg`. -/
theorem neg_def : Sg.neg = ⟨Sg.graph, fun e ↦ -Sg.sign e⟩ := rfl

/-- The underlying multigraph of `Sg.neg` is `Sg.graph`. -/
@[simp] theorem graph_neg : Sg.neg.graph = Sg.graph := rfl

/-- Each edge sign of `Sg.neg` is the negated edge sign of `Sg`. -/
@[simp] theorem sign_neg (e : β) : Sg.neg.sign e = -Sg.sign e := rfl

/-- The positive edge set of `Sg.neg` equals `Sg.negEdgeSet`. -/
@[simp] theorem posEdgeSet_neg : Sg.neg.posEdgeSet = Sg.negEdgeSet := by
  ext e; simp only [mem_posEdgeSet_iff, graph_neg, sign_neg, mem_negEdgeSet_iff]
  cases Sg.sign e <;> simp

/-- The negative edge set of `Sg.neg` equals `Sg.posEdgeSet`. -/
@[simp] theorem negEdgeSet_neg : Sg.neg.negEdgeSet = Sg.posEdgeSet := by
  ext e; simp only [mem_negEdgeSet_iff, graph_neg, sign_neg, mem_posEdgeSet_iff]
  cases Sg.sign e <;> simp

/-- Negating a signed multigraph twice recovers `Sg`. -/
@[simp] theorem neg_neg : Sg.neg.neg = Sg := by ext <;> simp

/-- Negating `allPos G` yields `allNeg G`. -/
@[simp] theorem neg_allPos : (allPos G).neg = allNeg G := by ext <;> simp

/-- Negating `allNeg G` yields `allPos G`. -/
@[simp] theorem neg_allNeg : (allNeg G).neg = allPos G := by ext <;> simp

/-- `Sg₁` is a signed subgraph of `Sg₂` if `Sg₁.graph ≤ Sg₂.graph` and signs agree on edges. -/
def IsSignedSubgraph : Prop :=
  Sg₁.graph ≤ Sg₂.graph ∧ ∀ e ∈ E(Sg₁.graph), Sg₁.sign e = Sg₂.sign e

/-- Definitional unfolding of `SignedGraph.IsSignedSubgraph`. -/
theorem isSignedSubgraph_def :
    Sg₁.IsSignedSubgraph Sg₂ ↔
      Sg₁.graph ≤ Sg₂.graph ∧ ∀ e ∈ E(Sg₁.graph), Sg₁.sign e = Sg₂.sign e := Iff.rfl
variable {Sg₁ Sg₂ Sg₃}
/-- The underlying graph of a signed subgraph is a subgraph of the ambient graph. -/
theorem IsSignedSubgraph.graph_le (h : Sg₁.IsSignedSubgraph Sg₂) : Sg₁.graph ≤ Sg₂.graph := h.1

/-- Edge signs of a signed subgraph agree with the ambient signed graph on `E(Sg₁.graph)`. -/
theorem IsSignedSubgraph.sign_eq (h : Sg₁.IsSignedSubgraph Sg₂) {e : β}
    (he : e ∈ E(Sg₁.graph)) : Sg₁.sign e = Sg₂.sign e := h.2 e he

/-- `IsSignedSubgraph` is reflexive. -/
@[refl] theorem IsSignedSubgraph.refl : Sg.IsSignedSubgraph Sg := ⟨le_rfl, fun _ _ ↦ rfl⟩

/-- `IsSignedSubgraph` is transitive. -/
@[trans] theorem IsSignedSubgraph.trans (h₁₂ : Sg₁.IsSignedSubgraph Sg₂)
    (h₂₃ : Sg₂.IsSignedSubgraph Sg₃) : Sg₁.IsSignedSubgraph Sg₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun e he ↦ (h₁₂.2 e he).trans (h₂₃.2 e (h₁₂.1.edgeSet_mono he))⟩

/-- Deleting an edge set `F` yields a signed subgraph of `Sg`. -/
theorem deleteEdges_isSignedSubgraph (F : Set β) : (Sg.deleteEdges F).IsSignedSubgraph Sg :=
  ⟨Graph.deleteEdges_le, fun _ _ ↦ rfl⟩

end Constructions

section Morphisms

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
variable {α₃ : Type u₃} {β₃ : Type v₃}
variable {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} {Sg₃ : SignedGraph α₃ β₃}

/-- A homomorphism `Sg₁ → Sg₂` is a multigraph homomorphism preserving signs on actual edges. -/
@[ext]
structure Hom (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) where
  /-- The underlying multigraph homomorphism. -/
  toGraphHom : Sg₁.graph.Hom Sg₂.graph
  /-- Edge signs are preserved on actual edges of `Sg₁.graph`. -/
  map_sign : ∀ e : E(Sg₁.graph), Sg₂.sign (toGraphHom.edgeFun e).val = Sg₁.sign e.val

namespace Hom

/-- The identity homomorphism on a signed multigraph. -/
def id (Sg : SignedGraph α₁ β₁) : Sg.Hom Sg where
  toGraphHom := Graph.Hom.id Sg.graph; map_sign _ := by simp

/-- The underlying graph homomorphism of `Hom.id Sg` is `Graph.Hom.id Sg.graph`. -/
@[simp] theorem id_toGraphHom (Sg : SignedGraph α₁ β₁) :
    (Hom.id Sg).toGraphHom = Graph.Hom.id Sg.graph := rfl

/-- Composition of signed multigraph homomorphisms. -/
def comp (ψ : Sg₂.Hom Sg₃) (φ : Sg₁.Hom Sg₂) : Sg₁.Hom Sg₃ where
  toGraphHom := ψ.toGraphHom.comp φ.toGraphHom
  map_sign e := by
    rw [Graph.Hom.comp_edgeFun]
    exact (ψ.map_sign (φ.toGraphHom.edgeFun e)).trans (φ.map_sign e)

/-- The underlying graph homomorphism of `ψ.comp φ` is `ψ.toGraphHom.comp φ.toGraphHom`. -/
@[simp] theorem comp_toGraphHom (ψ : Sg₂.Hom Sg₃) (φ : Sg₁.Hom Sg₂) :
    (ψ.comp φ).toGraphHom = ψ.toGraphHom.comp φ.toGraphHom := rfl

/-- Left identity law for signed multigraph homomorphism composition. -/
@[simp] theorem id_comp (φ : Sg₁.Hom Sg₂) : (Hom.id Sg₂).comp φ = φ := by ext <;> simp

/-- Right identity law for signed multigraph homomorphism composition. -/
@[simp] theorem comp_id (φ : Sg₁.Hom Sg₂) : φ.comp (Hom.id Sg₁) = φ := by ext <;> simp

/-- Associativity of signed multigraph homomorphism composition. -/
theorem comp_assoc {α₄ : Type*} {β₄ : Type*} {Sg₄ : SignedGraph α₄ β₄}
    (χ : Sg₃.Hom Sg₄) (ψ : Sg₂.Hom Sg₃) (φ : Sg₁.Hom Sg₂) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext <;> simp [Graph.Hom.comp_assoc]

/-- Canonical inclusion homomorphism associated to `Sg₁.IsSignedSubgraph Sg₂`. -/
def ofIsSignedSubgraph {Sg₁ Sg₂ : SignedGraph α₁ β₁} (h : Sg₁.IsSignedSubgraph Sg₂) :
    Sg₁.Hom Sg₂ where
  toGraphHom := Graph.Hom.ofLE h.1
  map_sign e := by rw [Graph.Hom.ofLE_edgeFun]; exact (h.2 e.val e.property).symm

/-- The underlying graph homomorphism of `Hom.ofIsSignedSubgraph h` is `Graph.Hom.ofLE h.1`. -/
@[simp] theorem ofIsSignedSubgraph_toGraphHom {Sg₁ Sg₂ : SignedGraph α₁ β₁}
    (h : Sg₁.IsSignedSubgraph Sg₂) :
    (ofIsSignedSubgraph h).toGraphHom = Graph.Hom.ofLE h.1 := rfl

/-- Sign preservation for an actual edge given explicit membership `e ∈ E(Sg₁.graph)`. -/
theorem map_sign_of_mem (φ : Sg₁.Hom Sg₂) {e : β₁} (he : e ∈ E(Sg₁.graph)) :
    Sg₂.sign (φ.toGraphHom.edgeFun ⟨e, he⟩).val = Sg₁.sign e := φ.map_sign ⟨e, he⟩

end Hom

/-- An isomorphism `Sg₁ ≃ Sg₂` is a multigraph isomorphism preserving signs on actual edges. -/
@[ext]
structure Iso (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) where
  /-- The underlying multigraph isomorphism. -/
  toGraphIso : Sg₁.graph.Iso Sg₂.graph
  /-- Edge signs are preserved on actual edges of `Sg₁.graph`. -/
  map_sign : ∀ e : E(Sg₁.graph), Sg₂.sign (toGraphIso.edgeEquiv e).val = Sg₁.sign e.val

namespace Iso

/-- The identity isomorphism of a signed multigraph. -/
@[refl] def refl (Sg : SignedGraph α₁ β₁) : Sg.Iso Sg where
  toGraphIso := Graph.Iso.refl Sg.graph; map_sign _ := by simp

/-- The inverse of a signed multigraph isomorphism. -/
@[symm] def symm (Φ : Sg₁.Iso Sg₂) : Sg₂.Iso Sg₁ where
  toGraphIso := Φ.toGraphIso.symm
  map_sign e := by
    rw [Graph.Iso.symm_edgeEquiv]
    have h := Φ.map_sign (Φ.toGraphIso.edgeEquiv.symm e)
    rw [Equiv.apply_symm_apply] at h; exact h.symm

/-- Composition of signed multigraph isomorphisms. -/
@[trans] def trans (Φ : Sg₁.Iso Sg₂) (Ψ : Sg₂.Iso Sg₃) : Sg₁.Iso Sg₃ where
  toGraphIso := Φ.toGraphIso.trans Ψ.toGraphIso
  map_sign e := by
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply]
    exact (Ψ.map_sign (Φ.toGraphIso.edgeEquiv e)).trans (Φ.map_sign e)

/-- The underlying signed multigraph homomorphism of an isomorphism. -/
def toHom (Φ : Sg₁.Iso Sg₂) : Sg₁.Hom Sg₂ where
  toGraphHom := Φ.toGraphIso.toHom
  map_sign e := by rw [Graph.Iso.toHom_edgeFun]; exact Φ.map_sign e

/-- The underlying graph isomorphism of `Iso.refl Sg` is `Graph.Iso.refl Sg.graph`. -/
@[simp] theorem refl_toGraphIso (Sg : SignedGraph α₁ β₁) :
    (Iso.refl Sg).toGraphIso = Graph.Iso.refl Sg.graph := rfl

/-- The underlying graph isomorphism of `Φ.symm` is `Φ.toGraphIso.symm`. -/
@[simp] theorem symm_toGraphIso (Φ : Sg₁.Iso Sg₂) : Φ.symm.toGraphIso = Φ.toGraphIso.symm := rfl

/-- The underlying graph isomorphism of `Φ.trans Ψ` is `Φ.toGraphIso.trans Ψ.toGraphIso`. -/
@[simp] theorem trans_toGraphIso (Φ : Sg₁.Iso Sg₂) (Ψ : Sg₂.Iso Sg₃) :
    (Φ.trans Ψ).toGraphIso = Φ.toGraphIso.trans Ψ.toGraphIso := rfl

/-- The underlying graph homomorphism of `Φ.toHom` is `Φ.toGraphIso.toHom`. -/
@[simp] theorem toHom_toGraphHom (Φ : Sg₁.Iso Sg₂) : Φ.toHom.toGraphHom = Φ.toGraphIso.toHom := rfl

/-- The homomorphism underlying `Iso.refl Sg` is `Hom.id Sg`. -/
@[simp] theorem refl_toHom (Sg : SignedGraph α₁ β₁) : (Iso.refl Sg).toHom = Hom.id Sg := by
  ext <;> simp

/-- Converting a composite isomorphism to a homomorphism yields the composite homomorphism. -/
@[simp] theorem trans_toHom (Φ : Sg₁.Iso Sg₂) (Ψ : Sg₂.Iso Sg₃) :
    (Φ.trans Ψ).toHom = Ψ.toHom.comp Φ.toHom := by ext <;> simp

/-- Left-inverse law for the homomorphism induced by an isomorphism and its inverse. -/
@[simp] theorem symm_toHom_comp (Φ : Sg₁.Iso Sg₂) : Φ.symm.toHom.comp Φ.toHom = Hom.id Sg₁ := by
  rw [← trans_toHom]; ext <;> simp

/-- Right-inverse law for the homomorphism induced by an isomorphism and its inverse. -/
@[simp] theorem toHom_comp_symm (Φ : Sg₁.Iso Sg₂) : Φ.toHom.comp Φ.symm.toHom = Hom.id Sg₂ := by
  rw [← trans_toHom]; ext <;> simp

/-- Inverting a signed multigraph isomorphism twice returns `Φ`. -/
@[simp] theorem symm_symm (Φ : Sg₁.Iso Sg₂) : Φ.symm.symm = Φ := by ext <;> simp

/-- Left identity law for signed multigraph isomorphism composition. -/
@[simp] theorem refl_trans (Φ : Sg₁.Iso Sg₂) : (Iso.refl Sg₁).trans Φ = Φ := by ext <;> simp

/-- Right identity law for signed multigraph isomorphism composition. -/
@[simp] theorem trans_refl (Φ : Sg₁.Iso Sg₂) : Φ.trans (Iso.refl Sg₂) = Φ := by ext <;> simp

/-- Composing a signed multigraph isomorphism with its inverse yields the identity. -/
@[simp] theorem self_trans_symm (Φ : Sg₁.Iso Sg₂) : Φ.trans Φ.symm = Iso.refl Sg₁ := by ext <;> simp

/-- Composing the inverse of a signed multigraph isomorphism with it yields the identity. -/
@[simp] theorem symm_trans_self (Φ : Sg₁.Iso Sg₂) : Φ.symm.trans Φ = Iso.refl Sg₂ := by ext <;> simp

/-- An isomorphism `Φ : Sg₁.Iso Sg₂` induces an isomorphism `Sg₁.neg.Iso Sg₂.neg`. -/
def neg (Φ : Sg₁.Iso Sg₂) : Sg₁.neg.Iso Sg₂.neg where
  toGraphIso := Φ.toGraphIso
  map_sign e := by simp only [sign_neg]; exact congrArg (-·) (Φ.map_sign e)

/-- An isomorphism `Φ : Sg₁.Iso Sg₂` induces an isomorphism between positive subgraphs. -/
def posGraphIso (Φ : Sg₁.Iso Sg₂) : Sg₁.posGraph.Iso Sg₂.posGraph where
  vertexEquiv := Φ.toGraphIso.vertexEquiv
  edgeEquiv :=
    { toFun e := ⟨(Φ.toGraphIso.edgeEquiv ⟨e.val, e.property.1⟩).val,
        ⟨(Φ.toGraphIso.edgeEquiv ⟨e.val, e.property.1⟩).property,
            (Φ.map_sign ⟨e.val, e.property.1⟩).trans e.property.2⟩⟩
      invFun e := ⟨(Φ.toGraphIso.edgeEquiv.symm ⟨e.val, e.property.1⟩).val,
        ⟨(Φ.toGraphIso.edgeEquiv.symm ⟨e.val, e.property.1⟩).property,
          by simpa using (Φ.symm.map_sign ⟨e.val, e.property.1⟩).trans e.property.2⟩⟩
      left_inv _ := by apply Subtype.ext; simp
      right_inv _ := by apply Subtype.ext; simp }
  map_isLink_iff e x y := by
    simp only [posGraph_isLink, Equiv.coe_fn_mk]
    exact and_congr (by rw [Φ.map_sign ⟨e.val, e.property.1⟩])
        (Φ.toGraphIso.map_isLink_iff ⟨e.val, e.property.1⟩ x y)

end Iso

end Morphisms

/-! ### Switching and Switching Equivalence -/

section Switching

variable {α : Type u} {β : Type v} (Sg : SignedGraph α β)

/-- Vertex-subset switching of `Sg` along `X : Set α`, negating edges in `Sg.graph.edgeCut X`. -/
noncomputable def switch (X : Set α) : SignedGraph α β :=
  ⟨Sg.graph, fun e ↦
    @ite Graph.Sign (e ∈ Sg.graph.edgeCut X) (Classical.propDecidable _) (-Sg.sign e) (Sg.sign e)⟩

/-- Definitional unfolding of `SignedGraph.switch`. -/
theorem switch_def (X : Set α) :
    Sg.switch X = ⟨Sg.graph, fun e ↦
      @ite Graph.Sign (e ∈ Sg.graph.edgeCut X) (Classical.propDecidable _)
        (-Sg.sign e) (Sg.sign e)⟩ := rfl

/-- Switching preserves the underlying multigraph `Sg.graph`. -/
@[simp] theorem graph_switch (X : Set α) : (Sg.switch X).graph = Sg.graph := rfl

/-- Evaluation of `(Sg.switch X).sign e`. -/
theorem sign_switch (X : Set α) (e : β) [Decidable (e ∈ Sg.graph.edgeCut X)] :
    (Sg.switch X).sign e = if e ∈ Sg.graph.edgeCut X then -Sg.sign e else Sg.sign e := by
  rw [switch_def]; dsimp only; split_ifs <;> rfl

variable {Sg}

/-- On an edge belonging to `Sg.graph.edgeCut X`, switching negates its sign. -/
theorem sign_switch_of_mem_edgeCut {X : Set α} {e : β} (he : e ∈ Sg.graph.edgeCut X) :
    (Sg.switch X).sign e = -Sg.sign e := by classical rw [sign_switch]; simp [he]

/-- On an edge outside `Sg.graph.edgeCut X`, switching leaves its sign unchanged. -/
theorem sign_switch_of_notMem_edgeCut {X : Set α} {e : β} (he : e ∉ Sg.graph.edgeCut X) :
    (Sg.switch X).sign e = Sg.sign e := by classical rw [sign_switch]; simp [he]

/-- On a link `Sg.graph.IsLink e x y`, switching preserves `Sg.sign e` iff `x ∈ X ↔ y ∈ X`. -/
theorem sign_switch_of_isLink {X : Set α} {e : β} {x y : α} (hxy : Sg.graph.IsLink e x y)
    [Decidable (x ∈ X ↔ y ∈ X)] :
    (Sg.switch X).sign e = if x ∈ X ↔ y ∈ X then Sg.sign e else -Sg.sign e := by
  classical rw [sign_switch, hxy.mem_edgeCut_iff]; split_ifs <;> tauto

/-- Multiplicative factorization of switching along a link `Sg.graph.IsLink e x y`. -/
theorem sign_switch_mul_of_isLink {X : Set α} {e : β} {x y : α} (hxy : Sg.graph.IsLink e x y)
    [DecidablePred (· ∈ X)] :
    (Sg.switch X).sign e =
      (if x ∈ X then .neg else .pos) * Sg.sign e * (if y ∈ X then .neg else .pos) := by
  classical rw [sign_switch_of_isLink hxy]
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> cases hs : Sg.sign e <;> simp [hx, hy]

/-- Switching along the empty vertex set leaves `Sg` unchanged. -/
@[simp] theorem switch_empty (Sg : SignedGraph α β) : Sg.switch ∅ = Sg :=
  SignedGraph.ext rfl (funext fun _ ↦ sign_switch_of_notMem_edgeCut (by simp))

/-- Switching along `Set.univ` leaves `Sg` unchanged. -/
@[simp] theorem switch_univ (Sg : SignedGraph α β) : Sg.switch Set.univ = Sg := by
  refine SignedGraph.ext rfl (funext fun e ↦ sign_switch_of_notMem_edgeCut fun h ↦ ?_)
  obtain ⟨_, _, _, _, hv⟩ := Graph.mem_edgeCut_iff.mp h; exact hv (mem_univ _)

/-- Switching along `Xᶜ` coincides with switching along `X`. -/
theorem switch_compl (Sg : SignedGraph α β) (X : Set α) : Sg.switch Xᶜ = Sg.switch X := by
  have hcut : Sg.graph.edgeCut Xᶜ = Sg.graph.edgeCut X := by
    ext e; simp only [Graph.mem_edgeCut_iff, mem_compl_iff, not_not]
    exact ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨v, u, huv.symm, hv, hu⟩,
      fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨v, u, huv.symm, hv, hu⟩⟩
  refine SignedGraph.ext rfl (funext fun _ ↦ ?_)
  classical rw [sign_switch, sign_switch, hcut]

/-- Switching along `V(Sg.graph) \ X` coincides with switching along `X`. -/
theorem switch_vertexSet_diff (Sg : SignedGraph α β) (X : Set α) :
    Sg.switch (V(Sg.graph) \ X) = Sg.switch X := by
  refine SignedGraph.ext rfl (funext fun _ ↦ ?_)
  classical rw [sign_switch, sign_switch, Graph.edgeCut_vertexSet_diff]

/-- Iterated switching along `X` then `Y` equals switching along `symmDiff X Y`. -/
theorem switch_switch (Sg : SignedGraph α β) (X Y : Set α) :
    (Sg.switch X).switch Y = Sg.switch (symmDiff X Y) := by
  refine SignedGraph.ext rfl (funext fun e ↦ ?_)
  classical
  rw [sign_switch, graph_switch, sign_switch, sign_switch, Graph.edgeCut_symmDiff, Set.mem_symmDiff]
  by_cases hX : e ∈ Sg.graph.edgeCut X <;> by_cases hY : e ∈ Sg.graph.edgeCut Y <;> simp [hX, hY]

/-- Switching twice along `X` recovers `Sg`. -/
@[simp] theorem switch_idem (Sg : SignedGraph α β) (X : Set α) : (Sg.switch X).switch X = Sg := by
  rw [switch_switch, symmDiff_self, bot_eq_empty, switch_empty]

/-- On a loopless signed multigraph, switching at `{v}` negates edges incident to `v`. -/
theorem sign_switch_singleton_of_loopless (Sg : SignedGraph α β) [Sg.graph.Loopless]
    (v : α) (e : β) [Decidable (Sg.graph.Inc e v)] :
    (Sg.switch {v}).sign e = if Sg.graph.Inc e v then -Sg.sign e else Sg.sign e := by
  classical rw [sign_switch, Graph.edgeCut_singleton_eq_incidenceSet]
  split_ifs <;> simp_all [Graph.mem_incidenceSet]

/-- An isomorphism `Φ : Sg₁.Iso Sg₂` transports switching along `X`. -/
noncomputable def Iso.switch {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (Φ : Sg₁.Iso Sg₂) (X : Set α₁) :
    (Sg₁.switch X).Iso (Sg₂.switch (Φ.toGraphIso.mapVertexSet X)) where
  toGraphIso := Φ.toGraphIso
  map_sign e := by
    classical
    let e₁ : E(Sg₁.graph) := ⟨e.val, e.property⟩
    change (Sg₂.switch (Φ.toGraphIso.mapVertexSet X)).sign (Φ.toGraphIso.edgeEquiv e₁).val =
      (Sg₁.switch X).sign e₁.val
    rw [sign_switch, sign_switch]
    have hcut : (Φ.toGraphIso.edgeEquiv e₁).val ∈ Sg₂.graph.edgeCut (Φ.toGraphIso.mapVertexSet X) ↔
        e₁.val ∈ Sg₁.graph.edgeCut X := by
      obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet e₁.property
      have hxy' := (Φ.toGraphIso.map_isLink_iff e₁ ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩).mpr hxy
      rw [hxy.mem_edgeCut_iff, hxy'.mem_edgeCut_iff, Graph.Iso.mem_mapVertexSet_iff,
        Graph.Iso.mem_mapVertexSet_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp only [hcut, Φ.map_sign e₁]

variable {Sg₁ Sg₂ Sg₃ : SignedGraph α β}

/-- Two signed multigraphs on `(α, β)` are switching equivalent if `Sg₂.graph = Sg₁.graph` and
for some `X : Set α`, edge signs of `Sg₂` and `Sg₁.switch X` agree on `E(Sg₁.graph)`. -/
def SwitchingEquiv (Sg₁ Sg₂ : SignedGraph α β) : Prop :=
  ∃ X : Set α, Sg₂.graph = Sg₁.graph ∧ ∀ e ∈ E(Sg₁.graph), Sg₂.sign e = (Sg₁.switch X).sign e

/-- Definitional unfolding of `SignedGraph.SwitchingEquiv`. -/
theorem switchingEquiv_def (Sg₁ Sg₂ : SignedGraph α β) :
    Sg₁.SwitchingEquiv Sg₂ ↔
      ∃ X : Set α, Sg₂.graph = Sg₁.graph ∧
        ∀ e ∈ E(Sg₁.graph), Sg₂.sign e = (Sg₁.switch X).sign e := Iff.rfl

/-- Switching equivalence is reflexive. -/
@[refl] theorem SwitchingEquiv.refl (Sg : SignedGraph α β) : Sg.SwitchingEquiv Sg :=
  ⟨∅, rfl, fun _ _ ↦ by rw [switch_empty]⟩

/-- Switching equivalence is symmetric. -/
@[symm] theorem SwitchingEquiv.symm (h : Sg₁.SwitchingEquiv Sg₂) : Sg₂.SwitchingEquiv Sg₁ := by
  obtain ⟨X, hG, hsign⟩ := h; refine ⟨X, hG.symm, fun e he ↦ ?_⟩
  classical
  have hcut : Sg₂.graph.edgeCut X = Sg₁.graph.edgeCut X := by rw [hG]
  rw [sign_switch, hcut, hsign e (hG ▸ he), sign_switch]; split_ifs <;> simp

/-- Switching equivalence is transitive. -/
@[trans] theorem SwitchingEquiv.trans (h₁₂ : Sg₁.SwitchingEquiv Sg₂)
    (h₂₃ : Sg₂.SwitchingEquiv Sg₃) : Sg₁.SwitchingEquiv Sg₃ := by
  obtain ⟨X, hG₁₂, hs₁₂⟩ := h₁₂; obtain ⟨Y, hG₂₃, hs₂₃⟩ := h₂₃
  refine ⟨symmDiff X Y, hG₂₃.trans hG₁₂, fun e he ↦ ?_⟩
  classical
  have hcut : Sg₂.graph.edgeCut Y = Sg₁.graph.edgeCut Y := by rw [hG₁₂]
  have hlhs : ((Sg₁.switch X).switch Y).sign e =
      if e ∈ Sg₁.graph.edgeCut Y then -(Sg₁.switch X).sign e else (Sg₁.switch X).sign e := by
    rw [sign_switch, graph_switch]
  rw [hs₂₃ e (hG₁₂ ▸ he), sign_switch, hcut, hs₁₂ e he, ← hlhs, switch_switch]

/-- Every signed multigraph is switching equivalent to `Sg.switch X`. -/
theorem switchingEquiv_switch (Sg : SignedGraph α β) (X : Set α) :
    Sg.SwitchingEquiv (Sg.switch X) := ⟨X, rfl, fun _ _ ↦ rfl⟩

/-- Construct a signed multigraph isomorphism from equal graphs and agreeing signs on edges. -/
def isoOfEq (hG : Sg₁.graph = Sg₂.graph)
    (hsign : ∀ e ∈ E(Sg₁.graph), Sg₁.sign e = Sg₂.sign e) : Sg₁.Iso Sg₂ where
  toGraphIso :=
    { vertexEquiv := ⟨fun x ↦ ⟨x.val, hG ▸ x.property⟩, fun x ↦ ⟨x.val, hG.symm ▸ x.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      edgeEquiv := ⟨fun e ↦ ⟨e.val, hG ▸ e.property⟩, fun e ↦ ⟨e.val, hG.symm ▸ e.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      map_isLink_iff _ _ _ := by
        simp only [Equiv.coe_fn_mk]
        exact (fun {e' x' y'} ↦ by rw [hG] :
          ∀ {e' x' y'}, Sg₁.graph.IsLink e' x' y' ↔ Sg₂.graph.IsLink e' x' y').symm }
  map_sign e := (hsign e.val e.property).symm

/-- Construct an isomorphism `(Sg₁.switch X).Iso Sg₂` from switching-equivalence data. -/
noncomputable def SwitchingEquiv.isoOfEq {X : Set α}
    (hG : Sg₂.graph = Sg₁.graph) (hsign : ∀ e ∈ E(Sg₁.graph), Sg₂.sign e = (Sg₁.switch X).sign e) :
    (Sg₁.switch X).Iso Sg₂ := SignedGraph.isoOfEq hG.symm fun e he ↦ (hsign e he).symm

/-- Every switching equivalence `Sg₁.SwitchingEquiv Sg₂` yields `(Sg₁.switch X).Iso Sg₂`. -/
theorem SwitchingEquiv.exists_iso_switch (h : Sg₁.SwitchingEquiv Sg₂) :
    ∃ X : Set α, Nonempty ((Sg₁.switch X).Iso Sg₂) :=
  let ⟨X, hG, hsign⟩ := h; ⟨X, ⟨SwitchingEquiv.isoOfEq hG hsign⟩⟩

end Switching

/-! ### Walk Signs, Balanced Circles, and Balanced Signed Multigraphs -/

section WalkSignAndBalance

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β} {C : Set β}

/-- The product of edge signs along a walk `w : Sg.graph.Walk u v`. -/
def walkSign (Sg : SignedGraph α β) {u v : α} (w : Sg.graph.Walk u v) : Graph.Sign :=
  (w.edges.map Sg.sign).prod

/-- Definitional unfolding of `SignedGraph.walkSign`. -/
theorem walkSign_def (Sg : SignedGraph α β) {u v : α} (w : Sg.graph.Walk u v) :
    Sg.walkSign w = (w.edges.map Sg.sign).prod := rfl

/-- The walk sign of `.nil` is `.pos`. -/
@[simp] theorem walkSign_nil (Sg : SignedGraph α β) (u : α) :
    Sg.walkSign (.nil : Sg.graph.Walk u u) = .pos := by simp [walkSign]

/-- The walk sign of `.cons e h w` is `Sg.sign e * Sg.walkSign w`. -/
@[simp] theorem walkSign_cons (Sg : SignedGraph α β) {u v z : α} (e : β)
    (h : Sg.graph.IsLink e u v) (w : Sg.graph.Walk v z) :
    Sg.walkSign (.cons e h w) = Sg.sign e * Sg.walkSign w := by simp [walkSign]

/-- Walk sign is multiplicative under walk concatenation. -/
@[simp] theorem walkSign_append (Sg : SignedGraph α β) {u v z : α} (w₁ : Sg.graph.Walk u v)
    (w₂ : Sg.graph.Walk v z) : Sg.walkSign (w₁.append w₂) = Sg.walkSign w₁ * Sg.walkSign w₂ := by
  simp [walkSign]

/-- Reversing a walk preserves its walk sign. -/
@[simp] theorem walkSign_reverse (Sg : SignedGraph α β) {u v : α} (w : Sg.graph.Walk u v) :
    Sg.walkSign w.reverse = Sg.walkSign w := by simp [walkSign, List.prod_reverse]

/-- The walk sign of a single-edge walk `h.toWalk` is `Sg.sign e`. -/
@[simp] theorem walkSign_toWalk (Sg : SignedGraph α β) {e : β} {u v : α}
    (h : Sg.graph.IsLink e u v) : Sg.walkSign h.toWalk = Sg.sign e := by
  simp [Graph.IsLink.toWalk_eq_cons]

/-- Changing walk endpoints via `Walk.copy` preserves the walk sign. -/
@[simp] theorem walkSign_copy (Sg : SignedGraph α β) {u v u' v' : α} (w : Sg.graph.Walk u v)
    (hu : u = u') (hv : v = v') : Sg.walkSign (w.copy hu hv) = Sg.walkSign w := by simp [walkSign]

/-- A walk has sign `.pos` iff it traverses an even number of negative steps. -/
theorem walkSign_eq_pos_iff_even_countP (Sg : SignedGraph α β) {u v : α} (w : Sg.graph.Walk u v) :
    Sg.walkSign w = .pos ↔ Even (w.edges.countP fun e ↦ decide (Sg.sign e = .neg)) := by
  induction w with
  | nil => simp
  | @cons _ _ _ e _ p ih =>
    rw [walkSign_cons, Graph.Walk.edges_cons, List.countP_cons]
    cases hs : Sg.sign e <;> simp only [Graph.Sign.pos_ne_neg, decide_false, decide_true,
      Bool.false_eq_true, ↓reduceIte, add_zero, Graph.Sign.pos_mul, Nat.even_add_one]
    · exact ih
    · rw [← ih]; cases hp : Sg.walkSign p <;> simp

/-- Switching along `X` multiplies `Sg.walkSign w` by the endpoint indicators of `X`. -/
theorem walkSign_switch (Sg : SignedGraph α β) (X : Set α) {u v : α} (w : Sg.graph.Walk u v)
    [DecidablePred (· ∈ X)] :
    (Sg.switch X).walkSign w =
      (if u ∈ X then .neg else .pos) * Sg.walkSign w * (if v ∈ X then .neg else .pos) := by
  let g : α → Graph.Sign := fun a ↦ if a ∈ X then .neg else .pos
  change (w.edges.map (Sg.switch X).sign).prod = g u * Sg.walkSign w * g v
  rw [walkSign_def Sg w]
  induction w with
  | @nil a => simp [g]; by_cases ha : a ∈ X <;> simp [ha]
  | @cons x y z e h p ih =>
    have hinv : g y * g y = .pos := by dsimp [g]; by_cases hy : y ∈ X <;> simp [hy]
    rw [Graph.Walk.edges_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      sign_switch_mul_of_isLink h, ih]
    have hre : g x * Sg.sign e * g y * (g y * (p.edges.map Sg.sign).prod * g z) =
        (g y * g y) * (g x * (Sg.sign e * (p.edges.map Sg.sign).prod) * g z) := by ac_rfl
    change g x * Sg.sign e * g y * (g y * (p.edges.map Sg.sign).prod * g z) =
      g x * (Sg.sign e * (p.edges.map Sg.sign).prod) * g z
    rw [hre, hinv, Graph.Sign.pos_mul]

/-- Switching leaves the sign of every closed walk invariant. -/
theorem walkSign_switch_of_closed (Sg : SignedGraph α β) (X : Set α) {u : α}
    (w : Sg.graph.Walk u u) : (Sg.switch X).walkSign w = Sg.walkSign w := by
  classical rw [Sg.walkSign_switch X w, mul_right_comm, Graph.Sign.mul_self_eq_pos,
    Graph.Sign.pos_mul]

/-- Signed multigraph homomorphisms preserve walk signs. -/
theorem Hom.walkSign_mapWalk {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (φ : Sg₁.Hom Sg₂)
    {u v : α₁} (w : Sg₁.graph.Walk u v) (hu : u ∈ V(Sg₁.graph)) :
    Sg₂.walkSign (φ.toGraphHom.mapWalk w hu) = Sg₁.walkSign w := by
  induction w with
  | nil => simp
  | @cons _ _ _ e h _ ih =>
    rw [Graph.Hom.mapWalk_cons, walkSign_cons, walkSign_cons, ih h.right_mem,
      φ.map_sign ⟨e, h.edge_mem⟩]

/-- Signed multigraph isomorphisms preserve walk signs. -/
theorem Iso.walkSign_mapWalk {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (Φ : Sg₁.Iso Sg₂)
    {u v : V(Sg₁.graph)} (w : Sg₁.graph.Walk u v) :
    Sg₂.walkSign (Φ.toGraphIso.mapWalk w) = Sg₁.walkSign w := by
  rw [← Graph.Iso.toHom_mapWalk Φ.toGraphIso w, walkSign_copy, ← Φ.toHom_toGraphHom]
  exact Φ.toHom.walkSign_mapWalk w u.property

private theorem walkSign_eq_pos_iff_even_ncard_of_isTrail {u v : α} {w : Sg.graph.Walk u v}
    (hw : w.IsTrail) : Sg.walkSign w = .pos ↔ Even ({e | e ∈ w.edges} ∩ Sg.negEdgeSet).ncard := by
  classical
  have hnodup : (w.edges.filter fun e ↦ decide (Sg.sign e = .neg)).Nodup :=
    ((Graph.Walk.isTrail_def w).mp hw).filter _
  have hset : ({e | e ∈ w.edges} ∩ Sg.negEdgeSet) =
      ((w.edges.filter fun e ↦ decide (Sg.sign e = .neg)).toFinset : Set β) := by
    ext e; simp only [mem_inter_iff, mem_ofPred_eq, mem_negEdgeSet_iff, Finset.mem_coe,
      List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨hew, _, hs⟩ ↦ ⟨hew, hs⟩, fun ⟨hew, hs⟩ ↦ ⟨hew, w.edges_subset_edgeSet hew, hs⟩⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup,
    ← List.countP_eq_length_filter]
  exact Sg.walkSign_eq_pos_iff_even_countP w

/-- A circle `C` of `Sg.graph` is balanced if it contains an even number of negative edges. -/
def IsBalancedCircle (Sg : SignedGraph α β) (C : Set β) : Prop :=
  Sg.graph.IsCircle C ∧ Even (C ∩ Sg.negEdgeSet).ncard

/-- Definitional unfolding of `SignedGraph.IsBalancedCircle`. -/
theorem isBalancedCircle_def (Sg : SignedGraph α β) (C : Set β) :
    Sg.IsBalancedCircle C ↔ Sg.graph.IsCircle C ∧ Even (C ∩ Sg.negEdgeSet).ncard := Iff.rfl

/-- For any cycle `c`, its edge set is a balanced circle iff `Sg.walkSign c = .pos`. -/
theorem isBalancedCircle_iff_walkSign_eq_pos {u : α} {c : Sg.graph.Walk u u} (hc : c.IsCycle) :
    Sg.IsBalancedCircle {e | e ∈ c.edges} ↔ Sg.walkSign c = .pos := by
  have hpos : 0 < c.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
  have hC : Sg.graph.IsCircle {e | e ∈ c.edges} := Graph.isCircle_iff_exists_isCycle.mpr
    ⟨u, c.support_subset_vertexSet_of_pos hpos u c.start_mem_support, c, hc, rfl⟩
  rw [isBalancedCircle_def, and_iff_right hC,
    (walkSign_eq_pos_iff_even_ncard_of_isTrail hc.isTrail).symm]

/-- A circle `C` is balanced iff every cycle tracing `C` has walk sign `.pos`. -/
theorem _root_.Graph.IsCircle.isBalancedCircle_iff_forall_walkSign (hC : Sg.graph.IsCircle C) :
    Sg.IsBalancedCircle C ↔
      ∀ ⦃u : α⦄ (c : Sg.graph.Walk u u),
        c.IsCycle → {e | e ∈ c.edges} = C → Sg.walkSign c = .pos := by
  refine ⟨fun hbal u c hc hcedges ↦ ?_, fun h ↦ ?_⟩
  · subst hcedges; exact (isBalancedCircle_iff_walkSign_eq_pos hc).mp hbal
  · obtain ⟨u, _, c, hc, hcedges⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
    rw [← hcedges]; exact (isBalancedCircle_iff_walkSign_eq_pos hc).mpr (h c hc hcedges)

/-- A circle `C` is balanced iff some cycle tracing `C` has walk sign `.pos`. -/
theorem _root_.Graph.IsCircle.isBalancedCircle_iff_exists_walkSign (hC : Sg.graph.IsCircle C) :
    Sg.IsBalancedCircle C ↔
      ∃ u ∈ V(Sg.graph), ∃ c : Sg.graph.Walk u u,
        c.IsCycle ∧ {e | e ∈ c.edges} = C ∧ Sg.walkSign c = .pos := by
  refine ⟨fun hbal ↦ ?_, fun ⟨u, _, c, hc, hcedges, hpos⟩ ↦ ?_⟩
  · obtain ⟨u, hu, c, hc, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
    exact ⟨u, hu, c, hc, rfl, (isBalancedCircle_iff_walkSign_eq_pos hc).mp hbal⟩
  · rw [← hcedges]; exact (isBalancedCircle_iff_walkSign_eq_pos hc).mpr hpos

/-- Every all-positive circle is balanced. -/
theorem IsAllPosCircle.isBalancedCircle (hC : Sg.IsAllPosCircle C) : Sg.IsBalancedCircle C := by
  have hinter : C ∩ Sg.negEdgeSet = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨heC, _, heneg⟩ ↦
    Graph.Sign.pos_ne_neg ((hC.2 _ heC).symm.trans heneg)
  exact ⟨hC.1, by rw [hinter, Set.ncard_empty]; exact Even.zero⟩

/-- No weakly negative circle is balanced. -/
theorem IsWeaklyNegCircle.not_isBalancedCircle (hC : Sg.IsWeaklyNegCircle C) :
    ¬ Sg.IsBalancedCircle C := fun hbal ↦ by
  have h1 : (C ∩ Sg.negEdgeSet).ncard = 1 := (isWeaklyNegCircle_iff_ncard.mp hC).2
  rw [isBalancedCircle_def, h1] at hbal; exact Nat.not_even_one hbal.2

private theorem even_ncard_symmDiff_iff {A B : Set β} (hA : A.Finite) (hB : B.Finite) :
    Even (symmDiff A B).ncard ↔ (Even A.ncard ↔ Even B.ncard) := by
  have hcard : (symmDiff A B).ncard = (A \ B).ncard + (B \ A).ncard := by
    rw [show symmDiff A B = (A \ B) ∪ (B \ A) from rfl,
      Set.ncard_union_eq disjoint_sdiff_sdiff hA.sdiff hB.sdiff]
  have hAeq := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B hA
  have hBeq := Set.ncard_inter_add_ncard_sdiff_eq_ncard B A hB
  rw [Set.inter_comm B A] at hBeq
  have hsum : (symmDiff A B).ncard + 2 * (A ∩ B).ncard = A.ncard + B.ncard := by omega
  exact ⟨fun h ↦ Nat.even_add.mp (hsum ▸ h.add (even_two_mul _)),
    fun h ↦ (Nat.even_add.mp (hsum ▸ Nat.even_add.mpr h)).mpr (even_two_mul _)⟩

/-- Switching preserves circle balance (proved via cycle--cut orthogonality). -/
theorem isBalancedCircle_switch_iff (Sg : SignedGraph α β) (X : Set α) (C : Set β) :
    (Sg.switch X).IsBalancedCircle C ↔ Sg.IsBalancedCircle C := by
  rw [isBalancedCircle_def, isBalancedCircle_def, graph_switch]
  refine and_congr_right fun hC ↦ ?_
  obtain ⟨u, _, c, hc, hcedges⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
  have hcut_even : Even (C ∩ Sg.graph.edgeCut X).ncard := by
    rw [← hcedges]; exact hc.even_ncard_setOf_mem_edges_inter_edgeCut X
  have hinter_eq : C ∩ (Sg.switch X).negEdgeSet =
      symmDiff (C ∩ Sg.negEdgeSet) (C ∩ Sg.graph.edgeCut X) := by
    ext e; simp only [mem_inter_iff, mem_negEdgeSet_iff, graph_switch, Set.mem_symmDiff]
    by_cases heC : e ∈ C
    · have heE : e ∈ E(Sg.graph) := hC.subset_edgeSet heC
      by_cases hcut : e ∈ Sg.graph.edgeCut X
      · rw [sign_switch_of_mem_edgeCut hcut]; cases hs : Sg.sign e <;> simp [heC, heE, hcut]
      · rw [sign_switch_of_notMem_edgeCut hcut]; simp [heC, heE, hcut]
    · simp [heC]
  rw [hinter_eq, even_ncard_symmDiff_iff (hC.finite.inter_of_left _) (hC.finite.inter_of_left _)]
  simp [hcut_even]

/-- A signed multigraph `Sg` is balanced if every circle of `Sg.graph` is balanced. -/
def IsBalanced (Sg : SignedGraph α β) : Prop :=
  ∀ C : Set β, Sg.graph.IsCircle C → Sg.IsBalancedCircle C

/-- Definitional unfolding of `SignedGraph.IsBalanced`. -/
theorem isBalanced_def (Sg : SignedGraph α β) :
    Sg.IsBalanced ↔ ∀ C : Set β, Sg.graph.IsCircle C → Sg.IsBalancedCircle C := Iff.rfl

/-- A signed multigraph is balanced iff every cycle of `Sg.graph` has walk sign `.pos`. -/
theorem isBalanced_iff_forall_isCycle (Sg : SignedGraph α β) :
    Sg.IsBalanced ↔ ∀ ⦃u : α⦄ (c : Sg.graph.Walk u u), c.IsCycle → Sg.walkSign c = .pos := by
  refine ⟨fun h u c hc ↦ ?_, fun h C hC ↦ ?_⟩
  · have hpos : 0 < c.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
    have hC : Sg.graph.IsCircle {e | e ∈ c.edges} := Graph.isCircle_iff_exists_isCycle.mpr
      ⟨u, c.support_subset_vertexSet_of_pos hpos u c.start_mem_support, c, hc, rfl⟩
    exact (isBalancedCircle_iff_walkSign_eq_pos hc).mp (h {e | e ∈ c.edges} hC)
  · obtain ⟨u, _, c, hc, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
    exact (isBalancedCircle_iff_walkSign_eq_pos hc).mpr (h c hc)

private theorem exists_closed_subwalk_split {G : Graph α β} {u x : α} (q : G.Walk x u)
    (hq : ¬ q.support.Nodup) :
    ∃ w, ∃ (q₁ : G.Walk x w) (q₂ : G.Walk w w) (q₃ : G.Walk w u),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hq
  | @cons a _ _ e he r ih =>
    rw [Graph.Walk.support_cons, List.nodup_cons] at hq
    by_cases har : a ∈ r.support
    · exact ⟨a, .nil, .cons e he (r.takeUntil a har), r.dropUntil a har, by simp,
        by simp [r.takeUntil_append_dropUntil har]⟩
    · obtain ⟨w, r₁, r₂, r₃, hr₂, rfl⟩ := ih (fun hr ↦ hq ⟨har, hr⟩)
      exact ⟨w, .cons e he r₁, r₂, r₃, hr₂, by simp⟩

/-- A signed multigraph is balanced iff every closed walk in `Sg.graph` has walk sign `.pos`. -/
theorem isBalanced_iff_forall_walkSign (Sg : SignedGraph α β) :
    Sg.IsBalanced ↔ ∀ ⦃u : α⦄ (w : Sg.graph.Walk u u), Sg.walkSign w = .pos := by
  refine ⟨fun hbal ↦ ?_, fun h ↦ Sg.isBalanced_iff_forall_isCycle.mpr fun _ c _ ↦ h c⟩
  have hcyc := Sg.isBalanced_iff_forall_isCycle.mp hbal
  suffices ∀ n, ∀ {u : α} (w : Sg.graph.Walk u u), w.length = n → Sg.walkSign w = .pos from
    fun u w ↦ this w.length w rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u w hlen; cases w with
    | nil => simp
    | @cons _ _ _ e₁ h₁ q =>
      by_cases hq : q.support.Nodup
      · have hqpath : q.IsPath := (Graph.Walk.isPath_def q).mpr hq
        by_cases he₁ : e₁ ∈ q.edges
        · rw [walkSign_cons, hqpath.eq_toWalk_of_isLink_mem_edges h₁.symm he₁, walkSign_toWalk,
            Graph.Sign.mul_self_eq_pos]
        · exact hcyc (.cons e₁ h₁ q) ((Graph.Walk.cons_isCycle_iff e₁ h₁ q).mpr ⟨hqpath, he₁⟩)
      · obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ := exists_closed_subwalk_split q hq
        let w' : Sg.graph.Walk u u := .cons e₁ h₁ (q₁.append q₃)
        have hsum : w'.length + q₂.length = n := by
          subst hlen; simp only [w', Graph.Walk.length_cons, Graph.Walk.length_append]; omega
        have hw'pos : Sg.walkSign w' = .pos := ih w'.length (by omega) w' rfl
        have hw'len : 0 < w'.length := by simp [w']
        have hq₂pos' : Sg.walkSign q₂ = .pos := ih q₂.length (by omega) q₂ rfl
        have hperm : (Graph.Walk.cons e₁ h₁ (q₁.append (q₂.append q₃))).edges.Perm
            (w'.edges ++ q₂.edges) := by
          simp only [w', Graph.Walk.edges_cons, Graph.Walk.edges_append, List.cons_append]
          exact List.Perm.cons e₁ (((List.perm_append_comm (l₁ := q₂.edges)
            (l₂ := q₃.edges)).append_left q₁.edges).trans (by rw [List.append_assoc]))
        have hprod : Sg.walkSign (.cons e₁ h₁ (q₁.append (q₂.append q₃))) =
            Sg.walkSign w' * Sg.walkSign q₂ := by
          simp only [walkSign_def]; exact (hperm.map Sg.sign).prod_eq.trans (by simp)
        rw [hprod, hw'pos, hq₂pos', Graph.Sign.mul_pos]

/-- Every all-positive signed multigraph is balanced. -/
theorem isBalanced_allPos (G : Graph α β) : (allPos G).IsBalanced := by
  rw [isBalanced_iff_forall_isCycle]; intro u c _; rw [walkSign_def]
  induction c.edges with | nil => simp [Graph.Sign.one_eq_pos] | cons _ _ ih => simp [ih]

/-- A signed multigraph whose underlying multigraph is a forest is balanced. -/
theorem isBalanced_of_isForest (Sg : SignedGraph α β) (hF : Sg.graph.IsForest) : Sg.IsBalanced := by
  rw [isBalanced_iff_forall_isCycle]; intro u c hc; exact (Graph.isForest_def.mp hF c hc).elim

/-- Every signed multigraph whose underlying multigraph is a forest is balanced. -/
theorem _root_.Graph.IsForest.isBalanced {Sg : SignedGraph α β} (hF : Sg.graph.IsForest) :
    Sg.IsBalanced := isBalanced_of_isForest Sg hF

/-- Switching preserves balance of a signed multigraph. -/
theorem isBalanced_switch_iff (Sg : SignedGraph α β) (X : Set α) :
    (Sg.switch X).IsBalanced ↔ Sg.IsBalanced := by
  simp only [isBalanced_def, graph_switch, isBalancedCircle_switch_iff]

private theorem isBalanced_of_iso {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (Φ : Sg₁.Iso Sg₂)
    (h : Sg₂.IsBalanced) : Sg₁.IsBalanced := by
  rw [isBalanced_iff_forall_isCycle] at h ⊢
  intro u c hc
  have hpos : 0 < c.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
  have hu : u ∈ V(Sg₁.graph) := c.support_subset_vertexSet_of_pos hpos u c.start_mem_support
  let c₀ : Sg₁.graph.Walk (⟨u, hu⟩ : V(Sg₁.graph)) (⟨u, hu⟩ : V(Sg₁.graph)) := c
  exact (Φ.walkSign_mapWalk c₀).symm.trans
    (h (Φ.toGraphIso.mapWalk c₀) ((Graph.Iso.isCycle_mapWalk Φ.toGraphIso c₀).mpr hc))

/-- Balance is invariant under signed multigraph isomorphisms. -/
theorem Iso.isBalanced_iff {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (Φ : Sg₁.Iso Sg₂) :
    Sg₁.IsBalanced ↔ Sg₂.IsBalanced :=
  ⟨fun h ↦ isBalanced_of_iso Φ.symm h, fun h ↦ isBalanced_of_iso Φ h⟩

/-- Switching equivalent signed multigraphs are simultaneously balanced or unbalanced. -/
theorem SwitchingEquiv.isBalanced_iff {Sg₁ Sg₂ : SignedGraph α β}
    (h : Sg₁.SwitchingEquiv Sg₂) : Sg₁.IsBalanced ↔ Sg₂.IsBalanced := by
  obtain ⟨X, hG, hsign⟩ := h
  exact (Sg₁.isBalanced_switch_iff X).symm.trans (SwitchingEquiv.isoOfEq hG hsign).isBalanced_iff

/-! ### Harary's Balance Theorem -/

/-- **Harary's balance theorem (switching form)**: an arbitrary signed multigraph (without
finiteness assumptions) is balanced iff it is switching equivalent to `allPos Sg.graph`. -/
theorem isBalanced_iff_switchingEquiv_allPos (Sg : SignedGraph α β) :
    Sg.IsBalanced ↔ Sg.SwitchingEquiv (allPos Sg.graph) := by
  refine ⟨fun hbal ↦ ?_, fun hsw ↦ hsw.isBalanced_iff.mpr (isBalanced_allPos Sg.graph)⟩
  classical
  obtain ⟨F, hF⟩ := Sg.graph.exists_isSpanningForest
  let s : Setoid V(F) := ⟨fun x y ↦ F.Reachable x.val y.val, F.reachable_is_equivalence⟩
  let r : V(F) → V(F) := fun x ↦ Quotient.out (Quotient.mk s x)
  have hr_reach : ∀ x : V(F), F.Reachable x.val (r x).val := fun x ↦
    (Quotient.exact (Quotient.out_eq (Quotient.mk s x))).symm
  have hr_eq : ∀ {x y : V(F)}, F.Reachable x.val y.val → r x = r y := fun hxy ↦
    congrArg Quotient.out (Quotient.sound hxy)
  let p : ∀ x : V(F), F.Walk x.val (r x).val := fun x ↦ (hr_reach x).exists_isPath.choose
  let X : Set α := {u | ∃ hu : u ∈ V(F), Sg.walkSign ((p ⟨u, hu⟩).mapLe hF.le) = .neg}
  refine ⟨X, rfl, fun e he ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet he
  have huF : u ∈ V(F) := hF.vertexSet_eq.symm ▸ huv.left_mem
  have hvF : v ∈ V(F) := hF.vertexSet_eq.symm ▸ huv.right_mem
  have hreq : r ⟨u, huF⟩ = r ⟨v, hvF⟩ := hr_eq (hF.reachable_iff.mpr huv.reachable)
  let pu : Sg.graph.Walk u (r ⟨u, huF⟩).val := (p ⟨u, huF⟩).mapLe hF.le
  let pv : Sg.graph.Walk v (r ⟨v, hvF⟩).val := (p ⟨v, hvF⟩).mapLe hF.le
  let w : Sg.graph.Walk u u :=
    (Graph.Walk.cons e huv pv).append ((pu.copy rfl (congrArg Subtype.val hreq)).reverse)
  have hw_pos : Sg.walkSign w = .pos := (Sg.isBalanced_iff_forall_walkSign.mp hbal) w
  have hw_eq : Sg.walkSign w = Sg.sign e * Sg.walkSign pv * Sg.walkSign pu := by simp [w, mul_assoc]
  have hind : ∀ {z : α} (hz : z ∈ V(F)),
      (if z ∈ X then Graph.Sign.neg else .pos) = Sg.walkSign ((p ⟨z, hz⟩).mapLe hF.le) := by
    intro z hz
    have hmem : z ∈ X ↔ Sg.walkSign ((p ⟨z, hz⟩).mapLe hF.le) = .neg := by
      simp only [X, mem_ofPred_eq]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hz, h⟩⟩
    cases hs : Sg.walkSign ((p ⟨z, hz⟩).mapLe hF.le) <;> simp [hmem, hs]
  rw [sign_allPos, sign_switch_mul_of_isLink huv, hind huF, hind hvF]
  have hcomm : Sg.walkSign pu * Sg.sign e * Sg.walkSign pv =
      Sg.sign e * Sg.walkSign pv * Sg.walkSign pu := by ac_rfl
  exact (hcomm.trans hw_eq.symm).trans hw_pos |>.symm

/-- **Harary's balance theorem (subset switching-function form)**: `Sg` is balanced iff there
exists `X : Set α` such that every link is positive iff its endpoints agree on `X`. -/
theorem isBalanced_iff_exists_switch_set (Sg : SignedGraph α β) :
    Sg.IsBalanced ↔
      ∃ X : Set α, ∀ ⦃e x y⦄, Sg.graph.IsLink e x y → (Sg.sign e = .pos ↔ (x ∈ X ↔ y ∈ X)) := by
  rw [Sg.isBalanced_iff_switchingEquiv_allPos]
  classical
  constructor
  · rintro ⟨X, -, hsign⟩
    refine ⟨X, fun e x y hxy ↦ ?_⟩
    have hs : (Sg.switch X).sign e = .pos := (hsign e hxy.edge_mem).symm
    rw [Sg.sign_switch_of_isLink hxy] at hs
    split_ifs at hs with heq
    · exact ⟨fun _ ↦ heq, fun _ ↦ hs⟩
    · exact ⟨fun hp ↦ absurd (by simp [hp] at hs) Graph.Sign.neg_ne_pos, fun hxy' ↦ absurd hxy' heq⟩
  · rintro ⟨X, hlink⟩
    refine ⟨X, rfl, fun e he ↦ ?_⟩
    obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
    rw [sign_allPos, Sg.sign_switch_of_isLink hxy]; have hl := hlink hxy
    split_ifs with heq
    · exact (hl.mpr heq).symm
    · cases hs : Sg.sign e
      · exact absurd (hl.mp hs) heq
      · rfl

/-- **Harary's balance theorem (bipartition form)**: `Sg` is balanced iff `V(Sg.graph)` admits a
bipartition `(A, B)` (possibly with one part empty) such that every link is positive iff both
endpoints lie in the same part. -/
theorem isBalanced_iff_exists_bipartition (Sg : SignedGraph α β) :
    Sg.IsBalanced ↔
      ∃ A B : Set α, Disjoint A B ∧ A ∪ B = V(Sg.graph) ∧
        ∀ ⦃e x y⦄, Sg.graph.IsLink e x y →
          (Sg.sign e = .pos ↔ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) := by
  rw [Sg.isBalanced_iff_exists_switch_set]
  constructor
  · rintro ⟨X, hlink⟩
    refine ⟨V(Sg.graph) ∩ X, V(Sg.graph) \ X,
      disjoint_left.mpr fun _ hx ⟨_, hnx⟩ ↦ hnx hx.2,
      Set.inter_union_sdiff V(Sg.graph) X, fun e x y hxy ↦ ?_⟩
    simp only [mem_inter_iff, mem_sdiff, hxy.left_mem, hxy.right_mem, true_and]
    rw [hlink hxy]; tauto
  · rintro ⟨A, B, hdisj, hunion, hlink⟩; refine ⟨A, fun e x y hxy ↦ ?_⟩
    rw [hlink hxy]
    have hxAB : x ∈ A ∨ x ∈ B := by rw [← mem_union, hunion]; exact hxy.left_mem
    have hyAB : y ∈ A ∨ y ∈ B := by rw [← mem_union, hunion]; exact hxy.right_mem
    have hdisj' := Set.disjoint_left.mp hdisj; tauto

/-- Every balanced signed multigraph is clusterable (in the sense of Davis's clustering theorem). -/
theorem IsBalanced.isClusterable {Sg : SignedGraph α β} (hbal : Sg.IsBalanced) : Sg.IsClusterable :=
  Sg.davis_isClusterable_iff.mpr fun C hC ↦ hC.not_isBalancedCircle (hbal C hC.1)

end WalkSignAndBalance

/-! ### Concrete Balance and Clusterability Witnesses on `K₃` -/

section ConcreteWitnesses

/-- `SignedGraph.balancedTriangle` (two negative edges and one positive edge on `K₃`) is
balanced. -/
theorem isBalanced_balancedTriangle : balancedTriangle.IsBalanced := by
  rw [isBalanced_iff_switchingEquiv_allPos]
  refine ⟨{1}, rfl, fun e he ↦ ?_⟩
  have hmem : e ∈ E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))) := he
  rw [Graph.edgeSet_ofSimpleGraph] at hmem
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.completeGraph_eq_top,
      SimpleGraph.top_adj] at hmem
    have hlink : balancedTriangle.graph.IsLink s(a, b) a b := by
      change (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))).IsLink s(a, b) a b
      simp [Graph.ofSimpleGraph_isLink, hmem]
    classical rw [sign_allPos, sign_switch_of_isLink hlink]
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hmem
      | (simp only [Set.mem_singleton_iff]
         split_ifs with h <;> first | exact absurd h (by decide) | rfl)

/-- `SignedGraph.weaklyNegTriangle` is not balanced. -/
theorem not_isBalanced_weaklyNegTriangle : ¬ weaklyNegTriangle.IsBalanced :=
  fun h ↦ not_isClusterable_weaklyNegTriangle h.isClusterable

/-- The all-negative signed triangle on `Fin 3`. -/
def allNegTriangle : SignedGraph (Fin 3) (Sym2 (Fin 3)) :=
  allNeg (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)))

/-- `SignedGraph.allNegTriangle` is not balanced (witnessed by its 3-cycle of sign `.neg`). -/
theorem not_isBalanced_allNegTriangle : ¬ allNegTriangle.IsBalanced := by
  rw [isBalanced_iff_forall_isCycle]; push Not
  have h01 : allNegTriangle.graph.IsLink s(0, 1) 0 1 := by
    simp [allNegTriangle, Graph.ofSimpleGraph_isLink]
  have h12 : allNegTriangle.graph.IsLink s(1, 2) 1 2 := by
    simp [allNegTriangle, Graph.ofSimpleGraph_isLink]
  have h20 : allNegTriangle.graph.IsLink s(0, 2) 2 0 := by
    simp [allNegTriangle, Graph.ofSimpleGraph_isLink]
  let c : allNegTriangle.graph.Walk 0 0 := .cons s(0, 1) h01 (.cons s(1, 2) h12 h20.toWalk)
  have hc : c.IsCycle := by
    rw [Graph.Walk.cons_isCycle_iff, Graph.Walk.isPath_cons]
    exact ⟨⟨h20.isPath_toWalk_iff.mpr (by decide), by simp⟩, by simp⟩
  exact ⟨0, c, hc, by rw [walkSign_cons, walkSign_cons, walkSign_toWalk]; simp [allNegTriangle]⟩

/-- `SignedGraph.allNegTriangle` is clusterable, separating Davis clusterability from Harary
balance. -/
theorem isClusterable_allNegTriangle : allNegTriangle.IsClusterable := by
  rw [davis_isClusterable_iff]; intro C hC
  have hloop : allNegTriangle.graph.Loopless := by rw [allNegTriangle, graph_allNeg]; infer_instance
  have h2 : 2 ≤ C.ncard := hC.1.two_le_ncard
  have h1 : (C ∩ allNegTriangle.negEdgeSet).ncard = 1 := (isWeaklyNegCircle_iff_ncard.mp hC).2
  have hsub : C ⊆ E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))) := hC.subset_edgeSet
  rw [allNegTriangle, negEdgeSet_allNeg, inter_eq_left.mpr hsub] at h1; omega

end ConcreteWitnesses

/-! ### Signed Digon Graph -/

section DigonGraph

variable {α : Type u} {β : Type v} {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}

/-- The signed digon graph of `G : Graph α β`, replacing each edge `e ∈ E(G)` by `(e, .pos)`
and `(e, .neg)` sharing the endpoints of `e`. -/
def digonGraph (G : Graph α β) : SignedGraph α (β × Graph.Sign) where
  graph :=
    { vertexSet := V(G), edgeSet := E(G) ×ˢ Set.univ
      IsLink e x y := G.IsLink e.1 x y
      isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
      eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := G.eq_or_eq_of_isLink_of_isLink h₁ h₂
      edge_mem_iff_exists_isLink e := by simp [G.edge_mem_iff_exists_isLink e.1]
      left_mem_of_isLink _ _ _ h := h.left_mem }
  sign e := e.2

/-- The vertex set of `(digonGraph G).graph` is `V(G)`. -/
@[simp] theorem vertexSet_digonGraph (G : Graph α β) : V((digonGraph G).graph) = V(G) := rfl

/-- The edge set of `(digonGraph G).graph` is `E(G) ×ˢ Set.univ`. -/
@[simp] theorem edgeSet_digonGraph (G : Graph α β) :
    E((digonGraph G).graph) = E(G) ×ˢ Set.univ := rfl

/-- Link characterization of `(digonGraph G).graph`. -/
@[simp] theorem digonGraph_isLink (G : Graph α β) (e : β × Graph.Sign) (x y : α) :
    (digonGraph G).graph.IsLink e x y ↔ G.IsLink e.1 x y := Iff.rfl

/-- Sign characterization of `digonGraph G`. -/
@[simp] theorem sign_digonGraph (G : Graph α β) (e : β × Graph.Sign) :
    (digonGraph G).sign e = e.2 := rfl

/-- If `G` is loopless, then `(digonGraph G).graph` is loopless. -/
theorem digonGraph_loopless (G : Graph α β) [G.Loopless] : (digonGraph G).graph.Loopless :=
  ⟨fun e x h ↦ G.not_isLoopAt e.1 x h⟩

/-- If `V(G)` is finite, then `V((digonGraph G).graph)` is finite. -/
theorem digonGraph_finite_vertexSet (G : Graph α β) [Finite V(G)] :
    Finite V((digonGraph G).graph) := by rw [vertexSet_digonGraph]; infer_instance

/-- If `E(G)` is finite, then `E((digonGraph G).graph)` is finite. -/
theorem digonGraph_finite_edgeSet (G : Graph α β) [Finite E(G)] :
    Finite E((digonGraph G).graph) := by
  rw [edgeSet_digonGraph]; exact ((Set.toFinite E(G)).prod Set.finite_univ).to_subtype

/-- Canonical signed multigraph homomorphism from `Sg` into `digonGraph Sg.graph`. -/
def homDigonGraph (Sg : SignedGraph α β) : Sg.Hom (digonGraph Sg.graph) where
  toGraphHom :=
    { vertexFun x := x, edgeFun e := ⟨(e.val, Sg.sign e.val), ⟨e.property, Set.mem_univ _⟩⟩
      map_isLink _ _ _ h := h }
  map_sign _ := rfl

/-- Switching `digonGraph G` along any vertex subset `X` yields an isomorphic signed multigraph. -/
noncomputable def digonGraphSwitchIso (G : Graph α β) (X : Set α) :
    ((digonGraph G).switch X).Iso (digonGraph G) := by
  classical
  let f : E((digonGraph G).graph) → E((digonGraph G).graph) := fun e ↦
    if e.val ∈ (digonGraph G).graph.edgeCut X then ⟨(e.val.1, -e.val.2), ⟨e.property.1,
        Set.mem_univ _⟩⟩
    else e
  have hcut : ∀ e : E((digonGraph G).graph),
      (e.val.1, -e.val.2) ∈ (digonGraph G).graph.edgeCut X ↔
          e.val ∈ (digonGraph G).graph.edgeCut X :=
    fun e ↦ by simp [Graph.mem_edgeCut_iff]
  have hf_idem : ∀ e, f (f e) = e := fun e ↦ by
    dsimp only [f]
    split_ifs with h₁ h₂
    · ext <;> simp
    · exact absurd ((hcut e).mpr h₁) h₂
    · rfl
  refine
    { toGraphIso :=
        { vertexEquiv := Equiv.refl V(G), edgeEquiv := ⟨f, f, hf_idem, hf_idem⟩
          map_isLink_iff e x y := by
            let e' : E((digonGraph G).graph) := ⟨e.val, e.property⟩
            change (digonGraph G).graph.IsLink (f e').val x.val y.val ↔
              (digonGraph G).graph.IsLink e'.val x.val y.val
            dsimp only [f]; by_cases hc : e'.val ∈ (digonGraph G).graph.edgeCut X <;> simp [hc] }
      map_sign e := ?_ }
  let e' : E((digonGraph G).graph) := ⟨e.val, e.property⟩
  change (digonGraph G).sign (f e').val = ((digonGraph G).switch X).sign e'.val
  rw [sign_switch]; dsimp only [f]; split_ifs <;> simp

/-- A multigraph isomorphism `Φ : G.Iso H` lifts to `(digonGraph G).Iso (digonGraph H)`. -/
def digonGraphIsoOfGraphIso {G : Graph α₁ β₁} {H : Graph α₂ β₂} (Φ : G.Iso H) :
    (digonGraph G).Iso (digonGraph H) where
  toGraphIso :=
    { vertexEquiv := Φ.vertexEquiv
      edgeEquiv :=
        { toFun e := ⟨((Φ.edgeEquiv ⟨e.val.1, e.property.1⟩).val, e.val.2),
            ⟨(Φ.edgeEquiv ⟨e.val.1, e.property.1⟩).property, Set.mem_univ _⟩⟩
          invFun e := ⟨((Φ.edgeEquiv.symm ⟨e.val.1, e.property.1⟩).val, e.val.2),
            ⟨(Φ.edgeEquiv.symm ⟨e.val.1, e.property.1⟩).property, Set.mem_univ _⟩⟩
          left_inv e := by
            apply Subtype.ext; ext
            · exact congrArg Subtype.val (Φ.edgeEquiv.symm_apply_apply ⟨e.val.1, e.property.1⟩)
            · rfl
          right_inv e := by
            apply Subtype.ext; ext
            · exact congrArg Subtype.val (Φ.edgeEquiv.apply_symm_apply ⟨e.val.1, e.property.1⟩)
            · rfl }
      map_isLink_iff e x y := by
        simp only [digonGraph_isLink, Equiv.coe_fn_mk]
        exact Φ.map_isLink_iff ⟨e.val.1, e.property.1⟩ x y }
  map_sign _ := rfl

end DigonGraph

end SignedGraph
