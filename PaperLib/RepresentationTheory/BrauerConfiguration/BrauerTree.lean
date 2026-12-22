module

public import PaperLib.RepresentationTheory.BrauerConfiguration.GabrielIso
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Componentwise.Basic
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Componentwise.Decomposition

import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.RepresentationTheory.Quiver.Zigzag.Componentwise.Idempotents
import TauCeti.RepresentationTheory.Quiver.Zigzag.Componentwise.Multiplication

/-!
# Brauer Trees, Exceptional Multiplicities, Path Trees, and Zigzag Isomorphisms

This module develops the combinatorial and algebraic theory of *Brauer trees* within the
ribbon-angle `BrauerConfiguration` hierarchy under standard Lean axioms, following
Auslander–Reiten–Smalø (*Representation Theory of Artin Algebras*, 1995, Section X.2) and Rickard
(1989):

1. **Underlying simple graph, Brauer tree class, and exceptional multiplicity**:
   - `BrauerConfiguration.underlyingSimpleGraph`: simple graph on `Γ.Vertex` whose edges record
     non-loop partner pairs `(s(h), s(partner(h)))`.
   - `BrauerConfiguration.IsBrauerTree`: `Prop`-valued mixin class requiring every polygon to be a
     `2`-gon, absence of self-folded loops and parallel multiple edges, tree structure on
     `Γ.underlyingSimpleGraph`, and at most one vertex of multiplicity `> 1`.
   - `BrauerConfiguration.exceptionalMult`: canonical exceptional multiplicity
     `1 + ∑ᶠ w : Γ.Vertex, (Γ.m w - 1)`, equal to `1` iff `Γ` is multiplicity-free and equal to
     `Γ.m w₀` at any vertex `w₀` with `1 < Γ.m w₀`.
2. **Structural equivalences, Euler count, nondegeneracy threshold, and benchmarks**:
   - `BrauerConfiguration.dartEquiv` (`H ≃ Γ.underlyingSimpleGraph.Dart`) and
     `BrauerConfiguration.polygonEquivEdgeSet` (`Γ.Polygon ≃ Γ.underlyingSimpleGraph.edgeSet`).
   - Angle connectedness `IsBrauerTree.isConnected`, tree Euler relation
     `IsBrauerTree.card_vertex_eq_card_polygon_add_one`, nondegeneracy and Brauer-graph upgrade for
     `2 ≤ Nat.card Γ.Polygon`, converse `2 ≤ Nat.card Γ.Polygon` for nondegenerate
     multiplicity-free Brauer trees, and benchmark checks on `allTruncatedEdgeBrauerConfig`,
     `intervalBrauerGraph`, and `loopBrauerGraph`.
3. **Path Brauer trees and type-$A$ zigzag algebra isomorphisms**:
   - Multiplicity-free $e$-edge path Brauer tree `BrauerConfiguration.pathBrauerTree` (`e ≥ 1`),
     with polygon count `e`, underlying simple graph isomorphic to `SimpleGraph.pathGraph (e + 1)`,
     and `IsBrauerTree` instance.
   - Canonical $k$-algebra isomorphisms `BrauerConfiguration.pathBrauerTreeAlgEquivZigzag` (`2 ≤ e`)
     and `BrauerConfiguration.pathBrauerTreeFullAlgEquivZigzag` (`e ≥ 1`) with
     `TauCeti.zigzagAlgebra k (SimpleGraph.pathGraph e)`.

## Main declarations

* Core definitions and invariants:
  `BrauerConfiguration.underlyingSimpleGraph`, `BrauerConfiguration.IsBrauerTree`,
  `BrauerConfiguration.exceptionalMult`, `BrauerConfiguration.exceptionalMult_eq_one_iff`,
  `BrauerConfiguration.IsBrauerTree.exceptionalMult_eq_m_of_gt_one`.
* Structural theory and benchmarks:
  `BrauerConfiguration.dartEquiv`, `BrauerConfiguration.polygonEquivEdgeSet`,
  `BrauerConfiguration.IsBrauerTree.isConnected`,
  `BrauerConfiguration.IsBrauerTree.card_vertex_eq_card_polygon_add_one`,
  `BrauerConfiguration.IsBrauerTree.isNondegenerate_of_two_le_card_polygon`,
  `BrauerConfiguration.IsBrauerTree.two_le_card_polygon_of_isNondegenerate`,
  `BrauerConfiguration.instIsBrauerTreeAllTruncatedEdgeBrauerConfig`,
  `BrauerConfiguration.instIsBrauerTreeIntervalBrauerGraph`,
  `BrauerConfiguration.not_isBrauerTree_loopBrauerGraph`.
* Path Brauer trees and zigzag isomorphisms:
  `BrauerConfiguration.pathBrauerTree`, `BrauerConfiguration.pathBrauerTreePolygonEquiv`,
  `BrauerConfiguration.pathBrauerTreeUnderlyingIso`,
  `BrauerConfiguration.instIsBrauerTreePathBrauerTree`,
  `BrauerConfiguration.pathBrauerTreeAlgEquivZigzag`,
  `BrauerConfiguration.pathBrauerTreeFullAlgEquivZigzag`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics 36, Cambridge University Press (1995), Section X.2.
* J. Rickard, *Derived categories and stable equivalence*, J. Pure Appl. Algebra 61 (1989),
  303–317.
* R. S. Huerfano, M. Khovanov, *A category for the adjoint representation*, J. Algebra 246
  (2001), 514–542.
* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace BrauerConfiguration

section CoreDefinitions

variable {H : Type*}

/-- The underlying simple graph on `Γ.Vertex` attached to a Brauer configuration `Γ` on a finite
half-edge type `H`: two distinct vertices `w₁ ≠ w₂` are adjacent when some half-edge `h : H` has
`Γ.s h = w₁` and `Γ.s (Γ.partner h) = w₂`. -/
noncomputable def underlyingSimpleGraph [Finite H] (Γ : BrauerConfiguration H) :
    SimpleGraph Γ.Vertex where
  Adj w₁ w₂ :=
    let _ := Fintype.ofFinite H
    w₁ ≠ w₂ ∧ ∃ h : H, Γ.s h = w₁ ∧ Γ.s (Γ.partner h) = w₂
  symm := ⟨fun _ _ ↦ by
    let _ := Fintype.ofFinite H
    rintro ⟨hne, h, rfl, rfl⟩
    exact ⟨hne.symm, Γ.partner h, rfl, by rw [Γ.partner_partner]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `BrauerConfiguration.underlyingSimpleGraph`. -/
lemma underlyingSimpleGraph_def [Finite H] (Γ : BrauerConfiguration H) :
    Γ.underlyingSimpleGraph =
      { Adj := fun w₁ w₂ ↦
          let _ := Fintype.ofFinite H
          w₁ ≠ w₂ ∧ ∃ h : H, Γ.s h = w₁ ∧ Γ.s (Γ.partner h) = w₂
        symm := ⟨fun _ _ ↦ by
          let _ := Fintype.ofFinite H
          rintro ⟨hne, h, rfl, rfl⟩
          exact ⟨hne.symm, Γ.partner h, rfl, by rw [Γ.partner_partner]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  unfold underlyingSimpleGraph
  rfl

/-- Adjacency characterization for `BrauerConfiguration.underlyingSimpleGraph`. -/
@[simp]
theorem underlyingSimpleGraph_adj [Fintype H] (Γ : BrauerConfiguration H) (w₁ w₂ : Γ.Vertex) :
    Γ.underlyingSimpleGraph.Adj w₁ w₂ ↔
      w₁ ≠ w₂ ∧ ∃ h : H, Γ.s h = w₁ ∧ Γ.s (Γ.partner h) = w₂ := by
  change (let _ := Fintype.ofFinite H
    w₁ ≠ w₂ ∧ ∃ h : H, Γ.s h = w₁ ∧ Γ.s (Γ.partner h) = w₂) ↔ _
  convert Iff.rfl

/-- A ribbon-angle Brauer configuration `Γ` on a finite half-edge type `H` is a *Brauer tree*
(Auslander–Reiten–Smalø 1995, Section X.2) when every polygon is an edge (`2`-gon), there are no
self-folded loops or parallel multiple edges, `Γ.underlyingSimpleGraph` is a tree, and at most one
vertex has multiplicity strictly greater than `1`. -/
class IsBrauerTree [Finite H] (Γ : BrauerConfiguration H) : Prop where
  /-- Every polygon of `Γ` is a `2`-gon. -/
  isEdge :
    let _ := Fintype.ofFinite H
    ∀ U : Γ.Polygon, Γ.IsEdge U
  /-- No half-edge has both endpoints at the same vertex. -/
  not_self_loop :
    let _ := Fintype.ofFinite H
    ∀ h : H, Γ.s (Γ.partner h) ≠ Γ.s h
  /-- Distinct half-edges cannot share both incident vertex and partner vertex. -/
  angle_unique :
    let _ := Fintype.ofFinite H
    ∀ ⦃h₁ h₂ : H⦄, Γ.s h₁ = Γ.s h₂ → Γ.s (Γ.partner h₁) = Γ.s (Γ.partner h₂) → h₁ = h₂
  /-- The underlying simple graph on `Γ.Vertex` is connected and acyclic. -/
  isTree : Γ.underlyingSimpleGraph.IsTree
  /-- At most one vertex has multiplicity strictly greater than `1`. -/
  atMostOne_exceptional : ∀ ⦃w₁ w₂ : Γ.Vertex⦄, 1 < Γ.m w₁ → 1 < Γ.m w₂ → w₁ = w₂

/-- Unpacking characterization of `BrauerConfiguration.IsBrauerTree`. -/
theorem isBrauerTree_iff [Fintype H] (Γ : BrauerConfiguration H) :
    Γ.IsBrauerTree ↔
      (∀ U : Γ.Polygon, Γ.IsEdge U) ∧
      (∀ h : H, Γ.s (Γ.partner h) ≠ Γ.s h) ∧
      (∀ ⦃h₁ h₂ : H⦄, Γ.s h₁ = Γ.s h₂ → Γ.s (Γ.partner h₁) = Γ.s (Γ.partner h₂) → h₁ = h₂) ∧
      Γ.underlyingSimpleGraph.IsTree ∧
      (∀ ⦃w₁ w₂ : Γ.Vertex⦄, 1 < Γ.m w₁ → 1 < Γ.m w₂ → w₁ = w₂) := by
  have hft : Fintype.ofFinite H = ‹Fintype H› := Subsingleton.elim _ _
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3
    rw [hft] at h1 h2 h3
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, h4, h5⟩ <;> dsimp only <;> rwa [hft]

private lemma isEdge_of_isBrauerTree [Fintype H] (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] :
    ∀ U : Γ.Polygon, Γ.IsEdge U :=
  ((Γ.isBrauerTree_iff).mp ‹_›).1

private lemma not_self_loop_of_isBrauerTree [Fintype H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] : ∀ h : H, Γ.s (Γ.partner h) ≠ Γ.s h :=
  ((Γ.isBrauerTree_iff).mp ‹_›).2.1

private lemma angle_unique_of_isBrauerTree [Fintype H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] :
    ∀ ⦃h₁ h₂ : H⦄, Γ.s h₁ = Γ.s h₂ → Γ.s (Γ.partner h₁) = Γ.s (Γ.partner h₂) → h₁ = h₂ :=
  ((Γ.isBrauerTree_iff).mp ‹_›).2.2.1

/-- The *exceptional multiplicity* `1 + ∑ᶠ w : Γ.Vertex, (Γ.m w - 1)` of a Brauer configuration
`Γ`, equal to `1` when `Γ` is multiplicity-free and equal to `Γ.m w₀` at the exceptional vertex
`w₀` when `1 < Γ.m w₀` in a Brauer tree. -/
noncomputable def exceptionalMult (Γ : BrauerConfiguration H) : ℕ :=
  1 + ∑ᶠ w : Γ.Vertex, (Γ.m w - 1)

/-- Definitional unfolding of `BrauerConfiguration.exceptionalMult`. -/
lemma exceptionalMult_def (Γ : BrauerConfiguration H) :
    Γ.exceptionalMult = 1 + ∑ᶠ w : Γ.Vertex, (Γ.m w - 1) := by
  unfold exceptionalMult
  rfl

/-- Every Brauer configuration has positive exceptional multiplicity. -/
theorem exceptionalMult_pos (Γ : BrauerConfiguration H) : 0 < Γ.exceptionalMult := by
  rw [exceptionalMult_def]
  omega

/-- On a finite half-edge type `H`, `Γ.exceptionalMult = 1` if and only if `Γ` is
multiplicity-free. -/
theorem exceptionalMult_eq_one_iff [Finite H] (Γ : BrauerConfiguration H) :
    Γ.exceptionalMult = 1 ↔ Γ.IsMultiplicityFree := by
  cases nonempty_fintype Γ.Vertex
  rw [exceptionalMult_def, finsum_eq_sum_of_fintype, Γ.isMultiplicityFree_iff]
  have hsum : (1 + ∑ w : Γ.Vertex, (Γ.m w - 1) = 1) ↔
      ∑ w : Γ.Vertex, (Γ.m w - 1) = 0 := by omega
  rw [hsum, Finset.sum_eq_zero_iff]
  refine ⟨fun h w ↦ ?_, fun h w _ ↦ by simp [h w]⟩
  have hw := h w (Finset.mem_univ w)
  have hpos := Γ.one_le_m w
  omega

/-- In a Brauer tree `Γ`, if a vertex `w₀` has multiplicity `1 < Γ.m w₀`, then
`Γ.exceptionalMult = Γ.m w₀`. -/
theorem IsBrauerTree.exceptionalMult_eq_m_of_gt_one [Finite H] {Γ : BrauerConfiguration H}
    [Γ.IsBrauerTree] {w₀ : Γ.Vertex} (hw₀ : 1 < Γ.m w₀) :
    Γ.exceptionalMult = Γ.m w₀ := by
  rw [exceptionalMult_def, finsum_eq_single _ w₀]
  · omega
  · intro w hne
    have hle : ¬ (1 < Γ.m w) := fun hw ↦ hne (IsBrauerTree.atMostOne_exceptional hw hw₀)
    have hpos := Γ.one_le_m w
    omega

end CoreDefinitions

section StructuralTheory

variable {H : Type*}

/-- Canonical bijection between the half-edges `H` of a Brauer tree `Γ` and the oriented darts of
`Γ.underlyingSimpleGraph`, sending `h` to the dart from `Γ.s h` to `Γ.s (Γ.partner h)`. -/
noncomputable def dartEquiv [Finite H] (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] :
    H ≃ Γ.underlyingSimpleGraph.Dart := by
  let _ := Fintype.ofFinite H
  exact
    { toFun := fun h ↦
        ⟨(Γ.s h, Γ.s (Γ.partner h)),
          (Γ.underlyingSimpleGraph_adj _ _).mpr
            ⟨(not_self_loop_of_isBrauerTree Γ h).symm, h, rfl, rfl⟩⟩
      invFun := fun d ↦
        (((Γ.underlyingSimpleGraph_adj d.fst d.snd).mp d.adj).2).choose
      left_inv := fun h ↦ by
        have hspec :=
          (((Γ.underlyingSimpleGraph_adj (Γ.s h) (Γ.s (Γ.partner h))).mp
            ((Γ.underlyingSimpleGraph_adj _ _).mpr
              ⟨(not_self_loop_of_isBrauerTree Γ h).symm, h, rfl, rfl⟩)).2).choose_spec
        exact angle_unique_of_isBrauerTree Γ hspec.1 hspec.2
      right_inv := fun d ↦ by
        have hspec := (((Γ.underlyingSimpleGraph_adj d.fst d.snd).mp d.adj).2).choose_spec
        ext <;> [exact hspec.1; exact hspec.2] }

/-- First-vertex projection of `BrauerConfiguration.dartEquiv`. -/
@[simp]
theorem dartEquiv_fst [Finite H] (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h : H) :
    (Γ.dartEquiv h).fst = Γ.s h := by
  unfold dartEquiv
  rfl

/-- Second-vertex projection of `BrauerConfiguration.dartEquiv`. -/
@[simp]
theorem dartEquiv_snd [Fintype H] (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h : H) :
    (Γ.dartEquiv h).snd = Γ.s (Γ.partner h) := by
  unfold dartEquiv
  change Γ.s (@partner H (Fintype.ofFinite H) Γ h) = Γ.s (Γ.partner h)
  rw [Subsingleton.elim (Fintype.ofFinite H) ‹Fintype H›]

/-- `BrauerConfiguration.dartEquiv` intertwines `Γ.partner` with `SimpleGraph.Dart.symm`. -/
@[simp]
theorem dartEquiv_partner [Fintype H] (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h : H) :
    Γ.dartEquiv (Γ.partner h) = (Γ.dartEquiv h).symm := by
  ext
  · simp
  · simp [Γ.partner_partner]

/-- Canonical bijection between the polygons `Γ.Polygon` of a Brauer tree `Γ` and the undirected
edges `Γ.underlyingSimpleGraph.edgeSet`. -/
noncomputable def polygonEquivEdgeSet [Finite H] (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] :
    Γ.Polygon ≃ Γ.underlyingSimpleGraph.edgeSet := by
  classical
  let _ := Fintype.ofFinite H
  refine Equiv.ofBijective
    (Quotient.lift (fun h : H ↦ (⟨(Γ.dartEquiv h).edge, (Γ.dartEquiv h).edge_mem⟩ :
        Γ.underlyingSimpleGraph.edgeSet)) fun h₁ h₂ hψ ↦ ?_)
    ⟨?_, ?_⟩
  · have hp : Γ.polygonOf h₁ = Γ.polygonOf h₂ := (Γ.polygonOf_eq_iff).mpr hψ
    by_cases hne : h₁ = h₂
    · subst hne; rfl
    · have hpart : h₁ = Γ.partner h₂ :=
        (isEdge_of_isBrauerTree Γ (Γ.polygonOf h₂)).eq_partner_of_ne hp hne
      subst hpart
      apply Subtype.ext
      simp [SimpleGraph.Dart.edge_symm]
  · intro U₁ U₂ hEq
    obtain ⟨h₁, rfl⟩ := Γ.exists_polygonOf_eq U₁
    obtain ⟨h₂, rfl⟩ := Γ.exists_polygonOf_eq U₂
    have hedge_eq : (Γ.dartEquiv h₁).edge = (Γ.dartEquiv h₂).edge := congrArg Subtype.val hEq
    simp only [SimpleGraph.Dart.edge, Sym2.eq_iff] at hedge_eq
    rcases hedge_eq with ⟨hf, hs⟩ | ⟨hf, hs⟩
    · have hd : Γ.dartEquiv h₁ = Γ.dartEquiv h₂ := by ext <;> [exact hf; exact hs]
      rw [Γ.dartEquiv.injective hd]
    · have hd : Γ.dartEquiv h₁ = (Γ.dartEquiv h₂).symm := by ext <;> [exact hf; exact hs]
      rw [← Γ.dartEquiv_partner h₂] at hd
      rw [Γ.dartEquiv.injective hd, Γ.polygonOf_partner]
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      let d : Γ.underlyingSimpleGraph.Dart := ⟨(u, v), he⟩
      refine ⟨Γ.polygonOf (Γ.dartEquiv.symm d), ?_⟩
      apply Subtype.ext
      change (Γ.dartEquiv (Γ.dartEquiv.symm d)).edge = s(u, v)
      rw [Γ.dartEquiv.apply_symm_apply]
      rfl

/-- Evaluation of `BrauerConfiguration.polygonEquivEdgeSet` on `Γ.polygonOf h`. -/
@[simp]
theorem coe_polygonEquivEdgeSet_polygonOf [Fintype H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] (h : H) :
    ((Γ.polygonEquivEdgeSet (Γ.polygonOf h) : Γ.underlyingSimpleGraph.edgeSet) :
      Sym2 Γ.Vertex) = s(Γ.s h, Γ.s (Γ.partner h)) := by
  classical
  unfold polygonEquivEdgeSet
  change (Γ.dartEquiv h).edge = _
  simp [SimpleGraph.Dart.edge]

/-- Every Brauer tree `Γ` is angle-connected (`BrauerConfiguration.IsConnected`). -/
theorem IsBrauerTree.isConnected [Finite H] {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] :
    Γ.IsConnected := by
  cases nonempty_fintype H
  have hwalk : ∀ {w₁ w₂ : Γ.Vertex}, Γ.underlyingSimpleGraph.Walk w₁ w₂ →
      ∀ {h₁ h₂ : H}, Γ.s h₁ = w₁ → Γ.s h₂ = w₂ → Relation.ReflTransGen Γ.AngleStep h₁ h₂ := by
    intro w₁ w₂ p
    induction p with
    | nil =>
      intro h₁ h₂ hs₁ hs₂
      exact Relation.ReflTransGen.single (Or.inl (hs₁.trans hs₂.symm))
    | cons hadj p ih =>
      intro h₁ h₂ hs₁ hs₂
      obtain ⟨_, h, rfl, rfl⟩ := (Γ.underlyingSimpleGraph_adj _ _).mp hadj
      have h1 : Relation.ReflTransGen Γ.AngleStep h₁ h :=
        Relation.ReflTransGen.single (Or.inl hs₁)
      have h2 : Relation.ReflTransGen Γ.AngleStep h (Γ.partner h) :=
        Relation.ReflTransGen.single (Or.inr (Γ.polygonOf_partner h).symm)
      exact (h1.trans h2).trans (ih rfl hs₂)
  refine ⟨fun h₁ h₂ ↦ ?_⟩
  obtain ⟨p⟩ := (IsBrauerTree.isTree (Γ := Γ)).connected (Γ.s h₁) (Γ.s h₂)
  exact hwalk p rfl rfl

/-- Tree Euler relation for a Brauer tree `Γ`: `Nat.card Γ.Vertex = Nat.card Γ.Polygon + 1`. -/
theorem IsBrauerTree.card_vertex_eq_card_polygon_add_one [Finite H] {Γ : BrauerConfiguration H}
    [Γ.IsBrauerTree] :
    Nat.card Γ.Vertex = Nat.card Γ.Polygon + 1 := by
  classical
  cases nonempty_fintype H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have htree := (IsBrauerTree.isTree (Γ := Γ)).card_edgeFinset
  rw [SimpleGraph.edgeFinset, Set.toFinset_card,
    ← Fintype.card_congr Γ.polygonEquivEdgeSet] at htree
  omega

/-- Every Brauer tree with at least two polygons (`2 ≤ Nat.card Γ.Polygon`) is nondegenerate. -/
theorem IsBrauerTree.isNondegenerate_of_two_le_card_polygon [Finite H]
    {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] (h2 : 2 ≤ Nat.card Γ.Polygon) :
    Γ.IsNondegenerate := by
  have : Γ.IsConnected := IsBrauerTree.isConnected
  have : Nontrivial Γ.Polygon := (Finite.one_lt_card_iff_nontrivial).mp (by omega)
  infer_instance

/-- Every Brauer tree on `[Fintype H]` with `2 ≤ Nat.card Γ.Polygon` is a Brauer graph. -/
theorem IsBrauerTree.isBrauerGraph_of_two_le_card_polygon [Fintype H]
    {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] (h2 : 2 ≤ Nat.card Γ.Polygon) :
    Γ.IsBrauerGraph :=
  { toIsNondegenerate := IsBrauerTree.isNondegenerate_of_two_le_card_polygon h2
    isEdge := isEdge_of_isBrauerTree Γ }

/-- Every nondegenerate multiplicity-free Brauer tree has at least two polygons
(`2 ≤ Nat.card Γ.Polygon`). -/
theorem IsBrauerTree.two_le_card_polygon_of_isNondegenerate [Finite H]
    {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] [Γ.IsNondegenerate] [Γ.IsMultiplicityFree] :
    2 ≤ Nat.card Γ.Polygon := by
  classical
  cases nonempty_fintype H
  have hpos : 0 < Nat.card Γ.Polygon := by
    have : Nonempty Γ.Polygon := Γ.polygon_nonempty
    exact Nat.card_pos
  by_contra hlt
  have hcardP : Fintype.card Γ.Polygon = 1 := by
    rw [← Nat.card_eq_fintype_card]
    omega
  have hcardH : Fintype.card H = 2 := by
    rw [Γ.card_eq_two_mul_card_polygon_of_forall_isEdge (isEdge_of_isBrauerTree Γ), hcardP]
  have hcardV : Fintype.card Γ.Vertex = 2 := by
    have hV := IsBrauerTree.card_vertex_eq_card_polygon_add_one (Γ := Γ)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardP] at hV
    exact hV
  have hbij : Function.Bijective Γ.s :=
    (Fintype.bijective_iff_surjective_and_card Γ.s).mpr ⟨Γ.s_surjective, hcardH.trans hcardV.symm⟩
  have htrunc : ∀ w : Γ.Vertex, Γ.IsTruncated w := by
    intro w
    obtain ⟨h, rfl⟩ := Γ.s_surjective w
    have hfix : Γ.σ h = h := hbij.1 (Γ.s_σ h)
    have hval : Γ.valency (Γ.s h) = 1 := by
      rw [Γ.valency_s, Γ.anglePeriod_def]
      exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    rw [Γ.isTruncated_iff, Γ.m_eq_one_of_isMultiplicityFree, hval]
  obtain ⟨h₀⟩ := Γ.nonempty
  obtain ⟨h, _, hnt⟩ := Γ.exists_not_isTruncated_of_isNondegenerate (Γ.polygonOf h₀)
  exact hnt (htrunc (Γ.s h))

end StructuralTheory

section BenchmarkConfigurations

private lemma isBrauerTree_of_fin2_one (Γ : BrauerConfiguration (Fin 2)) (hσ : Γ.σ = 1)
    (hψ : ∀ a b : Fin 2, Γ.ψ a b)
    (hm : ∀ ⦃w₁ w₂ : Γ.Vertex⦄, 1 < Γ.m w₁ → 1 < Γ.m w₂ → w₁ = w₂) :
    Γ.IsBrauerTree := by
  have hedge : ∀ U : Γ.Polygon, Γ.IsEdge U := by
    intro U
    obtain ⟨h, rfl⟩ := Γ.exists_polygonOf_eq U
    rw [Γ.isEdge_iff, Γ.polygonSize_def]
    have hset : Γ.polygonFinset (Γ.polygonOf h) = Finset.univ := by
      ext x
      simp [Γ.mem_polygonFinset_iff, Γ.polygonOf_eq_iff, hψ x h]
    rw [hset, Finset.card_fin]
  have hs_inj : Function.Injective Γ.s := by
    intro a b hab
    rw [Γ.s_eq_iff, hσ] at hab
    rcases hab with ⟨k, hk⟩
    simpa using hk
  have hpart : ∀ h : Fin 2, Γ.partner h = 1 - h := by
    intro h
    have hne : (1 - h : Fin 2) ≠ h := by fin_cases h <;> decide
    have hpol : Γ.polygonOf (1 - h) = Γ.polygonOf h := (Γ.polygonOf_eq_iff).mpr (hψ _ _)
    exact ((hedge (Γ.polygonOf h)).eq_partner_of_ne hpol hne).symm
  let hsEquiv : Fin 2 ≃ Γ.Vertex :=
    Equiv.ofBijective Γ.s ⟨hs_inj, Γ.s_surjective⟩
  have hiso : SimpleGraph.pathGraph 2 ≃g Γ.underlyingSimpleGraph :=
    { toEquiv := hsEquiv
      map_rel_iff' := @fun i j ↦ by
        change Γ.underlyingSimpleGraph.Adj (Γ.s i) (Γ.s j) ↔ (SimpleGraph.pathGraph 2).Adj i j
        rw [Γ.underlyingSimpleGraph_adj]
        constructor
        · rintro ⟨_, h, hs₁, h2⟩
          have hi : h = i := hs_inj hs₁
          subst hi
          have hj : j = 1 - h := (hs_inj h2.symm).trans (hpart h)
          subst hj
          fin_cases h <;> decide
        · intro hadj
          have hne : Γ.s i ≠ Γ.s j := fun hEq ↦ hadj.ne (hs_inj hEq)
          refine ⟨hne, i, rfl, ?_⟩
          rw [hpart i]
          congr 1
          fin_cases i <;> fin_cases j <;> simp_all }
  exact (Γ.isBrauerTree_iff).mpr
    ⟨hedge,
      fun h hEq ↦ by
        have := hs_inj hEq
        rw [hpart h] at this
        fin_cases h <;> simp at this,
      fun _ _ hs₁ _ ↦ hs_inj hs₁,
      hiso.isTree_iff.mp (SimpleGraph.isTree_pathGraph_add_one 1),
      hm⟩

/-- `BrauerConfiguration.allTruncatedEdgeBrauerConfig` is a single-edge multiplicity-free Brauer
tree. -/
instance instIsBrauerTreeAllTruncatedEdgeBrauerConfig :
    allTruncatedEdgeBrauerConfig.IsBrauerTree :=
  isBrauerTree_of_fin2_one allTruncatedEdgeBrauerConfig rfl (fun _ _ ↦ trivial) fun w₁ _ hw₁ _ ↦ by
    rw [allTruncatedEdgeBrauerConfig_m] at hw₁
    omega

/-- `BrauerConfiguration.allTruncatedEdgeBrauerConfig` has exceptional multiplicity `1`. -/
@[simp]
theorem exceptionalMult_allTruncatedEdgeBrauerConfig :
    allTruncatedEdgeBrauerConfig.exceptionalMult = 1 :=
  (allTruncatedEdgeBrauerConfig.exceptionalMult_eq_one_iff).mpr inferInstance

/-- `BrauerConfiguration.allTruncatedEdgeBrauerConfig` has polygon count `1`. -/
@[simp]
theorem card_polygon_allTruncatedEdgeBrauerConfig :
    Nat.card allTruncatedEdgeBrauerConfig.Polygon = 1 :=
  @Nat.card_unique _ ⟨allTruncatedEdgeBrauerConfig.polygonOf 0⟩ inferInstance

/-- `BrauerConfiguration.intervalBrauerGraph` is a single-edge Brauer tree with exceptional
multiplicity `2`. -/
instance instIsBrauerTreeIntervalBrauerGraph : intervalBrauerGraph.IsBrauerTree :=
  isBrauerTree_of_fin2_one intervalBrauerGraph rfl (fun _ _ ↦ trivial) fun w₁ w₂ hw₁ hw₂ ↦ by
    obtain ⟨h₁, rfl⟩ := intervalBrauerGraph.s_surjective w₁
    obtain ⟨h₂, rfl⟩ := intervalBrauerGraph.s_surjective w₂
    rw [intervalBrauerGraph_m_s] at hw₁ hw₂
    have hh₁ : h₁ = 0 := by split_ifs at hw₁ with h <;> [exact h; omega]
    have hh₂ : h₂ = 0 := by split_ifs at hw₂ with h <;> [exact h; omega]
    rw [hh₁, hh₂]

/-- `BrauerConfiguration.intervalBrauerGraph` has exceptional multiplicity `2`. -/
@[simp]
theorem exceptionalMult_intervalBrauerGraph : intervalBrauerGraph.exceptionalMult = 2 := by
  have hm0 : 1 < intervalBrauerGraph.m (intervalBrauerGraph.s 0) := by
    rw [intervalBrauerGraph_m_s]
    decide
  rw [IsBrauerTree.exceptionalMult_eq_m_of_gt_one hm0, intervalBrauerGraph_m_s]
  rfl

/-- `BrauerConfiguration.intervalBrauerGraph` has polygon count `1`. -/
@[simp]
theorem card_polygon_intervalBrauerGraph : Nat.card intervalBrauerGraph.Polygon = 1 := by
  have : Subsingleton intervalBrauerGraph.Polygon :=
    ⟨fun U V ↦ by
      obtain ⟨h₁, rfl⟩ := intervalBrauerGraph.exists_polygonOf_eq U
      obtain ⟨h₂, rfl⟩ := intervalBrauerGraph.exists_polygonOf_eq V
      exact (intervalBrauerGraph.polygonOf_eq_iff).mpr trivial⟩
  exact @Nat.card_unique _ ⟨intervalBrauerGraph.polygonOf 0⟩ this

/-- The single-loop Brauer graph `BrauerConfiguration.loopBrauerGraph` is not a Brauer tree. -/
theorem not_isBrauerTree_loopBrauerGraph : ¬ loopBrauerGraph.IsBrauerTree := by
  intro hBT
  have hloop := ((loopBrauerGraph.isBrauerTree_iff).mp hBT).2.1 0
  exact hloop (loopBrauerGraph_s_eq (loopBrauerGraph.partner 0))

end BenchmarkConfigurations

section PathBrauerTree

/-- Fixed-point-free involution on `Fin (2 * e)` pairing half-edges `2 * i` and `2 * i + 1` of the
`i`-th edge (`0 ≤ i < e`). -/
def pathPolygonPerm (e : ℕ) : Equiv.Perm (Fin (2 * e)) where
  toFun h := ⟨if h.val % 2 = 0 then h.val + 1 else h.val - 1, by split_ifs <;> omega⟩
  invFun h := ⟨if h.val % 2 = 0 then h.val + 1 else h.val - 1, by split_ifs <;> omega⟩
  left_inv h := by ext; dsimp only; split_ifs <;> omega
  right_inv h := by ext; dsimp only; split_ifs <;> omega

/-- Definitional unfolding of `BrauerConfiguration.pathPolygonPerm` on values. -/
@[simp]
theorem pathPolygonPerm_apply_val {e : ℕ} (h : Fin (2 * e)) :
    (pathPolygonPerm e h).val = if h.val % 2 = 0 then h.val + 1 else h.val - 1 := by
  unfold pathPolygonPerm
  rfl

/-- `BrauerConfiguration.pathPolygonPerm` is an involution. -/
theorem pathPolygonPerm_involutive (e : ℕ) : Function.Involutive (pathPolygonPerm e) := fun h ↦ by
  ext
  simp only [pathPolygonPerm_apply_val]
  split_ifs <;> omega

/-- `BrauerConfiguration.pathPolygonPerm` has no fixed points. -/
theorem pathPolygonPerm_ne_self {e : ℕ} (h : Fin (2 * e)) : pathPolygonPerm e h ≠ h := by
  intro hEq
  have hval := congrArg Fin.val hEq
  rw [pathPolygonPerm_apply_val] at hval
  split_ifs at hval <;> omega

/-- Vertex involution on `Fin (2 * e)` fixing endpoint half-edges `0` and `2 * e - 1` and swapping
interior half-edges `2 * i - 1` and `2 * i` (`1 ≤ i < e`). -/
def pathVertexPerm (e : ℕ) : Equiv.Perm (Fin (2 * e)) where
  toFun h :=
    ⟨if h.val = 0 ∨ h.val = 2 * e - 1 then h.val
      else if h.val % 2 = 1 then h.val + 1 else h.val - 1, by split_ifs <;> omega⟩
  invFun h :=
    ⟨if h.val = 0 ∨ h.val = 2 * e - 1 then h.val
      else if h.val % 2 = 1 then h.val + 1 else h.val - 1, by split_ifs <;> omega⟩
  left_inv h := by
    ext
    have := h.isLt
    dsimp only
    split_ifs <;> simp_all <;> omega
  right_inv h := by
    ext
    have := h.isLt
    dsimp only
    split_ifs <;> simp_all <;> omega

/-- Definitional unfolding of `BrauerConfiguration.pathVertexPerm` on values. -/
@[simp]
theorem pathVertexPerm_apply_val {e : ℕ} (h : Fin (2 * e)) :
    (pathVertexPerm e h).val =
      if h.val = 0 ∨ h.val = 2 * e - 1 then h.val
      else if h.val % 2 = 1 then h.val + 1
      else h.val - 1 := by
  unfold pathVertexPerm
  rfl

/-- `BrauerConfiguration.pathVertexPerm` is an involution. -/
theorem pathVertexPerm_involutive (e : ℕ) : Function.Involutive (pathVertexPerm e) := fun h ↦ by
  ext
  have := h.isLt
  simp only [pathVertexPerm_apply_val]
  split_ifs <;> simp_all <;> omega

/-- Multiplicity-free `e`-edge linear path Brauer tree on `Fin (2 * e)` (`e ≥ 1`). -/
def pathBrauerTree (e : ℕ) [NeZero e] : BrauerConfiguration (Fin (2 * e)) :=
  have : Nonempty (Fin (2 * e)) := ⟨⟨0, Nat.mul_pos Nat.zero_lt_two (NeZero.pos e)⟩⟩
  ofPolygonPerm (pathVertexPerm e) (pathPolygonPerm e) pathPolygonPerm_ne_self
    (fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one)

/-- Definitional unfolding of `BrauerConfiguration.pathBrauerTree`. -/
lemma pathBrauerTree_def (e : ℕ) [NeZero e] :
    pathBrauerTree e =
      have : Nonempty (Fin (2 * e)) := ⟨⟨0, Nat.mul_pos Nat.zero_lt_two (NeZero.pos e)⟩⟩
      ofPolygonPerm (pathVertexPerm e) (pathPolygonPerm e) pathPolygonPerm_ne_self
        (fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) := by
  unfold pathBrauerTree
  rfl

@[simp]
private lemma pathBrauerTree_σ (e : ℕ) [NeZero e] :
    (pathBrauerTree e).σ = pathVertexPerm e := by
  rw [pathBrauerTree_def, ofPolygonPerm_σ]

private lemma pathBrauerTree_ψ (e : ℕ) [NeZero e] :
    (pathBrauerTree e).ψ = Equiv.Perm.SameCycle.setoid (pathPolygonPerm e) := by
  rw [pathBrauerTree_def, ofPolygonPerm_ψ]

@[simp]
private lemma pathBrauerTree_m (e : ℕ) [NeZero e] (w : (pathBrauerTree e).Vertex) :
    (pathBrauerTree e).m w = 1 := by
  unfold pathBrauerTree
  rfl

/-- `BrauerConfiguration.pathBrauerTree` is multiplicity-free for every `e ≥ 1`. -/
instance instIsMultiplicityFreePathBrauerTree (e : ℕ) [NeZero e] :
    (pathBrauerTree e).IsMultiplicityFree where
  m_eq_one := pathBrauerTree_m e

private lemma sameCycle_iff_of_involutive_perm {α : Type*} {f : Equiv.Perm α}
    (hf : Function.Involutive f) {x y : α} :
    f.SameCycle x y ↔ y = x ∨ y = f x := by
  have hsq : f ^ (2 : ℤ) = 1 := by
    ext z
    change f (f z) = z
    exact hf z
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [show m + m = 2 * m by omega, zpow_mul, hsq, one_zpow]
      rfl
    · right
      rw [zpow_add, zpow_mul, hsq, one_zpow, zpow_one, one_mul]
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.rfl
    · exact ⟨1, by simp⟩

private lemma polygonOf_pathBrauerTree_eq_iff (e : ℕ) [NeZero e] (h₁ h₂ : Fin (2 * e)) :
    (pathBrauerTree e).polygonOf h₁ = (pathBrauerTree e).polygonOf h₂ ↔
      h₁.val / 2 = h₂.val / 2 := by
  rw [(pathBrauerTree e).polygonOf_eq_iff, pathBrauerTree_ψ]
  change (pathPolygonPerm e).SameCycle h₁ h₂ ↔ _
  rw [sameCycle_iff_of_involutive_perm (pathPolygonPerm_involutive e)]
  simp only [Fin.ext_iff, pathPolygonPerm_apply_val]
  split_ifs <;> omega

private lemma s_pathBrauerTree_eq_iff (e : ℕ) [NeZero e] (h₁ h₂ : Fin (2 * e)) :
    (pathBrauerTree e).s h₁ = (pathBrauerTree e).s h₂ ↔
      (h₁.val + 1) / 2 = (h₂.val + 1) / 2 := by
  rw [(pathBrauerTree e).s_eq_iff, pathBrauerTree_σ,
    sameCycle_iff_of_involutive_perm (pathVertexPerm_involutive e)]
  simp only [Fin.ext_iff, pathVertexPerm_apply_val]
  split_ifs <;> omega

private lemma partner_pathBrauerTree (e : ℕ) [NeZero e] (h : Fin (2 * e)) :
    (pathBrauerTree e).partner h = pathPolygonPerm e h := by
  have : Nonempty (Fin (2 * e)) := ⟨⟨0, Nat.mul_pos Nat.zero_lt_two (NeZero.pos e)⟩⟩
  rw [pathBrauerTree_def]
  exact partner_ofPolygonPerm_of_involutive (pathVertexPerm e) (pathPolygonPerm e)
    pathPolygonPerm_ne_self (fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) (pathPolygonPerm_involutive e) h

/-- Canonical bijection between the polygons of `BrauerConfiguration.pathBrauerTree e` and `Fin e`,
sending `polygonOf h` to `⟨h.val / 2, _⟩`. -/
def pathBrauerTreePolygonEquiv (e : ℕ) [NeZero e] : (pathBrauerTree e).Polygon ≃ Fin e where
  toFun := Quotient.lift (fun h : Fin (2 * e) ↦ (⟨h.val / 2, by omega⟩ : Fin e)) fun h₁ h₂ hψ ↦ by
    ext
    exact (polygonOf_pathBrauerTree_eq_iff e h₁ h₂).mp
      (((pathBrauerTree e).polygonOf_eq_iff).mpr hψ)
  invFun i := (pathBrauerTree e).polygonOf ⟨2 * i.val, by omega⟩
  left_inv U := by
    obtain ⟨h, rfl⟩ := (pathBrauerTree e).exists_polygonOf_eq U
    change (pathBrauerTree e).polygonOf ⟨2 * (h.val / 2), _⟩ = (pathBrauerTree e).polygonOf h
    rw [polygonOf_pathBrauerTree_eq_iff]
    dsimp only
    omega
  right_inv i := by
    ext
    change (2 * i.val) / 2 = i.val
    omega

/-- Evaluation of `BrauerConfiguration.pathBrauerTreePolygonEquiv` on `polygonOf h`. -/
@[simp]
theorem pathBrauerTreePolygonEquiv_polygonOf (e : ℕ) [NeZero e] (h : Fin (2 * e)) :
    pathBrauerTreePolygonEquiv e ((pathBrauerTree e).polygonOf h) = ⟨h.val / 2, by omega⟩ := by
  unfold pathBrauerTreePolygonEquiv
  rfl

/-- Inverse evaluation of `BrauerConfiguration.pathBrauerTreePolygonEquiv`. -/
@[simp]
theorem pathBrauerTreePolygonEquiv_symm_apply (e : ℕ) [NeZero e] (i : Fin e) :
    (pathBrauerTreePolygonEquiv e).symm i = (pathBrauerTree e).polygonOf ⟨2 * i.val, by omega⟩ := by
  unfold pathBrauerTreePolygonEquiv
  rfl

/-- `BrauerConfiguration.pathBrauerTree e` has exactly `e` polygons. -/
@[simp]
theorem card_polygon_pathBrauerTree (e : ℕ) [NeZero e] :
    Nat.card (pathBrauerTree e).Polygon = e := by
  rw [Nat.card_congr (pathBrauerTreePolygonEquiv e), Nat.card_fin]

private def pathBrauerTreeVertexEquiv (e : ℕ) [NeZero e] :
    (pathBrauerTree e).Vertex ≃ Fin (e + 1) where
  toFun := Quotient.lift (fun h : Fin (2 * e) ↦ (⟨(h.val + 1) / 2, by omega⟩ : Fin (e + 1)))
    fun h₁ h₂ hsc ↦ by
      ext
      exact (s_pathBrauerTree_eq_iff e h₁ h₂).mp (((pathBrauerTree e).s_eq_iff).mpr hsc)
  invFun v :=
    have hpos : 0 < e := NeZero.pos e
    (pathBrauerTree e).s ⟨min (2 * v.val) (2 * e - 1), by omega⟩
  left_inv w := by
    obtain ⟨h, rfl⟩ := (pathBrauerTree e).s_surjective w
    have hpos : 0 < e := NeZero.pos e
    change (pathBrauerTree e).s ⟨min (2 * ((h.val + 1) / 2)) (2 * e - 1), _⟩ =
      (pathBrauerTree e).s h
    rw [s_pathBrauerTree_eq_iff]
    dsimp only
    omega
  right_inv v := by
    have hpos : 0 < e := NeZero.pos e
    ext
    change (min (2 * v.val) (2 * e - 1) + 1) / 2 = v.val
    omega

/-- Graph isomorphism between the underlying simple graph of `pathBrauerTree e` and
`SimpleGraph.pathGraph (e + 1)`. -/
noncomputable def pathBrauerTreeUnderlyingIso (e : ℕ) [NeZero e] :
    (pathBrauerTree e).underlyingSimpleGraph ≃g SimpleGraph.pathGraph (e + 1) where
  toEquiv := pathBrauerTreeVertexEquiv e
  map_rel_iff' := @fun w₁ w₂ ↦ by
    obtain ⟨h₁, rfl⟩ := (pathBrauerTree e).s_surjective w₁
    obtain ⟨h₂, rfl⟩ := (pathBrauerTree e).s_surjective w₂
    rw [SimpleGraph.pathGraph_adj, (pathBrauerTree e).underlyingSimpleGraph_adj]
    have hv1 : (pathBrauerTreeVertexEquiv e ((pathBrauerTree e).s h₁)).val =
        (h₁.val + 1) / 2 := rfl
    have hv2 : (pathBrauerTreeVertexEquiv e ((pathBrauerTree e).s h₂)).val =
        (h₂.val + 1) / 2 := rfl
    rw [hv1, hv2]
    constructor
    · intro hadj
      have hne : (pathBrauerTree e).s h₁ ≠ (pathBrauerTree e).s h₂ := by
        intro hEq
        rw [s_pathBrauerTree_eq_iff] at hEq
        omega
      refine ⟨hne, ?_⟩
      rcases hadj with hlt | hgt
      · refine ⟨⟨2 * ((h₁.val + 1) / 2), by omega⟩, ?_, ?_⟩
        · rw [s_pathBrauerTree_eq_iff]; dsimp only; omega
        · rw [partner_pathBrauerTree, s_pathBrauerTree_eq_iff, pathPolygonPerm_apply_val]
          dsimp only; split_ifs <;> omega
      · refine ⟨⟨2 * ((h₂.val + 1) / 2) + 1, by omega⟩, ?_, ?_⟩
        · rw [s_pathBrauerTree_eq_iff]; dsimp only; omega
        · rw [partner_pathBrauerTree, s_pathBrauerTree_eq_iff, pathPolygonPerm_apply_val]
          dsimp only; split_ifs <;> omega
    · rintro ⟨_, h, hs₁, hs₂⟩
      rw [s_pathBrauerTree_eq_iff] at hs₁
      rw [partner_pathBrauerTree, s_pathBrauerTree_eq_iff, pathPolygonPerm_apply_val] at hs₂
      split_ifs at hs₂ <;> omega

/-- `BrauerConfiguration.pathBrauerTree e` is a Brauer tree for every `e ≥ 1`. -/
instance instIsBrauerTreePathBrauerTree (e : ℕ) [NeZero e] :
    (pathBrauerTree e).IsBrauerTree := by
  have : Nonempty (Fin (2 * e)) := ⟨⟨0, Nat.mul_pos Nat.zero_lt_two (NeZero.pos e)⟩⟩
  refine ((pathBrauerTree e).isBrauerTree_iff).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U
    unfold pathBrauerTree at U ⊢
    exact isEdge_ofPolygonPerm_of_involutive (pathVertexPerm e) (pathPolygonPerm e)
      pathPolygonPerm_ne_self (fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one)
      (pathPolygonPerm_involutive e) U
  · intro h hEq
    rw [partner_pathBrauerTree, s_pathBrauerTree_eq_iff, pathPolygonPerm_apply_val] at hEq
    split_ifs at hEq <;> omega
  · intro h₁ h₂ hs₁ hs₂
    rw [s_pathBrauerTree_eq_iff] at hs₁
    rw [partner_pathBrauerTree, partner_pathBrauerTree, s_pathBrauerTree_eq_iff,
      pathPolygonPerm_apply_val, pathPolygonPerm_apply_val] at hs₂
    ext
    split_ifs at hs₂ <;> omega
  · exact (pathBrauerTreeUnderlyingIso e).symm.isTree_iff.mp
      (SimpleGraph.isTree_pathGraph_add_one e)
  · intro w₁ _ hw₁ _
    rw [pathBrauerTree_m] at hw₁
    omega

/-- `BrauerConfiguration.pathBrauerTree e` has exceptional multiplicity `1`. -/
@[simp]
theorem exceptionalMult_pathBrauerTree (e : ℕ) [NeZero e] :
    (pathBrauerTree e).exceptionalMult = 1 :=
  ((pathBrauerTree e).exceptionalMult_eq_one_iff).mpr inferInstance

end PathBrauerTree

section PathBrauerTreeZigzag

open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

private lemma isTruncated_s_pathBrauerTree_iff (e : ℕ) [NeZero e] (h : Fin (2 * e)) :
    (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h) ↔
      h.val = 0 ∨ h.val = 2 * e - 1 := by
  rw [(pathBrauerTree e).isTruncated_iff, pathBrauerTree_m, one_mul,
    (pathBrauerTree e).valency_s, (pathBrauerTree e).anglePeriod_def, pathBrauerTree_σ,
    Function.minimalPeriod_eq_one_iff_isFixedPt]
  change pathVertexPerm e h = h ↔ _
  have := h.isLt
  simp only [Fin.ext_iff, pathVertexPerm_apply_val]
  split_ifs <;> omega

private lemma specialCycleLength_pathBrauerTree_of_not_isTruncated {e : ℕ} [NeZero e]
    {h : Fin (2 * e)} (ht : ¬ (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h)) :
    (pathBrauerTree e).specialCycleLength h = 2 := by
  have hne : pathVertexPerm e h ≠ h := by
    intro hEq
    apply ht
    rw [isTruncated_s_pathBrauerTree_iff]
    have hval := congrArg Fin.val hEq
    have := h.isLt
    rw [pathVertexPerm_apply_val] at hval
    split_ifs at hval <;> omega
  rw [(pathBrauerTree e).specialCycleLength_apply, pathBrauerTree_m, one_mul,
    (pathBrauerTree e).valency_eq_card_vertexFinset]
  have hset : (pathBrauerTree e).vertexFinset ((pathBrauerTree e).s h) =
      {h, pathVertexPerm e h} := by
    ext x
    simp only [mem_vertexFinset_iff, Finset.mem_insert, Finset.mem_singleton,
      (pathBrauerTree e).s_eq_iff, pathBrauerTree_σ]
    exact ⟨fun hx ↦ (sameCycle_iff_of_involutive_perm (pathVertexPerm_involutive e)).mp hx.symm,
      fun hx ↦ ((sameCycle_iff_of_involutive_perm (pathVertexPerm_involutive e)).mpr hx).symm⟩
  rw [hset]
  exact Finset.card_pair hne.symm

private def pathInteriorDart {e : ℕ} [NeZero e] (h : Fin (2 * e))
    (ht : ¬ (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h)) :
    (SimpleGraph.pathGraph e).Dart where
  fst := pathBrauerTreePolygonEquiv e ((pathBrauerTree e).polygonOf h)
  snd := pathBrauerTreePolygonEquiv e ((pathBrauerTree e).polygonOf ((pathBrauerTree e).σ h))
  adj := by
    have hbd : ¬ (h.val = 0 ∨ h.val = 2 * e - 1) :=
      mt (isTruncated_s_pathBrauerTree_iff e h).mpr ht
    have := h.isLt
    rw [SimpleGraph.pathGraph_adj, pathBrauerTree_σ, pathBrauerTreePolygonEquiv_polygonOf,
      pathBrauerTreePolygonEquiv_polygonOf]
    dsimp only
    rw [pathVertexPerm_apply_val]
    split_ifs <;> omega

@[simp]
private lemma pathInteriorDart_fst {e : ℕ} [NeZero e] (h : Fin (2 * e))
    (ht : ¬ (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h)) :
    (pathInteriorDart h ht).fst =
      pathBrauerTreePolygonEquiv e ((pathBrauerTree e).polygonOf h) :=
  rfl

@[simp]
private lemma pathInteriorDart_snd {e : ℕ} [NeZero e] (h : Fin (2 * e))
    (ht : ¬ (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h)) :
    (pathInteriorDart h ht).snd =
      pathBrauerTreePolygonEquiv e ((pathBrauerTree e).polygonOf ((pathBrauerTree e).σ h)) :=
  rfl

private lemma pathInteriorDart_σ {e : ℕ} [NeZero e] (h : Fin (2 * e))
    (ht : ¬ (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h)) :
    pathInteriorDart ((pathBrauerTree e).σ h) ((pathBrauerTree e).not_isTruncated_σ ht) =
      (pathInteriorDart h ht).symm := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · rfl
  · change pathBrauerTreePolygonEquiv e
        ((pathBrauerTree e).polygonOf ((pathBrauerTree e).σ ((pathBrauerTree e).σ h))) =
      pathBrauerTreePolygonEquiv e ((pathBrauerTree e).polygonOf h)
    rw [pathBrauerTree_σ, pathVertexPerm_involutive]

private lemma pathInteriorDart_eq_iff {e : ℕ} [NeZero e] {h₁ h₂ : Fin (2 * e)}
    {ht₁ : ¬ (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h₁)}
    {ht₂ : ¬ (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h₂)} :
    pathInteriorDart h₁ ht₁ = pathInteriorDart h₂ ht₂ ↔ h₁ = h₂ := by
  refine ⟨fun hd ↦ ?_, fun hEq ↦ by subst hEq; rfl⟩
  have h1 := congrArg (fun d ↦ d.fst.val) hd
  have h2 := congrArg (fun d ↦ d.snd.val) hd
  simp only [pathInteriorDart_fst, pathInteriorDart_snd, pathBrauerTree_σ,
    pathBrauerTreePolygonEquiv_polygonOf, pathVertexPerm_apply_val] at h1 h2
  have hb1 : ¬ (h₁.val = 0 ∨ h₁.val = 2 * e - 1) :=
    mt (isTruncated_s_pathBrauerTree_iff e h₁).mpr ht₁
  have hb2 : ¬ (h₂.val = 0 ∨ h₂.val = 2 * e - 1) :=
    mt (isTruncated_s_pathBrauerTree_iff e h₂).mpr ht₂
  ext
  split_ifs at h2 <;> omega

private lemma exists_pathInteriorDart_eq {e : ℕ} [NeZero e]
    (d : (SimpleGraph.pathGraph e).Dart) :
    ∃ (h : Fin (2 * e)) (ht : ¬ (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h)),
      pathInteriorDart h ht = d := by
  rcases SimpleGraph.pathGraph_adj.mp d.adj with hlt | hgt
  · have hpos : d.snd.val < e := d.snd.isLt
    let h : Fin (2 * e) := ⟨2 * d.fst.val + 1, by omega⟩
    have ht : ¬ (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h) := by
      rw [isTruncated_s_pathBrauerTree_iff]
      dsimp only [h]
      omega
    refine ⟨h, ht, ?_⟩
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · apply Fin.ext
      change (2 * d.fst.val + 1) / 2 = d.fst.val
      omega
    · apply Fin.ext
      change (pathVertexPerm e h).val / 2 = d.snd.val
      rw [pathVertexPerm_apply_val]
      dsimp only [h]
      split_ifs <;> simp only [false_or, not_or] at * <;> omega
  · have hpos : d.fst.val < e := d.fst.isLt
    let h : Fin (2 * e) := ⟨2 * d.fst.val, by omega⟩
    have ht : ¬ (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h) := by
      rw [isTruncated_s_pathBrauerTree_iff]
      dsimp only [h]
      omega
    refine ⟨h, ht, ?_⟩
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · apply Fin.ext
      change (2 * d.fst.val) / 2 = d.fst.val
      omega
    · apply Fin.ext
      change (pathVertexPerm e h).val / 2 = d.snd.val
      rw [pathVertexPerm_apply_val]
      dsimp only [h]
      split_ifs <;> omega

private lemma completeOrthogonalIdempotents_pathZigzag (k : Type*) [CommRing k]
    (e : ℕ) [NeZero e] [Fintype (pathBrauerTree e).QuiverVertex] :
    CompleteOrthogonalIdempotents
      (fun u : (pathBrauerTree e).QuiverVertex ↦
        zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
          (.inl (pathBrauerTreePolygonEquiv e u.polygon))) := by
  have hcoi := completeOrthogonalIdempotents_zigzagAlgebraBasis_inl k (SimpleGraph.pathGraph e)
  let eqv : (pathBrauerTree e).QuiverVertex ≃ Fin e :=
    (QuiverVertex.equivPolygon (pathBrauerTree e)).trans (pathBrauerTreePolygonEquiv e)
  refine ⟨⟨fun u ↦ hcoi.idem (eqv u), fun u v huv ↦ hcoi.ortho (eqv.injective.ne huv)⟩, ?_⟩
  rw [← hcoi.complete]
  exact Equiv.sum_comp eqv
    (fun i : Fin e ↦ zigzagAlgebraBasis k (SimpleGraph.pathGraph e) (.inl i))

private lemma pathZigzagArrow_mul_left (k : Type*) [CommRing k] (e : ℕ) [NeZero e]
    {u v : (pathBrauerTree e).QuiverVertex} (α : u ⟶ v) :
    zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
        (.inl (pathBrauerTreePolygonEquiv e v.polygon)) *
      zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
        (.inr (.inl (pathInteriorDart α.angle α.not_isTruncated))) =
      zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
        (.inr (.inl (pathInteriorDart α.angle α.not_isTruncated))) := by
  have hv : v.polygon = (pathBrauerTree e).polygonOf ((pathBrauerTree e).σ α.angle) :=
    (congrArg QuiverVertex.polygon α.target_eq).symm
  rw [hv, zigzagAlgebraBasis_mul, zigzagBasisMul_vertex_dart, pathInteriorDart_snd]
  simp

private lemma pathZigzagArrow_mul_right (k : Type*) [CommRing k] (e : ℕ) [NeZero e]
    {u v : (pathBrauerTree e).QuiverVertex} (α : u ⟶ v) :
    zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
        (.inr (.inl (pathInteriorDart α.angle α.not_isTruncated))) *
      zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
        (.inl (pathBrauerTreePolygonEquiv e u.polygon)) =
      zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
        (.inr (.inl (pathInteriorDart α.angle α.not_isTruncated))) := by
  have hu : u.polygon = (pathBrauerTree e).polygonOf α.angle :=
    (congrArg QuiverVertex.polygon α.source_eq).symm
  rw [hu, zigzagAlgebraBasis_mul, zigzagBasisMul_dart_vertex, pathInteriorDart_fst]
  simp

private noncomputable def pathToZigzagPathAlgHom (k : Type*) [CommRing k] (e : ℕ) [NeZero e] :
    pathAlgebra k (pathBrauerTree e).QuiverVertex →ₐ[k]
      zigzagAlgebra k (SimpleGraph.pathGraph e) :=
  let _ := Fintype.ofFinite (pathBrauerTree e).QuiverVertex
  liftAlgHomOfArrows k
    (fun u : (pathBrauerTree e).QuiverVertex ↦ zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
      (.inl (pathBrauerTreePolygonEquiv e u.polygon)))
    (completeOrthogonalIdempotents_pathZigzag k e)
    (fun {u v : (pathBrauerTree e).QuiverVertex} (α : u ⟶ v) ↦
      zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
        (.inr (.inl (pathInteriorDart α.angle α.not_isTruncated))))
    (pathZigzagArrow_mul_left k e)
    (pathZigzagArrow_mul_right k e)

private lemma pathToZigzagPathAlgHom_def (k : Type*) [CommRing k] (e : ℕ) [NeZero e] :
    pathToZigzagPathAlgHom k e =
      let _ := Fintype.ofFinite (pathBrauerTree e).QuiverVertex
      liftAlgHomOfArrows k
        (fun u : (pathBrauerTree e).QuiverVertex ↦ zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
          (.inl (pathBrauerTreePolygonEquiv e u.polygon)))
        (completeOrthogonalIdempotents_pathZigzag k e)
        (fun {u v : (pathBrauerTree e).QuiverVertex} (α : u ⟶ v) ↦
          zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
            (.inr (.inl (pathInteriorDart α.angle α.not_isTruncated))))
        (pathZigzagArrow_mul_left k e)
        (pathZigzagArrow_mul_right k e) := by
  unfold pathToZigzagPathAlgHom
  rfl

private lemma pathToZigzagPathAlgHom_vertexIdempotent (k : Type*) [CommRing k] (e : ℕ) [NeZero e]
    (u : (pathBrauerTree e).QuiverVertex) :
    pathToZigzagPathAlgHom k e (vertexIdempotent k u) =
      zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
        (.inl (pathBrauerTreePolygonEquiv e u.polygon)) := by
  let _ := Fintype.ofFinite (pathBrauerTree e).QuiverVertex
  rw [pathToZigzagPathAlgHom_def, liftAlgHomOfArrows_vertexIdempotent]

private lemma pathToZigzagPathAlgHom_ofArrow (k : Type*) [CommRing k] (e : ℕ) [NeZero e]
    {u v : (pathBrauerTree e).QuiverVertex} (α : u ⟶ v) :
    pathToZigzagPathAlgHom k e (ofArrow α) =
      zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
        (.inr (.inl (pathInteriorDart α.angle α.not_isTruncated))) := by
  let _ := Fintype.ofFinite (pathBrauerTree e).QuiverVertex
  rw [ofArrow_eq_ofPath, pathToZigzagPathAlgHom_def, liftAlgHomOfArrows_ofPath_toPath]

private lemma pathToZigzagPathAlgHom_specialCycleElem (k : Type*) [CommRing k] (e : ℕ) [NeZero e]
    (h : Fin (2 * e)) (ht : ¬ (pathBrauerTree e).IsTruncated ((pathBrauerTree e).s h)) :
    pathToZigzagPathAlgHom k e ((pathBrauerTree e).specialCycleElem k h ht) =
      zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
        (.inr (.inr (pathBrauerTreePolygonEquiv e ((pathBrauerTree e).polygonOf h)))) := by
  rw [(pathBrauerTree e).specialCycleElem_def k, (pathBrauerTree e).specialCycleTotalPath_def,
    specialCycleLength_pathBrauerTree_of_not_isTruncated ht,
    (pathBrauerTree e).ofPath_orbitTotalPath_succ k h ht 1,
    (pathBrauerTree e).ofPath_orbitTotalPath_one k h ht, map_mul,
    pathToZigzagPathAlgHom_ofArrow, pathToZigzagPathAlgHom_ofArrow]
  simp only [zigzagAlgebraBasis_mul, zigzagBasisMul_dart_dart]
  have hsymm : pathInteriorDart ((pathBrauerTree e).arrowOfAngle h ht).angle
        ((pathBrauerTree e).arrowOfAngle h ht).not_isTruncated =
      (pathInteriorDart
        ((pathBrauerTree e).arrowOfAngle (((pathBrauerTree e).σ ^ 1) h)
          ((pathBrauerTree e).not_isTruncated_σ_pow ht 1)).angle
        ((pathBrauerTree e).arrowOfAngle (((pathBrauerTree e).σ ^ 1) h)
          ((pathBrauerTree e).not_isTruncated_σ_pow ht 1)).not_isTruncated).symm := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · change pathBrauerTreePolygonEquiv e ((pathBrauerTree e).polygonOf h) =
        pathBrauerTreePolygonEquiv e
          ((pathBrauerTree e).polygonOf ((pathBrauerTree e).σ (((pathBrauerTree e).σ ^ 1) h)))
      rw [pow_one, pathBrauerTree_σ, pathVertexPerm_involutive]
    · change pathBrauerTreePolygonEquiv e ((pathBrauerTree e).polygonOf ((pathBrauerTree e).σ h)) =
        pathBrauerTreePolygonEquiv e ((pathBrauerTree e).polygonOf (((pathBrauerTree e).σ ^ 1) h))
      rw [pow_one]
  split_ifs
  simp only [Option.elim_some]
  congr 3
  change pathBrauerTreePolygonEquiv e
      ((pathBrauerTree e).polygonOf ((pathBrauerTree e).σ (((pathBrauerTree e).σ ^ 1) h))) =
    pathBrauerTreePolygonEquiv e ((pathBrauerTree e).polygonOf h)
  rw [pow_one, pathBrauerTree_σ, pathVertexPerm_involutive]

private lemma brauerIdeal_le_ker_pathToZigzagPathAlgHom (k : Type*) [CommRing k]
    (e : ℕ) [NeZero e] :
    (pathBrauerTree e).brauerIdeal k ≤ RingHom.ker (pathToZigzagPathAlgHom k e).toRingHom := by
  intro x hx
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine (((pathBrauerTree e).brauerIdeal_le_ker_iff k
    (pathToZigzagPathAlgHom k e).toLinearMap).mpr fun q p r hr ↦ ?_) x hx
  change pathToZigzagPathAlgHom k e (ofPath q * r * ofPath p) = 0
  have hr0 : pathToZigzagPathAlgHom k e r = 0 := by
    rcases ((pathBrauerTree e).mem_brauerRelationSet_iff k).mp hr with (hr1 | hr2) | hr3
    · obtain ⟨h, h', ht, ht', hp, rfl⟩ := ((pathBrauerTree e).mem_type1RelationSet_iff k).mp hr1
      rw [(pathBrauerTree e).type1RelElem_def k, map_sub,
        pathToZigzagPathAlgHom_specialCycleElem, pathToZigzagPathAlgHom_specialCycleElem,
        hp, sub_self]
    · obtain ⟨h, ht, rfl⟩ := ((pathBrauerTree e).mem_type2RelationSet_iff k).mp hr2
      rw [(pathBrauerTree e).type2RelElem_eq_mul k, map_mul, pathToZigzagPathAlgHom_ofArrow,
        pathToZigzagPathAlgHom_specialCycleElem, zigzagAlgebraBasis_mul,
        zigzagBasisMul_dart_volume, Option.elim_none]
    · obtain ⟨u, m, v, α, β, hne, rfl⟩ := ((pathBrauerTree e).mem_type3RelationSet_iff k).mp hr3
      rw [(pathBrauerTree e).type3RelElem_eq_mul k, map_mul, pathToZigzagPathAlgHom_ofArrow,
        pathToZigzagPathAlgHom_ofArrow, zigzagAlgebraBasis_mul, zigzagBasisMul_dart_dart]
      have hd_ne : pathInteriorDart α.angle α.not_isTruncated ≠
          (pathInteriorDart β.angle β.not_isTruncated).symm := by
        rw [← pathInteriorDart_σ, ne_eq, pathInteriorDart_eq_iff]
        intro hEq
        apply hne
        rw [hEq, pathBrauerTree_σ, pathVertexPerm_involutive]
      split_ifs with hEq
      · exact False.elim (hd_ne hEq)
      · rfl
  rw [map_mul, map_mul, hr0, mul_zero, zero_mul]

private noncomputable def pathToZigzagAlgHom (k : Type*) [CommRing k] (e : ℕ) [NeZero e] :
    (pathBrauerTree e).BrauerAlgebra k →ₐ[k] zigzagAlgebra k (SimpleGraph.pathGraph e) :=
  Ideal.Quotient.liftₐ ((pathBrauerTree e).brauerIdeal k) (pathToZigzagPathAlgHom k e)
    (fun _ hx ↦ brauerIdeal_le_ker_pathToZigzagPathAlgHom k e hx)

private noncomputable def pathBasisIndexEquiv (e : ℕ) [NeZero e] :
    (pathBrauerTree e).BasisIndex ≃ ZigzagBasisIndex (SimpleGraph.pathGraph e) := by
  refine Equiv.ofBijective
    (fun b ↦ match b with
      | .idem U => .inl (pathBrauerTreePolygonEquiv e U)
      | .properOrbit h _ hm_pos hm_lt =>
          .inr (.inl (pathInteriorDart h (not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt)))
      | .specialCycle U => .inr (.inr (pathBrauerTreePolygonEquiv e U)))
    ⟨?_, ?_⟩
  · intro b₁ b₂ hEq
    cases b₁ with
    | idem U₁ =>
      cases b₂ with
      | idem U₂ =>
        exact congrArg BasisIndex.idem
          ((pathBrauerTreePolygonEquiv e).injective (Sum.inl.inj hEq))
      | properOrbit _ _ _ _ => cases hEq
      | specialCycle _ => cases hEq
    | properOrbit h₁ m₁ hp₁ hlt₁ =>
      cases b₂ with
      | idem _ => cases hEq
      | properOrbit h₂ m₂ hp₂ hlt₂ =>
        have hd : pathInteriorDart h₁ (not_isTruncated_of_lt_specialCycleLength hp₁ hlt₁) =
            pathInteriorDart h₂ (not_isTruncated_of_lt_specialCycleLength hp₂ hlt₂) :=
          Sum.inl.inj (Sum.inr.inj hEq)
        have hh : h₁ = h₂ := pathInteriorDart_eq_iff.mp hd
        subst hh
        have hlen := specialCycleLength_pathBrauerTree_of_not_isTruncated
          (not_isTruncated_of_lt_specialCycleLength hp₁ hlt₁)
        have hm₁ : m₁ = 1 := by omega
        have hm₂ : m₂ = 1 := by omega
        subst hm₁ hm₂
        rfl
      | specialCycle _ => cases hEq
    | specialCycle U₁ =>
      cases b₂ with
      | idem _ => cases hEq
      | properOrbit _ _ _ _ => cases hEq
      | specialCycle U₂ =>
        exact congrArg BasisIndex.specialCycle
          ((pathBrauerTreePolygonEquiv e).injective (Sum.inr.inj (Sum.inr.inj hEq)))
  · rintro (i | d | i)
    · exact ⟨.idem ((pathBrauerTreePolygonEquiv e).symm i), by simp⟩
    · obtain ⟨h, ht, rfl⟩ := exists_pathInteriorDart_eq d
      have hlen := specialCycleLength_pathBrauerTree_of_not_isTruncated ht
      exact ⟨.properOrbit h 1 Nat.one_pos (by omega), rfl⟩
    · exact ⟨.specialCycle ((pathBrauerTreePolygonEquiv e).symm i), by simp⟩

/-- Canonical `k`-algebra isomorphism between the pruned Brauer tree algebra of `pathBrauerTree e`
(`2 ≤ e`) and the type-`A` zigzag algebra `TauCeti.zigzagAlgebra k (SimpleGraph.pathGraph e)`. -/
noncomputable def pathBrauerTreeAlgEquivZigzag (k : Type*) [CommRing k] (e : ℕ) (he : 2 ≤ e) :
    have : NeZero e := ⟨by omega⟩
    (pathBrauerTree e).BrauerAlgebra k ≃ₐ[k]
      TauCeti.zigzagAlgebra k (SimpleGraph.pathGraph e) := by
  have : NeZero e := ⟨by omega⟩
  have hnd : (pathBrauerTree e).IsNondegenerate :=
    IsBrauerTree.isNondegenerate_of_two_le_card_polygon (by simpa using he)
  refine AlgEquiv.ofBijective (pathToZigzagAlgHom k e) ?_
  let linEqv : (pathBrauerTree e).BrauerAlgebra k ≃ₗ[k]
      zigzagAlgebra k (SimpleGraph.pathGraph e) :=
    ((pathBrauerTree e).brauerBasis k).equiv
      (zigzagAlgebraBasis k (SimpleGraph.pathGraph e)) (pathBasisIndexEquiv e)
  have hlin : (pathToZigzagAlgHom k e).toLinearMap = linEqv.toLinearMap := by
    apply ((pathBrauerTree e).brauerBasis k).ext
    intro b
    simp only [AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap, linEqv,
        Module.Basis.equiv_apply]
    rw [coe_brauerBasis]
    dsimp only
    cases b with
    | idem U =>
      rw [BasisIndex.toAlgebra_idem, vertexIdem_def]
      change pathToZigzagPathAlgHom k e (vertexIdempotent k ⟨U⟩) = _
      rw [pathToZigzagPathAlgHom_vertexIdempotent]
      rfl
    | properOrbit h m hm_pos hm_lt =>
      have ht := not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt
      have hlen := specialCycleLength_pathBrauerTree_of_not_isTruncated ht
      have hm1 : m = 1 := by omega
      subst hm1
      rw [BasisIndex.toAlgebra_properOrbit k h 1 hm_pos hm_lt (ht := ht), orbitElem_one,
        arrowElem_def]
      change pathToZigzagPathAlgHom k e (ofArrow ((pathBrauerTree e).arrowOfAngle h ht)) = _
      rw [pathToZigzagPathAlgHom_ofArrow]
      rfl
    | specialCycle U =>
      rw [BasisIndex.toAlgebra_specialCycle, polygonSpecialCycle_def, specialCycleClass_def]
      change pathToZigzagPathAlgHom k e
          ((pathBrauerTree e).specialCycleElem k ((pathBrauerTree e).repAngle U)
            ((pathBrauerTree e).not_isTruncated_repAngle U)) = _
      rw [pathToZigzagPathAlgHom_specialCycleElem, repAngle_polygonOf]
      rfl
  change Function.Bijective (pathToZigzagAlgHom k e).toLinearMap
  rw [hlin]
  exact linEqv.bijective

/-- `BrauerConfiguration.pathBrauerTreeAlgEquivZigzag` maps each polygon idempotent
`vertexIdem k U` to the corresponding zigzag vertex idempotent. -/
@[simp]
theorem pathBrauerTreeAlgEquivZigzag_vertexIdem (k : Type*) [CommRing k] (e : ℕ) [NeZero e]
    (he : 2 ≤ e) (U : (pathBrauerTree e).Polygon) :
    pathBrauerTreeAlgEquivZigzag k e he ((pathBrauerTree e).vertexIdem k U) =
      TauCeti.zigzagAlgebraBasis k (SimpleGraph.pathGraph e)
        (.inl (pathBrauerTreePolygonEquiv e U)) := by
  unfold pathBrauerTreeAlgEquivZigzag
  rw [AlgEquiv.ofBijective_apply, vertexIdem_def]
  exact pathToZigzagPathAlgHom_vertexIdempotent k e ⟨U⟩

/-- Canonical `k`-algebra isomorphism between the unpruned full Brauer tree algebra of
`pathBrauerTree e` (`e ≥ 1`) and `TauCeti.zigzagAlgebra k (SimpleGraph.pathGraph e)`. -/
noncomputable def pathBrauerTreeFullAlgEquivZigzag (k : Type*) [CommRing k]
    (e : ℕ) [NeZero e] :
    (pathBrauerTree e).FullBrauerAlgebra k ≃ₐ[k]
      TauCeti.zigzagAlgebra k (SimpleGraph.pathGraph e) :=
  if he : 2 ≤ e then
    have : (pathBrauerTree e).IsNondegenerate :=
      IsBrauerTree.isNondegenerate_of_two_le_card_polygon (by simpa using he)
    ((pathBrauerTree e).fullBrauerAlgEquiv k).trans (pathBrauerTreeAlgEquivZigzag k e he)
  else
    have he1 : e = 1 := by
      have := NeZero.pos e
      omega
    have hall : ∀ h : Fin (2 * e), (pathBrauerTree e).specialCycleLength h = 1 := fun h ↦ by
      rw [(pathBrauerTree e).specialCycleLength_apply, ← (pathBrauerTree e).isTruncated_iff,
        isTruncated_s_pathBrauerTree_iff]
      have := h.isLt
      omega
    let gIso : (⊥ : SimpleGraph (Fin 1)) ≃g SimpleGraph.pathGraph e :=
      { toEquiv := finCongr he1.symm
        map_rel_iff' := @fun i j ↦ by
          subst he1
          fin_cases i; fin_cases j; simp }
    ((pathBrauerTree e).fullBrauerAlgEquivDualNumberOfCardOne k (by simp [he1]) hall).trans
      ((TauCeti.zigzagAlgebraEquivA1 k).symm.trans
        (TauCeti.zigzagAlgebraEquiv k (⊥ : SimpleGraph (Fin 1)) gIso))

end PathBrauerTreeZigzag

end BrauerConfiguration
