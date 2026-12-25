module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Acyclic Orientation Enumeration, Deletion–Contraction, and Chromatic Polynomials

This module develops the enumerative and algebraic theory of acyclic orientations and chromatic
polynomials of simple graphs, culminating in Stanley's reciprocity theorem evaluating the chromatic
polynomial at `-1`:

1. **Acyclic orientation enumeration and forest closed forms
   (`SimpleGraph.acyclicOrientationCount`)**:
   Defines `G.acyclicOrientationCount` (`Nat.card G.AcyclicOrientation`), establishes isomorphism
   transport (`SimpleGraph.Iso.mapAcyclicOrientation`, `SimpleGraph.Iso.acyclicOrientationEquiv`,
   `SimpleGraph.Iso.acyclicOrientationCount_eq`), positivity on finite vertex sets, `⊥` evaluation,
   the universal upper bound `G.acyclicOrientationCount ≤ 2 ^ G.edgeFinset.card` (and
   `2 ^ Nat.card G.edgeSet`), and the exact closed form `2 ^ G.edgeFinset.card` (and
   `2 ^ Nat.card G.edgeSet`) when `G` is a forest (`G.IsAcyclic`).
2. **Universal deletion–contraction for acyclic orientations**:
   Establishes the single-arc acyclicity criterion `Digraph.IsAcyclic.sup_single_iff`, constructs
   the canonical disjoint-union equivalence
   `G.AcyclicOrientation ≃ (G.deleteEdges {s(u, v)}).AcyclicOrientation ⊕
     (G.contractEdge s(u, v)).AcyclicOrientation`
   for any edge `huv : G.Adj u v`, and deduces `a(G) = a(G - {u, v}) + a(G / {u, v})` and its
   non-edge addition form `a(H ⊔ fromEdgeSet {s(u, v)}) = a(H) + a(H / {u, v})`.
3. **Canonical chromatic polynomial and Stanley's theorem
(`PaperLib.Combinatorics.chromaticPolynomial`)**:
   Defines `G.chromaticPolynomial : Polynomial ℤ` on finite vertex types as the sum of falling
   factorials `descPochhammer ℤ P.parts.card` over partitions `P` of `V` into nonempty independent
   sets; proves `P_G(k) = |Coloring G (Fin k)|` for all `k : ℕ`, uniqueness among integer
   polynomials, isomorphism invariance, monicity and degree `|V|`, closed forms on `⊥`, `⊤`, and
   finite trees (`IsTree.chromaticPolynomial_eq`), deletion–contraction
   `P_G = P_{G - e} - P_{G / e}`, and **Stanley's theorem (1973)**
   `(G.acyclicOrientationCount : ℤ) = (-1) ^ Fintype.card V * G.chromaticPolynomial.eval (-1)`
   together with `(⊤ : SimpleGraph V).acyclicOrientationCount = (Fintype.card V).factorial` and
   explicit `Fin 3` complete-graph and path-tree benchmarks.

## Main declarations

- `SimpleGraph.acyclicOrientationCount`, `SimpleGraph.acyclicOrientationCount_def`,
  `SimpleGraph.acyclicOrientationCount_eq_fintype_card`,
  `SimpleGraph.Iso.mapAcyclicOrientation`, `SimpleGraph.Iso.acyclicOrientationEquiv`,
  `SimpleGraph.Iso.acyclicOrientationCount_eq`, `SimpleGraph.acyclicOrientationCount_pos`,
  `SimpleGraph.acyclicOrientationCount_bot`,
  `SimpleGraph.acyclicOrientationCount_le_two_pow_natCard_edgeSet`,
  `SimpleGraph.acyclicOrientationCount_le_two_pow`,
  `SimpleGraph.IsAcyclic.isAcyclic_of_isOrientationOf`,
  `SimpleGraph.IsAcyclic.acyclicOrientationCount_eq_two_pow_natCard_edgeSet`,
  `SimpleGraph.IsAcyclic.acyclicOrientationCount_eq_two_pow`
- `Digraph.IsAcyclic.sup_single_iff`,
  `SimpleGraph.Adj.acyclicOrientationEquivDeleteEdgesSumContractEdge`,
  `SimpleGraph.Adj.acyclicOrientationCount_eq_deleteEdges_add_contractEdge`,
  `SimpleGraph.acyclicOrientationCount_eq_deleteEdges_add_contractEdge_of_mem_edgeSet`,
  `SimpleGraph.acyclicOrientationCount_sup_fromEdgeSet_singleton`
- `PaperLib.Combinatorics.chromaticPolynomial`, `PaperLib.Combinatorics.chromaticPolynomial_def`,
  `SimpleGraph.chromaticPolynomial_eq_sum_finpartition`,
  `SimpleGraph.eval_chromaticPolynomial_natCast`,
  `SimpleGraph.eval_chromaticPolynomial_natCast_eq_natCard`,
  `SimpleGraph.eq_chromaticPolynomial_of_eval_natCast`,
  `SimpleGraph.eq_chromaticPolynomial_of_eval_natCast_natCard`,
  `PaperLib.Combinatorics.chromaticPolynomial_eq`, `SimpleGraph.monic_chromaticPolynomial`,
  `SimpleGraph.natDegree_chromaticPolynomial`, `SimpleGraph.chromaticPolynomial_bot_natCard`,
  `PaperLib.Combinatorics.chromaticPolynomial_bot`, `SimpleGraph.chromaticPolynomial_top_natCard`,
  `PaperLib.Combinatorics.chromaticPolynomial_top`,
  `PaperLib.Combinatorics.ChromaticPolynomial.chromaticPolynomial_eq`,
  `SimpleGraph.Adj.deleteEdgesColoringEquivSum`,
  `SimpleGraph.Adj.chromaticPolynomial_eq_deleteEdges_sub_contractEdge`,
  `SimpleGraph.chromaticPolynomial_eq_deleteEdges_sub_contractEdge_of_mem_edgeSet`,
  `SimpleGraph.chromaticPolynomial_sup_fromEdgeSet_singleton`
- `SimpleGraph.acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one_natCard`,
  `SimpleGraph.acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one`,
  `SimpleGraph.eval_chromaticPolynomial_neg_one`,
  `SimpleGraph.acyclicOrientationCount_top_natCard`,
  `SimpleGraph.acyclicOrientationCount_top`,
  `SimpleGraph.chromaticPolynomial_top_fin_three`,
  `SimpleGraph.acyclicOrientationCount_top_fin_three`,
  `SimpleGraph.chromaticPolynomial_pathGraph_three`,
  `SimpleGraph.acyclicOrientationCount_pathGraph_three`

## References

* Peter J. Cameron, C. A. Glass, Kamilla Rekvényi, R. U. Schumacher, *Acyclic orientations and
  poly-Bernoulli numbers*, arXiv:1412.3685 (2014) (source licensed under CC BY 4.0).
-/

public section

open Function Polynomial Relation

namespace Digraph

/-- **Single-arc acyclicity criterion**: adjoining a single directed arc `(a, b)` to an acyclic
digraph `D` produces an acyclic digraph if and only if `D` contains no directed walk of zero or
more steps from `b` to `a`. -/
theorem IsAcyclic.sup_single_iff {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) (a b : V) :
    (D ⊔ ⟨fun x y ↦ x = a ∧ y = b⟩).IsAcyclic ↔ ¬ ReflTransGen D.Adj b a := by
  let E : Digraph V := ⟨fun x y ↦ x = a ∧ y = b⟩
  refine ⟨fun hacyc hba ↦ ?_, fun hnot ↦ ?_⟩
  · exact hacyc b (TransGen.tail' (ReflTransGen.mono le_sup_left b a hba) (Or.inr ⟨rfl, rfl⟩))
  · rw [isAcyclic_iff]
    have hsplit : ∀ {x y : V}, TransGen (D ⊔ E).Adj x y →
        TransGen D.Adj x y ∨ (ReflTransGen D.Adj x a ∧ ReflTransGen D.Adj b y) := by
      intro x y hxy
      induction hxy with
      | single hadj =>
        rcases hadj with hadj | ⟨rfl, rfl⟩
        exacts [.inl (.single hadj), .inr ⟨.refl, .refl⟩]
      | tail _ hadj ih =>
        rcases ih with hxz | ⟨hxu, hvz⟩ <;> rcases hadj with hadj | ⟨rfl, rfl⟩
        · exact .inl (hxz.tail hadj)
        · exact .inr ⟨hxz.to_reflTransGen, .refl⟩
        · exact .inr ⟨hxu, hvz.tail hadj⟩
        · exact .inr ⟨hxu, .refl⟩
    intro w hww
    rcases hsplit hww with hww' | ⟨hwa, hbw⟩
    exacts [hD w hww', hnot (hbw.trans hwa)]

end Digraph

namespace SimpleGraph

universe u

section AcyclicOrientationEnumeration

/-- The number of acyclic orientations of a simple graph `G`, defined as
`Nat.card G.AcyclicOrientation`. -/
noncomputable def acyclicOrientationCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card G.AcyclicOrientation

/-- Definitional characterization of `SimpleGraph.acyclicOrientationCount`. -/
theorem acyclicOrientationCount_def {V : Type*} (G : SimpleGraph V) :
    G.acyclicOrientationCount = Nat.card G.AcyclicOrientation := by rfl

/-- On a `[Fintype V]` vertex type, `G.acyclicOrientationCount` equals
`Fintype.card G.AcyclicOrientation`. -/
@[simp, grind =] theorem acyclicOrientationCount_eq_fintype_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.acyclicOrientationCount = Fintype.card G.AcyclicOrientation :=
  Nat.card_eq_fintype_card

/-- Push an acyclic orientation of `G` forward along a graph isomorphism `e : G ≃g H`. -/
def Iso.mapAcyclicOrientation {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ρ : G.AcyclicOrientation) : H.AcyclicOrientation where
  toDigraph := ⟨fun x y ↦ ρ.toDigraph.Adj (e.symm x) (e.symm y)⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      exact fun h₁ h₂ ↦ ρ.not_adj_symm h₁ h₂
    · ext x y
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
      rw [← ρ.adj_iff_or_rev, e.symm.map_rel_iff]
  isAcyclic := by
    have hpull : ∀ {x y : W},
        TransGen (fun a b : W ↦ ρ.toDigraph.Adj (e.symm a) (e.symm b)) x y →
          TransGen ρ.toDigraph.Adj (e.symm x) (e.symm y) := by
      intro x y hxy
      induction hxy with | single h => exact .single h | tail _ h ih => exact ih.tail h
    exact fun x hxx ↦ ρ.isAcyclic (e.symm x) (hpull hxx)

@[simp, grind =] theorem Iso.mapAcyclicOrientation_adj {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ρ : G.AcyclicOrientation) (x y : W) :
    (e.mapAcyclicOrientation ρ).toDigraph.Adj x y ↔ ρ.toDigraph.Adj (e.symm x) (e.symm y) := by rfl

/-- Canonical equivalence between acyclic orientations induced by a graph isomorphism
`e : G ≃g H`. -/
def Iso.acyclicOrientationEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.AcyclicOrientation ≃ H.AcyclicOrientation where
  toFun := e.mapAcyclicOrientation
  invFun := e.symm.mapAcyclicOrientation
  left_inv ρ := by ext u v; simp
  right_inv ρ := by ext x y; simp

@[simp, grind =] theorem Iso.acyclicOrientationEquiv_apply {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ρ : G.AcyclicOrientation) :
    e.acyclicOrientationEquiv ρ = e.mapAcyclicOrientation ρ := by rfl

@[simp, grind =] theorem Iso.acyclicOrientationEquiv_symm_apply {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ρ : H.AcyclicOrientation) :
    e.acyclicOrientationEquiv.symm ρ = e.symm.mapAcyclicOrientation ρ := by rfl

/-- Graph isomorphisms preserve `SimpleGraph.acyclicOrientationCount`. -/
theorem Iso.acyclicOrientationCount_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.acyclicOrientationCount = H.acyclicOrientationCount :=
  Nat.card_congr e.acyclicOrientationEquiv

/-- The edgeless simple graph `⊥` on any vertex type has a unique acyclic orientation, namely the
empty digraph `⊥`. -/
instance AcyclicOrientation.instUniqueBot {V : Type*} :
    Unique (⊥ : SimpleGraph V).AcyclicOrientation where
  default := ⟨⊥, Digraph.isOrientationOf_bot_iff.mpr rfl, Digraph.isAcyclic_bot⟩
  uniq ρ := AcyclicOrientation.ext (Digraph.isOrientationOf_bot_iff.mp ρ.isOrientationOf)

/-- The edgeless simple graph `⊥` has exactly `1` acyclic orientation. -/
@[simp, grind =] theorem acyclicOrientationCount_bot {V : Type*} :
    (⊥ : SimpleGraph V).acyclicOrientationCount = 1 :=
  Nat.card_unique

/-- Every simple graph on a finite vertex type admits at least one acyclic orientation. -/
theorem acyclicOrientationCount_pos {V : Type*} [Finite V] (G : SimpleGraph V) :
    0 < G.acyclicOrientationCount := by
  have := G.nonempty_acyclicOrientation
  exact Nat.card_pos

/-- Canonical bijection between all digraph orientations of `G` and Boolean functions on
`G.edgeSet`, determined relative to a linear order on `V`. -/
private noncomputable def orientationEquivEdgeSetBool {V : Type*} (G : SimpleGraph V) :
    {D : Digraph V // D.IsOrientationOf G} ≃ (G.edgeSet → Bool) := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let toBool : {D : Digraph V // D.IsOrientationOf G} → G.edgeSet → Bool := fun D e ↦
    Sym2.lift ⟨fun u v ↦ if G.Adj u v then decide (D.val.Adj u v) == decide (u < v) else false, by
      intro u v
      dsimp only
      by_cases huv : G.Adj u v
      · simp only [huv, huv.symm, ↓reduceIte]
        have hna := fun {a b : V} (h : D.val.Adj a b) ↦ D.property.isOriented.not_adj_symm h
        rcases D.property.adj_or_adj_of_adj huv with hd | hd <;>
          rcases lt_or_gt_of_ne huv.ne with hl | hl
        · rw [decide_eq_true hd, decide_eq_false (hna hd), decide_eq_true hl,
            decide_eq_false (not_lt_of_gt hl)]; rfl
        · rw [decide_eq_true hd, decide_eq_false (hna hd), decide_eq_false (not_lt_of_gt hl),
            decide_eq_true hl]; rfl
        · rw [decide_eq_false (hna hd), decide_eq_true hd, decide_eq_true hl,
            decide_eq_false (not_lt_of_gt hl)]; rfl
        · rw [decide_eq_false (hna hd), decide_eq_true hd, decide_eq_false (not_lt_of_gt hl),
            decide_eq_true hl]; rfl
      · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
        simp only [huv, hvu, ↓reduceIte]⟩ e.val
  let ofBoolDigraph : (G.edgeSet → Bool) → Digraph V := fun f ↦
    ⟨fun u v ↦ ∃ h : G.Adj u v, f ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = decide (u < v)⟩
  have hOrient : ∀ f : G.edgeSet → Bool, (ofBoolDigraph f).IsOrientationOf G := by
    intro f
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      rintro ⟨huv, hf₁⟩ ⟨hvu, hf₂⟩
      have heq : (⟨s(v, u), G.mem_edgeSet.mpr hvu⟩ : G.edgeSet) =
          ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ := Subtype.ext Sym2.eq_swap
      rw [heq, hf₁] at hf₂
      rcases lt_or_gt_of_ne huv.ne with hl | hl
      · rw [decide_eq_true hl, decide_eq_false (not_lt_of_gt hl)] at hf₂
        exact Bool.noConfusion hf₂
      · rw [decide_eq_false (not_lt_of_gt hl), decide_eq_true hl] at hf₂
        exact Bool.noConfusion hf₂
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
      refine ⟨fun h ↦ h.elim (fun ⟨huv, _⟩ ↦ huv) (fun ⟨hvu, _⟩ ↦ hvu.symm), fun huv ↦ ?_⟩
      have heq : (⟨s(v, u), G.mem_edgeSet.mpr huv.symm⟩ : G.edgeSet) =
          ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ := Subtype.ext Sym2.eq_swap
      rcases Bool.eq_false_or_eq_true (f ⟨s(u, v), G.mem_edgeSet.mpr huv⟩) with hf | hf <;>
        rcases lt_or_gt_of_ne huv.ne with hl | hl
      · exact .inl ⟨huv, by rw [hf, decide_eq_true hl]⟩
      · exact .inr ⟨huv.symm, by rw [heq, hf, decide_eq_true hl]⟩
      · exact .inr ⟨huv.symm, by rw [heq, hf, decide_eq_false (not_lt_of_gt hl)]⟩
      · exact .inl ⟨huv, by rw [hf, decide_eq_false (not_lt_of_gt hl)]⟩
  refine { toFun := toBool, invFun := fun f ↦ ⟨ofBoolDigraph f, hOrient f⟩,
           left_inv := ?_, right_inv := ?_ }
  · rintro ⟨D, hD⟩; ext u v
    change (∃ h : G.Adj u v,
      (if G.Adj u v then decide (D.Adj u v) == decide (u < v) else false) = decide (u < v)) ↔
      D.Adj u v
    refine ⟨fun ⟨huv, hb⟩ ↦ ?_, fun hd ↦ ⟨hD.adj_of_adj hd, ?_⟩⟩
    · simp only [huv, ↓reduceIte] at hb
      by_cases hl : u < v
      · rw [decide_eq_true hl] at hb; exact of_decide_eq_true (by simpa using hb)
      · rw [decide_eq_false hl] at hb; exact of_decide_eq_true (by simpa using hb)
    · simp only [hD.adj_of_adj hd, ↓reduceIte]
      by_cases hl : u < v
      · rw [decide_eq_true hd, decide_eq_true hl]; rfl
      · rw [decide_eq_true hd, decide_eq_false hl]; rfl
  · intro f; ext ⟨e, he⟩
    induction e with | mk u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      dsimp only [toBool]
      simp only [Sym2.lift_mk, huv, ↓reduceIte]
      by_cases hadj : (ofBoolDigraph f).Adj u v
      · obtain ⟨_, hf⟩ := hadj
        rw [@decide_eq_true _ (Classical.propDecidable _) ⟨huv, hf⟩, hf]
        by_cases hl : u < v
        · rw [decide_eq_true hl]; rfl
        · rw [decide_eq_false hl]; rfl
      · have hne : f ⟨s(u, v), he⟩ ≠ decide (u < v) := fun hf ↦ hadj ⟨huv, hf⟩
        rw [@decide_eq_false _ (Classical.propDecidable _) hadj]
        rcases Bool.eq_false_or_eq_true (f ⟨s(u, v), he⟩) with hf | hf <;>
          by_cases hl : u < v
        · exact False.elim (hne (by rw [hf, decide_eq_true hl]))
        · rw [hf, decide_eq_false hl]; rfl
        · rw [hf, decide_eq_true hl]; rfl
        · exact False.elim (hne (by rw [hf, decide_eq_false hl]))

/-- Universal upper bound on `acyclicOrientationCount` in terms of `Nat.card G.edgeSet`:
every simple graph on a finite vertex type has at most `2 ^ Nat.card G.edgeSet` acyclic
orientations. -/
theorem acyclicOrientationCount_le_two_pow_natCard_edgeSet {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.acyclicOrientationCount ≤ 2 ^ Nat.card G.edgeSet := by
  let emb : G.AcyclicOrientation → G.edgeSet → Bool := fun ρ ↦
    orientationEquivEdgeSetBool G ⟨ρ.toDigraph, ρ.isOrientationOf⟩
  have hinj : Injective emb := fun _ _ h ↦ AcyclicOrientation.toDigraph_injective
    (congrArg Subtype.val ((orientationEquivEdgeSetBool G).injective h))
  exact (Nat.card_le_card_of_injective emb hinj).trans_eq (by simp [Nat.card_fun])

/-- Universal upper bound on `acyclicOrientationCount` in terms of `G.edgeFinset.card`:
every finite simple graph has at most `2 ^ G.edgeFinset.card` acyclic orientations. -/
theorem acyclicOrientationCount_le_two_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.acyclicOrientationCount ≤ 2 ^ G.edgeFinset.card := by
  have hcard : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hcard ▸ G.acyclicOrientationCount_le_two_pow_natCard_edgeSet

private def arrowWalkToSimpleGraphWalk {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk D.AdjHom s t → G.Walk s t
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
      (arrowWalkToSimpleGraphWalk hD p).concat (hD.adj_of_adj e.down)

private lemma support_arrowWalkToSimpleGraphWalk {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (arrowWalkToSimpleGraphWalk hD p).support = p.vertices := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((arrowWalkToSimpleGraphWalk hD p).concat (hD.adj_of_adj e.down)).support = _
    rw [Walk.support_concat, ih, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]

private lemma length_arrowWalkToSimpleGraphWalk {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (arrowWalkToSimpleGraphWalk hD p).length = TauCeti.ArrowWalk.length p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((arrowWalkToSimpleGraphWalk hD p).concat (hD.adj_of_adj e.down)).length =
      TauCeti.ArrowWalk.length p + 1
    rw [Walk.length_concat, ih]

/-- Every digraph orientation of an undirected forest (`G.IsAcyclic`) is an acyclic digraph. -/
theorem IsAcyclic.isAcyclic_of_isOrientationOf {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Digraph V} (hD : D.IsOrientationOf G) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v, c, hc⟩
  obtain ⟨hlen_pos, hnodup_tail⟩ := (TauCeti.ArrowWalk.isCycle_def c).mp hc
  cases c with
  | nil => exact Nat.lt_irrefl 0 hlen_pos
  | @cons u _ p e =>
    let p' : TauCeti.ArrowWalk D.AdjHom v u := p
    have hp_ne : p'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v u p
    have hp_head : p'.vertices = v :: p'.vertices.tail := by
      conv_lhs => rw [← List.cons_head_tail hp_ne]
      rw [@Quiver.Path.vertices_head_eq V ⟨D.AdjHom⟩ v u p hp_ne]
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.tail_append_of_ne_nil hp_ne, List.nodup_append] at hnodup_tail
    have hp_nodup : p'.vertices.Nodup := by
      rw [hp_head, List.nodup_cons]
      exact ⟨fun hv ↦ hnodup_tail.2.2 v hv v (List.mem_singleton_self v) rfl, hnodup_tail.1⟩
    let w : G.Walk v u := arrowWalkToSimpleGraphWalk hD p'
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def, support_arrowWalkToSimpleGraphWalk hD p']; exact hp_nodup
    have hp_len_ge_two : 2 ≤ TauCeti.ArrowWalk.length p' := by
      cases p with
      | nil => exact (hD.isLoopless v e.down).elim
      | @cons z _ q e' =>
        cases q with
        | nil => exact (hD.isOriented.not_adj_symm e'.down e.down).elim
        | cons _ _ => change 2 ≤ TauCeti.ArrowWalk.length _ + 1 + 1; omega
    have hpath_eq : (⟨w, hw_path⟩ : G.Path v u) = Path.singleton (hD.adj_of_adj e.down).symm :=
      (hG.subsingleton_path v u).elim _ _
    have hlen_eq : w.length = 1 := by
      simpa using congrArg (fun q : G.Path v u ↦ q.val.length) hpath_eq
    rw [length_arrowWalkToSimpleGraphWalk hD p'] at hlen_eq
    omega

/-- **Forest closed form (`Nat.card G.edgeSet` version)**: if `G` is an undirected forest on a
finite vertex type `V`, then `G.acyclicOrientationCount = 2 ^ Nat.card G.edgeSet`. -/
theorem IsAcyclic.acyclicOrientationCount_eq_two_pow_natCard_edgeSet {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.acyclicOrientationCount = 2 ^ Nat.card G.edgeSet := by
  let eqv : G.AcyclicOrientation ≃ {D : Digraph V // D.IsOrientationOf G} :=
    { toFun := fun ρ ↦ ⟨ρ.toDigraph, ρ.isOrientationOf⟩
      invFun := fun D ↦ ⟨D.val, D.property, hG.isAcyclic_of_isOrientationOf D.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [acyclicOrientationCount_def, Nat.card_congr (eqv.trans (orientationEquivEdgeSetBool G))]
  simp [Nat.card_fun]

/-- **Forest closed form (`G.edgeFinset.card` version)**: if `G` is a finite undirected forest,
then `G.acyclicOrientationCount = 2 ^ G.edgeFinset.card`. -/
theorem IsAcyclic.acyclicOrientationCount_eq_two_pow {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.acyclicOrientationCount = 2 ^ G.edgeFinset.card := by
  have hcard : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hcard ▸ hG.acyclicOrientationCount_eq_two_pow_natCard_edgeSet

end AcyclicOrientationEnumeration

section DeletionContractionAcyclic

private lemma isOrientationOf_sup_single {V : Type*} {H : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf H) {u v : V} (hne : u ≠ v) (hnot : ¬ H.Adj u v) :
    (D ⊔ ⟨fun x y ↦ x = u ∧ y = v⟩).IsOrientationOf (H ⊔ fromEdgeSet {s(u, v)}) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.sup_adj, Digraph.bot_adj,
      iff_false,
      not_and]
    rintro (hxy | ⟨rfl, rfl⟩) (hyx | ⟨hyv, hxu⟩)
    · exact hD.isOriented.not_adj_symm hxy hyx
    · subst hyv hxu; exact hnot (hD.adj_of_adj hxy).symm
    · exact hnot (hD.adj_of_adj hyx).symm
    · exact hne hyv.symm
  · ext x y
    simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, sup_adj,
      fromEdgeSet_adj,
      Set.mem_singleton_iff]
    constructor
    · rintro ((hxy | ⟨rfl, rfl⟩) | (hyx | ⟨rfl, rfl⟩))
      · exact .inl (hD.adj_of_adj hxy)
      · exact .inr ⟨rfl, hne⟩
      · exact .inl (hD.adj_of_adj hyx).symm
      · exact .inr ⟨Sym2.eq_swap, hne.symm⟩
    · rintro (hxy | ⟨hpair, _⟩)
      · exact (hD.adj_or_adj_of_adj hxy).elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr (.inl h)
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl (.inr ⟨rfl, rfl⟩), .inr (.inr ⟨rfl, rfl⟩)]

private lemma deleteEdges_sup_fromEdgeSet_singleton {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) :
    G.deleteEdges {s(u, v)} ⊔ fromEdgeSet {s(u, v)} = G := by
  ext x y
  simp only [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, fromEdgeSet_adj]
  refine ⟨?_, fun hxy ↦ ?_⟩
  · rintro (⟨hxy, -⟩ | ⟨hpair, -⟩)
    · exact hxy
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]
  · classical
    exact if hp : s(x, y) = s(u, v) then .inr ⟨hp, hxy.ne⟩ else .inl ⟨hxy, hp⟩

private lemma deleteEdges_singleton_sup_fromEdgeSet_singleton {V : Type*} {H : SimpleGraph V}
    {u v : V} (hnot : ¬ H.Adj u v) :
    (H ⊔ fromEdgeSet {s(u, v)}).deleteEdges {s(u, v)} = H := by
  ext x y
  simp only [deleteEdges_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  refine ⟨fun ⟨hor, hne⟩ ↦ hor.resolve_right fun h ↦ hne h.1, fun hxy ↦ ⟨.inl hxy, fun hpair ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hnot hxy; exact hnot hxy.symm]

private lemma contractEdge_sup_fromEdgeSet_singleton {V : Type*} (H : SimpleGraph V) (u v : V) :
    (H ⊔ fromEdgeSet {s(u, v)}).contractEdge s(u, v) = H.contractEdge s(u, v) := by
  ext c₁ c₂
  simp only [contractEdge_adj_iff, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  refine and_congr_right fun hcne ↦ exists_congr fun x ↦ exists_congr fun y ↦ ?_
  refine ⟨fun ⟨hor, hx, hy⟩ ↦ ⟨hor.resolve_right fun ⟨hpair, _⟩ ↦ ?_, hx, hy⟩,
    fun ⟨hxy, hx, hy⟩ ↦ ⟨.inl hxy, hx, hy⟩⟩
  exact hcne (hx.symm.trans ((contractProj_eq_iff.mpr (.inr hpair)).trans hy))

/-- Restrict an acyclic orientation of `G` to `G.deleteEdges {s(u, v)}` by deleting the arc
between `u` and `v`. -/
private def restrictDeleteEdge {V : Type*} {G : SimpleGraph V} (u v : V)
    (ρ : G.AcyclicOrientation) : (G.deleteEdges {s(u, v)}).AcyclicOrientation where
  toDigraph := ⟨fun x y ↦ ρ.toDigraph.Adj x y ∧ s(x, y) ≠ s(u, v)⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      exact fun ⟨h₁, _⟩ h₂ _ ↦ ρ.not_adj_symm h₁ h₂
    · ext x y
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, deleteEdges_adj,
        Set.mem_singleton_iff]
      refine ⟨?_, fun ⟨hxy, hne⟩ ↦ ?_⟩
      · rintro (⟨hxy, hne⟩ | ⟨hyx, hne⟩)
        · exact ⟨ρ.adj_of_toDigraph_adj hxy, hne⟩
        · exact ⟨(ρ.adj_of_toDigraph_adj hyx).symm, fun hp ↦ hne (Sym2.eq_swap.trans hp)⟩
      · rcases ρ.adj_iff_or_rev.mp hxy with h | h
        exacts [.inl ⟨h, hne⟩, .inr ⟨h, fun hp ↦ hne (Sym2.eq_swap.trans hp)⟩]
  isAcyclic := ρ.isAcyclic.anti fun _ _ h ↦ h.1

/-- Bijection between acyclic orientations of `G - {u, v}` in which neither `u` nor `v` reaches the
other and acyclic orientations of the contracted graph `G / {u, v}`. -/
private noncomputable def incompAcyclicOrientationEquivContractEdge {V : Type*}
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    {σ : (G.deleteEdges {s(u, v)}).AcyclicOrientation //
        ¬ ReflTransGen σ.toDigraph.Adj u v ∧ ¬ ReflTransGen σ.toDigraph.Adj v u} ≃
      (G.contractEdge s(u, v)).AcyclicOrientation := by
  let H := G.deleteEdges {s(u, v)}
  let π := contractProj s(u, v)
  let fwdDigraph : H.AcyclicOrientation → Digraph (Quotient (edgeSetoid s(u, v))) :=
    fun σ ↦ ⟨fun c₁ c₂ ↦ ∃ x y : V, σ.toDigraph.Adj x y ∧ π x = c₁ ∧ π y = c₂⟩
  have hno_uv_trans : ∀ (σ : H.AcyclicOrientation),
      ¬ ReflTransGen σ.toDigraph.Adj u v → ¬ ReflTransGen σ.toDigraph.Adj v u →
      ∀ {a b : V}, (a = u ∨ a = v) → (b = u ∨ b = v) → ¬ TransGen σ.toDigraph.Adj a b := by
    intro σ huv_not hvu_not a b ha hb htr
    rcases ha with hau | hav <;> rcases hb with hbu | hbv
    · rw [hau, hbu] at htr; exact σ.isAcyclic u htr
    · rw [hau, hbv] at htr; exact huv_not htr.to_reflTransGen
    · rw [hav, hbu] at htr; exact hvu_not htr.to_reflTransGen
    · rw [hav, hbv] at htr; exact σ.isAcyclic v htr
  have hfwdAcyc : ∀ σ : {σ : H.AcyclicOrientation //
      ¬ ReflTransGen σ.toDigraph.Adj u v ∧ ¬ ReflTransGen σ.toDigraph.Adj v u},
      (fwdDigraph σ.val).IsAcyclic := by
    rintro ⟨σ, huv_not, hvu_not⟩
    have hno : ∀ {a b : V}, (a = u ∨ a = v) → (b = u ∨ b = v) → ¬ TransGen σ.toDigraph.Adj a b :=
      hno_uv_trans σ huv_not hvu_not
    have hinv : ∀ {c₁ c₂ : Quotient (edgeSetoid s(u, v))},
        TransGen (fwdDigraph σ).Adj c₁ c₂ →
          (∃ x y : V, π x = c₁ ∧ π y = c₂ ∧ TransGen σ.toDigraph.Adj x y) ∨
            ((∃ x : V, π x = c₁ ∧ (TransGen σ.toDigraph.Adj x u ∨ TransGen σ.toDigraph.Adj x v)) ∧
              ∃ y : V, π y = c₂ ∧
                (TransGen σ.toDigraph.Adj u y ∨ TransGen σ.toDigraph.Adj v y)) := by
      intro c₁ c₂ ht
      induction ht with
      | single hadj =>
        rcases hadj with ⟨x, y, hxy, hx, hy⟩
        exact .inl ⟨x, y, hx, hy, .single hxy⟩
      | tail _ hadj ih =>
        rcases hadj with ⟨x', z, hx'z, hx', hz⟩
        rcases ih with ⟨x, y, hx, hy, hxy⟩ | ⟨hx_part, y, hy, hvy⟩
        · rcases contractProj_eq_iff.mp (hy.trans hx'.symm) with rfl | hpair
          · exact .inl ⟨x, z, hx, hz, hxy.tail hx'z⟩
          · rcases Sym2.eq_iff.mp hpair with ⟨hyu, hx'v⟩ | ⟨hyv, hx'u⟩
            · rw [hyu] at hxy; rw [hx'v] at hx'z
              exact .inr ⟨⟨x, hx, .inl hxy⟩, ⟨z, hz, .inr (.single hx'z)⟩⟩
            · rw [hyv] at hxy; rw [hx'u] at hx'z
              exact .inr ⟨⟨x, hx, .inr hxy⟩, ⟨z, hz, .inl (.single hx'z)⟩⟩
        · rcases contractProj_eq_iff.mp (hy.trans hx'.symm) with rfl | hpair
          · exact .inr ⟨hx_part, z, hz,
              hvy.elim (fun h ↦ .inl (h.tail hx'z)) fun h ↦ .inr (h.tail hx'z)⟩
          · have hy_uv : y = u ∨ y = v := by
              rcases Sym2.eq_iff.mp hpair with ⟨hyu, _⟩ | ⟨hyv, _⟩
              exacts [.inl hyu, .inr hyv]
            exact False.elim (hvy.elim (hno (.inl rfl) hy_uv) (hno (.inr rfl) hy_uv))
    rw [Digraph.isAcyclic_iff]
    intro c hcc
    rcases hinv hcc with ⟨x, y, hx, hy, hxy⟩ | ⟨⟨x, hx, hxu⟩, ⟨y, hy, huy⟩⟩
    · rcases contractProj_eq_iff.mp (hx.trans hy.symm) with rfl | hpair
      · exact σ.isAcyclic x hxy
      · rcases Sym2.eq_iff.mp hpair with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
        · rw [hxu, hyv] at hxy; exact huv_not hxy.to_reflTransGen
        · rw [hxv, hyu] at hxy; exact hvu_not hxy.to_reflTransGen
    · rcases contractProj_eq_iff.mp (hx.trans hy.symm) with rfl | hpair
      · rcases huy with huy | hvy <;> rcases hxu with hxu | hxv
        exacts [hno (.inl rfl) (.inl rfl) (huy.trans hxu),
          hno (.inl rfl) (.inr rfl) (huy.trans hxv),
          hno (.inr rfl) (.inl rfl) (hvy.trans hxu),
          hno (.inr rfl) (.inr rfl) (hvy.trans hxv)]
      · have hy_uv : y = u ∨ y = v := by
          rcases Sym2.eq_iff.mp hpair with ⟨_, hyv⟩ | ⟨_, hyu⟩
          exacts [.inr hyv, .inl hyu]
        exact huy.elim (hno (.inl rfl) hy_uv) (hno (.inr rfl) hy_uv)
  have hfwdOrient : ∀ σ : {σ : H.AcyclicOrientation //
      ¬ ReflTransGen σ.toDigraph.Adj u v ∧ ¬ ReflTransGen σ.toDigraph.Adj v u},
      (fwdDigraph σ.val).IsOrientationOf (G.contractEdge s(u, v)) := by
    intro σ
    have hacyc := hfwdAcyc σ
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨Digraph.isOriented_iff_inf_reverse_eq_bot.mp hacyc.isOriented, ?_⟩
    ext c₁ c₂
    simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, contractEdge_adj_iff]
    constructor
    · rintro (⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hyx, rfl, rfl⟩)
      · exact ⟨hacyc.isLoopless.ne_of_adj ⟨x, y, hxy, rfl, rfl⟩,
          x, y, (deleteEdges_adj.mp (σ.val.adj_of_toDigraph_adj hxy)).1, rfl, rfl⟩
      · exact ⟨(hacyc.isLoopless.ne_of_adj ⟨x, y, hyx, rfl, rfl⟩).symm,
          y, x, (deleteEdges_adj.mp (σ.val.adj_of_toDigraph_adj hyx)).1.symm, rfl, rfl⟩
    · rintro ⟨hcne, x, y, hxy, rfl, rfl⟩
      have hHxy : H.Adj x y :=
        deleteEdges_adj.mpr ⟨hxy, fun hp ↦ hcne (contractProj_eq_iff.mpr (.inr hp))⟩
      rcases σ.val.adj_iff_or_rev.mp hHxy with hd | hd
      exacts [.inl ⟨x, y, hd, rfl, rfl⟩, .inr ⟨y, x, hd, rfl, rfl⟩]
  let invDigraph : (G.contractEdge s(u, v)).AcyclicOrientation → Digraph V :=
    fun τ ↦ ⟨fun x y ↦ H.Adj x y ∧ τ.toDigraph.Adj (π x) (π y)⟩
  have hinvOrient : ∀ τ : (G.contractEdge s(u, v)).AcyclicOrientation,
      (invDigraph τ).IsOrientationOf H := by
    intro τ
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
      exact fun ⟨⟨_, h₁⟩, _, h₂⟩ ↦ τ.not_adj_symm h₁ h₂
    · ext x y
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
      refine ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ h₂.1.symm), fun hHxy ↦ ?_⟩
      obtain ⟨hxy, hp_ne⟩ := deleteEdges_adj.mp hHxy
      have hcne : π x ≠ π y := fun hp ↦ hp_ne ((contractProj_eq_iff.mp hp).resolve_left hxy.ne)
      rcases τ.adj_iff_or_rev.mp (contractEdge_adj_iff.mpr ⟨hcne, x, y, hxy, rfl, rfl⟩) with hd | hd
      exacts [.inl ⟨hHxy, hd⟩, .inr ⟨hHxy.symm, hd⟩]
  have hinvAcyc : ∀ τ : (G.contractEdge s(u, v)).AcyclicOrientation, (invDigraph τ).IsAcyclic :=
    fun τ ↦ Digraph.Hom.isAcyclic_of_codomain ⟨π, fun h ↦ h.2⟩ τ.isAcyclic
  have hinvIncomp : ∀ τ : (G.contractEdge s(u, v)).AcyclicOrientation,
      ¬ ReflTransGen (invDigraph τ).Adj u v ∧ ¬ ReflTransGen (invDigraph τ).Adj v u := by
    intro τ
    have hpush : ∀ {a b : V}, TransGen (invDigraph τ).Adj a b →
        TransGen τ.toDigraph.Adj (π a) (π b) := by
      intro a b ht
      induction ht with | single h => exact .single h.2 | tail _ h ih => exact ih.tail h.2
    have hπ_uv : π u = π v := contractProj_eq_iff.mpr (.inr rfl)
    refine ⟨fun hrt ↦ ?_, fun hrt ↦ ?_⟩
    · rcases reflTransGen_iff_eq_or_transGen.mp hrt with heq | htr
      · exact huv.ne heq.symm
      · have htr' := hpush htr
        rw [hπ_uv] at htr'
        exact τ.isAcyclic (π v) htr'
    · rcases reflTransGen_iff_eq_or_transGen.mp hrt with heq | htr
      · exact huv.ne heq
      · have htr' := hpush htr
        rw [hπ_uv] at htr'
        exact τ.isAcyclic (π v) htr'
  refine
    { toFun := fun σ ↦ ⟨fwdDigraph σ.val, hfwdOrient σ, hfwdAcyc σ⟩
      invFun := fun τ ↦ ⟨⟨invDigraph τ, hinvOrient τ, hinvAcyc τ⟩, hinvIncomp τ⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨σ, huv_not, hvu_not⟩
    ext x y
    change (H.Adj x y ∧ ∃ x' y' : V, σ.toDigraph.Adj x' y' ∧ π x' = π x ∧ π y' = π y) ↔
      σ.toDigraph.Adj x y
    refine ⟨fun ⟨hHxy, x', y', hx'y', hx', hy'⟩ ↦ ?_,
      fun hxy ↦ ⟨σ.adj_of_toDigraph_adj hxy, x, y, hxy, rfl, rfl⟩⟩
    exact (σ.adj_iff_or_rev.mp hHxy).resolve_right fun hyx ↦
      (hfwdAcyc ⟨σ, huv_not, hvu_not⟩).isOriented.not_adj_symm
        ⟨x', y', hx'y', hx', hy'⟩ ⟨y, x, hyx, rfl, rfl⟩
  · intro τ
    ext c₁ c₂
    change (∃ x y : V, (H.Adj x y ∧ τ.toDigraph.Adj (π x) (π y)) ∧ π x = c₁ ∧ π y = c₂) ↔
      τ.toDigraph.Adj c₁ c₂
    refine ⟨fun ⟨x, y, ⟨_, hd⟩, hx, hy⟩ ↦ by rwa [← hx, ← hy], fun hd ↦ ?_⟩
    obtain ⟨hcne, x, y, hxy, hx, hy⟩ := contractEdge_adj_iff.mp (τ.adj_of_toDigraph_adj hd)
    exact ⟨x, y, ⟨deleteEdges_adj.mpr ⟨hxy, fun hp ↦
        hcne (hx.symm.trans ((contractProj_eq_iff.mpr (.inr hp)).trans hy))⟩,
      by dsimp only [π]; rwa [hx, hy]⟩, hx, hy⟩

/-- **Bijective deletion–contraction for acyclic orientations**: for any adjacent pair
`huv : G.Adj u v`, `G.AcyclicOrientation` decomposes into the disjoint sum of acyclic orientations
of `G.deleteEdges {s(u, v)}` and acyclic orientations of `G.contractEdge s(u, v)`. -/
noncomputable def Adj.acyclicOrientationEquivDeleteEdgesSumContractEdge {V : Type*}
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    G.AcyclicOrientation ≃
      (G.deleteEdges {s(u, v)}).AcyclicOrientation ⊕
        (G.contractEdge s(u, v)).AcyclicOrientation := by
  classical
  let H := G.deleteEdges {s(u, v)}
  have hH_not_adj : ¬ H.Adj u v := by simp [H]
  have hHG : H ⊔ fromEdgeSet {s(u, v)} = G := deleteEdges_sup_fromEdgeSet_singleton huv
  let extUV : ∀ σ : H.AcyclicOrientation, ¬ ReflTransGen σ.toDigraph.Adj v u →
      G.AcyclicOrientation := fun σ hvu ↦
    ⟨σ.toDigraph ⊔ ⟨fun x y ↦ x = u ∧ y = v⟩,
      hHG ▸ isOrientationOf_sup_single σ.isOrientationOf huv.ne hH_not_adj,
      (σ.isAcyclic.sup_single_iff u v).mpr hvu⟩
  let extVU : ∀ σ : H.AcyclicOrientation, ¬ ReflTransGen σ.toDigraph.Adj u v →
      G.AcyclicOrientation := fun σ huv_not ↦
    ⟨σ.toDigraph ⊔ ⟨fun x y ↦ x = v ∧ y = u⟩,
      (Sym2.eq_swap ▸ hHG : H ⊔ fromEdgeSet {s(v, u)} = G) ▸
        isOrientationOf_sup_single σ.isOrientationOf huv.ne.symm (fun h ↦ hH_not_adj h.symm),
      (σ.isAcyclic.sup_single_iff v u).mpr huv_not⟩
  have hnot_both : ∀ σ : H.AcyclicOrientation,
      ReflTransGen σ.toDigraph.Adj v u → ¬ ReflTransGen σ.toDigraph.Adj u v :=
    fun σ hvu huv' ↦ huv.ne (σ.isAcyclic.eq_of_reflTransGen huv' hvu)
  have hrestr_uv : ∀ (σ : H.AcyclicOrientation) (hvu : ¬ ReflTransGen σ.toDigraph.Adj v u),
      restrictDeleteEdge u v (extUV σ hvu) = σ := by
    intro σ hvu; ext x y
    change ((σ.toDigraph.Adj x y ∨ (x = u ∧ y = v)) ∧ s(x, y) ≠ s(u, v)) ↔ σ.toDigraph.Adj x y
    refine ⟨fun ⟨hor, hp⟩ ↦ hor.resolve_right fun ⟨hxu, hyv⟩ ↦ hp (by rw [hxu, hyv]),
      fun hxy ↦ ⟨.inl hxy, (deleteEdges_adj.mp (σ.adj_of_toDigraph_adj hxy)).2⟩⟩
  have hrestr_vu : ∀ (σ : H.AcyclicOrientation) (huv' : ¬ ReflTransGen σ.toDigraph.Adj u v),
      restrictDeleteEdge u v (extVU σ huv') = σ := by
    intro σ huv'; ext x y
    change ((σ.toDigraph.Adj x y ∨ (x = v ∧ y = u)) ∧ s(x, y) ≠ s(u, v)) ↔ σ.toDigraph.Adj x y
    refine ⟨fun ⟨hor, hp⟩ ↦ hor.resolve_right fun ⟨hxv, hyu⟩ ↦ hp (by rw [hxv, hyu, Sym2.eq_swap]),
      fun hxy ↦ ⟨.inl hxy, (deleteEdges_adj.mp (σ.adj_of_toDigraph_adj hxy)).2⟩⟩
  let splitEquiv : G.AcyclicOrientation ≃
      H.AcyclicOrientation ⊕
        {σ : H.AcyclicOrientation //
          ¬ ReflTransGen σ.toDigraph.Adj u v ∧ ¬ ReflTransGen σ.toDigraph.Adj v u} :=
    { toFun := fun ρ ↦
        let σ := restrictDeleteEdge u v ρ
        if hd : ρ.toDigraph.Adj u v then .inl σ
        else if hvu : ReflTransGen σ.toDigraph.Adj v u then .inl σ
        else .inr ⟨σ, ⟨fun huv' ↦ by
          have hvu_adj : ρ.toDigraph.Adj v u := (ρ.adj_iff_or_rev.mp huv).resolve_left hd
          have hsub : σ.toDigraph ≤ ρ.toDigraph := fun _ _ h ↦ h.1
          exact ρ.isAcyclic u (TransGen.tail'
            (ReflTransGen.mono hsub u v huv') hvu_adj), hvu⟩⟩
      invFun := Sum.elim
        (fun σ ↦ if hvu : ReflTransGen σ.toDigraph.Adj v u
          then extVU σ (hnot_both σ hvu) else extUV σ hvu)
        (fun σ ↦ extVU σ.val σ.property.1)
      left_inv := fun ρ ↦ by
        let σ := restrictDeleteEdge u v ρ
        have hsub : σ.toDigraph ≤ ρ.toDigraph := fun _ _ h ↦ h.1
        have hρ_uv : ∀ (hd : ρ.toDigraph.Adj u v) (hvu : ¬ ReflTransGen σ.toDigraph.Adj v u),
            extUV σ hvu = ρ := by
          intro hd hvu; ext x y
          change (ρ.toDigraph.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ (x = u ∧ y = v) ↔
            ρ.toDigraph.Adj x y
          refine ⟨fun hor ↦ hor.elim (fun h ↦ h.1) fun ⟨hx, hy⟩ ↦ hx.symm ▸ hy.symm ▸ hd,
            fun hxy ↦ ?_⟩
          by_cases hp : s(x, y) = s(u, v)
          · rcases Sym2.eq_iff.mp hp with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
            · exact .inr ⟨hxu, hyv⟩
            · exact False.elim (ρ.not_adj_symm hd (hxv ▸ hyu ▸ hxy))
          · exact .inl ⟨hxy, hp⟩
        have hρ_vu : ∀ (hd : ρ.toDigraph.Adj v u) (huv' : ¬ ReflTransGen σ.toDigraph.Adj u v),
            extVU σ huv' = ρ := by
          intro hd huv'; ext x y
          change (ρ.toDigraph.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ (x = v ∧ y = u) ↔
            ρ.toDigraph.Adj x y
          refine ⟨fun hor ↦ hor.elim (fun h ↦ h.1) fun ⟨hx, hy⟩ ↦ hx.symm ▸ hy.symm ▸ hd,
            fun hxy ↦ ?_⟩
          by_cases hp : s(x, y) = s(u, v)
          · rcases Sym2.eq_iff.mp hp with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
            · exact False.elim (ρ.not_adj_symm hd (hxu ▸ hyv ▸ hxy))
            · exact .inr ⟨hxv, hyu⟩
          · exact .inl ⟨hxy, hp⟩
        dsimp only
        by_cases hd : ρ.toDigraph.Adj u v
        · simp only [hd, ↓reduceDIte, Sum.elim_inl]
          split_ifs with hvu
          · exact False.elim (ρ.isAcyclic v (TransGen.tail' (ReflTransGen.mono hsub v u hvu) hd))
          · exact hρ_uv hd hvu
        · have hvu_adj : ρ.toDigraph.Adj v u := (ρ.adj_iff_or_rev.mp huv).resolve_left hd
          simp only [hd, ↓reduceDIte]
          by_cases hvu : ReflTransGen (restrictDeleteEdge u v ρ).toDigraph.Adj v u
          · simp only [hvu, ↓reduceDIte, Sum.elim_inl]
            exact hρ_vu hvu_adj (hnot_both _ hvu)
          · simp only [hvu, ↓reduceDIte, Sum.elim_inr]
            exact hρ_vu hvu_adj fun huv' ↦
              ρ.isAcyclic u (TransGen.tail' (ReflTransGen.mono hsub u v huv') hvu_adj)
      right_inv := by
        rintro (σ | ⟨σ, huv_not, hvu_not⟩)
        · dsimp only [Sum.elim_inl]
          by_cases hvu : ReflTransGen σ.toDigraph.Adj v u
          · simp only [hvu, ↓reduceDIte]
            split_ifs with h₁ h₂
            · exfalso
              rcases h₁ with h | ⟨heq, _⟩
              exacts [hH_not_adj (σ.adj_of_toDigraph_adj h), huv.ne heq]
            · exact congrArg Sum.inl (hrestr_vu σ (hnot_both σ hvu))
            · rw [hrestr_vu σ (hnot_both σ hvu)] at h₂
              exact False.elim (h₂ hvu)
          · simp only [hvu, ↓reduceDIte]
            split_ifs with h₁ h₂
            · exact congrArg Sum.inl (hrestr_uv σ hvu)
            · exact False.elim (h₁ (.inr ⟨rfl, rfl⟩))
            · exact False.elim (h₁ (.inr ⟨rfl, rfl⟩))
        · dsimp only [Sum.elim_inr]
          split_ifs with h₁ h₂
          · exfalso
            rcases h₁ with h | ⟨heq, _⟩
            exacts [hH_not_adj (σ.adj_of_toDigraph_adj h), huv.ne heq]
          · rw [hrestr_vu σ huv_not] at h₂
            exact False.elim (hvu_not h₂)
          · exact congrArg Sum.inr (Subtype.ext (hrestr_vu σ huv_not)) }
  exact splitEquiv.trans (Equiv.sumCongr (Equiv.refl _)
    (incompAcyclicOrientationEquivContractEdge huv))

/-- **Universal deletion–contraction for `acyclicOrientationCount`**: for any adjacent pair
`huv : G.Adj u v` in a simple graph on a finite vertex type,
`a(G) = a(G - {u, v}) + a(G / {u, v})`. -/
theorem Adj.acyclicOrientationCount_eq_deleteEdges_add_contractEdge {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    G.acyclicOrientationCount =
      (G.deleteEdges {s(u, v)}).acyclicOrientationCount +
        (G.contractEdge s(u, v)).acyclicOrientationCount := by
  rw [acyclicOrientationCount_def, acyclicOrientationCount_def, acyclicOrientationCount_def,
    Nat.card_congr huv.acyclicOrientationEquivDeleteEdgesSumContractEdge, Nat.card_sum]

/-- Edge-set version of `SimpleGraph.Adj.acyclicOrientationCount_eq_deleteEdges_add_contractEdge`
for any `e ∈ G.edgeSet`. -/
theorem acyclicOrientationCount_eq_deleteEdges_add_contractEdge_of_mem_edgeSet {V : Type*}
    [Finite V] {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.acyclicOrientationCount =
      (G.deleteEdges {e}).acyclicOrientationCount +
        (G.contractEdge e).acyclicOrientationCount := by
  induction e with | mk u v =>
    exact (G.mem_edgeSet.mp he).acyclicOrientationCount_eq_deleteEdges_add_contractEdge

/-- **Edge-addition recurrence for `acyclicOrientationCount`**: for any distinct non-adjacent
vertices `u ≠ v` (`¬ H.Adj u v`) in a simple graph `H` on a finite vertex type, adjoining the edge
`s(u, v)` satisfies `a(H + {u, v}) = a(H) + a(H / {u, v})`. -/
theorem acyclicOrientationCount_sup_fromEdgeSet_singleton {V : Type*} [Finite V]
    {H : SimpleGraph V} {u v : V} (hne : u ≠ v) (hnot : ¬ H.Adj u v) :
    (H ⊔ fromEdgeSet {s(u, v)}).acyclicOrientationCount =
      H.acyclicOrientationCount + (H.contractEdge s(u, v)).acyclicOrientationCount := by
  have huv : (H ⊔ fromEdgeSet {s(u, v)}).Adj u v :=
    .inr ((fromEdgeSet_adj _).mpr ⟨Set.mem_singleton _, hne⟩)
  rw [huv.acyclicOrientationCount_eq_deleteEdges_add_contractEdge,
    deleteEdges_singleton_sup_fromEdgeSet_singleton hnot,
    contractEdge_sup_fromEdgeSet_singleton]

end DeletionContractionAcyclic

section ChromaticPolynomial

/-- The canonical **chromatic polynomial** $P_G(X) \in \mathbb{Z}[X]$ of a simple graph `G` on a
finite vertex type `V`, defined in the falling-factorial basis as the sum of
`descPochhammer ℤ P.parts.card` over all `Finpartition`s `P` of `V` whose parts are `G`-independent
sets. -/
noncomputable def _root_.PaperLib.Combinatorics.chromaticPolynomial {V : Type*} [Finite V]
  (G : SimpleGraph V) :
    Polynomial ℤ :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (fun P : Finpartition (Finset.univ : Finset V) ↦
    ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)) := Classical.decPred _
  ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset V) ↦
    ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)), descPochhammer ℤ P.parts.card

/-- Definitional expansion of `PaperLib.Combinatorics.chromaticPolynomial`. -/
theorem _root_.PaperLib.Combinatorics.chromaticPolynomial_def {V : Type*} [Finite V]
  (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G) =
      let _ : Fintype V := Fintype.ofFinite V
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidablePred (fun P : Finpartition (Finset.univ : Finset V) ↦
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)) := Classical.decPred _
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset V) ↦
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)), descPochhammer ℤ P.parts.card := by rfl

/-- Expansion of `PaperLib.Combinatorics.chromaticPolynomial` over `[Fintype V]` in terms of
independent-set
`Finpartition`s of `Finset.univ : Finset V`. -/
theorem chromaticPolynomial_eq_sum_finpartition {V : Type*} [inst : Fintype V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G) =
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidablePred (fun P : Finpartition (Finset.univ : Finset V) ↦
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)) := Classical.decPred _
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset V) ↦
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)), descPochhammer ℤ P.parts.card := by
  rw [PaperLib.Combinatorics.chromaticPolynomial_def]
  exact congrArg
    (fun ft : Fintype V ↦
      let _ : Fintype V := ft
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidablePred (fun P : Finpartition (Finset.univ : Finset V) ↦
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)) := Classical.decPred _
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset V) ↦
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)), descPochhammer ℤ P.parts.card)
    (Subsingleton.elim (Fintype.ofFinite V) inst)

private lemma finpartition_univ_eq_of_part_eq {V : Type*} [Fintype V] [DecidableEq V]
    {Q₁ Q₂ : Finpartition (Finset.univ : Finset V)} (h : ∀ a : V, Q₁.part a = Q₂.part a) :
    Q₁ = Q₂ := by
  ext S
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Q₁.nonempty_of_mem_parts hS
    rw [← Q₁.part_eq_of_mem hS ha, h a]
    exact Q₂.part_mem.mpr (Finset.mem_univ a)
  · obtain ⟨a, ha⟩ := Q₂.nonempty_of_mem_parts hS
    rw [← Q₂.part_eq_of_mem hS ha, ← h a]
    exact Q₁.part_mem.mpr (Finset.mem_univ a)

/-- Canonical bijection between proper `α`-colorings of `G` and pairs `(P, f)` consisting of a
partition `P` of `Finset.univ` into `G`-independent parts together with an injection
`f : P.parts ↪ α`. -/
private noncomputable def coloringEquivSigmaIndepFinpartition {V α : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) :
    G.Coloring α ≃
      Σ P : {P : Finpartition (Finset.univ : Finset V) //
          ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)},
        (P.val.parts ↪ α) := by
  classical
  have hIndepKer : ∀ C : G.Coloring α, ∀ S ∈ (Finpartition.ofSetoid (Setoid.ker C)).parts,
      G.IsIndepSet (S : Set V) := by
    intro C S hS x hx y hy _ hadj
    have hy_mem : y ∈ (Finpartition.ofSetoid (Setoid.ker C)).part x := by
      rw [(Finpartition.ofSetoid (Setoid.ker C)).part_eq_of_mem hS hx]; exact hy
    exact C.valid hadj (Finpartition.mem_part_ofSetoid_iff_rel.mp hy_mem)
  let partColor : ∀ C : G.Coloring α, (Finpartition.ofSetoid (Setoid.ker C)).parts ↪ α :=
    fun C ↦
      ⟨fun S ↦ C ((Finpartition.ofSetoid
          (Setoid.ker C)).nonempty_of_mem_parts S.property).choose, by
        rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq
        let P := Finpartition.ofSetoid (Setoid.ker C)
        have hx₁ : (P.nonempty_of_mem_parts hS₁).choose ∈ S₁ :=
          (P.nonempty_of_mem_parts hS₁).choose_spec
        have hx₂ : (P.nonempty_of_mem_parts hS₂).choose ∈ S₂ :=
          (P.nonempty_of_mem_parts hS₂).choose_spec
        have hx₂_in : (P.nonempty_of_mem_parts hS₂).choose ∈ P.part
            (P.nonempty_of_mem_parts hS₁).choose :=
          Finpartition.mem_part_ofSetoid_iff_rel.mpr heq
        rw [P.part_eq_of_mem hS₁ hx₁] at hx₂_in
        exact Subtype.ext (P.eq_of_mem_parts hS₁ hS₂ hx₂_in hx₂)⟩
  have hpartColor_eq : ∀ (C : G.Coloring α) (S : (Finpartition.ofSetoid (Setoid.ker C)).parts)
      {x : V}, x ∈ S.val → partColor C S = C x := by
    intro C S x hx
    let P := Finpartition.ofSetoid (Setoid.ker C)
    have hx₀ : (P.nonempty_of_mem_parts S.property).choose ∈ S.val :=
      (P.nonempty_of_mem_parts S.property).choose_spec
    have hx_mem : x ∈ P.part (P.nonempty_of_mem_parts S.property).choose := by
      rw [P.part_eq_of_mem S.property hx₀]; exact hx
    exact Finpartition.mem_part_ofSetoid_iff_rel.mp hx_mem
  let mkColoring :
      (Σ P : {P : Finpartition (Finset.univ : Finset V) //
          ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)}, (P.val.parts ↪ α)) → G.Coloring α :=
    fun ⟨P, f⟩ ↦ Coloring.mk
      (fun v ↦ f ⟨P.val.part v, P.val.part_mem.mpr (Finset.mem_univ v)⟩)
      fun {u v} huv heq ↦ by
        have hpeq : P.val.part u = P.val.part v := congrArg Subtype.val (f.injective heq)
        have hu : u ∈ P.val.part u := P.val.mem_part (Finset.mem_univ u)
        have hv : v ∈ P.val.part u := hpeq ▸ P.val.mem_part (Finset.mem_univ v)
        exact P.property (P.val.part u) (P.val.part_mem.mpr (Finset.mem_univ u)) hu hv huv.ne huv
  have hsigma_eq : ∀ (C : G.Coloring α)
      (Q : {P : Finpartition (Finset.univ : Finset V) //
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)})
      (hQ : (⟨Finpartition.ofSetoid (Setoid.ker C), hIndepKer C⟩ :
        {P : Finpartition (Finset.univ : Finset V) //
          ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)}) = Q)
      (g : Q.val.parts ↪ α),
      (∀ (S : Q.val.parts) {x : V}, x ∈ S.val → g S = C x) →
        (⟨⟨Finpartition.ofSetoid (Setoid.ker C), hIndepKer C⟩, partColor C⟩ :
          Σ P : {P : Finpartition (Finset.univ : Finset V) //
            ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)}, (P.val.parts ↪ α)) = ⟨Q, g⟩ := by
    rintro C _ rfl g hg
    congr 1
    ext S
    obtain ⟨x, hx⟩ := (Finpartition.ofSetoid (Setoid.ker C)).nonempty_of_mem_parts S.property
    exact (hpartColor_eq C S hx).trans (hg S hx).symm
  refine
    { toFun := fun C ↦ ⟨⟨Finpartition.ofSetoid (Setoid.ker C), hIndepKer C⟩, partColor C⟩
      invFun := mkColoring
      left_inv := fun C ↦ by
        ext v
        exact hpartColor_eq C
          ⟨(Finpartition.ofSetoid (Setoid.ker C)).part v,
            (Finpartition.ofSetoid (Setoid.ker C)).part_mem.mpr (Finset.mem_univ v)⟩
          ((Finpartition.ofSetoid (Setoid.ker C)).mem_part (Finset.mem_univ v))
      right_inv := fun ⟨P, f⟩ ↦ by
        let C := mkColoring ⟨P, f⟩
        have hP_eq : Finpartition.ofSetoid (Setoid.ker C) = P.val := by
          refine finpartition_univ_eq_of_part_eq fun a ↦ ?_
          ext b
          rw [Finpartition.mem_part_ofSetoid_iff_rel]
          change f ⟨P.val.part a, _⟩ = f ⟨P.val.part b, _⟩ ↔ b ∈ P.val.part a
          rw [f.injective.eq_iff, Subtype.ext_iff, eq_comm,
            ← P.val.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a)]
        refine hsigma_eq C P (Subtype.ext hP_eq) f fun S {x} hx ↦ ?_
        change f S = f ⟨P.val.part x, _⟩
        congr 1
        exact Subtype.ext (P.val.part_eq_of_mem S.property hx).symm }

/-- **Evaluation of the chromatic polynomial at natural numbers (`Fintype.card` version)**:
for every `k : ℕ`, `P_G(k)` counts the proper `k`-colorings `G.Coloring (Fin k)`. -/
theorem eval_chromaticPolynomial_natCast {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (PaperLib.Combinatorics.chromaticPolynomial G).eval (k : ℤ) = (Fintype.card (G.Coloring
      (Fin k)) : ℤ) := by
  rw [chromaticPolynomial_eq_sum_finpartition]
  dsimp only
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (fun P : Finpartition (Finset.univ : Finset V) ↦
    ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)) := Classical.decPred _
  let ℐ : Finset (Finpartition (Finset.univ : Finset V)) :=
    Finset.univ.filter fun P ↦ ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)
  rw [eval_finsetSum]
  have hcard_col : Fintype.card (G.Coloring (Fin k)) =
      ∑ P ∈ ℐ, Fintype.card (P.parts ↪ Fin k) := by
    have heqv := coloringEquivSigmaIndepFinpartition (α := Fin k) G
    rw [Fintype.card_congr heqv, Fintype.card_sigma]
    exact (Finset.sum_subtype ℐ (fun _ ↦ by simp [ℐ])
      (fun P ↦ Fintype.card (P.parts ↪ Fin k))).symm
  rw [hcard_col, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [descPochhammer_eval_eq_descFactorial, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_fin]

/-- **Evaluation of the chromatic polynomial at natural numbers (`Nat.card` version)** on any
`[Finite V]` vertex type. -/
theorem eval_chromaticPolynomial_natCast_eq_natCard {V : Type*} [Finite V] (G : SimpleGraph V)
    (k : ℕ) :
    (PaperLib.Combinatorics.chromaticPolynomial G).eval (k : ℤ) = (Nat.card (G.Coloring
      (Fin k)) : ℤ) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [eval_chromaticPolynomial_natCast, Nat.card_eq_fintype_card]

/-- **Uniqueness of the chromatic polynomial (`Nat.card` version)**: `G.chromaticPolynomial` is the
unique polynomial in `ℤ[X]` whose evaluation at every `k : ℕ` equals
`Nat.card (G.Coloring (Fin k))`. -/
theorem eq_chromaticPolynomial_of_eval_natCast_natCard {V : Type*} [Finite V]
    {G : SimpleGraph V} {P : Polynomial ℤ}
    (h : ∀ k : ℕ, P.eval (k : ℤ) = (Nat.card (G.Coloring (Fin k)) : ℤ)) :
    P = (PaperLib.Combinatorics.chromaticPolynomial G) := by
  refine Polynomial.eq_of_infinite_eval_eq P (PaperLib.Combinatorics.chromaticPolynomial G)
    (Set.infinite_of_injective_forall_mem Nat.cast_injective fun k ↦ ?_)
  rw [Set.mem_ofPred_eq, h k, eval_chromaticPolynomial_natCast_eq_natCard]

/-- **Uniqueness of the chromatic polynomial (`Fintype.card` version)**: `G.chromaticPolynomial` is
the unique polynomial in `ℤ[X]` whose evaluation at every `k : ℕ` equals
`Fintype.card (G.Coloring (Fin k))`. -/
theorem eq_chromaticPolynomial_of_eval_natCast {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : Polynomial ℤ}
    (h : ∀ k : ℕ, P.eval (k : ℤ) = (Fintype.card (G.Coloring (Fin k)) : ℤ)) :
    P = (PaperLib.Combinatorics.chromaticPolynomial G) :=
  eq_chromaticPolynomial_of_eval_natCast_natCard fun k ↦ by rw [Nat.card_eq_fintype_card, h k]

/-- Graph isomorphisms preserve `PaperLib.Combinatorics.chromaticPolynomial`. -/
theorem _root_.PaperLib.Combinatorics.chromaticPolynomial_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (PaperLib.Combinatorics.chromaticPolynomial G) = (PaperLib.Combinatorics.chromaticPolynomial H)
      := by
  symm
  refine eq_chromaticPolynomial_of_eval_natCast_natCard fun k ↦ ?_
  rw [eval_chromaticPolynomial_natCast_eq_natCard]
  have heqv : H.Coloring (Fin k) ≃ G.Coloring (Fin k) :=
    { toFun := fun C ↦ C.comp e.toHom
      invFun := fun C ↦ C.comp e.symm.toHom
      left_inv := fun C ↦ by ext x; simp
      right_inv := fun C ↦ by ext v; simp }
  rw [Nat.card_congr heqv]

private lemma card_parts_lt_of_ne_bot {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} (hne : P ≠ ⊥) :
    P.parts.card < (⊥ : Finpartition (Finset.univ : Finset V)).parts.card := by
  rw [Finpartition.card_bot]
  refine lt_of_le_of_ne P.card_parts_le_card fun heq ↦ hne ?_
  have hsum : ∑ S ∈ P.parts, (S.card - 1) = 0 := by
    have h1 : ∀ S ∈ P.parts, 1 ≤ S.card := fun S hS ↦ (P.nonempty_of_mem_parts hS).card_pos
    have hadd : (∑ S ∈ P.parts, (S.card - 1)) + ∑ _ ∈ P.parts, 1 = ∑ S ∈ P.parts, S.card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S hS ↦ Nat.sub_add_cancel (h1 S hS)
    rw [Finset.sum_const, smul_eq_mul, mul_one, P.sum_card_parts, heq] at hadd
    omega
  have hcard1 : ∀ S ∈ P.parts, S.card = 1 := fun S hS ↦ by
    have hle1 : S.card - 1 = 0 := Finset.sum_eq_zero_iff.mp hsum S hS
    have hpos : 0 < S.card := (P.nonempty_of_mem_parts hS).card_pos
    omega
  ext S
  rw [Finpartition.mem_bot_iff]
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hcard1 S hS)
    exact ⟨a, Finset.mem_univ a, rfl⟩
  · rintro ⟨a, -, rfl⟩
    obtain ⟨T, hT, haT⟩ := P.exists_mem (Finset.mem_univ a)
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hcard1 T hT)
    rw [Finset.mem_singleton] at haT
    exact haT ▸ hT

private lemma degree_sum_erase_bot_lt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidablePred fun P : Finpartition (Finset.univ : Finset V) ↦
      ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)] :
    (∑ P ∈ (Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset V) ↦
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V))).erase ⊥,
      descPochhammer ℤ P.parts.card).degree <
      (descPochhammer ℤ (⊥ : Finpartition (Finset.univ : Finset V)).parts.card).degree := by
  rw [degree_eq_natDegree (monic_descPochhammer ℤ _).ne_zero, descPochhammer_natDegree]
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro P hP
  rw [degree_eq_natDegree (monic_descPochhammer ℤ _).ne_zero, descPochhammer_natDegree]
  exact Nat.cast_lt.mpr (card_parts_lt_of_ne_bot (Finset.mem_erase.mp hP).1)

private lemma bot_mem_indep_finpartitions {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    [DecidablePred fun P : Finpartition (Finset.univ : Finset V) ↦
      ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)] :
    (⊥ : Finpartition (Finset.univ : Finset V)) ∈
      Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset V) ↦
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)) := by
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun S hS x hx y hy hne ↦ ?_⟩
  obtain ⟨a, -, rfl⟩ := Finpartition.mem_bot_iff.mp hS
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  exact (hne (hx.trans hy.symm)).elim

/-- The chromatic polynomial of any finite simple graph is monic. -/
theorem monic_chromaticPolynomial {V : Type*} [Finite V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).Monic := by
  rw [PaperLib.Combinatorics.chromaticPolynomial_def]
  dsimp only
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (fun P : Finpartition (Finset.univ : Finset V) ↦
    ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)) := Classical.decPred _
  rw [← Finset.add_sum_erase _ _ (bot_mem_indep_finpartitions G)]
  exact (monic_descPochhammer ℤ _).add_of_left (degree_sum_erase_bot_lt G)

/-- The `natDegree` of `G.chromaticPolynomial` equals `Nat.card V`. -/
theorem natDegree_chromaticPolynomial_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).natDegree = Nat.card V := by
  rw [PaperLib.Combinatorics.chromaticPolynomial_def]
  dsimp only
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (fun P : Finpartition (Finset.univ : Finset V) ↦
    ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)) := Classical.decPred _
  rw [Nat.card_eq_fintype_card, ← Finset.add_sum_erase _ _ (bot_mem_indep_finpartitions G),
    natDegree_add_eq_left_of_degree_lt (degree_sum_erase_bot_lt G), descPochhammer_natDegree,
    Finpartition.card_bot, Finset.card_univ]

/-- The `natDegree` of `G.chromaticPolynomial` on `[Fintype V]` equals `Fintype.card V`. -/
@[simp] theorem natDegree_chromaticPolynomial {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).natDegree = Fintype.card V := by
  rw [natDegree_chromaticPolynomial_natCard, Nat.card_eq_fintype_card]

/-- On `[Finite V]`, the chromatic polynomial of the edgeless graph `⊥` is `X ^ Nat.card V`. -/
@[simp, grind =] theorem chromaticPolynomial_bot_natCard {V : Type*} [Finite V] :
    (PaperLib.Combinatorics.chromaticPolynomial (⊥ : SimpleGraph V)) = X ^ Nat.card V := by
  symm
  refine eq_chromaticPolynomial_of_eval_natCast_natCard fun k ↦ ?_
  have heqv : (⊥ : SimpleGraph V).Coloring (Fin k) ≃ (V → Fin k) :=
    { toFun := fun C ↦ ⇑C
      invFun := fun f ↦ Coloring.mk f fun h ↦ False.elim h
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv, Nat.card_fun, Nat.card_fin, eval_pow, eval_X, Nat.cast_pow]

/-- On `[Fintype V]`, the chromatic polynomial of the edgeless graph `⊥` is `X ^ Fintype.card V`.
-/
@[grind =] theorem _root_.PaperLib.Combinatorics.chromaticPolynomial_bot {V : Type*} [Fintype V] :
    (PaperLib.Combinatorics.chromaticPolynomial (⊥ : SimpleGraph V)) = X ^ Fintype.card V := by
  simp

/-- On `[Finite V]`, the chromatic polynomial of the complete graph `⊤` is
`descPochhammer ℤ (Nat.card V)`. -/
@[simp, grind =] theorem chromaticPolynomial_top_natCard {V : Type*} [Finite V] :
    (PaperLib.Combinatorics.chromaticPolynomial (⊤ : SimpleGraph V)) = descPochhammer ℤ (Nat.card V)
      := by
  let _ : Fintype V := Fintype.ofFinite V
  symm
  refine eq_chromaticPolynomial_of_eval_natCast fun k ↦ ?_
  have heqv : (⊤ : SimpleGraph V).Coloring (Fin k) ≃ (V ↪ Fin k) :=
    { toFun := fun C ↦ ⟨⇑C, fun _ _ h ↦ by_contra fun hne ↦ C.valid hne h⟩
      invFun := fun f ↦ Coloring.mk f fun hne ↦ f.injective.ne hne
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr heqv, Fintype.card_embedding_eq,
    Fintype.card_fin, descPochhammer_eval_eq_descFactorial]

/-- On `[Fintype V]`, the chromatic polynomial of the complete graph `⊤` is
`descPochhammer ℤ (Fintype.card V)`. -/
@[grind =] theorem _root_.PaperLib.Combinatorics.chromaticPolynomial_top {V : Type*} [Fintype V] :
    (PaperLib.Combinatorics.chromaticPolynomial (⊤ : SimpleGraph V)) = descPochhammer ℤ
      (Fintype.card V) := by
  simp

private lemma tree_chromaticPolynomial_aux :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n → (PaperLib.Combinatorics.chromaticPolynomial T) = X * (X - 1) ^
        (n - 1)
  | 0, V, _, T, hT, hcard => by
      have := hT.connected.nonempty
      exact absurd hcard Fintype.card_ne_zero
  | 1, V, _, T, _, hcard => by
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      rw [Subsingleton.elim T ⊥, PaperLib.Combinatorics.chromaticPolynomial_bot, hcard]
      simp
  | n + 2, V, _, T, hT, hcard => by
      classical
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, huv, hu_uniq⟩ := (degree_eq_one_iff_existsUnique_adj (G := T) (v := v)).mp hv_deg
      let T' : SimpleGraph ({v}ᶜ : Set V) := T.induce {v}ᶜ
      have hT'_tree : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv_deg, hT.isAcyclic.induce _⟩
      have hcard' : Fintype.card ({v}ᶜ : Set V) = n + 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl,
          Set.ncard_singleton, Nat.card_eq_fintype_card, hcard]
        omega
      have ih := tree_chromaticPolynomial_aux (n + 1) hT'_tree hcard'
      symm
      refine eq_chromaticPolynomial_of_eval_natCast fun k ↦ ?_
      rcases k with _ | k
      · have := hT.connected.nonempty
        have : IsEmpty (T.Coloring (Fin 0)) := ⟨fun C ↦ IsEmpty.false (C this.some)⟩
        simp
      · let u' : ({v}ᶜ : Set V) := ⟨u, huv.ne.symm⟩
        let fibEquiv : T.Coloring (Fin (k + 1)) ≃
            Σ C' : T'.Coloring (Fin (k + 1)), {c : Fin (k + 1) // c ≠ C' u'} :=
          { toFun := fun C ↦
              ⟨C.comp (Embedding.induce {v}ᶜ).toHom, ⟨C v, C.valid huv⟩⟩
            invFun := fun ⟨C', c⟩ ↦
              Coloring.mk (fun x ↦ if hx : x = v then c.val else C' ⟨x, hx⟩) fun {a b} hab ↦ by
                by_cases ha : a = v
                · have hvb : T.Adj v b := ha ▸ hab
                  have hb : b ≠ v := hvb.ne.symm
                  have hbu : (⟨b, hb⟩ : ({v}ᶜ : Set V)) = u' := Subtype.ext (hu_uniq b hvb)
                  simp only [ha, hb, ↓reduceDIte, hbu]
                  exact c.property
                · by_cases hb : b = v
                  · have hva : T.Adj v a := hb ▸ hab.symm
                    have hau : (⟨a, ha⟩ : ({v}ᶜ : Set V)) = u' := Subtype.ext (hu_uniq a hva)
                    simp only [ha, hb, ↓reduceDIte, hau]
                    exact c.property.symm
                  · simp only [ha, hb, ↓reduceDIte]
                    exact C'.valid hab
            left_inv := fun C ↦ DFunLike.ext _ _ fun x ↦ by
              change (if hx : x = v then C v else C x) = C x
              split_ifs with hx <;> [exact congrArg C hx.symm; rfl]
            right_inv := fun ⟨C', c⟩ ↦ by
              have hsig : ∀ (D : T'.Coloring (Fin (k + 1))) (hD : D = C')
                  (d : Fin (k + 1)) (hd : d ≠ D u') (hdc : d = c.val),
                  (⟨D, ⟨d, hd⟩⟩ :
                    Σ C' : T'.Coloring (Fin (k + 1)), {c : Fin (k + 1) // c ≠ C' u'}) =
                    ⟨C', c⟩ := by
                rintro _ rfl _ _ hd_eq
                cases c with | mk cv hcv =>
                  subst hd_eq
                  rfl
              refine hsig _ (DFunLike.ext _ _ fun z ↦ ?_) _ _ ?_
              · rcases z with ⟨x, hx⟩
                have hxv : x ≠ v := hx
                change (if h : x = v then c.val else C' ⟨x, h⟩) = C' ⟨x, hx⟩
                simp only [hxv, ↓reduceDIte]
              · change (if h : v = v then c.val else C' ⟨v, h⟩) = c.val
                simp only [↓reduceDIte] }
        have hcompl : ∀ C' : T'.Coloring (Fin (k + 1)),
            Fintype.card {c : Fin (k + 1) // c ≠ C' u'} = k := fun C' ↦ by
          have heq_card : Fintype.card {c : Fin (k + 1) // c ≠ C' u'} =
              (Finset.univ.erase (C' u')).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun c ↦ ⟨c.val, Finset.mem_erase.mpr ⟨c.property, Finset.mem_univ _⟩⟩
                invFun := fun c ↦ ⟨c.val, (Finset.mem_erase.mp c.property).1⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          rw [heq_card, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          rfl
        have hcard_col : Fintype.card (T.Coloring (Fin (k + 1))) =
            Fintype.card (T'.Coloring (Fin (k + 1))) * k := by
          rw [Fintype.card_congr fibEquiv, Fintype.card_sigma]
          simp only [hcompl, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        have heval_T' := eval_chromaticPolynomial_natCast T' (k + 1)
        rw [ih, show n + 1 - 1 = n from rfl] at heval_T'
        rw [hcard_col, Nat.cast_mul, ← heval_T', show n + 2 - 1 = n + 1 from rfl]
        simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_right, pow_succ]
        ring

/-- **Tree chromatic polynomial closed form**: for every finite tree `T` (`T.IsTree`),
`T.chromaticPolynomial = X * (X - 1) ^ (Fintype.card V - 1)`. -/
theorem _root_.PaperLib.Combinatorics.ChromaticPolynomial.chromaticPolynomial_eq {V : Type*}
  [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    (PaperLib.Combinatorics.chromaticPolynomial T) = X * (X - 1) ^ (Fintype.card V - 1) :=
  tree_chromaticPolynomial_aux (Fintype.card V) hT rfl

/-- **Bijective coloring deletion–contraction**: for any adjacent pair `huv : G.Adj u v` and any
color type `α`, proper `α`-colorings of `G - {u, v}` decompose into proper `α`-colorings of `G`
(where `u` and `v` receive distinct colors) and proper `α`-colorings of `G / {u, v}` (where `u`
and `v` receive the same color). -/
noncomputable def Adj.deleteEdgesColoringEquivSum {V α : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).Coloring α ≃
      G.Coloring α ⊕ (G.contractEdge s(u, v)).Coloring α := by
  classical
  let π := contractProj s(u, v)
  refine
    { toFun := fun C ↦
        if hne : C u ≠ C v then
          .inl (Coloring.mk C fun {x y} hxy ↦ by
            by_cases hp : s(x, y) = s(u, v)
            · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [hne, hne.symm]
            · exact C.valid (deleteEdges_adj.mpr ⟨hxy, hp⟩))
        else
          have heq : C u = C v := not_ne_iff.mp hne
          .inr (Coloring.mk
            (Quotient.lift C fun a b hab ↦ by
              rcases hab with rfl | hpair
              · rfl
              · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                exacts [heq, heq.symm])
            fun {c₁ c₂} hadj ↦ by
              obtain ⟨hcne, x, y, hxy, rfl, rfl⟩ := contractEdge_adj_iff.mp hadj
              have hp : s(x, y) ≠ s(u, v) := fun h ↦ hcne (contractProj_eq_iff.mpr (.inr h))
              exact C.valid (deleteEdges_adj.mpr ⟨hxy, hp⟩))
      invFun := Sum.elim
        (fun C ↦ Coloring.mk C fun hxy ↦ C.valid (deleteEdges_adj.mp hxy).1)
        (fun C ↦ Coloring.mk (fun x ↦ C (π x)) fun {x y} hxy ↦ by
          obtain ⟨hxyG, hp_ne⟩ := deleteEdges_adj.mp hxy
          have hcne : π x ≠ π y := fun hp ↦ hp_ne ((contractProj_eq_iff.mp hp).resolve_left hxyG.ne)
          exact C.valid (contractEdge_adj_iff.mpr ⟨hcne, x, y, hxyG, rfl, rfl⟩))
      left_inv := fun C ↦ by
        dsimp only
        split_ifs with hne <;> exact DFunLike.ext _ _ fun _ ↦ rfl
      right_inv := by
        rintro (C | C)
        · have hne : C u ≠ C v := C.valid huv
          dsimp only [Sum.elim_inl]
          split_ifs with h
          · exact congrArg Sum.inl (DFunLike.ext _ _ fun _ ↦ rfl)
          · exact False.elim (h hne)
        · have heq : C (π u) = C (π v) := congrArg C (contractProj_eq_iff.mpr (.inr rfl))
          dsimp only [Sum.elim_inr]
          split_ifs with h
          · exact False.elim (h heq)
          · refine congrArg Sum.inr (DFunLike.ext _ _ fun c ↦ ?_)
            obtain ⟨x, rfl⟩ := Quotient.exists_rep c
            rfl }

/-- **Deletion–contraction for `chromaticPolynomial`**: for any adjacent pair `huv : G.Adj u v` in
a simple graph on a finite vertex type,
`P_G = P_{G - {u, v}} - P_{G / {u, v}}`. -/
theorem Adj.chromaticPolynomial_eq_deleteEdges_sub_contractEdge {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (PaperLib.Combinatorics.chromaticPolynomial G) =
      (PaperLib.Combinatorics.chromaticPolynomial (G.deleteEdges {s(u, v)})) -
        (PaperLib.Combinatorics.chromaticPolynomial (G.contractEdge s(u, v))) := by
  rw [eq_sub_iff_add_eq]
  refine eq_chromaticPolynomial_of_eval_natCast_natCard fun k ↦ ?_
  rw [eval_add, eval_chromaticPolynomial_natCast_eq_natCard,
    eval_chromaticPolynomial_natCast_eq_natCard, ← Nat.cast_add,
    Nat.card_congr (huv.deleteEdgesColoringEquivSum (α := Fin k)), Nat.card_sum]

/-- Edge-set version of `SimpleGraph.Adj.chromaticPolynomial_eq_deleteEdges_sub_contractEdge` for
any `e ∈ G.edgeSet`. -/
theorem chromaticPolynomial_eq_deleteEdges_sub_contractEdge_of_mem_edgeSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (PaperLib.Combinatorics.chromaticPolynomial G) =
      (PaperLib.Combinatorics.chromaticPolynomial (G.deleteEdges {e})) -
        (PaperLib.Combinatorics.chromaticPolynomial (G.contractEdge e)) := by
  induction e with | mk u v =>
    exact (G.mem_edgeSet.mp he).chromaticPolynomial_eq_deleteEdges_sub_contractEdge

/-- **Edge-addition recurrence for `chromaticPolynomial`**: for distinct non-adjacent vertices
`u ≠ v` (`¬ H.Adj u v`) in a simple graph `H` on a finite vertex type,
`P_{H + {u, v}} = P_H - P_{H / {u, v}}`. -/
theorem chromaticPolynomial_sup_fromEdgeSet_singleton {V : Type*} [Finite V]
    {H : SimpleGraph V} {u v : V} (hne : u ≠ v) (hnot : ¬ H.Adj u v) :
    (PaperLib.Combinatorics.chromaticPolynomial (H ⊔ fromEdgeSet {s(u, v)})) =
      (PaperLib.Combinatorics.chromaticPolynomial H) - (PaperLib.Combinatorics.chromaticPolynomial
        (H.contractEdge s(u, v))) := by
  have huv : (H ⊔ fromEdgeSet {s(u, v)}).Adj u v :=
    .inr ((fromEdgeSet_adj _).mpr ⟨Set.mem_singleton _, hne⟩)
  rw [(SimpleGraph.Adj.chromaticPolynomial_eq_deleteEdges_sub_contractEdge huv),
    deleteEdges_singleton_sup_fromEdgeSet_singleton hnot,
    contractEdge_sup_fromEdgeSet_singleton]

end ChromaticPolynomial

section StanleyTheorem

private lemma stanley_theorem_aux (m : ℕ) :
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V), G.edgeSet.ncard ≤ m →
      (G.acyclicOrientationCount : ℤ) =
        (-1 : ℤ) ^ Nat.card V * (PaperLib.Combinatorics.chromaticPolynomial G).eval (-1) := by
  induction m with
  | zero =>
    intro V _ G hm
    have hzero : G.edgeSet.ncard = 0 := Nat.eq_zero_of_le_zero hm
    have hempty : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite G.edgeSet)).mp hzero
    have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      exact fun huv ↦ Set.eq_empty_iff_forall_notMem.mp hempty s(u, v) (G.mem_edgeSet.mpr huv)
    subst hbot
    rw [acyclicOrientationCount_bot, chromaticPolynomial_bot_natCard, eval_pow, eval_X, ← mul_pow]
    norm_num
  | succ m ih =>
    intro V _ G hm
    rcases G.edgeSet.eq_empty_or_nonempty with hempty | ⟨e, he⟩
    · have hzero : G.edgeSet.ncard = 0 := by simp [hempty]
      exact ih G (by omega)
    · induction e with | mk u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      have hdel_card : (G.deleteEdges {s(u, v)}).edgeSet.ncard ≤ m := by
        rw [edgeSet_deleteEdges]
        have hdiff := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr he) (Set.toFinite G.edgeSet)
        rw [Set.ncard_singleton] at hdiff
        omega
      have hcon_card : (G.contractEdge s(u, v)).edgeSet.ncard ≤ m := by
        have := huv.ncard_edgeSet_contractEdge_add_one_le; omega
      have hv_card : Nat.card (Quotient (edgeSetoid s(u, v))) + 1 = Nat.card V :=
        huv.natCard_quotient_edgeSetoid_add_one
      rw [huv.acyclicOrientationCount_eq_deleteEdges_add_contractEdge, Nat.cast_add,
        ih (G.deleteEdges {s(u, v)}) hdel_card, ih (G.contractEdge s(u, v)) hcon_card,
        (SimpleGraph.Adj.chromaticPolynomial_eq_deleteEdges_sub_contractEdge huv), eval_sub, ←
          hv_card, pow_succ]
      ring

/-- **Stanley's Theorem (1973, `Nat.card` version)**: for any simple graph `G` on a finite vertex
type `V`, `(G.acyclicOrientationCount : ℤ) = (-1) ^ Nat.card V * G.chromaticPolynomial.eval (-1)`.
-/
theorem acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one_natCard {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    (G.acyclicOrientationCount : ℤ) =
      (-1 : ℤ) ^ Nat.card V * (PaperLib.Combinatorics.chromaticPolynomial G).eval (-1) :=
  stanley_theorem_aux G.edgeSet.ncard G le_rfl

/-- **Stanley's Theorem (1973)**: for any simple graph `G` on a `[Fintype V]` vertex type,
`(G.acyclicOrientationCount : ℤ) = (-1) ^ Fintype.card V * G.chromaticPolynomial.eval (-1)`. -/
theorem acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (G.acyclicOrientationCount : ℤ) =
      (-1 : ℤ) ^ Fintype.card V * (PaperLib.Combinatorics.chromaticPolynomial G).eval (-1) := by
  simpa using G.acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one_natCard

/-- Equivalent evaluation form of **Stanley's Theorem (1973)**:
`G.chromaticPolynomial.eval (-1) = (-1) ^ Fintype.card V * G.acyclicOrientationCount`. -/
theorem eval_chromaticPolynomial_neg_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).eval (-1) =
      (-1 : ℤ) ^ Fintype.card V * (G.acyclicOrientationCount : ℤ) := by
  rw [G.acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one, ← mul_assoc, ← mul_pow]
  norm_num

/-- On `[Finite V]`, the complete graph `⊤` has `(Nat.card V).factorial` acyclic orientations. -/
@[simp, grind =] theorem acyclicOrientationCount_top_natCard {V : Type*} [Finite V] :
    (⊤ : SimpleGraph V).acyclicOrientationCount = (Nat.card V).factorial := by
  apply Nat.cast_injective (R := ℤ)
  rw [acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one_natCard,
    chromaticPolynomial_top_natCard]
  have hp := ascPochhammer_eval_neg_eq_descPochhammer ℤ (-1 : ℤ) (Nat.card V)
  rw [neg_neg, ascPochhammer_eval_one] at hp
  exact hp.symm

/-- On `[Fintype V]`, the complete graph `⊤` has `(Fintype.card V).factorial` acyclic orientations.
-/
@[grind =] theorem acyclicOrientationCount_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).acyclicOrientationCount = (Fintype.card V).factorial := by
  rw [← Nat.card_eq_fintype_card, ← acyclicOrientationCount_top_natCard]

end StanleyTheorem

section Benchmarks

/-- Concrete benchmark on `⊤ : SimpleGraph (Fin 3)` ($K_3$):
$P_{K_3}(X) = X(X - 1)(X - 2)$. -/
theorem chromaticPolynomial_top_fin_three :
    (PaperLib.Combinatorics.chromaticPolynomial (⊤ : SimpleGraph (Fin 3))) = X * (X - 1) * (X - 2)
      := by
  rw [PaperLib.Combinatorics.chromaticPolynomial_top, Fintype.card_fin, descPochhammer_succ_right,
    descPochhammer_succ_right, descPochhammer_one]
  norm_num

/-- Concrete benchmark on `⊤ : SimpleGraph (Fin 3)` ($K_3$):
$a(K_3) = 6$. -/
theorem acyclicOrientationCount_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).acyclicOrientationCount = 6 := by
  rw [acyclicOrientationCount_top, Fintype.card_fin]
  rfl

/-- Concrete benchmark on the `3`-vertex path tree `pathGraph 3` ($P_3$):
$P_{P_3}(X) = X(X - 1)^2$. -/
theorem chromaticPolynomial_pathGraph_three :
    (PaperLib.Combinatorics.chromaticPolynomial (pathGraph 3)) = X * (X - 1) ^ 2 := by
  rw [(PaperLib.Combinatorics.ChromaticPolynomial.chromaticPolynomial_eq
    (isTree_pathGraph_add_one 2)), Fintype.card_fin]

/-- Concrete benchmark on the `3`-vertex path tree `pathGraph 3` ($P_3$):
$a(P_3) = 4$. -/
theorem acyclicOrientationCount_pathGraph_three :
    (pathGraph 3).acyclicOrientationCount = 4 := by
  apply Nat.cast_injective (R := ℤ)
  rw [acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one,
    chromaticPolynomial_pathGraph_three, Fintype.card_fin]
  norm_num

end Benchmarks

end SimpleGraph
