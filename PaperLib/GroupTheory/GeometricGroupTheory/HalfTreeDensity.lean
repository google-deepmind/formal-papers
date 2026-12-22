module

public import PaperLib.GroupTheory.GeometricGroupTheory.InvolutionCayleyTree
public import PaperLib.GroupTheory.GeometricGroupTheory.UnfoldingTree
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Half-Tree Density Dichotomy for Cocompact Trees, Base Case, and Sharpness Witnesses

This module proves the half-tree density dichotomy for cocompact trees together with its half-tree
nesting corollaries, the regular involution Cayley tree base case, and hypothesis-sharpness
counterexamples, under standard Lean axioms:

1. **Half-tree density dichotomy (`SimpleGraph.cocompactTree_isGeometricallyDense_or_focalCycle`)**:
   any nonempty, locally finite, leafless, cocompact simple tree `T` that is not isomorphic as an
   unrooted simple graph to any focal unfolding cycle tree `focalCycleTree hN k` (`N ≥ 1`,
   `∀ i, 1 ≤ k i`) has geometrically dense automorphism group (`T.IsGeometricallyDense`), yielding
   proper half-tree embeddings (`SimpleGraph.exists_aut_image_halfTree_ssubset_of_not_focalCycle`)
   and adjacent-endpoint capture
   (`SimpleGraph.exists_aut_adj_image_mem_halfTree_of_not_focalCycle`).
2. **Regular Cayley tree base case (`SimpleGraph.involutionCayleyTree`)**: `involutionCayleyTree α`
   is leafless whenever `2 ≤ Fintype.card α` (`SimpleGraph.isLeafless_involutionCayleyTree`),
   cocompact (`SimpleGraph.isCocompact_involutionCayleyTree`), and geometrically dense via
   generator permutations and left translations
   (`SimpleGraph.isGeometricallyDense_involutionCayleyTree`), instantiated on
   `*_{i : Fin 3} (ℤ/2ℤ)` (`SimpleGraph.involutionCayleyTree_fin_three_witness`).
3. **Hypothesis-sharpness counterexamples**: `SimpleGraph.pathGraph_three_sharpness` shows that
   `pathGraph 3` is a cocompact tree that fails leaflessness and geometric density, and
   `SimpleGraph.threeRayTree_sharpness` shows that the $3$-ray spider tree
   `SimpleGraph.threeRayTree` on `SimpleGraph.ThreeRayVertex` is a leafless tree that fails
   cocompactness and geometric density.

## Main declarations

* `SimpleGraph.cocompactTree_isGeometricallyDense_or_focalCycle`
* `SimpleGraph.exists_aut_image_halfTree_ssubset_of_not_focalCycle`
* `SimpleGraph.exists_aut_adj_image_mem_halfTree_of_not_focalCycle`
* `SimpleGraph.isLeafless_involutionCayleyTree`
* `SimpleGraph.isCocompact_involutionCayleyTree`
* `SimpleGraph.isGeometricallyDense_involutionCayleyTree`
* `SimpleGraph.involutionCayleyTree_fin_three_witness`
* `SimpleGraph.pathGraph_three_sharpness`
* `SimpleGraph.ThreeRayVertex`, `SimpleGraph.threeRayTree`,
  `SimpleGraph.threeRayTree_adj_none_left`, `SimpleGraph.threeRayTree_adj_none_right`,
  `SimpleGraph.threeRayTree_adj_some`, `SimpleGraph.instLocallyFiniteThreeRayTree`,
  `SimpleGraph.threeRayTree_sharpness`

## Source notes

None.

## References

* Roman Gorazd, *Cocompact unfolding trees*, arXiv:2507.07503 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

universe u

namespace SimpleGraph

/-! ### 1. Half-Tree Density Dichotomy for Cocompact Trees -/

section HalfTreeDensityDichotomy

private abbrev OrientedEdge {V : Type u} (T : SimpleGraph V) : Type u :=
  { p : V × V // T.Adj p.1 p.2 }

private instance instMulActionAutOrientedEdge {V : Type u} (T : SimpleGraph V) :
    MulAction (T ≃g T) (OrientedEdge T) where
  smul g e := ⟨(g e.val.1, g e.val.2), g.map_adj_iff.mpr e.property⟩
  one_smul e := by ext <;> rfl
  mul_smul g₁ g₂ e := by ext <;> rfl

private abbrev EdgeOrbit {V : Type u} (T : SimpleGraph V) : Type u :=
  MulAction.orbitRel.Quotient (T ≃g T) (OrientedEdge T)

private def mkEdgeOrbit {V : Type u} {T : SimpleGraph V} {u v : V} (h : T.Adj u v) :
    EdgeOrbit T :=
  ⟦⟨(u, v), h⟩⟧

private lemma exists_aut_of_mkEdgeOrbit_eq {V : Type u} {T : SimpleGraph V}
    {u₁ v₁ u₂ v₂ : V} {h₁ : T.Adj u₁ v₁} {h₂ : T.Adj u₂ v₂}
    (heq : mkEdgeOrbit h₁ = mkEdgeOrbit h₂) :
    ∃ g : T ≃g T, g u₂ = u₁ ∧ g v₂ = v₁ := by
  obtain ⟨g, hg⟩ := Quotient.exact heq
  exact ⟨g, congrArg (fun e : OrientedEdge T ↦ e.val.1) hg,
    congrArg (fun e : OrientedEdge T ↦ e.val.2) hg⟩

private lemma mkEdgeOrbit_aut {V : Type u} {T : SimpleGraph V} (g : T ≃g T)
    {u v : V} (h : T.Adj u v) :
    mkEdgeOrbit (g.map_adj_iff.mpr h) = mkEdgeOrbit h :=
  Quotient.sound ⟨g, rfl⟩

private lemma nonempty_edgeOrbit {V : Type u} [Nonempty V] (T : SimpleGraph V)
    [T.LocallyFinite] (hLeafless : T.IsLeafless) : Nonempty (EdgeOrbit T) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hpos : 0 < (T.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le Nat.zero_lt_two ((isLeafless_iff T).mp hLeafless u)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  rw [mem_neighborFinset] at hv
  exact ⟨mkEdgeOrbit hv⟩

private lemma finite_edgeOrbit {V : Type u} (T : SimpleGraph V) [T.LocallyFinite]
    (hCocompact : T.IsCocompact) : Finite (EdgeOrbit T) := by
  have : Finite (MulAction.orbitRel.Quotient (T ≃g T) V) := (isCocompact_iff T).mp hCocompact
  let φ : (Σ o : MulAction.orbitRel.Quotient (T ≃g T) V, T.neighborSet o.out) → EdgeOrbit T :=
    fun ⟨o, ⟨w, hw⟩⟩ ↦ mkEdgeOrbit hw
  refine Finite.of_surjective φ fun q ↦ Quotient.inductionOn q fun ⟨⟨u, v⟩, huv⟩ ↦ ?_
  let o : MulAction.orbitRel.Quotient (T ≃g T) V := ⟦u⟧
  obtain ⟨g, hgu⟩ := Quotient.exact (Quotient.out_eq o)
  change g u = o.out at hgu
  exact ⟨⟨o, ⟨g v, hgu ▸ g.map_adj_iff.mpr huv⟩⟩,
    Quotient.sound ⟨g, Subtype.ext (Prod.ext hgu rfl)⟩⟩

private def revEdge {V : Type u} {T : SimpleGraph V} (e : OrientedEdge T) : OrientedEdge T :=
  ⟨(e.val.2, e.val.1), e.property.symm⟩

private def revOrbit {V : Type u} {T : SimpleGraph V} : EdgeOrbit T → EdgeOrbit T :=
  Quotient.map' revEdge fun _ _ ⟨g, hg⟩ ↦ ⟨g, by rw [← hg]; rfl⟩

private lemma revOrbit_mk {V : Type u} {T : SimpleGraph V} {u v : V} (h : T.Adj u v) :
    revOrbit (mkEdgeOrbit h) = mkEdgeOrbit h.symm := rfl

@[simp]
private lemma revOrbit_revOrbit {V : Type u} {T : SimpleGraph V} (α : EdgeOrbit T) :
    revOrbit (revOrbit α) = α :=
  Quotient.inductionOn α fun _ ↦ rfl

private def EdgeStep {V : Type u} (T : SimpleGraph V) (α β : EdgeOrbit T) : Prop :=
  ∃ (u v w : V) (huv : T.Adj u v) (hvw : T.Adj v w),
    w ≠ u ∧ mkEdgeOrbit huv = α ∧ mkEdgeOrbit hvw = β

private abbrev EdgeReach {V : Type u} (T : SimpleGraph V) : EdgeOrbit T → EdgeOrbit T → Prop :=
  Relation.ReflTransGen (EdgeStep T)

private lemma edgeStep_lift {V : Type u} {T : SimpleGraph V} {u v : V} (huv : T.Adj u v)
    {β : EdgeOrbit T} (hstep : EdgeStep T (mkEdgeOrbit huv) β) :
    ∃ (w : V) (hvw : T.Adj v w), w ≠ u ∧ mkEdgeOrbit hvw = β := by
  obtain ⟨u', v', w', huv', hvw', hw'u', h1, rfl⟩ := hstep
  obtain ⟨g, rfl, rfl⟩ := exists_aut_of_mkEdgeOrbit_eq h1.symm
  exact ⟨g w', g.map_adj_iff.mpr hvw', fun h ↦ hw'u' (g.injective h), mkEdgeOrbit_aut g hvw'⟩

private lemma edgeStep_rev {V : Type u} {T : SimpleGraph V} {α β : EdgeOrbit T}
    (h : EdgeStep T α β) : EdgeStep T (revOrbit β) (revOrbit α) := by
  obtain ⟨u, v, w, huv, hvw, hwu, rfl, rfl⟩ := h
  exact ⟨w, v, u, hvw.symm, huv.symm, hwu.symm, rfl, rfl⟩

private lemma edgeReach_rev {V : Type u} {T : SimpleGraph V} {α β : EdgeOrbit T}
    (h : EdgeReach T α β) : EdgeReach T (revOrbit β) (revOrbit α) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (edgeStep_rev hbc) ih

private lemma exists_edgeStep {V : Type u} {T : SimpleGraph V} [T.LocallyFinite]
    (hLeafless : T.IsLeafless) (α : EdgeOrbit T) : ∃ β : EdgeOrbit T, EdgeStep T α β := by
  refine Quotient.inductionOn α fun ⟨⟨u, v⟩, huv⟩ ↦ ?_
  have hcard : 1 < (T.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le Nat.one_lt_two ((isLeafless_iff T).mp hLeafless v)
  obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne hcard u
  rw [mem_neighborFinset] at hw
  exact ⟨mkEdgeOrbit hw, u, v, w, huv, hw, hwu, rfl, rfl⟩

private lemma exists_aut_halfTree_subset_of_edgeReach {V : Type u} {T : SimpleGraph V}
    (hTree : T.IsTree) {α β : EdgeOrbit T} (hreach : EdgeReach T α β) :
    ∀ {u₂ v₂ u₁ v₁ : V} (h₂ : T.Adj u₂ v₂) (h₁ : T.Adj u₁ v₁),
      mkEdgeOrbit h₂ = α → mkEdgeOrbit h₁ = β →
      ∃ g : T ≃g T, g '' orientedHalfTree T u₁ v₁ ⊆ orientedHalfTree T u₂ v₂ := by
  induction hreach with
  | refl =>
    intro u₂ v₂ u₁ v₁ h₂ h₁ hα hβ
    obtain ⟨g, hgu, hgv⟩ := exists_aut_of_mkEdgeOrbit_eq (hα.trans hβ.symm)
    exact ⟨g, by rw [g.image_orientedHalfTree, hgu, hgv]⟩
  | @tail b c _ hbc ih =>
    intro u₂ v₂ u₁ v₁ h₂ h₁ hα hβ
    obtain ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩ := Quotient.exists_rep b
    obtain ⟨g₁, hg₁⟩ := ih h₂ hxy hα rfl
    obtain ⟨z, hyz, hzx, hmk_yz⟩ := edgeStep_lift hxy hbc
    obtain ⟨g₂, hg₂u, hg₂v⟩ := exists_aut_of_mkEdgeOrbit_eq (hmk_yz.trans hβ.symm)
    refine ⟨g₂.trans g₁, ?_⟩
    have hcomp : ⇑(g₂.trans g₁) = ⇑g₁ ∘ ⇑g₂ := rfl
    rw [hcomp, Set.image_comp, g₂.image_orientedHalfTree, hg₂u, hg₂v]
    exact (Set.image_mono (orientedHalfTree_mono_step hTree hxy hyz hzx)).trans hg₁

private lemma isGeometricallyDense_of_forall_edgeReach {V : Type u} {T : SimpleGraph V}
    (hTree : T.IsTree) (hall : ∀ α β : EdgeOrbit T, EdgeReach T α β) :
    T.IsGeometricallyDense := by
  rw [isGeometricallyDense_iff]
  exact fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ exists_aut_halfTree_subset_of_edgeReach hTree
    (hall (mkEdgeOrbit h₂) (mkEdgeOrbit h₁)) h₂ h₁ rfl rfl

private lemma edgeReach_of_isPath {V : Type u} {T : SimpleGraph V} :
    ∀ {u₀ v₀ x y : V} (h₀ : T.Adj u₀ v₀) (hxy : T.Adj x y) (p : T.Walk v₀ x),
      p.IsPath → u₀ ∉ p.support → y ∉ p.support → y ≠ u₀ →
      EdgeReach T (mkEdgeOrbit h₀) (mkEdgeOrbit hxy)
  | u₀, _, _, y, h₀, hxy, .nil, _, _, _, hyu₀ =>
    Relation.ReflTransGen.single ⟨u₀, _, y, h₀, hxy, hyu₀, rfl, rfl⟩
  | u₀, v₀, _, y, h₀, hxy, .cons h₁ q, hp, hu₀, hy, _ => by
    rw [Walk.support_cons, List.mem_cons, not_or] at hu₀ hy
    obtain ⟨hq, hv₀_notMem⟩ := (Walk.cons_isPath_iff h₁ q).mp hp
    have hv₁u₀ : _ ≠ u₀ := fun h ↦ hu₀.2 (h ▸ q.start_mem_support)
    exact Relation.ReflTransGen.head ⟨u₀, v₀, _, h₀, h₁, hv₁u₀, rfl, rfl⟩
      (edgeReach_of_isPath h₁ hxy q hq hv₀_notMem hy.2 hy.1)

private lemma end_notMem_support_takeUntil {V : Type u} [DecidableEq V] {T : SimpleGraph V}
    {v₀ x y : V} (p : T.Walk v₀ x) (hp : p.IsPath) (hy : y ∈ p.support) (hyx : y ≠ x) :
    x ∉ (p.takeUntil y hy).support := by
  have hnodup : ((p.takeUntil y hy).append (p.dropUntil y hy)).support.Nodup := by
    rw [p.take_spec hy]; exact hp.support_nodup
  rw [Walk.support_append] at hnodup
  have hdisj := (List.nodup_append.mp hnodup).2.2
  generalize p.dropUntil y hy = r at hdisj
  cases r with
  | nil => exact absurd rfl hyx
  | @cons _ w _ _ r' =>
    rw [Walk.support_cons, List.tail_cons] at hdisj
    exact fun hx_q ↦ hdisj x hx_q x r'.end_mem_support rfl

private lemma edgeReach_or_rev_of_mem_halfTree {V : Type u} {T : SimpleGraph V}
    (hTree : T.IsTree) {u₀ v₀ x y : V} (h₀ : T.Adj u₀ v₀) (hxy : T.Adj x y)
    (hx : x ∈ orientedHalfTree T u₀ v₀) (hy : y ∈ orientedHalfTree T u₀ v₀) :
    EdgeReach T (mkEdgeOrbit h₀) (mkEdgeOrbit hxy) ∨
      EdgeReach T (mkEdgeOrbit h₀) (revOrbit (mkEdgeOrbit hxy)) := by
  classical
  have hu₀_not : u₀ ∉ orientedHalfTree T u₀ v₀ := fst_notMem_orientedHalfTree hTree h₀
  have hxu₀ : x ≠ u₀ := fun h ↦ hu₀_not (h ▸ hx)
  have hyu₀ : y ≠ u₀ := fun h ↦ hu₀_not (h ▸ hy)
  obtain ⟨p₀, hp₀⟩ := ((mem_orientedHalfTree_iff T u₀ v₀ x).mp hx).exists_isPath
  let p : T.Walk v₀ x := p₀.mapLe (deleteEdges_le _)
  have hp_sup : p.support = p₀.support := by simp [p]
  have hp : p.IsPath := Walk.IsPath.mk' (hp_sup ▸ hp₀.support_nodup)
  have hu₀_p : u₀ ∉ p.support := by
    rw [hp_sup]; exact fun hu₀_mem ↦ hu₀_not ⟨p₀.takeUntil u₀ hu₀_mem⟩
  by_cases hy_mem : y ∈ p.support
  · right; rw [revOrbit_mk]
    exact edgeReach_of_isPath h₀ hxy.symm (p.takeUntil y hy_mem) (hp.takeUntil hy_mem)
      (fun h ↦ hu₀_p (p.support_takeUntil_subset_support hy_mem h))
      (end_notMem_support_takeUntil p hp hy_mem hxy.ne.symm) hxu₀
  · exact Or.inl (edgeReach_of_isPath h₀ hxy p hp hu₀_p hy_mem hyu₀)

private lemma edgeReach_four_way {V : Type u} {T : SimpleGraph V} (hTree : T.IsTree)
    (α₀ γ : EdgeOrbit T) :
    EdgeReach T α₀ γ ∨ EdgeReach T α₀ (revOrbit γ) ∨
      EdgeReach T (revOrbit α₀) γ ∨ EdgeReach T (revOrbit α₀) (revOrbit γ) := by
  refine Quotient.inductionOn₂ α₀ γ fun ⟨⟨u₀, v₀⟩, h₀⟩ ⟨⟨x, y⟩, hxy⟩ ↦ ?_
  by_cases hedge : s(x, y) = s(u₀, v₀)
  · rcases Sym2.eq_iff.mp hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl Relation.ReflTransGen.refl
    · exact Or.inr (Or.inl Relation.ReflTransGen.refl)
  · have hadj_del : (T.deleteEdges {s(u₀, v₀)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, hedge⟩
    have hunion : x ∈ orientedHalfTree T u₀ v₀ ∪ orientedHalfTree T v₀ u₀ := by
      rw [orientedHalfTree_union_symm hTree h₀]; trivial
    rcases hunion with hx | hx
    · have hy : y ∈ orientedHalfTree T u₀ v₀ := hx.trans hadj_del.reachable
      rcases edgeReach_or_rev_of_mem_halfTree hTree h₀ hxy hx hy with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hadj_del' : (T.deleteEdges {s(v₀, u₀)}).Adj x y := by rwa [Sym2.eq_swap]
      have hy : y ∈ orientedHalfTree T v₀ u₀ := hx.trans hadj_del'.reachable
      rcases edgeReach_or_rev_of_mem_halfTree hTree h₀.symm hxy hx hy with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

private def sinkSet {V : Type u} (T : SimpleGraph V) (α₀ : EdgeOrbit T) : Set (EdgeOrbit T) :=
  { β | EdgeReach T α₀ β }

private def cbarSet {V : Type u} (T : SimpleGraph V) (α₀ : EdgeOrbit T) : Set (EdgeOrbit T) :=
  { α | revOrbit α ∈ sinkSet T α₀ }

private lemma exists_sink_scc {V : Type u} [Nonempty V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) (hLeafless : T.IsLeafless) (hCocompact : T.IsCocompact)
    (hNotDense : ¬ T.IsGeometricallyDense) :
    ∃ α₀ : EdgeOrbit T,
      (∀ ⦃β γ : EdgeOrbit T⦄, β ∈ sinkSet T α₀ → γ ∈ sinkSet T α₀ → EdgeReach T β γ) ∧
      Disjoint (sinkSet T α₀) (cbarSet T α₀) := by
  classical
  have : Nonempty (EdgeOrbit T) := nonempty_edgeOrbit T hLeafless
  have : Finite (EdgeOrbit T) := finite_edgeOrbit T hCocompact
  let _ : Fintype (EdgeOrbit T) := Fintype.ofFinite (EdgeOrbit T)
  let reachFinset (α : EdgeOrbit T) : Finset (EdgeOrbit T) :=
    Finset.univ.filter (EdgeReach T α ·)
  obtain ⟨α₀, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun α ↦ (reachFinset α).card) Finset.univ_nonempty
  have hscc : ∀ ⦃β γ : EdgeOrbit T⦄, β ∈ sinkSet T α₀ → γ ∈ sinkSet T α₀ → EdgeReach T β γ := by
    intro β γ hβ hγ
    have hsub : reachFinset β ⊆ reachFinset α₀ := fun δ hδ ↦ by
      rw [Finset.mem_filter] at hδ ⊢; exact ⟨Finset.mem_univ _, hβ.trans hδ.2⟩
    have heq : reachFinset β = reachFinset α₀ :=
      Finset.eq_of_subset_of_card_le hsub (hmin β (Finset.mem_univ β))
    have hγ_mem : γ ∈ reachFinset β := by
      rw [heq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hγ⟩
    exact (Finset.mem_filter.mp hγ_mem).2
  refine ⟨α₀, hscc, Set.disjoint_left.mpr fun δ hδ_c hδ_cbar ↦ hNotDense ?_⟩
  apply isGeometricallyDense_of_forall_edgeReach hTree
  have hall_c : ∀ γ : EdgeOrbit T, γ ∈ sinkSet T α₀ := fun γ ↦ by
    have hor : γ ∈ sinkSet T α₀ ∨ revOrbit γ ∈ sinkSet T α₀ := by
      rcases edgeReach_four_way hTree δ γ with h | h | h | h
      · exact Or.inl (hδ_c.trans h)
      · exact Or.inr (hδ_c.trans h)
      · exact Or.inl (hδ_cbar.trans h)
      · exact Or.inr (hδ_cbar.trans h)
    rcases hor with hγ | hγ_rev
    · exact hγ
    · have h1 : EdgeReach T δ γ := by
        simpa only [revOrbit_revOrbit] using edgeReach_rev (hscc hγ_rev hδ_cbar)
      exact hδ_c.trans h1
  exact fun α β ↦ hscc (hall_c α) (hall_c β)

private lemma cbarSet_backwards_closed {V : Type u} {T : SimpleGraph V} {α₀ γ δ : EdgeOrbit T}
    (hstep : EdgeStep T γ δ) (hδ : δ ∈ cbarSet T α₀) : γ ∈ cbarSet T α₀ :=
  hδ.trans (Relation.ReflTransGen.single (edgeStep_rev hstep))

private lemma cbarSet_reach_backwards_closed {V : Type u} {T : SimpleGraph V}
    {α₀ γ δ : EdgeOrbit T} (hreach : EdgeReach T γ δ) (hδ : δ ∈ cbarSet T α₀) :
    γ ∈ cbarSet T α₀ :=
  hδ.trans (edgeReach_rev hreach)

private lemma cbarSet_scc {V : Type u} {T : SimpleGraph V} {α₀ : EdgeOrbit T}
    (hscc : ∀ ⦃β γ : EdgeOrbit T⦄, β ∈ sinkSet T α₀ → γ ∈ sinkSet T α₀ → EdgeReach T β γ)
    {γ δ : EdgeOrbit T} (hγ : γ ∈ cbarSet T α₀) (hδ : δ ∈ cbarSet T α₀) :
    EdgeReach T γ δ := by
  simpa only [revOrbit_revOrbit] using edgeReach_rev (hscc hδ hγ)

private lemma cbarSet_exists_step {V : Type u} {T : SimpleGraph V} [T.LocallyFinite]
    (hLeafless : T.IsLeafless) {α₀ : EdgeOrbit T}
    (hscc : ∀ ⦃β γ : EdgeOrbit T⦄, β ∈ sinkSet T α₀ → γ ∈ sinkSet T α₀ → EdgeReach T β γ)
    {δ : EdgeOrbit T} (hδ : δ ∈ cbarSet T α₀) :
    ∃ δ' ∈ cbarSet T α₀, EdgeStep T δ δ' := by
  obtain ⟨β, hstep_rev⟩ := exists_edgeStep hLeafless (revOrbit δ)
  have hrev_β_cbar : revOrbit β ∈ cbarSet T α₀ := by
    change revOrbit (revOrbit β) ∈ sinkSet T α₀
    rw [revOrbit_revOrbit]
    exact hδ.trans (Relation.ReflTransGen.single hstep_rev)
  have hstep_in : EdgeStep T (revOrbit β) δ := by
    simpa only [revOrbit_revOrbit] using edgeStep_rev hstep_rev
  rcases (cbarSet_scc hscc hδ hrev_β_cbar).cases_head with h_eq | ⟨δ', hstep', hreach'⟩
  · exact ⟨δ, hδ, h_eq ▸ hstep_in⟩
  · exact ⟨δ', cbarSet_reach_backwards_closed hreach' hrev_β_cbar, hstep'⟩

private def ECbar {V : Type u} (T : SimpleGraph V) (α₀ : EdgeOrbit T) (x y : V) : Prop :=
  ∃ h : T.Adj x y, mkEdgeOrbit h ∈ cbarSet T α₀

private lemma ecbar_unique {V : Type u} {T : SimpleGraph V} {α₀ : EdgeOrbit T}
    (hdisj : Disjoint (sinkSet T α₀) (cbarSet T α₀))
    {x y₁ y₂ : V} (hy₁ : ECbar T α₀ x y₁) (hy₂ : ECbar T α₀ x y₂) : y₁ = y₂ := by
  by_contra hne
  obtain ⟨h₁, hmem₁⟩ := hy₁; obtain ⟨h₂, hmem₂⟩ := hy₂
  exact Set.disjoint_left.mp hdisj
    (hmem₁.trans (Relation.ReflTransGen.single ⟨y₁, x, y₂, h₁.symm, h₂, Ne.symm hne, rfl, rfl⟩))
    hmem₂

private lemma ecbar_step_adj {V : Type u} {T : SimpleGraph V} [T.LocallyFinite]
    (hLeafless : T.IsLeafless) {α₀ : EdgeOrbit T}
    (hscc : ∀ ⦃β γ : EdgeOrbit T⦄, β ∈ sinkSet T α₀ → γ ∈ sinkSet T α₀ → EdgeReach T β γ)
    {u z w : V} (huz : ECbar T α₀ u z) (huw : T.Adj u w) :
    ∃ w' : V, ECbar T α₀ w w' := by
  obtain ⟨hadj_uz, hmem_uz⟩ := huz
  by_cases hwz : w = z
  · subst hwz
    obtain ⟨δ', hδ'_mem, hstep⟩ := cbarSet_exists_step hLeafless hscc hmem_uz
    obtain ⟨w', hww', -, rfl⟩ := edgeStep_lift hadj_uz hstep
    exact ⟨w', hww', hδ'_mem⟩
  · exact ⟨u, huw.symm, cbarSet_backwards_closed
      ⟨w, u, z, huw.symm, hadj_uz, Ne.symm hwz, rfl, rfl⟩ hmem_uz⟩

private lemma existsUnique_ecbar {V : Type u} {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) (hLeafless : T.IsLeafless) {α₀ : EdgeOrbit T}
    (hscc : ∀ ⦃β γ : EdgeOrbit T⦄, β ∈ sinkSet T α₀ → γ ∈ sinkSet T α₀ → EdgeReach T β γ)
    (hdisj : Disjoint (sinkSet T α₀) (cbarSet T α₀)) (x : V) :
    ∃! y : V, ECbar T α₀ x y := by
  have hrev_mem : revOrbit α₀ ∈ cbarSet T α₀ := by
    change revOrbit (revOrbit α₀) ∈ sinkSet T α₀
    rw [revOrbit_revOrbit]; exact Relation.ReflTransGen.refl
  obtain ⟨⟨⟨u₀, z₀⟩, h₀⟩, hrep⟩ := Quotient.exists_rep (revOrbit α₀)
  rw [← hrep] at hrev_mem
  obtain ⟨p⟩ := hTree.connected u₀ x
  have hwalk : ∀ {a b : V}, T.Walk a b → (∃ z, ECbar T α₀ a z) → ∃ z, ECbar T α₀ b z := by
    intro a b w hstart; induction w with
    | nil => exact hstart
    | cons hadj _ ih => obtain ⟨z, hz⟩ := hstart; exact ih (ecbar_step_adj hLeafless hscc hz hadj)
  obtain ⟨y, hy⟩ := hwalk p ⟨z₀, h₀, hrev_mem⟩
  exact ⟨y, hy, fun y' hy' ↦ ecbar_unique hdisj hy' hy⟩

/-! #### Spine Convergence and Unfolding Bijection from a Focal Map -/

section FocalMapIso

open Quiver (FocalCycleVertex FocalCycleQuiver FocalCycleHom)

private def optionSubtypeNeEquiv {α : Type*} [DecidableEq α] (a₀ : α) :
    Option { a : α // a ≠ a₀ } ≃ α where
  toFun | none => a₀ | some x => x.val
  invFun a := if h : a = a₀ then none else some ⟨a, h⟩
  left_inv | none => by simp | some ⟨a, ha⟩ => by simp [ha]
  right_inv a := by by_cases h : a = a₀ <;> simp [h]

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    Fintype.card { a : α // a ≠ a₀ } = Fintype.card α - 1 := by
  have h := Fintype.card_congr (optionSubtypeNeEquiv a₀)
  rw [Fintype.card_option] at h; omega

private def iteTargetEquiv {P : Prop} [Decidable P] (hP : P) (α : Type) :
    (if P then α else Empty) ≃ α :=
  Equiv.cast (by simp [hP])

private def elimIteEmpty {P : Prop} [Decidable P] {α : Type} {β : Sort*} (hP : ¬ P)
    (a : if P then α else Empty) : β :=
  Empty.elim (Equiv.cast (by simp [hP]) a)

private lemma fin_zero_sub_one_eq {N : ℕ} (hN : 1 ≤ N) [NeZero N] :
    (0 : Fin N) - 1 = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
  ext
  rcases eq_or_lt_of_le hN with hN1 | hN2
  · have : N = 1 := hN1.symm; subst this; simp
  · change ((N - (1 % N)) + 0) % N = N - 1
    rw [Nat.mod_eq_of_lt hN2, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

private lemma fin_eq_add_one_of_sub_one_eq {N : ℕ} [NeZero N] {a b : Fin N}
    (h : a - 1 = b) : a = b + 1 := by
  rw [← h, sub_add_cancel]

private def IsSpine {V : Type u} (f : V → V) (x₀ x : V) : Prop :=
  ∃ m : ℕ, f^[m] x₀ = x

private def FocalPathInv {V : Type u} (f : V → V) {N : ℕ} (idx : V → Fin N) (x₀ : V) :
    FocalCycleVertex N → ℕ → V → Prop
  | .root, len, x => len = 0 ∧ x = x₀
  | .outer i, len, x => 1 ≤ len ∧ x = f^[len] x₀ ∧ idx x = i
  | .inner i, _, x => ¬ IsSpine f x₀ x ∧ idx x = i

private lemma path_cons_of_ne_root {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ}
    {v : FocalCycleQuiver hN k}
    (p : Quiver.Path (FocalCycleQuiver.root (hN := hN) (k := k)) v)
    (hne : v ≠ FocalCycleQuiver.root) :
    ∃ (b : FocalCycleQuiver hN k) (q : Quiver.Path FocalCycleQuiver.root b)
      (a : b ⟶ v), p = q.cons a := by
  cases p with
  | nil => exact absurd rfl hne
  | cons q a => exact ⟨_, q, a, rfl⟩

variable {V : Type u} {T : SimpleGraph V} {f : V → V}

private lemma iterate_f_succ_mem_halfTree (hTree : T.IsTree)
    (hf_adj : ∀ x, T.Adj x (f x)) (hf_ne : ∀ x, f (f x) ≠ x) :
    ∀ (n : ℕ) (x : V), f^[n + 1] x ∈ orientedHalfTree T x (f x)
  | 0, x => self_mem_orientedHalfTree T x (f x)
  | n + 1, x => by
    rw [Function.iterate_succ_apply]
    exact orientedHalfTree_mono_step hTree (hf_adj x) (hf_adj (f x)) (hf_ne x)
      (iterate_f_succ_mem_halfTree hTree hf_adj hf_ne n (f x))

private lemma iterate_f_succ_ne_self (hTree : T.IsTree)
    (hf_adj : ∀ x, T.Adj x (f x)) (hf_ne : ∀ x, f (f x) ≠ x)
    (x : V) (n : ℕ) : f^[n + 1] x ≠ x := by
  intro h
  have hmem := iterate_f_succ_mem_halfTree hTree hf_adj hf_ne n x
  rw [h] at hmem
  exact fst_notMem_orientedHalfTree hTree (hf_adj x) hmem

private lemma iterate_f_injective (hTree : T.IsTree)
    (hf_adj : ∀ x, T.Adj x (f x)) (hf_ne : ∀ x, f (f x) ≠ x) (x : V) :
    Function.Injective (fun m : ℕ ↦ f^[m] x) := by
  intro a b hab; dsimp only at hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso; have hb : b = (b - a - 1 + 1) + a := by omega
    rw [hb, Function.iterate_add_apply] at hab
    exact iterate_f_succ_ne_self hTree hf_adj hf_ne (f^[a] x) (b - a - 1) hab.symm
  · rfl
  · exfalso; have ha : a = (a - b - 1 + 1) + b := by omega
    rw [ha, Function.iterate_add_apply] at hab
    exact iterate_f_succ_ne_self hTree hf_adj hf_ne (f^[b] x) (a - b - 1) hab

private lemma exists_iterate_mem_spine (hTree : T.IsTree)
    (hadj_iff : ∀ x y, T.Adj x y ↔ y = f x ∨ x = f y) (x₀ x : V) :
    ∃ r : ℕ, IsSpine f x₀ (f^[r] x) := by
  obtain ⟨p⟩ := hTree.connected x₀ x
  have hwalk : ∀ {a b : V}, T.Walk a b →
      (∃ r : ℕ, IsSpine f x₀ (f^[r] a)) → ∃ r : ℕ, IsSpine f x₀ (f^[r] b) := by
    intro a b w hstart; induction w with
    | nil => exact hstart
    | @cons u v _ huv _ ih =>
      apply ih; obtain ⟨r, m, hrm⟩ := hstart
      rcases (hadj_iff u v).mp huv with rfl | rfl
      · cases r with
        | zero =>
          refine ⟨0, m + 1, ?_⟩
          rw [Function.iterate_zero_apply] at hrm ⊢; rw [Function.iterate_succ_apply', hrm]
        | succ r₀ => exact ⟨r₀, m, by rwa [Function.iterate_succ_apply] at hrm⟩
      · exact ⟨r + 1, m, by rwa [Function.iterate_succ_apply]⟩
  exact hwalk p ⟨0, 0, rfl⟩

private lemma focalTarget_eq_of_pathInv (hTree : T.IsTree)
    (hf_adj : ∀ x, T.Adj x (f x)) (hf_ne : ∀ x, f (f x) ≠ x)
    {N : ℕ} {idx : V → Fin N} {x₀ x : V}
    {v₁ v₂ : FocalCycleVertex N} {l₁ l₂ : ℕ}
    (h₁ : FocalPathInv f idx x₀ v₁ l₁ x) (h₂ : FocalPathInv f idx x₀ v₂ l₂ x) :
    v₁ = v₂ := by
  have hinj := iterate_f_injective hTree hf_adj hf_ne x₀
  cases v₁ <;> cases v₂
  · rfl
  · exact absurd ⟨0, h₁.2.symm⟩ h₂.1
  · exfalso; have hl : l₂ = 0 := hinj (h₂.2.1.symm.trans h₁.2); have := h₂.1; omega
  · exact absurd ⟨0, h₂.2.symm⟩ h₁.1
  · exact congrArg FocalCycleVertex.inner (h₁.2.symm.trans h₂.2)
  · exact absurd ⟨l₂, h₂.2.1.symm⟩ h₁.1
  · exfalso; have hl : l₁ = 0 := hinj (h₁.2.1.symm.trans h₂.2); have := h₁.1; omega
  · exact absurd ⟨l₁, h₁.2.1.symm⟩ h₂.1
  · exact congrArg FocalCycleVertex.outer (h₁.2.2.symm.trans h₂.2.2)

private lemma iterate_spine_eq_of_not_inner {N : ℕ} {idx : V → Fin N} {x₀ x : V}
    {b : FocalCycleVertex N} {len : ℕ}
    (h : FocalPathInv f idx x₀ b len x) (hnot : ∀ i, b ≠ .inner i) : x = f^[len] x₀ := by
  cases b with
  | root => rw [h.1, h.2, Function.iterate_zero_apply]
  | outer _ => exact h.2.1
  | inner i => exact absurd rfl (hnot i)

private lemma not_isSpine_of_f_eq_x₀ (hTree : T.IsTree)
    (hf_adj : ∀ x, T.Adj x (f x)) (hf_ne : ∀ x, f (f x) ≠ x)
    {x₀ z : V} (hfz : f z = x₀) : ¬ IsSpine f x₀ z := by
  rintro ⟨m, rfl⟩; rw [← Function.iterate_succ_apply' f m x₀] at hfz
  exact iterate_f_succ_ne_self hTree hf_adj hf_ne x₀ m hfz

private lemma not_isSpine_of_f_eq_succ_ne (hTree : T.IsTree)
    (hf_adj : ∀ x, T.Adj x (f x)) (hf_ne : ∀ x, f (f x) ≠ x)
    {x₀ z : V} {m : ℕ} (hfz : f z = f^[m + 1] x₀) (hzne : z ≠ f^[m] x₀) :
    ¬ IsSpine f x₀ z := by
  rintro ⟨r, rfl⟩; rw [← Function.iterate_succ_apply' f r x₀] at hfz
  exact hzne (congrArg (fun t ↦ f^[t] x₀)
    (Nat.succ.inj (iterate_f_injective hTree hf_adj hf_ne x₀ hfz)))

private lemma not_isSpine_of_not_isSpine_f {x₀ x z : V}
    (hx : ¬ IsSpine f x₀ x) (hfz : f z = x) : ¬ IsSpine f x₀ z := by
  rintro ⟨r, rfl⟩; exact hx ⟨r + 1, by rw [Function.iterate_succ_apply', hfz]⟩

section FocalUnfolding

variable [T.LocallyFinite] {N : ℕ} [NeZero N] {idx : V → Fin N} {k : Fin N → ℕ} {x₀ : V}

private noncomputable def predEquiv (hf_adj : ∀ x, T.Adj x (f x)) (hf_ne : ∀ x, f (f x) ≠ x)
    (hadj_iff : ∀ x y, T.Adj x y ↔ y = f x ∨ x = f y)
    (hdeg : ∀ x, T.degree x = k (idx x) + 1) (x : V) :
    Fin (k (idx x)) ≃ { z : V // f z = x } := by
  classical
  let w₀ : T.neighborSet x := ⟨f x, hf_adj x⟩
  let e₁ : Fin (k (idx x)) ≃ { w : T.neighborSet x // w ≠ w₀ } :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, card_subtype_ne w₀, card_neighborSet_eq_degree, hdeg x,
        Nat.add_sub_cancel])
  refine e₁.trans
    { toFun := fun ⟨⟨z, hz_adj⟩, hne⟩ ↦
        ⟨z, (((hadj_iff x z).mp hz_adj).resolve_left fun h ↦ hne (Subtype.ext h)).symm⟩
      invFun := fun ⟨z, hfz⟩ ↦
        ⟨⟨z, (hadj_iff x z).mpr (Or.inr hfz.symm)⟩, fun h ↦ by
          have hzx : z = f x := congrArg Subtype.val h
          exact hf_ne x (by rw [← hzx, hfz])⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private noncomputable def spinePredEquiv (hf_adj : ∀ x, T.Adj x (f x)) (hf_ne : ∀ x, f (f x) ≠ x)
    (hadj_iff : ∀ x y, T.Adj x y ↔ y = f x ∨ x = f y)
    (hdeg : ∀ x, T.degree x = k (idx x) + 1) (x₀ : V) (m : ℕ) :
    Fin (k (idx (f^[m + 1] x₀)) - 1) ≃
      { z : V // f z = f^[m + 1] x₀ ∧ z ≠ f^[m] x₀ } := by
  classical
  let e := predEquiv hf_adj hf_ne hadj_iff hdeg (f^[m + 1] x₀)
  let i₀ : Fin (k (idx (f^[m + 1] x₀))) :=
    e.symm ⟨f^[m] x₀, (Function.iterate_succ_apply' f m x₀).symm⟩
  let e₁ : Fin (k (idx (f^[m + 1] x₀)) - 1) ≃
      { j : Fin (k (idx (f^[m + 1] x₀))) // j ≠ i₀ } :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_subtype_ne i₀, Fintype.card_fin])
  refine e₁.trans
    { toFun := fun ⟨j, hj⟩ ↦ ⟨(e j).val, (e j).property, fun h ↦ hj (by
        apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext h)⟩
      invFun := fun ⟨z, hfz, hzne⟩ ↦
        ⟨e.symm ⟨z, hfz⟩, fun h ↦ hzne (congrArg Subtype.val (e.symm.injective h))⟩
      left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.symm_apply_apply j)
      right_inv := fun ⟨z, hfz, _⟩ ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hfz⟩)) }

variable (hTree : T.IsTree) (hf_adj : ∀ x, T.Adj x (f x)) (hf_ne : ∀ x, f (f x) ≠ x)
variable (hadj_iff : ∀ x y, T.Adj x y ↔ y = f x ∨ x = f y) (hN : 1 ≤ N)
variable (hidx_x₀ : idx x₀ = Fin.ofNat N 0) (hidx_f : ∀ x, idx (f x) = idx x - 1)
variable (hdeg : ∀ x, T.degree x = k (idx x) + 1)

private noncomputable def focalStepVal :
    ∀ (b c : FocalCycleVertex N) (len : ℕ) (x : V),
      FocalPathInv f idx x₀ b len x → FocalCycleHom hN k b c →
      { y : V // FocalPathInv f idx x₀ c (len + 1) y }
  | .root, .inner j, _, _, _, a => by
    by_cases hj : j = Fin.ofNat N 1
    · let z := predEquiv hf_adj hf_ne hadj_iff hdeg x₀
        (finCongr (congrArg k hidx_x₀.symm) (iteTargetEquiv hj _ a))
      refine ⟨z.val, not_isSpine_of_f_eq_x₀ hTree hf_adj hf_ne z.property, ?_⟩
      have hidx_z : idx z.val = idx x₀ + 1 :=
        fin_eq_add_one_of_sub_one_eq ((hidx_f z.val).symm.trans (congrArg idx z.property))
      change idx z.val = j
      rw [hidx_z, hidx_x₀, hj]
      change (0 : Fin N) + 1 = 1
      rw [zero_add]
    · exact elimIteEmpty hj a
  | .root, .outer j, len, _, hx, a => by
    by_cases hj : j = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    · exact ⟨f x₀, Nat.succ_le_succ (Nat.zero_le _),
        by rw [hx.1, Function.iterate_one],
        by rw [hidx_f x₀, hidx_x₀, hj]; exact fin_zero_sub_one_eq hN⟩
    · exact elimIteEmpty hj a
  | .outer i, .outer j, _, x, hx, a => by
    by_cases hj : j = i - 1
    · exact ⟨f x, Nat.succ_le_succ (Nat.zero_le _),
        by rw [hx.2.1, Function.iterate_succ_apply'], by rw [hidx_f x, hx.2.2, hj]⟩
    · exact elimIteEmpty hj a
  | .outer i, .inner j, len, x, hx, a => by
    by_cases hj : j = i + 1
    · let m := len - 1
      have hlen : m + 1 = len := Nat.sub_add_cancel hx.1
      have hki : k i - 1 = k (idx (f^[m + 1] x₀)) - 1 := by rw [hlen, ← hx.2.1, hx.2.2]
      let z := spinePredEquiv hf_adj hf_ne hadj_iff hdeg x₀ m
        (finCongr hki (iteTargetEquiv hj _ a))
      refine ⟨z.val, not_isSpine_of_f_eq_succ_ne hTree hf_adj hf_ne z.property.1 z.property.2, ?_⟩
      have hfz : f z.val = x := by rw [z.property.1, hlen, hx.2.1]
      have hidx_z : idx z.val = idx x + 1 :=
        fin_eq_add_one_of_sub_one_eq ((hidx_f z.val).symm.trans (congrArg idx hfz))
      rw [hidx_z, hx.2.2, hj]
    · exact elimIteEmpty hj a
  | .inner i, .inner j, _, x, hx, a => by
    by_cases hj : j = i + 1
    · let z := predEquiv hf_adj hf_ne hadj_iff hdeg x
        (finCongr (congrArg k hx.2.symm) (iteTargetEquiv hj _ a))
      refine ⟨z.val, not_isSpine_of_not_isSpine_f hx.1 z.property, ?_⟩
      have hidx_z : idx z.val = idx x + 1 :=
        fin_eq_add_one_of_sub_one_eq ((hidx_f z.val).symm.trans (congrArg idx z.property))
      rw [hidx_z, hx.2, hj]
    · exact elimIteEmpty hj a
  | .root, .root, _, _, _, a => Empty.elim a
  | .inner _, .root, _, _, _, a => Empty.elim a
  | .inner _, .outer _, _, _, _, a => Empty.elim a
  | .outer _, .root, _, _, _, a => Empty.elim a

private noncomputable def evalFocalPath :
    ∀ {v : FocalCycleQuiver hN k}
      (p : Quiver.Path (FocalCycleQuiver.root (hN := hN) (k := k)) v),
      { x : V // FocalPathInv f idx x₀ (FocalCycleQuiver.equivVertex hN k v) p.length x }
  | _, .nil => ⟨x₀, rfl, rfl⟩
  | _, @Quiver.Path.cons _ _ _ b c q a =>
    focalStepVal hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
      (FocalCycleQuiver.equivVertex hN k b) (FocalCycleQuiver.equivVertex hN k c) q.length
      (evalFocalPath q).val (evalFocalPath q).property a

private noncomputable def focalToV
    (u : Quiver.UnfoldingVertex (FocalCycleQuiver.root (hN := hN) (k := k))) : V :=
  (evalFocalPath hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg u.path).val

private lemma focalStepVal_outer_eq_f (b : FocalCycleVertex N) (j : Fin N) (len : ℕ) (x : V)
    (hx : FocalPathInv f idx x₀ b len x) (a : FocalCycleHom hN k b (.outer j)) :
    (focalStepVal hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
      b (.outer j) len x hx a).val = f x := by
  cases b with
  | root =>
    dsimp only [focalStepVal]
    split_ifs with hj; · exact congrArg f hx.2.symm
    exact elimIteEmpty hj a
  | outer i =>
    dsimp only [focalStepVal]
    split_ifs with hj; · rfl
    exact elimIteEmpty hj a
  | inner _ => exact Empty.elim a

private lemma focalStepVal_inner_f_eq (b : FocalCycleVertex N) (j : Fin N) (len : ℕ) (x : V)
    (hx : FocalPathInv f idx x₀ b len x) (a : FocalCycleHom hN k b (.inner j)) :
    f (focalStepVal hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
      b (.inner j) len x hx a).val = x := by
  cases b with
  | root =>
    dsimp only [focalStepVal]
    split_ifs with hj; · exact (predEquiv hf_adj hf_ne hadj_iff hdeg x₀ _).property.trans hx.2.symm
    exact elimIteEmpty hj a
  | outer i =>
    dsimp only [focalStepVal]
    split_ifs with hj
    · have hlen : len - 1 + 1 = len := Nat.sub_add_cancel hx.1
      exact (spinePredEquiv hf_adj hf_ne hadj_iff hdeg x₀ (len - 1) _).property.1.trans
        (by rw [hlen, hx.2.1])
    · exact elimIteEmpty hj a
  | inner i =>
    dsimp only [focalStepVal]
    split_ifs with hj; · exact (predEquiv hf_adj hf_ne hadj_iff hdeg x _).property
    exact elimIteEmpty hj a

private lemma focalStepVal_injective_arrow (b c : FocalCycleVertex N) (len : ℕ) (x : V)
    (hx : FocalPathInv f idx x₀ b len x) {a₁ a₂ : FocalCycleHom hN k b c}
    (heq : (focalStepVal hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
      b c len x hx a₁).val =
      (focalStepVal hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
      b c len x hx a₂).val) : a₁ = a₂ := by
  cases b <;> cases c
  · exact Empty.elim a₁
  · dsimp only [focalStepVal] at heq
    split_ifs at heq with hj
    · have hinj := (predEquiv hf_adj hf_ne hadj_iff hdeg x₀).injective (Subtype.ext heq)
      exact (iteTargetEquiv hj _).injective ((finCongr _).injective hinj)
    · exact elimIteEmpty hj a₁
  · rename_i j
    by_cases hj : j = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    · exact (iteTargetEquiv hj Unit).injective (Subsingleton.elim _ _)
    · exact elimIteEmpty hj a₁
  · exact Empty.elim a₁
  · dsimp only [focalStepVal] at heq
    split_ifs at heq with hj
    · have hinj := (predEquiv hf_adj hf_ne hadj_iff hdeg x).injective (Subtype.ext heq)
      exact (iteTargetEquiv hj _).injective ((finCongr _).injective hinj)
    · exact elimIteEmpty hj a₁
  · exact Empty.elim a₁
  · exact Empty.elim a₁
  · dsimp only [focalStepVal] at heq
    split_ifs at heq with hj
    · have hinj := (spinePredEquiv hf_adj hf_ne hadj_iff hdeg x₀ (len - 1)).injective
        (Subtype.ext heq)
      exact (iteTargetEquiv hj _).injective ((finCongr _).injective hinj)
    · exact elimIteEmpty hj a₁
  · rename_i i j
    by_cases hj : j = i - 1
    · exact (iteTargetEquiv hj Unit).injective (Subsingleton.elim _ _)
    · exact elimIteEmpty hj a₁

private lemma focalToV_injective :
    Function.Injective (focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg) := by
  let evalP {v : FocalCycleQuiver hN k}
      (p : Quiver.Path (FocalCycleQuiver.root (hN := hN) (k := k)) v) :=
    evalFocalPath hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg p
  have hinj_f := iterate_f_injective hTree hf_adj hf_ne x₀
  rintro ⟨v₁, p₁⟩; induction p₁ with
  | nil =>
    rintro ⟨v₂, p₂⟩ heq
    have hinv₂ := (evalP p₂).property
    change (evalP .nil).val = (evalP p₂).val at heq; rw [← heq] at hinv₂
    have hv : FocalCycleQuiver.root = v₂ := (FocalCycleQuiver.equivVertex hN k).injective
      (focalTarget_eq_of_pathInv hTree hf_adj hf_ne (evalP .nil).property hinv₂)
    subst hv; rw [Quiver.Path.eq_nil_of_length_zero p₂ (evalP p₂).property.1]
  | @cons b₁ v₁ q₁ a₁ ih =>
    rintro ⟨v₂, p₂⟩ heq
    have hinv₁ := (evalP (q₁.cons a₁)).property; have hinv₂ := (evalP p₂).property
    change (evalP (q₁.cons a₁)).val = (evalP p₂).val at heq; rw [← heq] at hinv₂
    have hv : v₁ = v₂ := (FocalCycleQuiver.equivVertex hN k).injective
      (focalTarget_eq_of_pathInv hTree hf_adj hf_ne hinv₁ hinv₂)
    subst hv
    cases p₂ with
    | nil => induction b₁ using FocalCycleQuiver.casesOn' <;> exact Empty.elim a₁
    | @cons b₂ v₁ q₂ a₂ =>
      have hq_val : focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg ⟨b₁, q₁⟩ =
          focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg ⟨b₂, q₂⟩ := by
        induction v₁ using FocalCycleQuiver.casesOn' with
        | root => induction b₁ using FocalCycleQuiver.casesOn' <;> exact Empty.elim a₁
        | outer j =>
          have hnot₁ : ∀ i, FocalCycleQuiver.equivVertex hN k b₁ ≠ .inner i := by
            induction b₁ using FocalCycleQuiver.casesOn' with
            | inner _ => exact fun _ _ ↦ Empty.elim a₁
            | _ => simp
          have hnot₂ : ∀ i, FocalCycleQuiver.equivVertex hN k b₂ ≠ .inner i := by
            induction b₂ using FocalCycleQuiver.casesOn' with
            | inner _ => exact fun _ _ ↦ Empty.elim a₂
            | _ => simp
          have hlen_eq :=
              hinj_f (hinv₁.2.1.symm.trans (heq.trans (evalP (q₂.cons a₂)).property.2.1))
          exact (iterate_spine_eq_of_not_inner (evalP q₁).property hnot₁).trans
            ((congrArg (f^[·] x₀) (Nat.succ.inj hlen_eq)).trans
              (iterate_spine_eq_of_not_inner (evalP q₂).property hnot₂).symm)
        | inner j =>
          have hf1 := focalStepVal_inner_f_eq hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
            (FocalCycleQuiver.equivVertex hN k b₁) j q₁.length _ (evalP q₁).property a₁
          have hf2 := focalStepVal_inner_f_eq hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
            (FocalCycleQuiver.equivVertex hN k b₂) j q₂.length _ (evalP q₂).property a₂
          exact hf1.symm.trans ((congrArg f heq).trans hf2)
      have hu_eq := ih hq_val
      have hb_eq : b₁ = b₂ := congrArg Quiver.UnfoldingVertex.target hu_eq; subst hb_eq
      have hq_eq : q₁ = q₂ := eq_of_heq (Quiver.UnfoldingVertex.ext_iff.mp hu_eq).2; subst hq_eq
      rw [focalStepVal_injective_arrow hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
        (FocalCycleQuiver.equivVertex hN k b₁) (FocalCycleQuiver.equivVertex hN k v₁)
        q₁.length _ (evalP q₁).property heq]

private lemma exists_focalCycleTree_adj_f
    (u : Quiver.UnfoldingVertex (FocalCycleQuiver.root (hN := hN) (k := k))) :
    ∃ u' : Quiver.UnfoldingVertex (FocalCycleQuiver.root (hN := hN) (k := k)),
      (focalCycleTree hN k).Adj u u' ∧
        focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg u' =
          f (focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg u) := by
  rcases u with ⟨b, q⟩
  induction b using FocalCycleQuiver.casesOn' with
  | root =>
    have hq0 := Quiver.Path.eq_nil_of_length_zero q
      (evalFocalPath hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg q).property.1
    subst hq0
    let j₀ : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    let a₀ : FocalCycleQuiver.root (hN := hN) (k := k) ⟶ FocalCycleQuiver.outer j₀ :=
      (iteTargetEquiv (rfl : j₀ = j₀) Unit).symm ()
    refine ⟨⟨FocalCycleQuiver.outer j₀, Quiver.Path.nil.cons a₀⟩, ?_,
      focalStepVal_outer_eq_f hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
        .root j₀ 0 x₀ ⟨rfl, rfl⟩ a₀⟩
    rw [focalCycleTree_def, Quiver.unfoldingUnderlyingGraph_adj]
    exact Or.inl ⟨ULift.up ⟨a₀, rfl⟩⟩
  | outer i =>
    let a₀ : FocalCycleQuiver.outer (hN := hN) (k := k) i ⟶ FocalCycleQuiver.outer (i - 1) :=
      (iteTargetEquiv (rfl : i - 1 = i - 1) Unit).symm ()
    refine ⟨⟨FocalCycleQuiver.outer (i - 1), q.cons a₀⟩, ?_,
      focalStepVal_outer_eq_f hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg (.outer i)
        (i - 1) q.length _
        (evalFocalPath hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg q).property a₀⟩
    rw [focalCycleTree_def, Quiver.unfoldingUnderlyingGraph_adj]
    exact Or.inl ⟨ULift.up ⟨a₀, rfl⟩⟩
  | inner i =>
    obtain ⟨b₀, q₀, a₀, rfl⟩ := path_cons_of_ne_root q fun h ↦ by cases h
    refine ⟨⟨b₀, q₀⟩, ?_, (focalStepVal_inner_f_eq hTree hf_adj hf_ne hadj_iff hN hidx_x₀
      hidx_f hdeg (FocalCycleQuiver.equivVertex hN k b₀) i q₀.length _
      (evalFocalPath hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg q₀).property a₀).symm⟩
    rw [focalCycleTree_def, Quiver.unfoldingUnderlyingGraph_adj]
    exact Or.inr ⟨ULift.up ⟨a₀, rfl⟩⟩

private lemma focalToV_surjective :
    Function.Surjective (focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg) := by
  have hsurj_spine : ∀ m : ℕ,
      ∃ u : Quiver.UnfoldingVertex (FocalCycleQuiver.root (hN := hN) (k := k)),
        focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg u = f^[m] x₀ := by
    intro m; induction m with
    | zero => exact ⟨⟨FocalCycleQuiver.root, .nil⟩, rfl⟩
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨u', -, hu'⟩ := exists_focalCycleTree_adj_f hTree hf_adj hf_ne hadj_iff
        hN hidx_x₀ hidx_f hdeg u
      exact ⟨u', by rw [hu', hu, Function.iterate_succ_apply']⟩
  have hsurj_step : ∀ {z : V}, ¬ IsSpine f x₀ z →
      (∃ u : Quiver.UnfoldingVertex (FocalCycleQuiver.root (hN := hN) (k := k)),
        focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg u = f z) →
      ∃ u' : Quiver.UnfoldingVertex (FocalCycleQuiver.root (hN := hN) (k := k)),
        focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg u' = z := by
    rintro z hz_not ⟨⟨b, q⟩, hu⟩
    induction b using FocalCycleQuiver.casesOn' with
    | root =>
      have hinv := (evalFocalPath hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg q).property
      dsimp only [FocalCycleQuiver.equivVertex_root, FocalPathInv] at hinv
      let idx_s : Fin (k (Fin.ofNat N 0)) :=
        (finCongr (congrArg k hidx_x₀.symm)).symm
          ((predEquiv hf_adj hf_ne hadj_iff hdeg x₀).symm ⟨z, hu.symm.trans hinv.2⟩)
      let a : FocalCycleQuiver.root (hN := hN) (k := k) ⟶
          FocalCycleQuiver.inner (Fin.ofNat N 1) :=
        (iteTargetEquiv (rfl : Fin.ofNat N 1 = Fin.ofNat N 1) _).symm idx_s
      refine ⟨⟨FocalCycleQuiver.inner (Fin.ofNat N 1), q.cons a⟩, ?_⟩
      change (focalStepVal hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
        .root (.inner (Fin.ofNat N 1)) q.length _ hinv a).val = z
      dsimp only [focalStepVal]; split_ifs with h_eq
      · change (predEquiv hf_adj hf_ne hadj_iff hdeg x₀ (finCongr (congrArg k hidx_x₀.symm)
          ((iteTargetEquiv (rfl : Fin.ofNat N 1 = Fin.ofNat N 1) _) a))).val = z
        dsimp only [a, idx_s]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · exact absurd rfl h_eq
    | outer i =>
      have hinv := (evalFocalPath hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg q).property
      dsimp only [FocalCycleQuiver.equivVertex_outer, FocalPathInv] at hinv
      let m := q.length - 1
      have hlen : m + 1 = q.length := Nat.sub_add_cancel hinv.1
      have hfz : f z = f^[m + 1] x₀ :=
        hu.symm.trans (hinv.2.1.trans (congrArg (f^[·] x₀) hlen.symm))
      have hzne : z ≠ f^[m] x₀ := fun h ↦ hz_not ⟨m, h.symm⟩
      have hki : k i - 1 = k (idx (f^[m + 1] x₀)) - 1 := by rw [hlen, ← hinv.2.1, hinv.2.2]
      let idx_s : Fin (k i - 1) := (finCongr hki).symm
        ((spinePredEquiv hf_adj hf_ne hadj_iff hdeg x₀ m).symm ⟨z, hfz, hzne⟩)
      let a : FocalCycleQuiver.outer (hN := hN) (k := k) i ⟶ FocalCycleQuiver.inner (i + 1) :=
        (iteTargetEquiv (rfl : i + 1 = i + 1) _).symm idx_s
      refine ⟨⟨FocalCycleQuiver.inner (i + 1), q.cons a⟩, ?_⟩
      change (focalStepVal hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
        (.outer i) (.inner (i + 1)) q.length _ hinv a).val = z
      dsimp only [focalStepVal]; split_ifs with h_eq
      · change (spinePredEquiv hf_adj hf_ne hadj_iff hdeg x₀ m
          (finCongr hki ((iteTargetEquiv (rfl : i + 1 = i + 1) _) a))).val = z
        dsimp only [a, idx_s]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · exact absurd rfl h_eq
    | inner i =>
      have hinv := (evalFocalPath hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg q).property
      let x := (evalFocalPath hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg q).val
      change ¬ IsSpine f x₀ x ∧ idx x = i at hinv
      let idx_s : Fin (k i) := (finCongr (congrArg k hinv.2.symm)).symm
        ((predEquiv hf_adj hf_ne hadj_iff hdeg x).symm ⟨z, hu.symm⟩)
      let a : FocalCycleQuiver.inner (hN := hN) (k := k) i ⟶ FocalCycleQuiver.inner (i + 1) :=
        (iteTargetEquiv (rfl : i + 1 = i + 1) _).symm idx_s
      refine ⟨⟨FocalCycleQuiver.inner (i + 1), q.cons a⟩, ?_⟩
      change (focalStepVal hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
        (.inner i) (.inner (i + 1)) q.length x hinv a).val = z
      dsimp only [focalStepVal]; split_ifs with h_eq
      · change (predEquiv hf_adj hf_ne hadj_iff hdeg x (finCongr (congrArg k hinv.2.symm)
          ((iteTargetEquiv (rfl : i + 1 = i + 1) _) a))).val = z
        dsimp only [a, idx_s]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · exact absurd rfl h_eq
  have hrec : ∀ (r : ℕ) (x : V), IsSpine f x₀ (f^[r] x) →
      ∃ u : Quiver.UnfoldingVertex (FocalCycleQuiver.root (hN := hN) (k := k)),
        focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg u = x := by
    intro r; induction r with
    | zero => rintro x ⟨m, rfl⟩; exact hsurj_spine m
    | succ r ih =>
      intro x hsp
      by_cases hx : IsSpine f x₀ x
      · obtain ⟨m, rfl⟩ := hx; exact hsurj_spine m
      · rw [Function.iterate_succ_apply] at hsp; exact hsurj_step hx (ih (f x) hsp)
  intro x
  obtain ⟨r, hr⟩ := exists_iterate_mem_spine hTree hadj_iff x₀ x
  exact hrec r x hr

private noncomputable def focalTreeIso : focalCycleTree hN k ≃g T := by
  have htoV_inj := focalToV_injective hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
  have htoV_surj := focalToV_surjective hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg
  have hstep_adj : ∀ {u u' : Quiver.UnfoldingVertex
      (FocalCycleQuiver.root (hN := hN) (k := k))} (e : u ⟶ u'),
      T.Adj (focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg u)
        (focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg u') := by
    rintro ⟨b, q⟩ ⟨c, p⟩ ⟨⟨a, heq_p⟩⟩
    dsimp only at a heq_p; subst heq_p; rw [hadj_iff]
    induction c using FocalCycleQuiver.casesOn' with
    | root => induction b using FocalCycleQuiver.casesOn' <;> exact Empty.elim a
    | outer j =>
      exact Or.inl (focalStepVal_outer_eq_f hTree hf_adj hf_ne hadj_iff hN
        hidx_x₀ hidx_f hdeg (FocalCycleQuiver.equivVertex hN k b) j q.length _
        (evalFocalPath hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg q).property a)
    | inner j =>
      exact Or.inr (focalStepVal_inner_f_eq hTree hf_adj hf_ne hadj_iff hN
        hidx_x₀ hidx_f hdeg (FocalCycleQuiver.equivVertex hN k b) j q.length _
        (evalFocalPath hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg q).property a).symm
  refine
    { toEquiv := Equiv.ofBijective _ ⟨htoV_inj, htoV_surj⟩
      map_rel_iff' := fun {u₁ u₂} ↦ ?_ }
  change T.Adj (focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg u₁)
    (focalToV hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg u₂) ↔
    (focalCycleTree hN k).Adj u₁ u₂
  constructor
  · intro hadj
    rcases (hadj_iff _ _).mp hadj with h21 | h12
    · obtain ⟨u', hu'_adj, hu'_eq⟩ := exists_focalCycleTree_adj_f hTree hf_adj hf_ne
        hadj_iff hN hidx_x₀ hidx_f hdeg u₁
      rwa [htoV_inj (h21.trans hu'_eq.symm)]
    · obtain ⟨u', hu'_adj, hu'_eq⟩ := exists_focalCycleTree_adj_f hTree hf_adj hf_ne
        hadj_iff hN hidx_x₀ hidx_f hdeg u₂
      rw [htoV_inj (h12.trans hu'_eq.symm)]; exact hu'_adj.symm
  · intro hadj
    rw [focalCycleTree_def, Quiver.unfoldingUnderlyingGraph_adj] at hadj
    cases hadj with
    | inl h => obtain ⟨e⟩ := h; exact hstep_adj e
    | inr h => obtain ⟨e⟩ := h; exact (hstep_adj e).symm

end FocalUnfolding

end FocalMapIso

/-! #### Cyclic Action on `Cbar` and Main Dichotomy Proof -/

private lemma iterate_mod_period {α : Type*} {g : α → α} {x : α} {N : ℕ}
    (hper : g^[N] x = x) (m : ℕ) : g^[m % N] x = g^[m] x := by
  have haux : ∀ q : ℕ, g^[m % N + N * q] x = g^[m % N] x := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      have hadd : m % N + N * (q + 1) = (m % N + N * q) + N := by ring
      rw [hadd, Function.iterate_add_apply, hper, ih]
  rw [← haux (m / N), Nat.mod_add_div m N]

private lemma exists_fin_cycle_equiv {α : Type*} [Fintype α] [Nonempty α]
    (g : α → α) (a₀ : α) (hreach : ∀ a b : α, ∃ m : ℕ, g^[m] a = b) :
    have : NeZero (Fintype.card α) := ⟨Nat.ne_of_gt Fintype.card_pos⟩
    ∃ cyc : Fin (Fintype.card α) ≃ α,
      cyc (Fin.ofNat (Fintype.card α) 0) = a₀ ∧
        ∀ i : Fin (Fintype.card α), g (cyc i) = cyc (i - 1) := by
  let N := Fintype.card α
  have hN : 1 ≤ N := Nat.succ_le_of_lt Fintype.card_pos
  have : NeZero N := ⟨by omega⟩
  have hsurj : Function.Surjective g := fun γ ↦ by
    obtain ⟨m, hm⟩ := hreach (g γ) γ
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at hm
    exact ⟨g^[m] γ, hm⟩
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, rfl⟩
  have hper : g^[N] a₀ = a₀ := by
    have hlt : Fintype.card α < Fintype.card (Fin (N + 1)) := by
      rw [Fintype.card_fin]; exact Nat.lt_succ_self N
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun t : Fin (N + 1) ↦ g^[t.val] a₀) hlt
    have hex_p : ∃ p : ℕ, 1 ≤ p ∧ p ≤ N ∧ g^[p] a₀ = a₀ := by
      rcases lt_trichotomy i.val j.val with hlt_ij | heq_ij | hgt_ij
      · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
        have hj_eq : j.val = i.val + (j.val - i.val) := by omega
        change g^[i.val] a₀ = g^[j.val] a₀ at heq
        rw [hj_eq, Function.iterate_add_apply] at heq
        exact (hbij.injective.iterate i.val heq).symm
      · exact absurd (Fin.ext heq_ij) hij
      · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
        have hi_eq : i.val = j.val + (i.val - j.val) := by omega
        change g^[i.val] a₀ = g^[j.val] a₀ at heq
        rw [hi_eq, Function.iterate_add_apply] at heq
        exact hbij.injective.iterate j.val heq
    obtain ⟨p, hp1, hpN, hperp⟩ := hex_p
    have hsurj_p : Function.Surjective (fun t : Fin p ↦ g^[t.val] a₀) := fun γ ↦ by
      obtain ⟨m, rfl⟩ := hreach a₀ γ
      exact ⟨⟨m % p, Nat.mod_lt m (by omega)⟩, iterate_mod_period hperp m⟩
    have hN_le_p : N ≤ p := by
      have hcard_le := Fintype.card_le_of_surjective _ hsurj_p
      rwa [Fintype.card_fin] at hcard_le
    rwa [← le_antisymm hpN hN_le_p]
  let cycFun (i : Fin N) : α := g^[(-i : Fin N).val] a₀
  have hcyc_surj : Function.Surjective cycFun := fun γ ↦ by
    obtain ⟨m, rfl⟩ := hreach a₀ γ
    let j : Fin N := Fin.ofNat N m
    refine ⟨-j, ?_⟩
    change g^[(-(-j)).val] a₀ = g^[m] a₀
    rw [neg_neg]; exact iterate_mod_period hper m
  refine ⟨Equiv.ofBijective cycFun
    ((Fintype.bijective_iff_surjective_and_card cycFun).mpr ⟨hcyc_surj, Fintype.card_fin N⟩),
    by change g^[(-(0 : Fin N)).val] a₀ = a₀; simp, fun i ↦ ?_⟩
  have hneg : -(i - 1) = -i + 1 := by abel
  have hval : (-i + 1 : Fin N).val = ((-i).val + 1) % N := by
    rcases eq_or_lt_of_le hN with hN1 | hN2
    · have h1 : (-i + 1 : Fin N).val < N := (-i + 1).isLt
      have h2 : ((-i).val + 1) % N < N := Nat.mod_lt _ (by omega)
      omega
    · change ((-i).val + 1 % N) % N = ((-i).val + 1) % N
      rw [Nat.mod_eq_of_lt hN2]
  change g (g^[(-i).val] a₀) = g^[(-(i - 1)).val] a₀
  rw [hneg, hval, iterate_mod_period hper ((-i).val + 1), Function.iterate_succ_apply']

/-- **Half-Tree Density Dichotomy for Cocompact Trees**: let `T` be a nonempty, locally finite,
leafless, cocompact simple tree. If `T` is not isomorphic as an unrooted simple graph to
`focalCycleTree hN k` for any `N ≥ 1` and `k : Fin N → ℕ` with `∀ i, 1 ≤ k i`, then `Aut(T)`
acts geometrically densely on half-trees. -/
theorem cocompactTree_isGeometricallyDense_or_focalCycle
    {V : Type u} [Nonempty V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) (hLeafless : T.IsLeafless) (hCocompact : T.IsCocompact)
    (hNotFocal : ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) →
      IsEmpty (T ≃g focalCycleTree hN k)) :
    T.IsGeometricallyDense := by
  classical
  by_contra hNotDense
  obtain ⟨α₀, hscc, hdisj⟩ := exists_sink_scc T hTree hLeafless hCocompact hNotDense
  have hex_f := fun x : V ↦ existsUnique_ecbar hTree hLeafless hscc hdisj x
  let f (x : V) : V := (hex_f x).choose
  have hf_ecbar : ∀ x : V, ECbar T α₀ x (f x) := fun x ↦ (hex_f x).choose_spec.1
  have hf_eq : ∀ {x y : V}, ECbar T α₀ x y → y = f x :=
    fun hy ↦ (hex_f _).choose_spec.2 _ hy
  have hf_adj : ∀ x : V, T.Adj x (f x) := fun x ↦ (hf_ecbar x).1
  have hf_mem : ∀ x : V, mkEdgeOrbit (hf_adj x) ∈ cbarSet T α₀ := fun x ↦ (hf_ecbar x).2
  have hf_ne : ∀ x : V, f (f x) ≠ x := by
    intro x hff
    have hmem2 : mkEdgeOrbit (hf_adj (f x)) ∈ cbarSet T α₀ := hf_mem (f x)
    have hrev_eq : mkEdgeOrbit (hf_adj (f x)) = revOrbit (mkEdgeOrbit (hf_adj x)) :=
      congrArg (fun e : OrientedEdge T ↦ (⟦e⟧ : EdgeOrbit T)) (Subtype.ext (Prod.ext rfl hff))
    rw [hrev_eq] at hmem2
    change revOrbit (revOrbit (mkEdgeOrbit (hf_adj x))) ∈ sinkSet T α₀ at hmem2
    rw [revOrbit_revOrbit] at hmem2
    exact Set.disjoint_left.mp hdisj hmem2 (hf_mem x)
  have hadj_iff : ∀ x y : V, T.Adj x y ↔ y = f x ∨ x = f y := by
    intro x y; constructor
    · intro hxy
      by_cases hy : y = f x
      · exact Or.inl hy
      · exact Or.inr (hf_eq ⟨hxy.symm, cbarSet_backwards_closed
          ⟨y, x, f x, hxy.symm, hf_adj x, Ne.symm hy, rfl, rfl⟩ (hf_mem x)⟩)
    · rintro (rfl | rfl)
      · exact hf_adj x
      · exact (hf_adj y).symm
  have : Finite (EdgeOrbit T) := finite_edgeOrbit T hCocompact
  let Cbar := { δ : EdgeOrbit T // δ ∈ cbarSet T α₀ }
  let _ : Fintype Cbar := Fintype.ofFinite Cbar
  have hstep_cbar_unique : ∀ (δ γ₁ γ₂ : Cbar),
      EdgeStep T δ.val γ₁.val → EdgeStep T δ.val γ₂.val → γ₁ = γ₂ := by
    rintro ⟨δ, hδ⟩ ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩ hs₁ hs₂
    dsimp only at hs₁ hs₂; apply Subtype.ext
    obtain ⟨⟨⟨u, v⟩, huv⟩, hrep⟩ := Quotient.exists_rep δ
    rw [← hrep] at hs₁ hs₂
    obtain ⟨w₁, hvw₁, -, rfl⟩ := edgeStep_lift huv hs₁
    obtain ⟨w₂, hvw₂, -, rfl⟩ := edgeStep_lift huv hs₂
    have hw : w₁ = w₂ := (hf_eq ⟨hvw₁, hγ₁⟩).trans (hf_eq ⟨hvw₂, hγ₂⟩).symm
    subst hw; rfl
  have hex_next : ∀ δ : Cbar, ∃ γ : Cbar, EdgeStep T δ.val γ.val := fun ⟨δ, hδ⟩ ↦
    let ⟨δ', hδ', hs⟩ := cbarSet_exists_step hLeafless hscc hδ; ⟨⟨δ', hδ'⟩, hs⟩
  let nextCbar (δ : Cbar) : Cbar := (hex_next δ).choose
  have hnext_eq : ∀ {δ γ : Cbar}, EdgeStep T δ.val γ.val → nextCbar δ = γ :=
    fun hs ↦ hstep_cbar_unique _ _ _ (hex_next _).choose_spec hs
  let orbCbar (x : V) : Cbar := ⟨mkEdgeOrbit (hf_adj x), hf_mem x⟩
  have horb_f : ∀ x : V, orbCbar (f x) = nextCbar (orbCbar x) := fun x ↦
    (hnext_eq ⟨x, f x, f (f x), hf_adj x, hf_adj (f x), hf_ne x, rfl, rfl⟩).symm
  have hiter_reach : ∀ δ γ : Cbar, ∃ m : ℕ, nextCbar^[m] δ = γ := fun δ γ ↦ by
    have haux : ∀ {a b : EdgeOrbit T}, EdgeReach T a b →
        ∀ (ha : a ∈ cbarSet T α₀) (hb : b ∈ cbarSet T α₀),
        ∃ m : ℕ, nextCbar^[m] ⟨a, ha⟩ = ⟨b, hb⟩ := by
      intro a b hr; induction hr with
      | refl => intro _ _; exact ⟨0, rfl⟩
      | @tail d e _ hde ih =>
        intro ha he
        obtain ⟨m, hm⟩ := ih ha (cbarSet_backwards_closed hde he)
        exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm]; exact hnext_eq hde⟩
    exact haux (cbarSet_scc hscc δ.property γ.property) δ.property γ.property
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have : Nonempty Cbar := ⟨orbCbar x₀⟩
  let N : ℕ := Fintype.card Cbar
  have hN : 1 ≤ N := Nat.succ_le_of_lt Fintype.card_pos
  have : NeZero N := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  obtain ⟨cyc, hcyc_zero, hcyc_next⟩ := exists_fin_cycle_equiv nextCbar (orbCbar x₀) hiter_reach
  let idx (x : V) : Fin N := cyc.symm (orbCbar x)
  have hidx_x₀ : idx x₀ = Fin.ofNat N 0 := by
    apply cyc.injective; rw [cyc.apply_symm_apply]; exact hcyc_zero.symm
  have hidx_f : ∀ x : V, idx (f x) = idx x - 1 := fun x ↦ by
    apply cyc.injective; rw [cyc.apply_symm_apply, horb_f x, ← hcyc_next (idx x)]
    exact congrArg nextCbar (cyc.apply_symm_apply (orbCbar x)).symm
  let k (i : Fin N) : ℕ := T.degree (cyc i).val.out.val.1 - 1
  have hk : ∀ i : Fin N, 1 ≤ k i := fun i ↦ by
    have := (isLeafless_iff T).mp hLeafless (cyc i).val.out.val.1; dsimp only [k]; omega
  have hdeg : ∀ x : V, T.degree x = k (idx x) + 1 := fun x ↦ by
    have hcyc_x : (cyc (idx x)).val = mkEdgeOrbit (hf_adj x) :=
      congrArg Subtype.val (cyc.apply_symm_apply (orbCbar x))
    have hout_eq : (⟦(cyc (idx x)).val.out⟧ : EdgeOrbit T) = mkEdgeOrbit (hf_adj x) :=
      (Quotient.out_eq (cyc (idx x)).val).trans hcyc_x
    dsimp only [k]; generalize (cyc (idx x)).val.out = e at hout_eq ⊢
    obtain ⟨g, hgx, -⟩ := exists_aut_of_mkEdgeOrbit_eq (h₁ := e.property) hout_eq
    have hdeg_eq : T.degree e.val.1 = T.degree x := by rw [← hgx, g.degree_eq x]
    have := (isLeafless_iff T).mp hLeafless x; rw [hdeg_eq]; omega
  exact (hNotFocal N hN k hk).false
    (focalTreeIso hTree hf_adj hf_ne hadj_iff hN hidx_x₀ hidx_f hdeg).symm

/-- For any locally finite, leafless, cocompact simple tree `T` not isomorphic to any focal
unfolding cycle tree `focalCycleTree hN k` (`N ≥ 1`, `∀ i, 1 ≤ k i`), every half-tree
`orientedHalfTree T u₁ v₁` can be mapped by an automorphism `g : T ≃g T` onto a proper subset of any
half-tree `orientedHalfTree T u₂ v₂`. -/
theorem exists_aut_image_halfTree_ssubset_of_not_focalCycle
    {V : Type u} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) (hLeafless : T.IsLeafless) (hCocompact : T.IsCocompact)
    (hNotFocal : ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) →
      IsEmpty (T ≃g focalCycleTree hN k))
    {u₁ v₁ u₂ v₂ : V} (h₁ : T.Adj u₁ v₁) (h₂ : T.Adj u₂ v₂) :
    ∃ g : T ≃g T, g '' orientedHalfTree T u₁ v₁ ⊂ orientedHalfTree T u₂ v₂ := by
  have : Nonempty V := ⟨u₁⟩
  exact (cocompactTree_isGeometricallyDense_or_focalCycle
    T hTree hLeafless hCocompact hNotFocal).exists_ssubset_of_isLeafless
    hTree hLeafless h₁ h₂

/-- For any locally finite, leafless, cocompact simple tree `T` not isomorphic to any focal
unfolding cycle tree `focalCycleTree hN k` (`N ≥ 1`, `∀ i, 1 ≤ k i`) and any two oriented edges
`T.Adj u₁ v₁` and `T.Adj u₂ v₂`, there exists an automorphism `g : T ≃g T` sending both `u₁`
and `v₁` into `orientedHalfTree T u₂ v₂`. -/
theorem exists_aut_adj_image_mem_halfTree_of_not_focalCycle
    {V : Type u} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) (hLeafless : T.IsLeafless) (hCocompact : T.IsCocompact)
    (hNotFocal : ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) →
      IsEmpty (T ≃g focalCycleTree hN k))
    {u₁ v₁ u₂ v₂ : V} (h₁ : T.Adj u₁ v₁) (h₂ : T.Adj u₂ v₂) :
    ∃ g : T ≃g T, g u₁ ∈ orientedHalfTree T u₂ v₂ ∧ g v₁ ∈ orientedHalfTree T u₂ v₂ := by
  obtain ⟨g, hg⟩ := exists_aut_image_halfTree_ssubset_of_not_focalCycle
    T hTree hLeafless hCocompact hNotFocal h₁ h₂
  rw [g.image_orientedHalfTree] at hg
  exact ⟨g, orientedHalfTree_ssubset_parent_of_tree hTree h₂ (g.map_adj_iff.mpr h₁) hg⟩

end HalfTreeDensityDichotomy

/-! ### 2. Regular Cayley Tree Base Case -/

section InvolutionCayleyBaseCase

/-- For any finite generator index type `α` of cardinality at least `2`, the Cayley tree
`involutionCayleyTree α` is leafless. -/
theorem isLeafless_involutionCayleyTree {α : Type*} [Fintype α] (hα : 2 ≤ Fintype.card α) :
    (involutionCayleyTree α).IsLeafless := by
  rw [isLeafless_iff]; intro u; rw [isRegularOfDegree_involutionCayleyTree u]; exact hα

/-- For any generator index type `α`, the Cayley tree `involutionCayleyTree α` is cocompact. -/
theorem isCocompact_involutionCayleyTree (α : Type*) :
    (involutionCayleyTree α).IsCocompact := by
  rw [isCocompact_iff]
  have hsub : Subsingleton
      (MulAction.orbitRel.Quotient (involutionCayleyTree α ≃g involutionCayleyTree α)
        (Group.InvolutionFreeProduct α)) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun u v ↦
      Quotient.sound ⟨involutionCayleyMulLeftIso (u * v⁻¹), by simp⟩⟩
  exact Finite.of_subsingleton

private def involutionFreeProductPerm {α : Type*} (σ : Equiv.Perm α) :
    Group.InvolutionFreeProduct α ≃* Group.InvolutionFreeProduct α :=
  MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift (M := fun _ : α ↦ Multiplicative (ZMod 2))
      fun k ↦ Monoid.CoprodI.of (M := fun _ : α ↦ Multiplicative (ZMod 2)) (i := σ k))
    (Monoid.CoprodI.lift (M := fun _ : α ↦ Multiplicative (ZMod 2))
      fun k ↦ Monoid.CoprodI.of (M := fun _ : α ↦ Multiplicative (ZMod 2)) (i := σ.symm k))
    (by ext k x; simp) (by ext k x; simp)

private lemma involutionFreeProductPerm_gen {α : Type*} (σ : Equiv.Perm α) (k : α) :
    involutionFreeProductPerm σ (Group.involutionGen k) = Group.involutionGen (σ k) := by
  rw [Group.involutionGen_def, Group.involutionGen_def]
  exact Monoid.CoprodI.lift_of (M := fun _ : α ↦ Multiplicative (ZMod 2))
    (fun j ↦ Monoid.CoprodI.of (M := fun _ : α ↦ Multiplicative (ZMod 2)) (i := σ j))
    (Multiplicative.ofAdd (1 : ZMod 2))

private def involutionCayleyPermIso {α : Type*} (σ : Equiv.Perm α) :
    involutionCayleyTree α ≃g involutionCayleyTree α where
  toEquiv := (involutionFreeProductPerm σ).toEquiv
  map_rel_iff' {u v} := by
    change (involutionCayleyTree α).Adj (involutionFreeProductPerm σ u)
      (involutionFreeProductPerm σ v) ↔ (involutionCayleyTree α).Adj u v
    simp only [involutionCayleyTree_adj]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨σ k, by rw [hk, map_mul, involutionFreeProductPerm_gen]⟩⟩
    rintro ⟨k, hk⟩
    refine ⟨σ.symm k, (involutionFreeProductPerm σ).injective ?_⟩
    rw [map_mul, involutionFreeProductPerm_gen, Equiv.apply_symm_apply, hk]

/-- For any generator index type `α`, the automorphism group of `involutionCayleyTree α` acts
geometrically densely on half-trees. -/
theorem isGeometricallyDense_involutionCayleyTree (α : Type*) :
    (involutionCayleyTree α).IsGeometricallyDense := by
  classical
  rw [isGeometricallyDense_iff]; intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨i, rfl⟩ := involutionCayleyTree_adj.mp h₁
  obtain ⟨j, rfl⟩ := involutionCayleyTree_adj.mp h₂
  let g : involutionCayleyTree α ≃g involutionCayleyTree α :=
    ((involutionCayleyMulLeftIso u₁⁻¹).trans
      (involutionCayleyPermIso (Equiv.swap i j))).trans (involutionCayleyMulLeftIso u₂)
  have hgu : g u₁ = u₂ := by simp [g, involutionCayleyPermIso]
  have hgv : g (u₁ * Group.involutionGen i) = u₂ * Group.involutionGen j := by
    simp only [g, RelIso.trans_apply, involutionCayleyMulLeftIso_apply, ← mul_assoc,
      inv_mul_cancel, one_mul]
    change u₂ * involutionFreeProductPerm (Equiv.swap i j) (Group.involutionGen i) =
      u₂ * Group.involutionGen j
    rw [involutionFreeProductPerm_gen, Equiv.swap_apply_left]
  exact ⟨g, by rw [g.image_orientedHalfTree, hgu, hgv]⟩

/-- Concrete `Fin 3` witness: the Cayley tree of `*_{i : Fin 3} (ℤ/2ℤ)` is a locally finite,
leafless, cocompact tree with geometrically dense automorphism group. -/
theorem involutionCayleyTree_fin_three_witness :
    (involutionCayleyTree (Fin 3)).IsTree ∧
      (involutionCayleyTree (Fin 3)).IsLeafless ∧
      (involutionCayleyTree (Fin 3)).IsCocompact ∧
      (involutionCayleyTree (Fin 3)).IsGeometricallyDense :=
  ⟨isTree_involutionCayleyTree (Fin 3), isLeafless_involutionCayleyTree (by decide),
    isCocompact_involutionCayleyTree (Fin 3), isGeometricallyDense_involutionCayleyTree (Fin 3)⟩

end InvolutionCayleyBaseCase

/-! ### 3. Hypothesis-Sharpness Counterexamples -/

section SharpnessWitnesses

private lemma eq_zero_of_mem_halfTree_pathGraph_three {x : Fin 3}
    (hx : x ∈ orientedHalfTree (pathGraph 3) 1 0) : x = 0 := by
  obtain ⟨p⟩ := (mem_orientedHalfTree_iff (pathGraph 3) 1 0 x).mp hx
  cases p with
  | nil => rfl
  | @cons _ y _ hadj _ =>
    rw [deleteEdges_adj, Set.mem_singleton_iff, pathGraph_adj] at hadj
    exfalso; fin_cases y
    · exact absurd hadj.1 (by decide)
    · exact hadj.2 (by decide)
    · exact absurd hadj.1 (by decide)

/-- Sharpness of leaflessness: the $3$-vertex path graph `pathGraph 3` is a locally finite
cocompact tree that is neither leafless nor geometrically dense. -/
theorem pathGraph_three_sharpness :
    (pathGraph 3).IsTree ∧
      (pathGraph 3).IsCocompact ∧
      ¬ (pathGraph 3).IsLeafless ∧
      ¬ (pathGraph 3).IsGeometricallyDense := by
  refine ⟨isTree_pathGraph_add_one 2, isCocompact_of_finite (pathGraph 3), ?_, ?_⟩
  · rw [isLeafless_iff]; push Not; refine ⟨0, ?_⟩
    have hsub : (pathGraph 3).neighborFinset 0 ⊆ ({1} : Finset (Fin 3)) := fun v hv ↦ by
      rw [mem_neighborFinset, pathGraph_adj] at hv; fin_cases v <;> simp_all
    have hcard := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, Finset.card_singleton] at hcard; omega
  · rw [isGeometricallyDense_iff]; push Not
    have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
    refine ⟨0, 1, 1, 0, h01, h01.symm, fun g hg ↦ ?_⟩
    have hg1 : g 1 = 0 := eq_zero_of_mem_halfTree_pathGraph_three
      (hg ⟨1, self_mem_orientedHalfTree (pathGraph 3) 0 1, rfl⟩)
    have hg2 : g 2 = 0 := eq_zero_of_mem_halfTree_pathGraph_three
      (hg ⟨2, Adj.reachable (deleteEdges_adj.mpr ⟨h12, by decide⟩), rfl⟩)
    exact absurd (g.injective (hg1.trans hg2.symm)) (by decide)

/-- Vertex type of the $3$-ray spider tree: a central vertex `none` together with three infinite
rays `some (i, n)` indexed by `i : Fin 3` and `n : ℕ`. -/
abbrev ThreeRayVertex : Type :=
  Option (Fin 3 × ℕ)

/-- The $3$-ray spider tree on `ThreeRayVertex`: `none` is adjacent to `some (i, 0)` for each
`i : Fin 3`, and each `some (i, n)` is adjacent to `some (i, n + 1)`. -/
def threeRayTree : SimpleGraph ThreeRayVertex where
  Adj u v := match u, v with
    | none, some (_, 0) => True
    | some (_, 0), none => True
    | some (i, n), some (j, m) => i = j ∧ (n + 1 = m ∨ m + 1 = n)
    | _, _ => False
  symm := ⟨by rintro (_ | ⟨i, _ | n⟩) (_ | ⟨j, _ | m⟩) h <;> simp_all [eq_comm, or_comm]⟩
  loopless := ⟨by rintro (_ | ⟨i, n⟩) h <;> simp at h⟩

/-- Adjacency characterization from the center `none` in `threeRayTree`. -/
@[simp, grind =]
theorem threeRayTree_adj_none_left {v : ThreeRayVertex} :
    threeRayTree.Adj none v ↔ ∃ i : Fin 3, v = some (i, 0) := by
  rcases v with _ | ⟨i, _ | n⟩ <;> simp [threeRayTree]

/-- Adjacency characterization to the center `none` in `threeRayTree`. -/
@[simp, grind =]
theorem threeRayTree_adj_none_right {u : ThreeRayVertex} :
    threeRayTree.Adj u none ↔ ∃ i : Fin 3, u = some (i, 0) := by
  rcases u with _ | ⟨i, _ | n⟩ <;> simp [threeRayTree]

/-- Adjacency characterization along rays in `threeRayTree`. -/
@[simp, grind =]
theorem threeRayTree_adj_some {i j : Fin 3} {n m : ℕ} :
    threeRayTree.Adj (some (i, n)) (some (j, m)) ↔
      i = j ∧ (n + 1 = m ∨ m + 1 = n) := by
  simp [threeRayTree]

/-- The $3$-ray spider tree `threeRayTree` is locally finite. -/
noncomputable instance instLocallyFiniteThreeRayTree : threeRayTree.LocallyFinite := by
  classical
  rintro (_ | ⟨i, _ | n⟩)
  · have hset : threeRayTree.neighborSet none = Set.range fun i : Fin 3 ↦ some (i, 0) := by
      ext v; simp [mem_neighborSet, eq_comm]
    rw [hset]; exact (Set.finite_range _).fintype
  · have hset : threeRayTree.neighborSet (some (i, 0)) =
        ({none, some (i, 1)} : Set ThreeRayVertex) := by
      ext v; rcases v with _ | ⟨j, _ | _ | m⟩ <;> simp [mem_neighborSet, eq_comm]
    rw [hset]; exact Set.Finite.fintype (by simp)
  · have hset : threeRayTree.neighborSet (some (i, n + 1)) =
        ({some (i, n), some (i, n + 2)} : Set ThreeRayVertex) := by
      ext v; rcases v with _ | ⟨j, m⟩ <;> simp [mem_neighborSet]; omega
    rw [hset]; exact Set.Finite.fintype (by simp)

private lemma threeRayTree_degree_none : threeRayTree.degree none = 3 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hfin : threeRayTree.neighborFinset none =
      Finset.univ.image (fun i : Fin 3 ↦ (some (i, 0) : ThreeRayVertex)) := by
    ext v; simp [mem_neighborFinset, eq_comm]
  have hinj : Function.Injective fun i : Fin 3 ↦ (some (i, 0) : ThreeRayVertex) :=
    fun _ _ h ↦ by simpa using h
  rw [hfin, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma threeRayTree_degree_some (i : Fin 3) :
    ∀ n : ℕ, threeRayTree.degree (some (i, n)) = 2
  | 0 => by
    classical
    have hfin : threeRayTree.neighborFinset (some (i, 0)) =
        ({none, some (i, 1)} : Finset ThreeRayVertex) := by
      ext v; rcases v with _ | ⟨j, _ | _ | m⟩ <;> simp [mem_neighborFinset, eq_comm]
    rw [← card_neighborFinset_eq_degree, hfin, Finset.card_pair (by simp)]
  | n + 1 => by
    classical
    have hfin : threeRayTree.neighborFinset (some (i, n + 1)) =
        ({some (i, n), some (i, n + 2)} : Finset ThreeRayVertex) := by
      ext v; rcases v with _ | ⟨j, m⟩ <;> simp [mem_neighborFinset]; omega
    rw [← card_neighborFinset_eq_degree, hfin, Finset.card_pair (by simp)]

private lemma threeRayTree_isLeafless : threeRayTree.IsLeafless := by
  rw [isLeafless_iff]; rintro (_ | ⟨i, n⟩)
  · rw [threeRayTree_degree_none]; omega
  · rw [threeRayTree_degree_some]

private lemma threeRayTree_iso_apply_none (g : threeRayTree ≃g threeRayTree) :
    g none = none := by
  have hu : threeRayTree.degree (g none) = 3 := by
    rw [g.degree_eq none, threeRayTree_degree_none]
  rcases h : g none with _ | ⟨i, n⟩
  · rfl
  · rw [h, threeRayTree_degree_some] at hu; omega

private def threeRayHeight : ThreeRayVertex → ℕ
  | none => 0
  | some (_, n) => n + 1

private lemma threeRayHeight_le_of_adj {u v : ThreeRayVertex} (h : threeRayTree.Adj u v) :
    threeRayHeight v ≤ threeRayHeight u + 1 := by
  rcases u with _ | ⟨i, _ | n⟩ <;> rcases v with _ | ⟨j, _ | m⟩ <;>
    simp [threeRayHeight] at h ⊢ <;> omega

private lemma threeRayHeight_le_walk_length :
    ∀ {u v : ThreeRayVertex} (p : threeRayTree.Walk u v),
      threeRayHeight v ≤ threeRayHeight u + p.length
  | _, _, .nil => Nat.le_add_right _ _
  | _, _, .cons hadj q => by
    have h1 := threeRayHeight_le_of_adj hadj; have h2 := threeRayHeight_le_walk_length q
    rw [Walk.length_cons]; omega

private def threeRayWalkFromNone (i : Fin 3) :
    ∀ n : ℕ, { p : threeRayTree.Walk none (some (i, n)) // p.length = n + 1 }
  | 0 => ⟨Walk.cons (by simp) Walk.nil, rfl⟩
  | n + 1 =>
    let ⟨p, hp⟩ := threeRayWalkFromNone i n
    ⟨p.concat (by simp), by simp [hp]⟩

private lemma threeRayTree_connected : threeRayTree.Connected := by
  have hreach : ∀ v : ThreeRayVertex, threeRayTree.Reachable none v := by
    rintro (_ | ⟨i, n⟩); · exact Reachable.rfl
    exact ⟨(threeRayWalkFromNone i n).val⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma threeRayTree_dist_none (i : Fin 3) (n : ℕ) :
    threeRayTree.dist none (some (i, n)) = n + 1 := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := threeRayWalkFromNone i n; exact (dist_le p).trans_eq hp
  · obtain ⟨p, hp⟩ := threeRayTree_connected.exists_walk_length_eq_dist none (some (i, n))
    have hle := threeRayHeight_le_walk_length p
    rw [threeRayHeight, threeRayHeight, zero_add, hp] at hle; exact hle

private lemma threeRay_eq_of_adj_of_height_le {u v₁ v₂ : ThreeRayVertex}
    (h₁ : threeRayTree.Adj u v₁) (h₂ : threeRayTree.Adj u v₂)
    (hle₁ : threeRayHeight v₁ ≤ threeRayHeight u)
    (hle₂ : threeRayHeight v₂ ≤ threeRayHeight u) : v₁ = v₂ := by
  rcases u with _ | ⟨i, _ | n⟩ <;> rcases v₁ with _ | ⟨j₁, _ | m₁⟩ <;>
    rcases v₂ with _ | ⟨j₂, _ | m₂⟩ <;> simp [threeRayHeight] at * <;> omega

private lemma threeRayTree_isAcyclic : threeRayTree.IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨u, hu_mem, hmax⟩ := Finset.exists_max_image c.support.toFinset
    threeRayHeight ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hu : u ∈ c.support := List.mem_toFinset.mp hu_mem
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hnil := hc'.not_nil
  have hsnd_mem : c'.snd ∈ c.support :=
    (c.mem_support_rotate_iff u hu).mp (c'.getVert_mem_support 1)
  have hpen_mem : c'.penultimate ∈ c.support :=
    (c.mem_support_rotate_iff u hu).mp (c'.getVert_mem_support (c'.length - 1))
  exact hc'.snd_ne_penultimate (threeRay_eq_of_adj_of_height_le
    (c'.adj_snd hnil) (c'.adj_penultimate hnil).symm
    (hmax c'.snd (List.mem_toFinset.mpr hsnd_mem))
    (hmax c'.penultimate (List.mem_toFinset.mpr hpen_mem)))

private lemma threeRayTree_not_isCocompact : ¬ threeRayTree.IsCocompact := by
  rw [isCocompact_iff]; intro hfin
  let f : ℕ → MulAction.orbitRel.Quotient (threeRayTree ≃g threeRayTree) ThreeRayVertex :=
    fun n ↦ Quotient.mk'' (some (0, n))
  have hinj : Function.Injective f := fun n m hnm ↦ by
    obtain ⟨g, hg⟩ := Quotient.exact hnm
    change g (some (0, m)) = some (0, n) at hg
    have hdist := g.dist_eq none (some (0, m))
    rw [threeRayTree_iso_apply_none g, hg, threeRayTree_dist_none,
      threeRayTree_dist_none] at hdist
    omega
  exact (Finite.of_injective f hinj).false

private lemma threeRayTree_not_isGeometricallyDense : ¬ threeRayTree.IsGeometricallyDense := by
  rw [isGeometricallyDense_iff]; push Not
  have h0 : threeRayTree.Adj (some (0, 0)) none := by simp
  refine ⟨some (0, 0), none, none, some (0, 0), h0, h0.symm, fun g hg ↦ ?_⟩
  have hg_mem : none ∈ orientedHalfTree threeRayTree none (some (0, 0)) := by
    have h1' := hg ⟨none, self_mem_orientedHalfTree threeRayTree (some (0, 0)) none, rfl⟩
    rwa [threeRayTree_iso_apply_none g] at h1'
  exact fst_notMem_orientedHalfTree ⟨threeRayTree_connected, threeRayTree_isAcyclic⟩ h0.symm hg_mem

/-- Sharpness of cocompactness: the $3$-ray spider tree `threeRayTree` is a locally finite
leafless tree that is neither cocompact nor geometrically dense. -/
theorem threeRayTree_sharpness :
    threeRayTree.IsTree ∧
      threeRayTree.IsLeafless ∧
      ¬ threeRayTree.IsCocompact ∧
      ¬ threeRayTree.IsGeometricallyDense :=
  ⟨⟨threeRayTree_connected, threeRayTree_isAcyclic⟩,
    threeRayTree_isLeafless,
    threeRayTree_not_isCocompact,
    threeRayTree_not_isGeometricallyDense⟩

end SharpnessWitnesses

end SimpleGraph
