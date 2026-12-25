/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.MinimalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.DifferentTraversals
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.EveryChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.OddRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ZeroRungOfDegenerate
import Mathlib.Tactic.TypeStar

/-!
# The rungs between two disjoint traversals

This file finishes the proof that a minimal connected set `F` with nonlocal attachments to a maximal
`J`-strip system does not exist. By the earlier steps, `F` is the vertex set of a path, every choice
of rungs has a traversal with respect to the two ends of the path, and two choices `R₀` and `R₁`
have different traversals `uu'` and `vv'`. Every strip with an attachment belongs to an edge that
contains `u` or `u'`.

The rungs of `R₁` at `v` and at `v'` have attachments, except perhaps the one for `vv'`. So every
neighbour of `v` other than `v'` is `u` or `u'`, and the same holds for `v'`. As `J` is 3-connected,
it follows that `J` is `K₄` on `u, u', v, v'`. Call the four edges between `{u, u'}` and `{v, v'}`
the cross edges. On the cross edges, every rung of `R₀` has exactly one edge to `F`, and this edge
starts at the end of the rung in `N u` or `N u'`. For `R₁` it starts at the end in `N v` or `N v'`.

Replace the rung of `R₀` for the cross edge `uv` by the rung of `R₁`. The new choice has a
traversal, and all its cross rungs have a neighbour in `F`, so the traversal is `uu'` or `vv'`. If
it is `uu'`, then the end of the rung of `R₁` in `N v` is also its end in `N u`, so this rung has
length zero. If it is `vv'`, then the same argument shows that the other three cross rungs of `R₀`
have length zero, and that the vertices of `F` seen by the cross rungs of `R₀` at `u` and `u'` are
the same. The four cross rungs form a hole, so the rung of `R₀` for `uv` has even length. If this
length were positive, then a second hole through `F` would show that it is odd. So all four cross
rungs of `R₀` have length zero. But then `R₀` forms a degenerate line graph, which is excluded for
`K₄`. Hence the first case holds for every cross edge. So all four cross rungs of `R₁` have length
zero, and this is excluded in the same way.

## Main results

* `MinimalNonlocalSet.false`: there is no minimal connected set with nonlocal attachments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {F : Set V} {f₁ fn : V}
  {R R₀ R₁ : U → U → List V} {u u' v v' : U}

/-! ## Four vertices -/

/-- The vertices of `J` are the four different vertices `u, u', v, v'`, and `u` and `u'` are both
adjacent to `v` and to `v'`. -/
private structure FourVertices (J : SimpleGraph U) (u u' v v' : U) : Prop where
  left_ne : u ≠ u'
  right_ne : v ≠ v'
  adj : ∀ x ∈ ({u, u'} : Set U), ∀ y ∈ ({v, v'} : Set U), J.Adj x y
  cover : ∀ w : U, w = u ∨ w = u' ∨ w = v ∨ w = v'

/-- The pairs `u, u'` and `v, v'` can be exchanged. -/
private theorem FourVertices.symm (hq : FourVertices J u u' v v') : FourVertices J v v' u u' :=
  ⟨hq.right_ne, hq.left_ne, fun x hx y hy => (hq.adj y hy x hx).symm, fun w => by
    rcases hq.cover w with e | e | e | e <;> simp [e]⟩

/-- The vertices `v` and `v'` can be exchanged. -/
private theorem FourVertices.swap_right (hq : FourVertices J u u' v v') :
    FourVertices J u u' v' v :=
  ⟨hq.left_ne, hq.right_ne.symm, fun x hx y hy => hq.adj x hx y (Or.symm hy), fun w => by
    rcases hq.cover w with e | e | e | e <;> simp [e]⟩

/-- Let `F` be a minimal connected set with nonlocal attachments, and suppose every strip with a
neighbour of `F` belongs to an edge that contains `u` or `u'`. If some choice of rungs has a
traversal `vv' ≠ uu'`, then `J` has the four vertices `u, u', v, v'` and no others. -/
private theorem MinimalNonlocalSet.fourVertices [Finite U] (h : MinimalNonlocalSet G J S N F)
    (hR : RungChoice G J S N R) (hf₁ : f₁ ∈ F) (hfn : fn ∈ F)
    (hT : IsTraversal G J N F f₁ fn R v v') (huu' : u ≠ u') (hne : s(v, v') ≠ s(u, u'))
    (hmeet : ∀ a b : U, J.Adj a b → ∀ z ∈ S a b, (∃ f ∈ F, G.Adj z f) →
      (a = u ∨ b = u) ∨ a = u' ∨ b = u') : FourVertices J u u' v v' := by
  have hJ := h.isVertexConnected
  -- an edge `pw` at an end `p` of a traversal `pq` contains `u` or `u'`, unless `w = q`
  have hend : ∀ {p q : U} {f g : V}, IsTraversal G J N F f g R p q → f ∈ F → ∀ w : U,
      J.Adj p w → w ≠ q → (p = u ∨ w = u) ∨ p = u' ∨ w = u' := by
    intro p q f g hT' hf w hpw hwq
    obtain ⟨z, hz, -, hzf⟩ := hT'.exists_adj_first hR hf hpw hwq
    exact hmeet p w hpw z ((hR.isUVRung p w hpw).mem_strip z hz) ⟨f, hf, hzf⟩
  -- otherwise `q` would be `u` or `u'` as well, and `pq` would be the edge `uu'`
  have hoff : ∀ {p q : U} {f g : V}, IsTraversal G J N F f g R p q → g ∈ F →
      s(p, q) ≠ s(u, u') → p ≠ u ∧ p ≠ u' := by
    intro p q f g hT' hg hne'
    refine not_or.mp fun (hp : p = u ∨ p = u') => ?_
    obtain ⟨w, hqw, hwu, hwu'⟩ := hJ.exists_adj_ne_ne q u u'
    have hwp : w ≠ p := by
      rintro rfl
      exact hp.elim hwu hwu'
    have hq : q = u ∨ q = u' := by
      rcases hend hT'.symm hg w hqw hwp with (e | e) | e | e
      · exact Or.inl e
      · exact absurd e hwu
      · exact Or.inr e
      · exact absurd e hwu'
    have hpq := hT'.adj.ne
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] at hpq hne'
    · exact hpq rfl
    · exact hne' rfl
    · exact hne' Sym2.eq_swap
    · exact hpq rfl
  have hN : ∀ {p q : U} {f g : V}, IsTraversal G J N F f g R p q → f ∈ F → p ≠ u ∧ p ≠ u' →
      ∀ w : U, J.Adj p w → w = q ∨ w = u ∨ w = u' := by
    intro p q f g hT' hf hp w hpw
    by_cases hwq : w = q
    · exact Or.inl hwq
    · rcases hend hT' hf w hpw hwq with (e | e) | e | e
      · exact absurd e hp.1
      · exact Or.inr (Or.inl e)
      · exact absurd e hp.2
      · exact Or.inr (Or.inr e)
  have hv := hoff hT hfn hne
  have hv' := hoff hT.symm hf₁ fun e => hne (Sym2.eq_swap.trans e)
  have hcover := hJ.cover_of_adj hv.1 hv.2 (hN hT hf₁ hv) (hN hT.symm hfn hv')
  obtain ⟨φ⟩ := hJ.nonempty_iso_top_of_injective Function.injective_id hcover
  have hadj : ∀ {x y : U}, x ≠ y → J.Adj x y := fun hxy =>
    φ.map_adj_iff.mp ((SimpleGraph.top_adj _ _).mpr (φ.injective.ne hxy))
  refine ⟨huu', hT.adj.ne, ?_, fun w => ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl)
    exacts [hadj hv.1.symm, hadj hv'.1.symm, hadj hv.2.symm, hadj hv'.2.symm]
  · rcases hcover w with e | e | e | e <;> simp [e]

/-- Let `h, i, j, k` be four different vertices. A pair `p, q` that meets each of the pairs `hj`,
`hk`, `ij` and `ik` is `hi` or `jk`. -/
private theorem edge_meeting_four {h i j k p q : U} (hnd : [h, i, j, k].Nodup)
    (d1 : h = p ∨ h = q ∨ j = p ∨ j = q) (d2 : h = p ∨ h = q ∨ k = p ∨ k = q)
    (d3 : i = p ∨ i = q ∨ j = p ∨ j = q) (d4 : i = p ∨ i = q ∨ k = p ∨ k = q) :
    (p = h ∧ q = i) ∨ (p = i ∧ q = h) ∨ (p = j ∧ q = k) ∨ (p = k ∧ q = j) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  grind

/-! ## The edges between the cross rungs and `F` -/

/-- For every `x ∈ C` and `y ∈ D`, the only edge between the rung `R x y` and `F` joins the end of
the rung in `N x` to the vertex `φ x` of `F`, which does not depend on `y`. -/
private def SeesFrom (G : SimpleGraph V) (N : U → Set V) (F : Set V) (R : U → U → List V)
    (φ : U → V) (C D : Set U) : Prop :=
  ∀ x ∈ C, φ x ∈ F ∧ ∀ y ∈ D, ∀ z ∈ R x y, ∀ f ∈ F, (G.Adj z f ↔ z ∈ N x ∧ f = φ x)

/-- The condition passes to subsets. -/
private theorem SeesFrom.mono {φ : U → V} {C C' D D' : Set U} (hs : SeesFrom G N F R φ C D)
    (hC : C' ⊆ C) (hD : D' ⊆ D) : SeesFrom G N F R φ C' D' := fun x hx =>
  ⟨(hs x (hC hx)).1, fun y hy => (hs x (hC hx)).2 y (hD hy)⟩

/-- If `uu'` is a traversal of a choice of rungs, then on the rungs for the cross edges the only
edges to `F` start at the ends in `N u` and `N u'`. -/
private theorem IsTraversal.exists_seesFrom (hT : IsTraversal G J N F f₁ fn R u u')
    (hSN : IsJStripSystem G J S N) (hR : RungChoice G J S N R) (hf₁ : f₁ ∈ F) (hfn : fn ∈ F)
    (hq : FourVertices J u u' v v') : ∃ φ : U → V, SeesFrom G N F R φ {u, u'} {v, v'} := by
  classical
  refine ⟨fun x => if x = u then f₁ else fn, fun x hx => ⟨?_, fun y hy z hz f hf => ?_⟩⟩
  · dsimp only
    split_ifs
    · exact hf₁
    · exact hfn
  · have hxy := hq.adj x hx y hy
    have huy := (hq.adj u (Or.inl rfl) y hy).ne
    have hu'y := (hq.adj u' (Or.inr rfl) y hy).ne
    have hne : s(x, y) ≠ s(u, u') := fun e =>
      (Sym2.mem_iff.mp (e ▸ Sym2.mem_mk_right x y : y ∈ s(u, u'))).elim huy.symm hu'y.symm
    have hzS := (hR.isUVRung x y hxy).mem_strip z hz
    rw [hT.adj_iff x y hxy hne z hz f hf]
    have hx' : x = u ∨ x = u' := hx
    rcases hx' with e | e <;> rw [e] at hxy hzS ⊢
    · have hzN : z ∉ N u' := hSN.notMem_N_of_mem_strip hxy hq.left_ne.symm hu'y hzS
      simp [hzN]
    · have hzN : z ∉ N u := hSN.notMem_N_of_mem_strip hxy hq.left_ne huy hzS
      simp [hzN, hq.left_ne.symm]

/-- Let `pq` be a traversal of a choice of rungs, and suppose all cross rungs have a neighbour in
`F`. Then `pq` is `uu'` or `vv'`, and on the cross rungs the only edges to `F` start at the ends in
`N u` and `N u'`, or they start at the ends in `N v` and `N v'`. -/
private theorem IsTraversal.exists_seesFrom_or {p q : U} (hT : IsTraversal G J N F f₁ fn R p q)
    (hSN : IsJStripSystem G J S N) (hR : RungChoice G J S N R) (hf₁ : f₁ ∈ F) (hfn : fn ∈ F)
    (hq : FourVertices J u u' v v')
    (hF : ∀ x ∈ ({u, u'} : Set U), ∀ y ∈ ({v, v'} : Set U), ∃ z ∈ R x y, ∃ f ∈ F, G.Adj z f) :
    (∃ φ : U → V, SeesFrom G N F R φ {u, u'} {v, v'}) ∨
      ∃ φ : U → V, SeesFrom G N F R φ {v, v'} {u, u'} := by
  have hu : u ∈ ({u, u'} : Set U) := Or.inl rfl
  have hu' : u' ∈ ({u, u'} : Set U) := Or.inr rfl
  have hv : v ∈ ({v, v'} : Set U) := Or.inl rfl
  have hv' : v' ∈ ({v, v'} : Set U) := Or.inr rfl
  have hmeet : ∀ x ∈ ({u, u'} : Set U), ∀ y ∈ ({v, v'} : Set U),
      x = p ∨ x = q ∨ y = p ∨ y = q := by
    intro x hx y hy
    have hxy := hq.adj x hx y hy
    obtain ⟨z, hz, f, hf, hzf⟩ := hF x hx y hy
    have hzS := (hR.isUVRung x y hxy).mem_strip z hz
    by_cases he : s(x, y) = s(p, q)
    · exact (Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_left x y : x ∈ s(p, q))).imp id Or.inl
    · rcases (hT.adj_iff x y hxy he z hz f hf).mp hzf with ⟨hzN, -⟩ | ⟨hzN, -⟩ <;>
        rcases hSN.eq_or_eq_of_mem_strip_of_mem_N hxy hzS hzN with e | e <;> simp [e]
  have hnd : [u, u', v, v'].Nodup := by simp [hq.left_ne, (hq.adj u hu v hv).ne,
      (hq.adj u hu v' hv').ne, (hq.adj u' hu' v hv).ne, (hq.adj u' hu' v' hv').ne, hq.right_ne]
  have hpq := edge_meeting_four hnd (hmeet u hu v hv) (hmeet u hu v' hv')
    (hmeet u' hu' v hv) (hmeet u' hu' v' hv')
  rcases hpq with ⟨hp, hq'⟩ | ⟨hp, hq'⟩ | ⟨hp, hq'⟩ | ⟨hp, hq'⟩ <;> rw [hp, hq'] at hT
  · exact Or.inl (hT.exists_seesFrom hSN hR hf₁ hfn hq)
  · exact Or.inl (hT.symm.exists_seesFrom hSN hR hfn hf₁ hq)
  · exact Or.inr (hT.exists_seesFrom hSN hR hf₁ hfn hq.symm)
  · exact Or.inr (hT.symm.exists_seesFrom hSN hR hfn hf₁ hq.symm)

/-! ## The lengths of the cross rungs -/

/-- In the four-vertex case, the rungs of a choice for the four cross edges do not all have length
zero. Otherwise the choice would form a degenerate line graph. -/
private theorem MinimalNonlocalSet.false_of_zero_cross [Finite U]
    (h : MinimalNonlocalSet G J S N F) (hq : FourVertices J u u' v v')
    (hR : RungChoice G J S N R) (h₁ : pathLength (R u v) = 0) (h₂ : pathLength (R u v') = 0)
    (h₃ : pathLength (R u' v) = 0) (h₄ : pathLength (R u' v') = 0) : False := by
  have hJ := h.isVertexConnected
  have huv := hq.adj u (Or.inl rfl) v (Or.inl rfl)
  have huv' := hq.adj u (Or.inl rfl) v' (Or.inr rfl)
  have hu'v := hq.adj u' (Or.inr rfl) v (Or.inl rfl)
  have hu'v' := hq.adj u' (Or.inr rfl) v' (Or.inr rfl)
  obtain ⟨n, H, hForms⟩ :=
    exists_formsLineGraph_of_rungs G h.isBerge J hJ S N h.isJStripSystem hR
  have hK₄ := hJ.nonempty_iso_top_of_injective Function.injective_id hq.cover
  refine h.nondegenerate n H R hForms hK₄ (degenerate_of_zero_four_cycle hJ h.isJStripSystem hForms
    hK₄ (by simp [huv.ne, hq.left_ne, huv'.ne, hu'v.ne', hq.right_ne, hu'v'.ne]) (fun w => ?_)
    h₁ ?_ h₄ ?_)
  · rcases hq.cover w with e | e | e | e <;> simp [e]
  · rw [hR.reverse u' v hu'v, pathLength_reverse]
    exact h₃
  · rw [hR.reverse u v' huv', pathLength_reverse]
    exact h₂

/-- Let `R₀` and `R₁` be choices of rungs. Suppose that on the cross rungs of `R₀` the only edges to
`F` start at the ends in `N u` and `N u'`, and that on those of `R₁` they start at the ends in `N v`
and `N v'`. If every choice of rungs has a traversal, then the rung `R₁ u v` has length zero. -/
private theorem MinimalNonlocalSet.pathLength_cross_eq_zero [Finite U]
    (h : MinimalNonlocalSet G J S N F) (hq : FourVertices J u u' v v')
    (hR₀ : RungChoice G J S N R₀) (hR₁ : RungChoice G J S N R₁) (hf₁ : f₁ ∈ F) (hfn : fn ∈ F)
    (hT : ∀ R : U → U → List V, RungChoice G J S N R →
      ∃ p q : U, IsTraversal G J N F f₁ fn R p q)
    {φ₀ φ₁ : U → V} (hs₀ : SeesFrom G N F R₀ φ₀ {u, u'} {v, v'})
    (hs₁ : SeesFrom G N F R₁ φ₁ {v, v'} {u, u'}) : pathLength (R₁ u v) = 0 := by
  have hSN := h.isJStripSystem
  have hu : u ∈ ({u, u'} : Set U) := Or.inl rfl
  have hu' : u' ∈ ({u, u'} : Set U) := Or.inr rfl
  have hv : v ∈ ({v, v'} : Set U) := Or.inl rfl
  have hv' : v' ∈ ({v, v'} : Set U) := Or.inr rfl
  have huv := hq.adj u hu v hv
  have huv' := hq.adj u hu v' hv'
  have hu'v := hq.adj u' hu' v hv
  -- the end of `R₁ u v` in `N v` is adjacent to `φ₁ v`
  obtain ⟨y, hy, -, hyN, -⟩ := (hR₁.isUVRung v u huv.symm).exists_head
  have hvF := (hs₁ v hv).1
  have hyf : G.Adj y (φ₁ v) := ((hs₁ v hv).2 u hu y hy _ hvF).mpr ⟨hyN, rfl⟩
  rw [hR₁.reverse u v huv, List.mem_reverse] at hy
  -- the end of `R₀ x w` in `N x` is adjacent to `φ₀ x`
  have hend : ∀ x ∈ ({u, u'} : Set U), ∀ w ∈ ({v, v'} : Set U),
      ∃ z ∈ R₀ x w, z ∈ N x ∧ G.Adj z (φ₀ x) := by
    intro x hx w hw
    obtain ⟨z, hz, -, hzN, -⟩ := (hR₀.isUVRung x w (hq.adj x hx w hw)).exists_head
    exact ⟨z, hz, hzN, ((hs₀ x hx).2 w hw z hz _ (hs₀ x hx).1).mpr ⟨hzN, rfl⟩⟩
  -- replace the rung `R₀ u v` by `R₁ u v`
  obtain ⟨R, hR, hRuv, hagree⟩ := hSN.exists_rungChoice_replacing hR₀ (hR₁.isUVRung u v huv)
  obtain ⟨p, q, hpq⟩ := hT R hR
  have hF : ∀ x ∈ ({u, u'} : Set U), ∀ w ∈ ({v, v'} : Set U),
      ∃ z ∈ R x w, ∃ f ∈ F, G.Adj z f := by
    intro x hx w hw
    by_cases he : s(x, w) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨hxu, hwv⟩ | ⟨hxv, -⟩
      · rw [hxu, hwv, hRuv]
        exact ⟨y, hy, _, hvF, hyf⟩
      · exact absurd hxv (hq.adj x hx v hv).ne
    · obtain ⟨z, hz, -, hzf⟩ := hend x hx w hw
      rw [hagree x w (hq.adj x hx w hw) he]
      exact ⟨z, hz, _, (hs₀ x hx).1, hzf⟩
  rcases hpq.exists_seesFrom_or hSN hR hf₁ hfn hq hF with ⟨φ, hs⟩ | ⟨φ, hs⟩
  · exact (hR₁.isUVRung u v huv).pathLength_eq_zero_of_common_end hy
      (((hs u hu).2 v hv y (by rw [hRuv]; exact hy) _ hvF).mp hyf).1 hyN
  · exfalso
    -- the other three cross rungs of `R₀` have length zero
    have hzero : ∀ x ∈ ({u, u'} : Set U), ∀ w ∈ ({v, v'} : Set U), s(x, w) ≠ s(u, v) →
        pathLength (R₀ x w) = 0 ∧ φ₀ x = φ w ∧ ∃ z ∈ R₀ x w, z ∈ N w ∧ G.Adj z (φ₀ x) := by
      intro x hx w hw hne
      have hxw := hq.adj x hx w hw
      obtain ⟨z, hz, hzN, hzf⟩ := hend x hx w hw
      have hz' : z ∈ R w x := by
        rw [hR.reverse x w hxw, hagree x w hxw hne, List.mem_reverse]
        exact hz
      obtain ⟨hzN', he⟩ := ((hs w hw).2 x hx z hz' _ (hs₀ x hx).1).mp hzf
      exact ⟨(hR₀.isUVRung x w hxw).pathLength_eq_zero_of_common_end hz hzN hzN',
        he, z, hz, hzN', hzf⟩
    obtain ⟨h₂, e₂, -⟩ := hzero u hu v' hv' fun e => hq.right_ne (Sym2.congr_right.mp e).symm
    obtain ⟨h₃, -, z, hz, hzN, hzf⟩ :=
      hzero u' hu' v hv fun e => hq.left_ne (Sym2.congr_left.mp e).symm
    obtain ⟨h₄, e₄, -⟩ := hzero u' hu' v' hv' fun e =>
      (Sym2.eq_iff.mp e).elim (fun e => hq.left_ne e.1.symm) fun e => hu'v.ne e.1
    refine h.false_of_zero_cross hq hR₀ ?_ h₂ h₃ h₄
    -- the four cross rungs form a hole, and `R₀ u v`, `z` and `φ₀ u = φ₀ u'` form another one
    by_contra hpos
    obtain ⟨r, hr, -, hrN, hruniq⟩ := (hR₀.isUVRung u v huv).exists_head
    have hsee := (hs₀ u hu).2 v hv
    have huF := (hs₀ u hu).1
    have hodd := odd_pathLength_rung_of_adj_ends h.isBerge hSN hu'v hq.left_ne
      (hR₀.isUVRung u v huv) (f := φ₀ u) (h.subset_compl huF) hr hrN
      ((hsee r hr _ huF).mpr ⟨hrN, rfl⟩)
      (fun x hx hxf => hruniq x hx ((hsee x hx _ huF).mp hxf).1) hzN
      ((hR₀.isUVRung u' v hu'v).mem_strip z hz) (by rw [e₂, ← e₄]; exact hzf)
      (Nat.pos_of_ne_zero hpos)
    have hu'v' := hq.adj u' hu' v' hv'
    have hsum := sum_rung_lengths_modEq h.isBerge h.isVertexConnected hSN hR₀.isUVRung
      (c := [u, v, u', v']) (by simp)
      (by simp [huv.ne, hq.left_ne, huv'.ne, hu'v.ne', hq.right_ne, hu'v'.ne])
      (by simp [huv, hu'v.symm, hu'v', huv'.symm])
    refine Nat.not_even_iff_odd.mpr hodd (Nat.even_iff.mpr ?_)
    simpa [Nat.ModEq, hR₀.reverse u' v hu'v, hR₀.reverse u v' huv', h₂, h₃, h₄] using hsum

/-- In a finite graph, no set satisfies `MinimalNonlocalSet`. -/
protected theorem MinimalNonlocalSet.false [Finite V] [Finite U]
    (h : MinimalNonlocalSet G J S N F) : False := by
  have hSN := h.isJStripSystem
  obtain ⟨P, f₁, fn, R₀, u, u', hP, hPF, hR₀, hT₀, hmeet⟩ := h.exists_traversal
  obtain ⟨R₁, v, v', hR₁, hT₁, hne⟩ := h.exists_different_traversal hP hPF hR₀ hT₀
  have hf₁ : f₁ ∈ F := hPF.subset hP.ends_mem.1
  have hfn : fn ∈ F := hPF.subset hP.ends_mem.2
  have hq := h.fourVertices hR₁ hf₁ hfn hT₁ hT₀.adj.ne hne hmeet
  obtain ⟨φ₀, hs₀⟩ := hT₀.exists_seesFrom hSN hR₀ hf₁ hfn hq
  obtain ⟨φ₁, hs₁⟩ := hT₁.exists_seesFrom hSN hR₁ hf₁ hfn hq.symm
  -- for `x ∈ {u, u'}` and `y ∈ {v, v'}`, the rung `R₁ x y` has length zero
  have hzero : ∀ {x x' y y' : U}, FourVertices J x x' y y' → ({x, x'} : Set U) ⊆ {u, u'} →
      ({y, y'} : Set U) ⊆ {v, v'} → pathLength (R₁ x y) = 0 := fun hq' hx hy =>
    h.pathLength_cross_eq_zero hq' hR₀ hR₁ hf₁ hfn
      (fun R hR => h.exists_isTraversal hP hPF hR₀ hT₀ hR) (hs₀.mono hx hy) (hs₁.mono hy hx)
  have hq' := hq.symm.swap_right.symm
  have hu := (Set.pair_comm u' u).subset
  have hv := (Set.pair_comm v' v).subset
  exact h.false_of_zero_cross hq hR₁ (hzero hq subset_rfl subset_rfl)
    (hzero hq.swap_right subset_rfl hv) (hzero hq' hu subset_rfl) (hzero hq'.swap_right hu hv)

end PaperLib.PerfectGraph
