/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungSystem
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.EnlargeStrip
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungParity
import Mathlib.Tactic.TypeStar

/-!
# Replacing one rung of a rung system

Let the lists `R u v` form a rung system of a 3-connected graph `J` in a Berge graph `G`. Let `P` be
a path outside the rung system that attaches to the rung `R i j` and to the sets at `i` and `j` in
one of the four ways of `BranchAlternatives`. Then the rung `R i j` can be replaced by a rung that
starts with `P`. This is `P` itself, or `P` followed by an end of `R i j`. The vertices of `P` are
added to the strip of `ij`, so the old rung and the new rung are rungs of the same strip. Hence
their lengths have the same parity.

## Main results

* `IsRungSystem.exists_replaced_rung`: the new rung system
* `IsRungSystem.mem_rungHeads_iff_of_eq`, `IsRungSystem.mem_rungHeads_of_notMem`: rungs that do not
  change keep their ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

namespace IsRungSystem

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {R R' : U → U → List V}

/-- If two rung systems have the same rung for the edge `ab`, then a vertex of this rung is in the
same sets for both systems. -/
theorem mem_rungHeads_iff_of_eq (hR : IsRungSystem G J R) (hR' : IsRungSystem G J R') {a b w : U}
    (hab : J.Adj a b) (h : R' a b = R a b) {x : V} (hx : x ∈ R a b) :
    x ∈ rungHeads J R' w ↔ x ∈ rungHeads J R w := by
  have key : ∀ {Q Q' : U → U → List V}, IsRungSystem G J Q → IsRungSystem G J Q' →
      Q' a b = Q a b → x ∈ Q a b → x ∈ rungHeads J Q w → x ∈ rungHeads J Q' w := by
    intro Q Q' hQ hQ' h hx hxw
    obtain ⟨s, t, hp, hs, ht⟩ := hQ.exists_isPathFrom hab
    obtain ⟨s', t', hp', hs', ht'⟩ := hQ'.exists_isPathFrom hab
    rw [h] at hp' hs' ht'
    rcases hQ.eq_or_eq_of_mem_rungHeads hab hx hxw with rfl | rfl
    · rw [hs' x hx, Option.some_injective _ (hp'.head?_eq.symm.trans hp.head?_eq)]
      exact (hs x hx).mp hxw
    · rw [ht' x hx, Option.some_injective _ (hp'.getLast?_eq.symm.trans hp.getLast?_eq)]
      exact (ht x hx).mp hxw
  exact ⟨key hR' hR h.symm (h ▸ hx), key hR hR' h hx⟩

/-- Let two rung systems differ only in the rung of `ij`. Then a vertex off the rung `R' i j` that
is in the set at `w` for `R'` is off the rung `R i j` and in the set at `w` for `R`. -/
theorem mem_rungHeads_of_notMem (hR : IsRungSystem G J R) (hR' : IsRungSystem G J R') {i j w : U}
    (hij : J.Adj i j) (hsame : ∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → R' a b = R a b) {x : V}
    (hx : x ∈ rungHeads J R' w) (hxR : x ∉ R' i j) : x ∈ rungHeads J R w ∧ x ∉ R i j := by
  obtain ⟨v, hwv, hxv⟩ := exists_mem_of_mem_rungHeads hx
  have hne : s(w, v) ≠ s(i, j) := fun h => hxR ((hR'.mem_congr hwv h).mp hxv)
  have hxv' : x ∈ R w v := hsame w v hwv hne ▸ hxv
  exact ⟨(hR.mem_rungHeads_iff_of_eq hR' hwv (hsame w v hwv hne) hxv').mp hx,
    fun h => hne (hR.edge_eq hwv hij hxv' h)⟩

/-- Let `P` be a list of vertices outside a rung system, and add its vertices to the strip of `ij`.
Suppose that the vertices in `A w`, added to the set at `w`, keep this a strip system, and that `L`
is a path through all of `P` that is a rung of the new strip. Then replacing `R i j` by `L` gives a
rung system, and the lengths of `L` and `R i j` have the same parity. -/
private theorem exists_rungSystem_of_rung [Finite U] (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hR : IsRungSystem G J R) {i j : U} (hij : J.Adj i j) {P L : List V} {s t : V}
    (hPR : ∀ x ∈ P, x ∉ rungUnion J R) {A : U → Set V}
    (hA : ∀ w, ∀ f ∈ A w, f ∈ P ∧ (w = i ∨ w = j))
    (hadj : ∀ f ∈ P, ∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → ∀ y ∈ R a b,
      (G.Adj f y ↔ ∃ w, f ∈ A w ∧ y ∈ rungHeads J R w))
    (hL : IsPathFrom G L s t) (hLP : ∀ x ∈ L, x ∈ R i j ∨ x ∈ P) (hPL : ∀ x ∈ P, x ∈ L)
    (hs : ∀ x ∈ L, (x ∈ rungHeads J R i ∪ A i ↔ x = s))
    (ht : ∀ x ∈ L, (x ∈ rungHeads J R j ∪ A j ↔ x = t)) :
    ∃ R', IsRungSystem G J R' ∧ R' i j = L ∧
      (∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → R' a b = R a b) ∧
      (Even (pathLength L) ↔ Even (pathLength (R i j))) := by
  have hF : {x | x ∈ P} ⊆ (stripSystemVertices J fun u v => {x | x ∈ R u v})ᶜ := hPR
  let S' := largerStrip (fun u v => {x | x ∈ R u v}) i j {x | x ∈ P}
  let N' : U → Set V := fun w => rungHeads J R w ∪ A w
  have hSN : IsJStripSystem G J S' N' := hR.isJStripSystem.largerStrip hij hF hA
    hadj fun f hf => ⟨L, s, t, hL, hLP, hs, ht, hPL f hf⟩
  have hchoice : RungChoice G J S' N' R := ⟨fun a b hab =>
    isUVRung_largerStrip hF (fun w f hf => (hA w f hf).1) (hR.rungChoice.isUVRung a b hab),
    hR.rungChoice.reverse⟩
  have hLR : IsUVRung G J S' N' i j L :=
    ⟨hij, fun x hx => (hLP x hx).imp id fun h => ⟨h, rfl⟩, s, t, hL, hs, ht⟩
  obtain ⟨R', hR', hR'L, hsame⟩ := hSN.exists_rungChoice_replacing hchoice hLR
  exact ⟨R', hR'.isRungSystem hG hJ hSN, hR'L, hsame,
    even_pathLength_iff_of_isUVRung hG hJ hSN hLR (hchoice.isUVRung i j hij)⟩

/-- Let `P` be a path from `p₁` to `p₂` outside a rung system of a 3-connected graph `J` in a Berge
graph `G`. Suppose that `P` attaches to the rung `R i j` from `r₁` to `r₂` and to the sets at `i`
and `j` in one of the four ways of `BranchAlternatives`. Then some rung system differs from the
given one only in the rung of `ij`. The new rung starts at `p₁`, its length has the parity of the
old one, and it is `P` or it ends at `r₂`. -/
theorem exists_replaced_rung [Finite U] (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hR : IsRungSystem G J R) {i j : U} (hij : J.Adj i j) {P : List V} {p₁ p₂ r₁ r₂ : V}
    (hP : IsPathFrom G P p₁ p₂) (hPR : ∀ x ∈ P, x ∉ rungUnion J R)
    (hr : IsPathFrom G (R i j) r₁ r₂) (h₁ : ∀ x ∈ R i j, (x ∈ rungHeads J R i ↔ x = r₁))
    (h₂ : ∀ x ∈ R i j, (x ∈ rungHeads J R j ↔ x = r₂))
    (halt : BranchAlternatives G (rungUnion J R) (rungHeads J R i) (rungHeads J R j) (R i j) r₁ r₂ P
      p₁ p₂) :
    ∃ R', IsRungSystem G J R' ∧ (∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → R' a b = R a b) ∧
      (Even (pathLength (R' i j)) ↔ Even (pathLength (R i j))) ∧ (R' i j).head? = some p₁ ∧
      (R' i j = P ∨ (R' i j).getLast? = some r₂) := by
  obtain ⟨hr₁, hr₂⟩ := hr.ends_mem
  obtain ⟨hp₁, hp₂⟩ := hP.ends_mem
  have hK : ∀ {a b x}, J.Adj a b → x ∈ R a b → x ∈ rungUnion J R := fun hab hx =>
    mem_rungUnion.mpr ⟨_, _, hab, hx⟩
  -- a vertex of another rung is not on `R i j`, and a vertex of `P` is in no set
  have hoff : ∀ {a b y}, J.Adj a b → s(a, b) ≠ s(i, j) → y ∈ R a b → y ∉ R i j :=
    fun hab hne hy hy' => hne (hR.edge_eq hab hij hy hy')
  have hPN : ∀ {x w}, x ∈ P → x ∉ rungHeads J R w := fun hx hxw =>
    hPR _ hx (rungHeads_subset _ hxw)
  rcases halt.first_or_off_rung hP hr₁ hr₂ with ⟨hN₁, ⟨z, hz, hz'⟩, hno⟩ | ⟨hN₁, hN₂, hno⟩
  · -- follow `P`, and then the end of `R i j` that starts at the last neighbour of `p₂`
    obtain ⟨D, d, hDR, hDr, hD, hDadj⟩ := hr.exists_suffix_from_last_of_ne ⟨z, hz.1, hz.2, hz'⟩
    have hDP : ∀ x ∈ P, x ∉ D := fun x hx hx' => hPR x hx (hK hij (hDR.subset hx'))
    have hDi : ∀ x ∈ D, x ∉ rungHeads J R i := fun x hx hxi =>
      ne_of_mem_of_not_mem hx hDr ((h₁ x (hDR.subset hx)).mp hxi)
    have hL := hP.append hD hDP fun x hx y hy => ⟨fun hxy => by
      rcases hno x hx y (hK hij (hDR.subset hy)) (ne_of_mem_of_not_mem hy hDr) hxy with ⟨-, h⟩ |
        ⟨rfl, -⟩
      exacts [absurd h.1 (hDi y hy), ⟨rfl, (hDadj y hy).mp hxy⟩],
      fun ⟨hxp, hyp⟩ => hxp ▸ (hDadj y hy).mpr hyp⟩
    -- the only edges from `P` to other rungs join `p₁` to the heads at `i`
    have hadj : ∀ f ∈ P, ∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → ∀ y ∈ R a b,
        (G.Adj f y ↔ ∃ w, (w = i ∧ f = p₁) ∧ y ∈ rungHeads J R w) := by
      intro f hf a b hab hne y hy
      have hyr : y ≠ r₁ := fun h => hoff hab hne hy (h ▸ hr₁)
      refine ⟨fun hfy => ?_, ?_⟩
      · rcases hno f hf y (hK hab hy) hyr hfy with ⟨h, h'⟩ | ⟨-, h⟩
        exacts [⟨i, ⟨rfl, h⟩, h'.1⟩, absurd h.1 (hoff hab hne hy)]
      · rintro ⟨w, ⟨rfl, rfl⟩, hyw⟩
        exact hN₁ y ⟨hyw, hyr⟩
    -- on the new rung, only `p₁` belongs to the new set at `i`, and only `r₂` to the set at `j`
    have hs : ∀ x ∈ P ++ D, (x ∈ rungHeads J R i ∨ i = i ∧ x = p₁ ↔ x = p₁) := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (or_iff_right (hPN hx)).trans (and_iff_right rfl)
      · have hxp : x ≠ p₁ := fun h => hDP p₁ hp₁ (h ▸ hx)
        exact iff_of_false (fun h => h.elim (hDi x hx) fun h => hxp h.2) hxp
    have ht : ∀ x ∈ P ++ D, (x ∈ rungHeads J R j ∨ j = i ∧ x = p₁ ↔ x = r₂) := by
      intro x hx
      refine (or_iff_left fun h => hij.ne' h.1).trans ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact iff_of_false (hPN hx) fun h => hPR x hx (hK hij (h ▸ hr₂))
      · exact h₂ x (hDR.subset hx)
    obtain ⟨R', hR', hR'L, hsame, hpar⟩ := exists_rungSystem_of_rung hG hJ hR hij
      (A := fun w => {x | w = i ∧ x = p₁}) hPR (fun w f hf => ⟨hf.2 ▸ hp₁, Or.inl hf.1⟩) hadj hL
      (fun x hx => (List.mem_append.mp hx).symm.imp (hDR.subset ·) id)
      (fun x hx => List.mem_append_left _ hx) hs ht
    refine ⟨R', hR', hsame, hR'L ▸ hpar, ?_, Or.inr ?_⟩
    exacts [hR'L ▸ hL.head?_eq, hR'L ▸ hL.getLast?_eq]
  · -- the path `P` is the new rung
    -- the only edges from `P` to other rungs join `p₁` to the heads at `i`, and `p₂` to those at
    -- `j`
    have hadj : ∀ f ∈ P, ∀ a b, J.Adj a b → s(a, b) ≠ s(i, j) → ∀ y ∈ R a b,
        (G.Adj f y ↔ ∃ w, (w = i ∧ f = p₁ ∨ w = j ∧ f = p₂) ∧ y ∈ rungHeads J R w) := by
      intro f hf a b hab hne y hy
      have hyR := hoff hab hne hy
      refine ⟨fun hfy => ?_, ?_⟩
      · rcases hno f hf y (hK hab hy) hyR hfy with ⟨h, h'⟩ | ⟨h, h'⟩
        exacts [⟨i, Or.inl ⟨rfl, h⟩, h'⟩, ⟨j, Or.inr ⟨rfl, h⟩, h'⟩]
      · rintro ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hyw⟩
        exacts [hN₁ y hyw hyR, hN₂ y hyw hyR]
    obtain ⟨R', hR', hR'L, hsame, hpar⟩ := exists_rungSystem_of_rung hG hJ hR hij
      (A := fun w => {x | w = i ∧ x = p₁ ∨ w = j ∧ x = p₂}) hPR
      (fun w f hf => hf.elim (fun h => ⟨h.2 ▸ hp₁, Or.inl h.1⟩) fun h => ⟨h.2 ▸ hp₂, Or.inr h.1⟩)
      hadj hP (fun x hx => Or.inr hx) (fun x hx => hx)
      (fun x hx => (or_iff_right (hPN hx)).trans
        ((or_iff_left fun h => hij.ne h.1).trans (and_iff_right rfl)))
      fun x hx => (or_iff_right (hPN hx)).trans
        ((or_iff_right fun h => hij.ne' h.1).trans (and_iff_right rfl))
    exact ⟨R', hR', hsame, hR'L ▸ hpar, hR'L ▸ hP.head?_eq, Or.inl hR'L⟩

end IsRungSystem

end PaperLib.PerfectGraph
